/*---------------------------------------------------------------------------
  Copyright 2026, Tim Whiting, Microsoft Research, Daan Leijen.

  This is free software; you can redistribute it and/or modify it under the
  terms of the Apache License, Version 2.0. A copy of the License can be
  found in the LICENSE file at the root of this distribution.
---------------------------------------------------------------------------*/

// Threading primitives for `std/async`, built on libuv.
//
// - `kk_uv_queue_work` : run a pure computation on a libuv threadpool worker
//   thread and deliver the (thread-shared) result back on the owning loop.
//
// The heap is thread-local and Perceus refcounts are non-atomic, so anything
// that crosses a thread boundary is marked thread-shared first (atomic
// refcounts) exactly as `kk_task_schedule`/`kk_promise_set` do in
// `kklib/src/thread.c`. The `work` closure crosses to the worker (marked on
// the loop thread before queueing); the `result` crosses back (marked on the
// worker thread before the loop consumes it).

// for IDE
// #include <kklib.h>
// #include "std_async_api_uv_evloop.h"

#include <uv.h>

#if defined(__APPLE__)
#include <pthread/qos.h>
#elif defined(__linux__)
#include <sys/prctl.h>
#endif

// -------------------------------------------------------------------------
// compute: offload a pure `work` computation to a libuv threadpool thread
// -------------------------------------------------------------------------

// `kk_function_t` is a (boxed) datatype value, not a pointer, so — like the uv
// `handle->data` idiom in evloop.c — we store the underlying block pointer as a
// `void*` (NULL when consumed) and rebuild the function on use.
typedef struct kk_uv_compute_s {
  uv_work_t     req;       // must be first: we alias `kk_uv_compute_t*` <-> `uv_work_t*`
  void*         work;      // () -> box  block ptr ; marked thread-shared before queueing; NULL once consumed
  kk_box_t      result;    // filled by the worker (marked thread-shared there)
  void*         resume;    // (box) -> ioc () block ptr ; loop-thread callback; NULL once consumed/disposed
  bool          ran;       // whether `work` actually executed (vs. canceled before it started)
} kk_uv_compute_t;

// Runs on a libuv threadpool (worker) thread.
static void kk_uv_compute_work_cb(uv_work_t* req) {
  kk_uv_compute_t* w = (kk_uv_compute_t*)req;
  // libuv reuses a small fixed pool of worker threads; `kk_get_context` lazily
  // creates (and caches) a Koka context per OS thread.
  kk_context_t* ctx = kk_get_context();
  kk_function_t work = kk_datatype_from_ptr((kk_ptr_t)w->work, ctx);
  w->work = NULL;
  // call consumes (drops) the `work` reference; the reachable graph is already thread-shared
  kk_box_t res = kk_function_call(kk_box_t, (kk_function_t, kk_context_t*), work, (work, ctx), ctx);
  // the result was allocated on this worker heap and is about to cross back to
  // the loop thread: mark it thread-shared so refcounting stays atomic
  kk_box_mark_shared(res, ctx);
  w->result = res;
  w->ran = true;
}

// Runs on the owning (loop) thread after the worker completes or the request is canceled.
static void kk_uv_compute_after_cb(uv_work_t* req, int status) {
  kk_unused(status);
  kk_context_t* ctx = kk_get_context();
  kk_uv_compute_t* w = (kk_uv_compute_t*)req;
  void* resume_ptr = w->resume;
  w->resume = NULL;
  if (resume_ptr != NULL && w->ran) {
    // normal delivery on the loop thread; `resume` consumes both itself and the boxed result
    kk_function_t resume = kk_datatype_from_ptr((kk_ptr_t)resume_ptr, ctx);
    kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), resume, (resume, w->result, ctx), ctx);
  }
  else {
    // disposed/canceled before delivery: release anything still held
    if (w->ran) { kk_box_drop(w->result, ctx); }
    if (w->work != NULL) { kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)w->work, ctx), ctx); }
  }
  kk_free(w, ctx);
}

// Dispose (on cancelation). Runs on the loop thread (same thread as `after_cb`),
// so there is no race on `w->resume`. Prevents delivery and best-effort cancels
// the queued work; `after_cb` still runs exactly once and frees `w`.
static void kk_uv_compute_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(arg);
  kk_uv_compute_t* w = (kk_uv_compute_t*)h;
  if (w->resume != NULL) {
    kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)w->resume, ctx), ctx);
    w->resume = NULL;
  }
  uv_cancel((uv_req_t*)&w->req);  // if it already started/finished, after_cb still frees w
}

// Setup: queue `work` on the loop's threadpool, delivering the result via `resume`.
// `work` : () -> box , `resume` : (box) -> ioc () . Returns a dispose function.
kk_std_core_exn__error kk_uv_queue_work(kk_uv_loop_t loop, kk_function_t work, kk_function_t resume, kk_context_t* ctx) {
  kk_uv_compute_t* w = (kk_uv_compute_t*)kk_zalloc(sizeof(kk_uv_compute_t), ctx);
  if (w == NULL) {
    kk_function_drop(work, ctx);
    kk_function_drop(resume, ctx);
    return kk_error_from_uv_errno(UV_ENOMEM, ctx);
  }
  // `work` crosses to a worker thread -> mark its reachable graph thread-shared (atomic refcounts)
  kk_block_mark_shared(kk_datatype_as_ptr(work, ctx), ctx);
  w->work = (void*)kk_datatype_as_ptr(work, ctx);
  w->resume = (void*)kk_datatype_as_ptr(resume, ctx);   // stays on the loop thread; not marked
  w->ran = false;
  int err = uv_queue_work(kk_uv_loop(loop, ctx), &w->req, &kk_uv_compute_work_cb, &kk_uv_compute_after_cb);
  if (err != 0) {
    kk_function_drop(work, ctx);
    kk_function_drop(resume, ctx);
    kk_free(w, ctx);
    return kk_error_from_uv_errno(err, ctx);
  }
  return kk_result_uv_handle_dispose((uv_handle_t*)w, NULL, &kk_uv_compute_dispose, ctx);
}

// -------------------------------------------------------------------------
// xchannel: a THREAD-SAFE channel. Any thread may `xemit`; each value is marked
// thread-shared, pushed onto a mutex-protected FIFO queue, and the OWNER loop is
// woken via `uv_async_send`. The async callback (which runs on the owner loop
// thread) drains the whole queue and hands each value to `deliver` -- an
// owner-thread callback that emits into a normal loop-local Koka channel that
// receivers await.
//
// The channel is a refcounted, thread-shared box, so it is freed by whichever
// thread drops the last reference. The open uv handle holds one reference of its
// own, so the channel outlives the handle; the handle (owner-loop memory) is freed
// by its close callback on the owner thread. Only malloc'd memory and thread-shared
// values are released from other threads.
// -------------------------------------------------------------------------

typedef struct kk_xnode_s { struct kk_xnode_s* next; kk_box_t value; } kk_xnode_t;

typedef struct kk_xchan_s {
  uv_mutex_t   mutex;
  kk_xnode_t*  head;     // FIFO queue head/tail, guarded by `mutex`
  kk_xnode_t*  tail;
  bool         closed;   // guarded by `mutex`; set by `kk_xchan_close` BEFORE uv_close
  uv_async_t*  async;    // owner-loop handle; valid while not `closed`; `async->data` is this channel
  kk_box_t     handle_ref; // the reference held by the open handle, dropped by its close callback
  void*        deliver;  // (box) -> ioc () block ptr; OWNER-thread ref (delivers into the Koka channel)
} kk_xchan_t;

static void kk_xchan_drop_queue(kk_xchan_t* c, kk_context_t* ctx) {
  uv_mutex_lock(&c->mutex);
  kk_xnode_t* n = c->head; c->head = NULL; c->tail = NULL;
  uv_mutex_unlock(&c->mutex);
  while (n != NULL) { kk_xnode_t* next = n->next; kk_box_drop(n->value, ctx); kk_free(n, ctx); n = next; }
}

// OWNER loop thread: drain the queue and deliver each value in FIFO order. libuv
// coalesces `uv_async_send`s, so we must drain ALL queued values per wake.
static void kk_xchan_async_cb(uv_async_t* async) {
  kk_xchan_t* c = (kk_xchan_t*)async->data;
  kk_context_t* ctx = kk_get_context();
  uv_mutex_lock(&c->mutex);
  kk_xnode_t* n = c->head; c->head = NULL; c->tail = NULL;
  uv_mutex_unlock(&c->mutex);
  while (n != NULL) {
    kk_xnode_t* next = n->next;
    // keep our stored `deliver` ref alive across the (consuming) call
    kk_function_t deliver = kk_datatype_from_ptr((kk_ptr_t)c->deliver, ctx);
    kk_function_dup(deliver, ctx);
    kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), deliver, (deliver, n->value, ctx), ctx);
    kk_free(n, ctx);
    n = next;
  }
}

// after uv_close completes (owner thread): free the handle, drop any undelivered
// values and the deliver ref, and give up the handle's reference.
static void kk_xchan_close_cb(uv_handle_t* h) {
  kk_xchan_t* c = (kk_xchan_t*)h->data;
  kk_context_t* ctx = kk_get_context();
  kk_free(h, ctx);
  kk_xchan_drop_queue(c, ctx);
  if (c->deliver != NULL) kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)c->deliver, ctx), ctx);
  c->deliver = NULL;
  kk_box_drop(c->handle_ref, ctx);
}

// Any thread, once the last reference is gone; the handle has closed by then.
static void kk_xchan_free(void* p, kk_block_t* b, kk_context_t* ctx) {
  kk_unused(b);
  kk_xchan_t* c = (kk_xchan_t*)p;
  kk_xchan_drop_queue(c, ctx);
  uv_mutex_destroy(&c->mutex);
  kk_free(c, ctx);
}

// noop dispose for the creation await (the channel outlives the await; it is
// closed explicitly via `xchannel/close`)
static void kk_xchan_noop_dispose(uv_handle_t* h, void* arg, kk_context_t* ctx) {
  kk_unused(h); kk_unused(arg); kk_unused(ctx);
}

// Setup (owner loop thread): create the channel on `loop`, deliver its values via
// `deliver`, and hand the boxed channel back through `resume`.
kk_std_core_exn__error kk_xchan_create(kk_uv_loop_t loop, kk_function_t deliver, kk_function_t resume, kk_context_t* ctx) {
  kk_xchan_t* c = (kk_xchan_t*)kk_zalloc(sizeof(kk_xchan_t), ctx);
  uv_async_t* async = (uv_async_t*)kk_zalloc(sizeof(uv_async_t), ctx);
  if (c == NULL || async == NULL) { kk_free(c, ctx); kk_free(async, ctx); kk_function_drop(deliver, ctx); kk_function_drop(resume, ctx); return kk_error_from_uv_errno(UV_ENOMEM, ctx); }
  int err = uv_async_init(kk_uv_loop(loop, ctx), async, kk_xchan_async_cb);
  if (err != 0) { kk_free(c, ctx); kk_free(async, ctx); kk_function_drop(deliver, ctx); kk_function_drop(resume, ctx); return kk_error_from_uv_errno(err, ctx); }
  uv_mutex_init(&c->mutex);
  c->head = c->tail = NULL;
  c->async = async;
  async->data = c;
  c->deliver = (void*)kk_datatype_as_ptr(deliver, ctx);   // owner-thread ref
  kk_box_t boxed = kk_cptr_raw_box(&kk_xchan_free, c, ctx);
  kk_box_mark_shared(boxed, ctx);
  c->handle_ref = kk_box_dup(boxed, ctx);
  kk_function_call(kk_unit_t, (kk_function_t, kk_box_t, kk_context_t*), resume, (resume, boxed, ctx), ctx);
  return kk_result_uv_handle_dispose(NULL, NULL, &kk_xchan_noop_dispose, ctx);
}

// Close the channel from the OWNER thread (the loop that created it): set the
// `closed` flag under the mutex (so any concurrent `xemit` either got its wake in
// before us, or sees the flag and no-ops), then uv_close the async handle.
// Emits that arrive after close are safe no-ops that drop the value (see
// `kk_xchan_emit`); closing twice is likewise a no-op.
kk_unit_t kk_xchan_close(kk_box_t xcbox, kk_context_t* ctx) {
  kk_xchan_t* c = (kk_xchan_t*)kk_cptr_raw_unbox_borrowed(xcbox, ctx);
  uv_mutex_lock(&c->mutex);
  bool was_closed = c->closed;
  c->closed = true;
  uv_mutex_unlock(&c->mutex);
  if (!was_closed) {
    uv_close((uv_handle_t*)c->async, kk_xchan_close_cb);
  }
  kk_box_drop(xcbox, ctx);
  return kk_Unit;
}

// Emit `value` into the channel from ANY thread: mark it thread-shared, enqueue
// under the mutex, and wake the owner loop. The `closed` check and the
// `uv_async_send` both happen INSIDE the critical section: `kk_xchan_close` sets
// `closed` under the same mutex before it calls uv_close, so we can never call
// uv_async_send on a closed (or closing) handle -- either our send completes
// before close takes the lock, or we see `closed` and safely drop the value.
kk_unit_t kk_xchan_emit(kk_box_t xcbox, kk_box_t value, kk_context_t* ctx) {
  kk_xchan_t* c = (kk_xchan_t*)kk_cptr_raw_unbox_borrowed(xcbox, ctx);
  kk_box_mark_shared(value, ctx);
  uv_mutex_lock(&c->mutex);
  if (c->closed) {
    uv_mutex_unlock(&c->mutex);
    kk_box_drop(value, ctx);          // emit-after-close: drop the value, no wake
  }
  else {
    kk_xnode_t* n = (kk_xnode_t*)kk_malloc(sizeof(kk_xnode_t), ctx);
    n->next = NULL; n->value = value; // ownership of `value` transferred to the node
    if (c->tail != NULL) c->tail->next = n; else c->head = n;
    c->tail = n;
    uv_async_send(c->async);
    uv_mutex_unlock(&c->mutex);
  }
  kk_box_drop(xcbox, ctx);
  return kk_Unit;
}

// -------------------------------------------------------------------------
// spawn-thread: a PERSISTENT worker thread running its OWN Koka async loop.
// The thread gets a fresh per-thread Koka context and calls `body`, which is a
// Koka wrapper that runs `async(...)` -- i.e. it inits its own uv_loop, installs
// the async/exn handlers, runs the user body, and `uv_run(UV_RUN_DEFAULT)`s until
// its work drains. So the worker is "just another async main" on its own thread,
// able to host the delivery callbacks of thread-safe channels correctly.
// -------------------------------------------------------------------------

// `thread-priority` in thread.kk
#define KK_THREAD_BACKGROUND   0
#define KK_THREAD_NORMAL       1
#define KK_THREAD_INTERACTIVE  2

// Apply `priority` to the calling thread. A hint: a level the platform refuses
// (raising a Linux thread's priority needs privilege) leaves the default.
static void kk_thread_set_priority(int32_t priority) {
  if (priority == KK_THREAD_NORMAL) return;
#if defined(__APPLE__)
  // QoS, not scheduling priority, is what macOS acts on -- including timer
  // coalescing, which batches a default-QoS thread's timers once the process
  // is a GUI app
  pthread_set_qos_class_self_np(priority == KK_THREAD_INTERACTIVE ? QOS_CLASS_USER_INTERACTIVE : QOS_CLASS_UTILITY, 0);
#else
#if defined(__linux__)
  // the unprivileged counterpart of coalescing: how late a timer may fire (default 50us)
  if (priority == KK_THREAD_INTERACTIVE) prctl(PR_SET_TIMERSLACK, 1UL, 0UL, 0UL, 0UL);
#endif
#if (UV_VERSION_HEX >= 0x013000)  // uv_thread_setpriority: libuv 1.48
  uv_thread_setpriority(uv_thread_self(), priority == KK_THREAD_INTERACTIVE ? UV_THREAD_PRIORITY_ABOVE_NORMAL : UV_THREAD_PRIORITY_BELOW_NORMAL);
#endif
#endif
}

typedef struct kk_thread_start_s {
  void*   body;      // the `() -> ioc ()` body block (marked thread-shared before spawn)
  int32_t priority;
} kk_thread_start_t;

static void kk_thread_entry(void* arg) {
  kk_thread_start_t start = *(kk_thread_start_t*)arg;
  free(arg);
  kk_thread_set_priority(start.priority);
  kk_context_t* ctx = kk_get_context();   // fresh, lazily-created per-thread context
  kk_function_t body = kk_datatype_from_ptr((kk_ptr_t)start.body, ctx);
  kk_function_call(kk_unit_t, (kk_function_t, kk_context_t*), body, (body, ctx), ctx);
}

// Spawn an OS thread that runs `body` (a `() -> ioc ()` that wraps `async(...)`).
// The `uv_thread_t` is deliberately discarded: workers are DETACHED (never
// joined), and process exit does not wait for them -- see the doc comment on
// `spawn-thread` in thread.kk. Completion must be signaled through a channel.
kk_unit_t kk_spawn_thread(kk_function_t body, int32_t priority, kk_context_t* ctx) {
  // `body` crosses to the new thread -> mark its reachable graph thread-shared
  kk_block_mark_shared(kk_datatype_as_ptr(body, ctx), ctx);
  kk_thread_start_t* start = (kk_thread_start_t*)malloc(sizeof(kk_thread_start_t));
  if (start == NULL) {
    kk_function_drop(body, ctx);
    kk_warning_message("spawn-thread: out of memory\n");
    return kk_Unit;
  }
  start->body = (void*)kk_datatype_as_ptr(body, ctx);
  start->priority = priority;
  uv_thread_t tid;
  int err = uv_thread_create(&tid, kk_thread_entry, start);
  if (err != 0) {
    // reclaim the body ref on failure
    kk_datatype_drop(kk_datatype_from_ptr((kk_ptr_t)start->body, ctx), ctx);
    free(start);
    kk_warning_message("spawn-thread: uv_thread_create failed: %s\n", uv_strerror(err));
  }
  return kk_Unit;
}
