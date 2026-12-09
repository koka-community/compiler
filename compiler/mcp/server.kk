// Model Context Protocol server: the compiler as a long-running tool provider for coding agents.
//
// An agent that shells out to `koka -c` pays for loading every interface its file depends on, on every call.
// This server keeps one build `session` (resolved modules + dependency scan, see compile/build-context.kk) alive across calls,
// so a check after an edit recompiles only the edited module and its dependents, as an editor's language server does.
//
// Unlike the language server there is no overlay: an agent edits files on disk.
// The build's staleness walk compares every source with its interface on each compile, so an edited file -- or an edited import -- is recompiled without being told.
//
// Transport is MCP's stdio binding: one JSON-RPC message per line, no Content-Length headers.
// Requests are handled one at a time; a tool call blocks the next request until it finishes.
module compiler/mcp/server

import std/os/path
import std/os/process
import std/os/file
import std/os/dir
import std/data/map
import std/async
import std/core/undiv
import compiler/common/name
import compiler/common/range
import compiler/common/error
import compiler/common/file
import compiler/common/parse
import compiler/common/color-scheme
import compiler/platform/config
import compiler/common/color-scheme
import compiler/platform/config
import compiler/compile/options
import compiler/compile/build
import compiler/compile/build-context
import compiler/compile/module
import compiler/syntax/range-map
import compiler/syntax/lexer
import compiler/type/assumption
import compiler/type/pretty
import pretty/pprint
import compiler/lib/json
import compiler/lib/log
import compiler/compile/vfs
import compiler/lsp/jsonrpc
import compiler/lsp/stdio
import compiler/lsp/util
import compiler/lsp/hover
import compiler/lsp/definition

// The analysis of one file from its last check.
struct checked
  file: path
  modname: name
  text: string
  // when the check ran (nanoseconds since the epoch, as `file-mtime`): a later edit of this file or of any session source invalidates it
  at: int
  rmap: range-map
  gam: gamma

struct mcp-state
  flags: flags
  sess: session = Session()
  files: list<checked> = []

pub fun run(fl0: flags): <io,async,colors,comp-flags> ()
  with collapse-div
  // fd 1 is the protocol from here on; the compiler's own prints (phase logging, `--showtypesigs`) go to stderr, which MCP clients keep as a log
  claim-stdout()
  // phase logging and `--showtypesigs`-style output: stdout is claimed, so `println` writes to stderr
  with fun log-phase(level, phase, msg) if fl0.verbose >= level then println(phase ++ ": " ++ msg)
  with fun emit-line(line) println(line)
  // files come from disk: an agent edits them there
  with no-vfs
  // Artifacts go to their own build directory: an agent's CLI build in the same tree would otherwise race this server's compiles over one directory.
  val fl = fl0(buildTag = if fl0.buildTag.is-empty then "mcp" else fl0.buildTag ++ "-mcp")
  fun go(st: mcp-state, buf: bytes)
    match buf.take-line
      Just((line, rest)) ->
        if line.trim.is-empty then go(st, rest)
        else
          val (st2, mbout) = match try({ line.parse-message })
            Ok(m) -> st.on-message(m)
            Error(err) -> (st, Just(error-response(JSNull, parse-error-code, err.message)))
          match mbout
            Just(out) -> write-bytes((out ++ "\n").bytes)
            Nothing -> ()
          go(st2, rest)
      Nothing ->
        val chunk = read-chunk()
        if !chunk.is-empty then go(st, buf ++ chunk)
  go(McpState(fl), bytes/empty)

// The first newline-terminated message and the rest of the buffer; `Nothing` means more bytes are needed.
fun take-line(buf: bytes): <exn,div> maybe<(string, bytes)>
  fun go(i: int): _ maybe<int>
    if i >= buf.length then Nothing
    elif buf[i] == 10 then Just(i)
    else go(i + 1)
  match go(0)
    Nothing -> Nothing
    Just(i) -> Just((buf.subbytes(0, i).substring, buf.subbytes(i + 1)))

fun on-message(st: mcp-state, msg: message): _ (mcp-state, maybe<string>)
  match msg
    Request(id, "initialize", ps) ->
      // answer in the client's protocol version: every tool here is in the oldest one
      val protocol = ps.field("protocolVersion").as-string.default("2025-06-18")
      (st, Just(response(id, JSObj([
        ("protocolVersion", JSString(protocol)),
        ("capabilities", JSObj([("tools", JSObj([("listChanged", JSBool(False))]))])),
        ("serverInfo", JSObj([("name", JSString("koka")), ("version", JSString(comp-flags.version))])),
        ("instructions", JSString(instructions))]))))
    Request(id, "ping", _) -> (st, Just(response(id, JSObj([]))))
    Request(id, "tools/list", _) -> (st, Just(response(id, JSObj([("tools", JSList(tools))]))))
    Request(id, "tools/call", ps) ->
      val tool = ps.field("name").as-string.default("")
      val args = ps.field("arguments").default(JSObj([]))
      match st.call-tool(tool, args)
        Just((st2, text, is-error)) -> (st2, Just(response(id, tool-result(text, is-error))))
        Nothing -> (st, Just(error-response(id, invalid-params-code, "unknown tool: " ++ tool)))
    Request(id, m, _) -> (st, Just(error-response(id, method-not-found-code, "unsupported method: " ++ m)))
    // `notifications/initialized`, `notifications/cancelled`: nothing to do (a call is never interrupted)
    Notification(_, _) -> (st, Nothing)
    Response(_) -> (st, Nothing)

val instructions = "Koka compiler tools backed by a persistent build session: modules stay loaded between calls, so re-checking after an edit only recompiles what changed. Files are read from disk. Lines and columns are 1-based."

fun tool-result(text: string, is-error: bool): json
  JSObj([("content", JSList([JSObj([("type", JSString("text")), ("text", JSString(text))])])),
         ("isError", JSBool(is-error))])

//----------------------------------------------------------------------
// tool descriptions
//----------------------------------------------------------------------

fun prop(name: string, tp: string, desc: string): (string, json)
  (name, JSObj([("type", JSString(tp)), ("description", JSString(desc))]))

fun tool(name: string, desc: string, props: list<(string, json)>, required: list<string>): json
  JSObj([("name", JSString(name)), ("description", JSString(desc)),
         ("inputSchema", JSObj([("type", JSString("object")),
                                ("properties", JSObj(props)),
                                ("required", JSList(required.map(JSString)))]))])

val file-prop = prop("file", "string", "Path of a .kk source file (absolute, or relative to the server's working directory).")
val line-prop = prop("line", "integer", "1-based line.")
val column-prop = prop("column", "integer", "1-based column.")

val tools : list<json> = [
  tool("check", "Type-check a Koka file and its imports, and report errors and warnings. Unchanged modules are reused from memory.",
       [file-prop], ["file"]),
  tool("type_at", "The type (and doc comment) of the name or expression at a position, as an editor hover shows it.",
       [file-prop, line-prop, column-prop], ["file", "line", "column"]),
  tool("definition", "Where the name at a position is defined, as file:line:column.",
       [file-prop, line-prop, column-prop], ["file", "line", "column"]),
  tool("symbols", "The type signatures of every definition in a module (its own definitions, not its imports).",
       [file-prop], ["file"]),
  tool("eval", "Compile and run a Koka expression in the scope of a file (its private definitions included) and return what it prints, with the result shown.",
       [file-prop, prop("expr", "string", "The expression, e.g. `fib(10)` or `[1,2,3].map(inc)`."),
        prop("timeout", "integer", "Seconds before the program is killed (default 60).")], ["file", "expr"]),
  tool("run", "Compile a file to an executable, run an entry point (default `main`), and return its output and exit code.",
       [file-prop, prop("entry", "string", "The function to run (default `main`); any function of no arguments, e.g. a test."),
        prop("args", "array", "Command-line arguments for the program."),
        prop("timeout", "integer", "Seconds before the program is killed (default 60).")], ["file"]),
  tool("reset", "Drop every module held in memory, so the next call reloads from disk. Only needed if the session gets out of step with the build directory.",
       [], [])
]

//----------------------------------------------------------------------
// tools
//----------------------------------------------------------------------

fun call-tool(st: mcp-state, tool: string, args: json): _ maybe<(mcp-state, string, bool)>
  val file = args.field("file").as-string.default("")
  val timeout = args.field("timeout").as-int.default(60)
  fun need-file(f: (path) -> _ (mcp-state, string, bool)): _ maybe<(mcp-state, string, bool)>
    if file.is-empty then Just((st, "missing argument: file", True))
    elif !file.path.dir/is-file then Just((st, "no such file: " ++ file, True))
    else Just(f(file.path))
  match tool
    "check" -> need-file(fn(p) st.check-tool(p))
    "type_at" -> need-file(fn(p) st.with-checked(p, fn(c, sess) c.type-at(args.position(file), sess)))
    "definition" -> need-file(fn(p) st.with-checked(p, fn(c, sess) c.definition-at(args.position(file), sess)))
    "symbols" -> need-file(fn(p) st.with-checked(p, fn(c, sess) c.symbols(sess)))
    "eval" -> need-file fn(p)
      match args.field("expr").as-string
        Nothing -> (st, "missing argument: expr", True)
        Just(expr) -> st.build-and-run(p, expr, True, [], timeout)
    "run" -> need-file(fn(p) st.build-and-run(p, "", False, args.string-list("args"), timeout, entry = args.field("entry").as-string.default("main")))
    "reset" -> Just((st(sess = Session(), files = []), "session cleared", False))
    _ -> Nothing

fun position(args: json, file: string): pos
  Pos(Source(file, ""), 0, args.field("line").as-int.default(1), args.field("column").as-int.default(1))

fun string-list(args: json, key: string): list<string>
  match args.field(key)
    Just(JSList(xs)) -> xs.map(fn(x) Just(x).as-string.default(x.show))
    _ -> []

fun check-tool(st: mcp-state, p: path): _ (mcp-state, string, bool)
  val (st2, msgs, _) = st.check(p)
  (st2, msgs.report(p), msgs.any(fn(e) e.severity == SevError))

// The pretty-printing environments, with names printed relative to the checked module (as `--showtypesigs` prints them).
// Imported names print through the modules' import aliases, from the modules the session holds.
fun with-module-pretty(c: checked, sess: session, action)
  val imports = import-map-from-modules(Cons(c.modname, sess.mods.keys))
  with with-pretty-env
  with handler
    val ranked = rankedDefault
    val moduleContext = c.modname
    val importsMap = imports
  action()

fun type-at(c: checked, at: pos, sess: session): _ (string, bool)
  with c.with-module-pretty(sess)
  match c.rmap.find-at(at, lexer(c.file.string, 1, c.text))
    Nothing -> ("nothing at " ++ at.show-position, True)
    Just((r, ri)) ->
      val (code, doc) = ri.hover-text
      if code.is-empty then ("no type information at " ++ at.show-position, True)
      else (code ++ (if doc.is-empty then "" else "\n\n" ++ doc) ++ "\n(" ++ r.show-range ++ ")", False)

fun definition-at(c: checked, at: pos, sess: session): _ (string, bool)
  with c.with-module-pretty(sess)
  match c.rmap.find-at(at, lexer(c.file.string, 1, c.text))
    Nothing -> ("nothing at " ++ at.show-position, True)
    Just((_, ri)) -> match ri.def-ranges(c.gam, sess)
      Nil -> ("no definition site for the name at " ++ at.show-position, True)
      rs -> (rs.map(fn(r) r.start.show-position).join("\n"), False)

fun symbols(c: checked, sess: session): _ (string, bool)
  with c.with-module-pretty(sess)
  // a gamma is keyed by the unqualified name, so the module's own entries are found by their qualified names
  val own = c.gam.assumption/list.filter(fn((qname, _)) qname.qualifier == c.modname && !qname.is-hidden-name)
  (gamma/new(own).pp-gamma.show, False)

// `path(line,col): severity: message` per diagnostic, then a count.
fun report(msgs: errors, p: path): _ string
  val nerr = msgs.filter(fn(e) e.severity == SevError).length
  val nwarn = msgs.length - nerr
  val summary = if msgs.is-nil then p.string ++ ": ok" else nerr.show ++ " error(s), " ++ nwarn.show ++ " warning(s)"
  (msgs.map(fn(e) e.err/show) ++ [summary]).join("\n")

fun show-position(p: pos): string
  p.source.name ++ ":" ++ p.line.show ++ ":" ++ p.col.show

fun show-range(r: range): string
  r.start.show-position ++ "-" ++ r.end.line.show ++ ":" ++ r.end.col.show

// Answer from the file's last check, re-checking first if it is stale.
// A check is stale once the file, or any source module the session holds, has changed since: the analysis of a file depends on its imports' types.
fun with-checked(st: mcp-state, p: path, f: (checked, session) -> _ (string, bool)): _ (mcp-state, string, bool)
  val newest = st.sess.deps.list.foldl(file/file-mtime(p)) fn(acc, (_, (src, _, _, _))) max(acc, file/file-mtime(src))
  val (st2, msgs, mbc) = match st.files.find(fn(c) c.file.string == p.string)
    Just(c) | c.at >= newest -> (st, [], Just(c))
    _ -> st.check(p)
  match mbc
    Just(c) ->
      val (text, is-error) = f(c, st2.sess)
      (st2, text, is-error)
    Nothing -> (st2, "the file does not type-check:\n" ++ msgs.report(p), True)

// Type-check a file against the session; keep the session it produced and, when the file got as far as type checking, its analysis.
fun check(st: mcp-state, p: path): _ (mcp-state, errors, maybe<checked>)
  val started = epoch-nanos()
  var msgs : errors := []
  var sess2 : session := st.sess
  // a `ref`, not a `var`: the capture callback is handed to the build, whose row has no `local<h>`
  val cap : ref<global,maybe<module-check>> = ref(Nothing)
  val fl = st.flags
  fun check-it(): _ ()
    with handler
      final ctl parse-error(e: string, r: range)
        msgs := msgs ++ [ErrorMsg(r, e.text, SevError, ErrGeneral)]
        ()
    with handler
      final ctl add-errors(errs: errors)
        msgs := msgs ++ errs
        ()
      fun add-warnings(w: errors) msgs := msgs ++ w
      fun add-infos(w: errors) msgs := msgs ++ w
    val want = module-name-of(fl, p)
    // only the requested module's analysis: its imports may be type-checked in the same build
    fun capture(mc: module-check)
      if mc.modname == want then cap.set(Just(mc))
    match try({ check-file-session(fl(evaluate = False, library = True, typeCheckOnly = True), p.string, st.sess, on-range-map = capture) })
      // a parse error arrives as an exception with an already formatted message
      Error(exn) -> msgs := msgs ++ [ErrorMsg(exn.message.error-position(p), exn.message.strip-location.text, SevError, ErrGeneral)]
      Ok(s2) -> sess2 := s2
  check-it()
  val text = match try({ file/read-text-file(p) })
    Ok(t) -> t
    Error(_) -> ""
  val mbc = (!cap).map(fn(mc) Checked(p, mc.modname, text, started, mc.rmap, mc.gam))
  val others = st.files.filter(fn(c) c.file.string != p.string)
  val files = match mbc
    Just(c) -> Cons(c, others)
    Nothing -> others
  (st(sess = sess2, files = files), msgs, mbc)

// Compile `expr` (or, when it is empty, a call of `entry`) against the file's module as an executable, and run it.
// The session is reused for the dependencies, so only the synthetic entry module and the link are new work.
fun build-and-run(st: mcp-state, p: path, expr: string, add-show: bool, pargs: list<string>, timeout: int, entry: string = "main"): _ (mcp-state, string, bool)
  var msgs : errors := []
  val exe : ref<global,maybe<path>> = ref(Nothing)
  val fl0 = st.flags
  val fl = fl0(evaluate = False)
  fun build-it(): _ ()
    with handler
      final ctl parse-error(e: string, r: range)
        msgs := msgs ++ [ErrorMsg(r, e.text, SevError, ErrGeneral)]
        ()
    with handler
      final ctl add-errors(errs: errors)
        msgs := msgs ++ errs
        ()
      fun add-warnings(w: errors) msgs := msgs ++ w
      fun add-infos(w: errors) msgs := msgs ++ w
    match try({ val root = module-name-of(fl, p)
                // an entry is qualified with the file's module: `@open import` also brings in that module's imports, which may define their own `main`
                val code = if !expr.is-empty then expr
                           else (if entry.new-name.is-qualified then entry.new-name else qualify(root, entry.new-name)).show-plain ++ "()"
                compile-expr(fl, st.sess, code, [root], p.string, add-show = add-show) })
      Error(exn) -> msgs := msgs ++ [ErrorMsg(exn.message.error-position(p), exn.message.strip-location.text, SevError, ErrGeneral)]
      Ok(ExprResult(_s2, _tp, mbexe)) -> exe.set(mbexe)
  build-it()
  val errs = msgs.filter(fn(e) e.severity == SevError)
  match !exe
    Just(x) | errs.is-nil ->
      val warnings = if msgs.is-nil then "" else msgs.map(fn(e) e.err/show).join("\n") ++ "\n"
      (st, warnings ++ run-capture(x, pargs, timeout), False)
    _ -> (st, "compilation failed:\n" ++ msgs.report(p), True)

// Run an executable with a time limit and return its stdout and stderr interleaved, then the exit code.
// `perl`'s alarm is the time limit, since `timeout` is not on a stock macOS; a killed program reports exit 142 (SIGALRM).
fun run-capture(exe: path, pargs: list<string>, timeout: int): io string
  val cmd = (["perl", "-e", "alarm shift @ARGV; exec @ARGV or die", timeout.show, exe.string] ++ pargs).map(shell-quote).join(" ")
  match run-system-read(cmd ++ " 2>&1; echo \"[exit: $?]\"")
    Ok(out) -> out
    Error(err) -> "could not run " ++ exe.string ++ ": " ++ err.message

fun shell-quote(s: string): string
  "'" ++ s.replace-all("'", "'\\''") ++ "'"
