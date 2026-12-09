// A lambda that captures a matched value must not have its drop specialized to the value's pattern children: it does not capture them.
type ex
  Let(x: int, b: ex, rest: ex)
  Ret(v: vv)
  Cast(e: ex)
  Leaf(n: int)

type vv
  Ptr(a: int, v: av)
  Num(n: int)

type av
  Lam(ps: list<int>, body: ex)
  Atom(n: int)

fun big(b: ex): bool
  match b
    Leaf(n) -> n > 100
    _ -> False

fun inline-apply(expr: ex): div ex
  match expr
    Let(f, Ret(Ptr(_, Lam(ps, body))), rest) -> if big(body) then expr else
      fun apply(call: ex): div maybe<ex>
        match call
          Leaf(n) | n == f && ps.length == 1 -> Just(body)
          _ -> Nothing
      fun whole(): div ex
        match apply(rest)
          Just(body') -> body'
          Nothing -> expr
      match rest
        Let(x, call, e) -> if x == 0 then whole() else match apply(call)
          Just(body') -> Let(x, body', e)
          Nothing -> match call
            Cast(call') -> match apply(call')
              Just(body') -> Let(x, Cast(body'), e)
              Nothing -> whole()
            _ -> whole()
        _ -> whole()
    _ -> expr

fun show-e(x: ex): div string
  match x
    Let(i, b, r) -> "Let(" ++ i.show ++ "," ++ show-e(b) ++ "," ++ show-e(r) ++ ")"
    Ret(_) -> "Ret"
    Cast(e) -> "Cast(" ++ show-e(e) ++ ")"
    Leaf(n) -> n.show

fun main()
  val mk = fn(r: ex) Let(7, Ret(Ptr(1, Lam([1], Leaf(42)))), r)
  println(show-e(inline-apply(mk(Leaf(7)))))
  println(show-e(inline-apply(mk(Leaf(8)))))
  println(show-e(inline-apply(mk(Let(0, Leaf(1), Leaf(2))))))
  println(show-e(inline-apply(mk(Let(3, Leaf(7), Leaf(2))))))
  println(show-e(inline-apply(mk(Let(3, Cast(Leaf(9)), Leaf(2))))))
