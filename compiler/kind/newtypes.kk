// Ported as of 2026-01-29; approx upstream baseline commit c2ff6bf of Kind/Newtypes.hs (backfilled 2026-07-23)
module compiler/kind/newtypes

import compiler/common/name
import compiler/common/name-prim
import std/data/map
import compiler/common/name-collections
import compiler/core/core
import compiler/type/type
import compiler/common/syntax
import compiler/common/failure
import compiler/platform/config

pub alias newtypes = name-map<data-info>

pub effect newtypes-eff
  fun newtypes-extend(name: name, newtp: data-info): ()
  fun newtypes-lookup-any(name: name): maybe<data-info>
  fun newtypes-lookup-public(name: name): maybe<data-info>
  fun newtypes-find(name: name): data-info
  fun newtypes-list(): list<(name, data-info)>

pub fun withNewtypes(newtps0: newtypes, f: () -> _ a): _ a
  var newtps := newtps0
  with handler
    fun newtypes-extend(name: name, k: data-info) newtps := map/set(newtps, name, k)
    fun newtypes-lookup-any(name: name) newtps.lookup-any(name)
    fun newtypes-lookup-public(name: name) newtps.lookup-public(name)
    fun newtypes-find(name: name) newtps.newtypes/find(name)
    fun newtypes-list() newtps.list
  f()

pub fun newtypes/new(lst: list<data-info>): newtypes
  map/from-list(lst.map(fn(di) (di.name, di)))
pub fun newtypes/extend(newtps: newtypes, name: name, k: data-info)
  map/set(newtps, name, k)
pub fun newtypes/lookup-any(newtps: newtypes, name: name)
  newtps.lookup(name)
fun newtypes/lookup-public(newtps: newtypes, name: name)
  match newtps.lookup(name)
    Just(di) | di.vis.is-public -> Just(di)
    _ -> Nothing
fun newtypes/find(newtps: newtypes, name: name)
  match newtps.lookup(name)
    Just(di) -> di
    _ -> failure/fail("newTypes lookup failed")
pub fun newtypes/compose(ntps1: newtypes, ntps2: newtypes)
  map/unions([ntps2, ntps1])

fun single(name: name, d: data-info): newtypes
  map/from-list([(name, d)])
pub val newtypes/empty:newtypes = map/empty()

pub fun core/extract-newtypes(c: core): _ newtypes
  map/unions(c.typedefs.map(extract-newtypes))

fun tdg/extract-newtypes(g: typedef-group): _ newtypes
  map/unions(g.map(extract-newtypes))

fun td/extract-newtypes(d: typedef): _ newtypes
  match d
    Data(dataInfo) -> single(dataInfo.name, dataInfo)
    _ -> newtypes/empty

// TODO: Pretty print

//--------------------------------------------------------------------------
// Data info of types
//--------------------------------------------------------------------------

// The data type of a type; `Nothing` for type variables, functions, and `box`.
pub fun get-data-info-x(newtypes: newtypes, tp: ktype): <exn,div> maybe<data-info>
  match tp.extract-data-def-type
    Nothing -> Nothing
    Just(nm) | nm == nameTpBox -> Nothing
    Just(nm) -> match newtypes.lookup-any(nm)
      Nothing -> failure/fail("kind/newtypes/get-data-info-x: cannot find type: " ++ nm.show)
      Just(di) -> Just(di)

pub fun get-data-def-x(newtypes: newtypes, tp: ktype): <exn,div> maybe<data-def>
  match get-data-info-x(newtypes, tp)
    Just(di) -> Just(di.def)
    Nothing -> Nothing

// The data type of a type (or of the result of a function type), with its name.
pub fun extract-data-info(newtypes: newtypes, data-type: ktype): div maybe<(name, data-info)>
  match data-type.extract-data-name
    Nothing -> Nothing
    Just(nm) -> match newtypes.lookup-any(nm)
      Just(di) -> Just((nm, di))
      Nothing -> Nothing

// The name of the data type of a type, or of the result of a function type.
pub fun extract-data-name(tp: ktype): div maybe<name>
  match tp.expand-syn
    TForAll(_, t) -> t.extract-data-name
    TFun(_, _, t) -> t.extract-data-name
    TApp(t, _) -> t.extract-data-name
    TCon(TypeCon(nm, _)) -> Just(nm)
    _ -> Nothing

// The constructor info of a constructor, given its type and name.
pub fun get-con-info(newtypes: newtypes, con-type: ktype, con-name: name): div maybe<con-info>
  match extract-data-info(newtypes, con-type)
    Just((_, di)) -> di.constrs.find(fn(ci) ci.name == con-name)
    Nothing -> Nothing

// If all constructors of a type have the same shape, return the byte size and number of
// scan fields. A function value has none: its size depends on what the closure
// captures, and `extract-data-info` would otherwise answer with the size of its result type.
pub fun get-fixed-data-alloc-size(platform: platform, newtypes: newtypes, data-type: ktype): div maybe<(int, int)>
  if data-type.split-fun-scheme.is-just then Nothing else
    match extract-data-info(newtypes, data-type)
      Nothing -> Nothing
      Just((data-name, data-info)) ->
        if data-name.local.ends-with("_noreuse").bool then Nothing
        else if data-info.def.is-value then Nothing
        else
          val size-scans = data-info.constrs.map(fn(ci) platform.scan-size(ci.valueRepr))
          match size-scans
            Cons(ss, rest) | rest.all(fn(s) s.fst == ss.fst && s.snd == ss.snd) -> Just(ss)
            _ -> Nothing
