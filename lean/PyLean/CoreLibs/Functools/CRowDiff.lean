import PyLean.DiffCore
import PyLean.CoreLibs.Functools.CKey
import PyLean.CoreLibs.Functools.CReduce

/-! Differential-testing handlers for the `functools.crow_*` cases of difftest/corelibs_diff.py: the C rows of
Modules/_functoolsmodule.c in CPartial, CReduce, CLru and CKey, and their Python twins. -/

namespace PyLean.CoreLibs.Functools.CRow

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools

def okJ (j : Json) : Json := Json.mkObj [("ok", j)]

def getArr (j : Json) (key : String) : Except String (List Json) := do
  pure (← (← field j key).getArr?).toList

def getIntList (j : Json) (key : String) : Except String (List Int) := do
  (← getArr j key).mapM (·.getInt?)

def getStrList (j : Json) (key : String) : Except String (List String) := do
  (← getArr j key).mapM (·.getStr?)

/-- A keyword key `[name, sub]`: an exact `str` (`sub = 0`), whose identity is its text, or a fresh `str` subclass
instance with `str`'s hash whose `__eq__` defers to `str` (`1`) or raises `ValueError("eq")` (`2`). -/
def keyOfJ (fresh : Nat) (name : String) (sub : Nat) : KKey :=
  if sub = 0 then ⟨name.hash.toNat, name, true, .str name⟩
  else ⟨1000000 + fresh * 4 + sub, name, false, .str name⟩

def subRaises (k : KKey) : Bool := !k.exact && k.id % 4 == 2

/-- `PyObject_RichCompare(stored, key, Py_EQ)` on these keys (Objects/object.c `do_richcompare`): the subclass's reflected
`__eq__` first when the stored key is an exact `str`, else the stored key's own `__eq__`, which for an exact `str` or a
deferring subclass is `str.__eq__`. Pure: nothing re-enters. -/
def envJ (σ : Type) : KEnv σ :=
  ⟨fun a b s => (if (if a.exact then subRaises b else subRaises a) then .error (.valueError "eq") else .ok (a.s == b.s), s)⟩

def pargOf (j : Json) : Except String (PArg Int) :=
  match j.getStr? with
  | .ok "PH" => .ok .ph
  | _ => do pure (.val (← j.getInt?))

def pargJ : PArg Int → Json
  | .ph => toJson "PH"
  | .val v => toJson v

/-- Keyword triples `[name, sub, value]`, fresh subclass instances numbered from `base`. -/
def kwOf (base : Nat) (l : List Json) : Except String (List (KKey × PArg Int)) := do
  let mut out := []
  let mut i := base
  for e in l do
    let n ← (← e.getArrVal? 0).getStr?
    let s ← (← e.getArrVal? 1).getNat?
    let v ← pargOf (← e.getArrVal? 2)
    out := out ++ [(keyOfJ i n s, v)]
    i := i + 1
  pure out

/-- Build the object of a `crow_partial` spec with the twin's constructor: a callable (no vectorcall, so a C partial over
it calls through `partial_call`) or `0`, or `partial(fn, *args, **kw)`, given a `__dict__` when `dict`. A `stale` pair
`[raw, it]` (C only) is C's `__setstate__((p.func, T(raw), p.keywords, None))` with a tuple subclass `T` iterating as
`it`: Modules/_functoolsmodule.c:826-832 count the raw items, :834-835 turn the subclass into the tuple of its iteration,
and :856-860 store it with that count and no `__dict__` (`None`, :852-853). -/
partial def buildP (c : Bool) (ctr : Nat) (j : Json) : Except String (Py (PFn Int)) := do
  match ← getStr j "kind" with
  | "base" => pure (.ok (.obj (← getNat j "id") (← getBool j "callable") false))
  | _ =>
    match ← buildP c (ctr + 100) (← field j "fn") with
    | .error e => pure (.error e)
    | .ok f =>
      let args ← (← getArr j "args").mapM pargOf
      let kw ← kwOf ctr (← getArr j "kw")
      let E := envJ (PObj Int)
      let r := (if c then partialNewC else partialNewPy) E (some f) args kw
      let d ← getBool j "dict"
      let stale : Option (List (PArg Int) × List (PArg Int)) ← match (j.getObjVal? "stale").toOption with
        | some sj => do
          let raw ← (← (← sj.getArrVal? 0).getArr?).toList.mapM pargOf
          let it ← (← (← sj.getArrVal? 1).getArr?).toList.mapM pargOf
          pure (some (raw, it))
        | none => pure none
      pure (r.map fun o => match stale with
        | some (raw, it) => .part none d o.fn it o.kw (phCount raw.dropLast : Int)
        | none => .part none d o.fn o.args o.kw o.phcount)

def fnId : PFn Int → Nat
  | .obj i _ _ => i
  | _ => 0

def callJ (r : CallRec Int) : Json :=
  toJson [toJson "call", toJson (fnId r.fn), toJson (r.args.map pargJ),
    toJson (r.kw.map fun p => toJson [toJson p.1.s, toJson (!p.1.exact), pargJ p.2])]

def runPartial (c : Bool) (j : Json) : Except String Json := do
  match ← buildP c 0 (← field j "spec") with
  | .error e => pure (encPy id (.error e : Py Json))
  | .ok f =>
    let cargs ← (← getArr j "cargs").mapM pargOf
    let ckw ← kwOf 50 (← getArr j "ckw")
    let E := envJ (PObj Int)
    pure (encPy id ((callChain c E 8 f cargs ckw).map callJ))
where
  /-- A `partial` the C constructor did not take apart is itself the wrapped object: calling it is its `partial_call`. -/
  callChain (c : Bool) (E : KEnv (PObj Int)) : Nat → PFn Int → List (PArg Int) → List (KKey × PArg Int) → Py (CallRec Int)
    | 0, _, _, _ => .error .modelFuel
    | n + 1, f, args, kw =>
      match f with
      | .part _ _ fn pa pk ph =>
        match ((if c then partialCallC else partialCallPy) E ⟨fn, pa, pk, ph⟩ args kw).1 with
        | .error e => .error e
        | .ok r =>
          match r.fn with
          | .part .. => callChain c E n r.fn r.args r.kw
          | _ => .ok r
      | .obj .. => .error (.typeError "not a partial")

/-! ### `reduce` -/

def sentinelV : Int := 1000003

def runReduce (c : Bool) (j : Json) : Except String Json := do
  let xs ← getIntList j "xs"
  let its ← getStrList j "its"
  let calls : List (Bool × Bool × Bool) ← (← getArr j "calls").mapM fun e => do
    pure ((← (← e.getArrVal? 0).getBool?), (← (← e.getArrVal? 1).getBool?), (← (← e.getArrVal? 2).getBool?))
  let step : Nat → IStep Int := fun i =>
    match xs[i]?, its[i]? with
    | some x, some "raise" => let _ := x; .raise (.valueError "it")
    | some x, _ => .item x
    | none, _ => .stop
  let f : RFunc Int := ⟨fun a b pos =>
    let (raises, adv, keep) := calls.getD (min pos (calls.length - 1)) (false, false, false)
    let res : Py Int := if raises then .error (.valueError "f") else .ok (a * 2 + b)
    if adv then
      match step pos with
      | .raise e => (.error e, pos + 1, keep)
      | _ => (res, pos + 1, keep)
    else (res, pos, keep)⟩
  let getIter : Option (PyExc × Bool) := match (j.getObjVal? "getiter").toOption.bind (·.getStr?.toOption) with
    | some "TypeError" => some (.typeError "mine", true)
    | some _ => some (.valueError "mine", false)
    | none => none
  let si ← getBool j "selfiter"
  let selfIter : Option PyExc := if si then some (.valueError "selfiter") else none
  let iv ← getInt j "initv"
  let init : RInit Int := match ← getStr j "init" with
    | "given" => .given iv
    | "sentinel" => .sentinel sentinelV
    | _ => .missing
  let seq : RSeq Int := ⟨getIter, step, selfIter⟩
  let (r, n, kept) := (if c then reduceC else reducePy) 60 f seq init
  let rj := encPy (fun v => if v = sentinelV then toJson "SENTINEL" else toJson v) r
  let keptJ := kept.map fun o => match o with
    | some (a, b) => toJson [a, b]
    | none => Json.null
  pure (okJ (toJson [rj, toJson n, toJson keptJ]))

/-! ### `lru_cache_new` and `cache_info` -/

def tokCallable (t : Json) : Bool :=
  match t.getStr? with
  | .ok "callable" | .ok "ci" | .ok "ciraise" => true
  | _ => false

def tokOps : LruArgOps Json where
  callable := tokCallable
  isNone := fun t => t == Json.null
  truth := fun t => match t with
    | .bool b => .ok b
    | .num _ => .ok (t.getInt?.toOption != some 0)
    | .str "raise" => .error (.valueError "bool")
    | .str "empty" => .ok false
    | _ => .ok true
  index := fun t => match t with
    | .bool b => some (.ok (if b then 1 else 0))
    | .num _ => t.getInt?.toOption.map .ok
    | .str "idxraise" => some (.error (.valueError "idx"))
    | .str "idxbig" => some (.ok (2 ^ 70))
    | _ => none
  tname := fun t => match t with
    | .bool _ => "bool"
    | .str "idxbig" => "IdxB"
    | _ => "int"

def keyArg : CacheKey Int → Int
  | .scalar a => a
  | .tuple (.val a :: _) => a
  | _ => 0

def runLruNew (j : Json) : Except String Json := do
  let pos ← getArr j "pos"
  let kwl ← getArr j "kw"
  let mut kw : List (KKey × Json) := []
  let mut i := 0
  for e in kwl do
    kw := kw ++ [(keyOfJ i (← (← e.getArrVal? 0).getStr?) (← (← e.getArrVal? 1).getNat?), ← e.getArrVal? 2)]
    i := i + 1
  match lruNewC tokOps (envJ Unit) pos kw with
  | .error e => pure (encPy id (.error e : Py Json))
  | .ok o =>
    let calls ← getIntList j "calls"
    let KO : MkKeyOps Int := ⟨fun _ => true, fun _ => 0⟩
    let f : CacheKey Int → Nat → Prog (CacheKey Int) Int := fun k _ => .ret (keyArg k * 10)
    let oi : LruObj Int := ⟨o.mode, o.typed, o.maxsize, 0, 0⟩
    let mut s : LruState (CacheKey Int) Int := emptyC
    let mut outs : List Json := []
    for a in calls do
      let (r, s') := lruCallC KO f (noFaults _) 0 50 oi [a] [] s
      s := s'
      outs := outs ++ [encPy toJson r]
    let T : InfoType Json := fun h m mx cur =>
      if o.cit == Json.str "ciraise" then .error (.valueError "ci")
      else .ok (toJson [toJson h, toJson m, (match mx with | some v => toJson v | none => Json.null), toJson cur])
    pure (okJ (toJson [toJson outs, encPy id (cacheInfoC o T s.hits s.misses s.cache.length)]))

/-! ### Key objects -/

def runKey (j : Json) : Except String Json := do
  let pos ← getIntList j "pos"
  let kw ← (← kwOf 0 (← getArr j "kw")).mapM fun p => match p.2 with
    | .val v => pure (p.1, v)
    | .ph => throw "ph"
  let other ← getInt j "other"
  let E := envJ Unit
  let K : KeyObj Int := cmpToKeyC 0
  let call : Int → Int → Int → Py Json := fun _ a b => .ok (toJson (a - b))
  let sgn : Json → Int := fun r => r.getInt?.toOption.getD 0
  let chain ← getBool j "chain"
  let factory ← getBool j "factory"
  let r : Py Json := do
    let k ← keyCallC E K pos kw
    let k ← if chain then keyCallC E k [other] [] else pure k
    let cmpto ← if factory then pure K else keyCallC E K [other] []
    let lt := keyRichC call (fun r => .ok (toJson (decide (sgn r < 0)))) k cmpto
    let ge := keyRichC call (fun r => .ok (toJson (decide (sgn r ≤ 0)))) cmpto k
    pure (toJson [toJson k.object, encPy id lt, encPy id ge])
  pure (encPy id r)

def runCRow (fn : String) (j : Json) : Option (Except String Json) :=
  let c := (j.getObjVal? "twin").toOption.bind (·.getStr?.toOption) == some "c"
  match fn with
  | "crow_partial" => some (runPartial c j)
  | "crow_reduce" => some (runReduce c j)
  | "crow_lru_new" => some (runLruNew j)
  | "crow_key" => some (runKey j)
  | _ => none

end PyLean.CoreLibs.Functools.CRow
