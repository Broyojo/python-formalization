import PyLean.CoreLibs.Functools.EffTape
import PyLean.CoreLibs.Functools.EffDispatchProps
import PyLean.CoreLibs.Functools.EffRegTape
import PyLean.DiffCore

/-! The difftest cases of `Eff.lean`, `EffPartial.lean` and `EffC3.lean`, run in the world of `EffTape.lean`. -/

namespace PyLean.CoreLibs.Functools.Eff.Tape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools PyLean.CoreLibs.Functools.Eff

def strs (j : Json) : Except String (List String) := do
  let a ← j.getArr?
  a.toList.mapM (fun x => x.getStr?)

def nats (j : Json) : Except String (List Nat) := do
  let a ← j.getArr?
  a.toList.mapM (fun x => x.getNat?)

def natss (j : Json) : Except String (List (List Nat)) := do
  let a ← j.getArr?
  a.toList.mapM nats

/-- The outcome and the log. For an exception the log goes with the class; the message is compared by itself. -/
def out {α : Type} (enc : α → Json) (r : Py α × List String) : Json :=
  match r.1 with
  | .ok v => Json.mkObj [("ok", Json.arr #[enc v, toJson r.2.reverse])]
  | .error e => Json.mkObj [("exc", toJson ("; ".intercalate (e.className :: r.2.reverse))), ("msg", toJson e.message)]

def refJ (r : Ref) : Json := toJson (lab r)

def runEff (fn : String) (j : Json) : Except String Json := do
  let tapeL ← nats (← field j "tape")
  let vals ← (← (← field j "vals").getArr?).toList.mapM (fun p => do
    let a ← p.getArr?
    let k ← (a.getD 0 Json.null).getStr?
    let v ← strs (a.getD 1 Json.null)
    pure (k, v))
  let args ← strs (← field j "args")
  let kw ← (← (← field j "kw").getArr?).toList.mapM (fun p => do
    let a ← strs p
    pure (a.getD 0 "", ofLab (a.getD 1 "")))
  let a (i : Nat) : Ref := ofLab (args.getD i "")
  let rest (i : Nat) : List Ref := (args.drop i).map ofLab
  let opt (i : Nat) : Option Ref := if args.getD i "" = "" then none else some (a i)
  let s0 : TS := ⟨vals, tapeL, []⟩
  let ref (m : EM TS Ref) : Json := let r := m s0; out refJ (r.1, r.2.log)
  let str (m : EM TS String) : Json := let r := m s0; out toJson (r.1, r.2.log)
  let unit (m : EM TS Unit) : Json := let r := m s0; out (fun _ => Json.null) (r.1, r.2.log)
  let op ← getStr j "op"
  let cop : CmpOp := match op with
    | "lt" => .lt | "le" => .le | "eq" => .eq | "ne" => .ne | "gt" => .gt | _ => .ge
  let W := tape
  match fn with
  | "update_wrapper" => pure (ref (updateWrapperCall W (rest 0) kw))
  | "wraps" => pure (ref (do
      let p ← lift (wraps W (a 0) (opt 1) (opt 2))
      decorate W p (rest 3) kw))
  | "warn_outer" => pure (ref (warnPythonReduce W (a 0)))
  | "warn_inner" => pure (ref (reduceWrapper W op (a 0) (rest 1) kw))
  | "lru" =>
    let r := lruCache W (opt 0) (opt 1) s0
    let enc : LruOut → Json := fun o => match o with
      | .cached w => toJson [lab w]
      | .decorator m t => toJson [lab m, lab t]
    pure (out enc (r.1, r.2.log))
  | "lru_wrap" => pure (ref (do
      match ← lruCache W (opt 0) (opt 1) with
      | .cached w => pure w
      | .decorator m t => lruWrap W (a 2) m t))
  | "total_ordering" => pure (ref (totalOrderingE W (a 0)))
  | "key_cmp" => pure (ref (keyCompare W (a 0) cop (a 1) (a 2)))
  | "key_new" => pure (ref (keyNewE W (a 0) (rest 1) kw))
  | "init_subclass" => pure (unit (initSubclass W (a 0) (rest 1) kw))
  | "cached" => pure (ref (cachedGetE W (a 0) (a 1)))
  | "singledispatch" => pure (ref (singledispatchE W (a 0)))
  | "sd_call" => pure (ref (sdWrapperCall W (a 0) (fun c => W.call (a 1) [c] []) (rest 2) kw))
  | "sdm_init" => pure (unit (sdmInitE W (a 0) (a 1)))
  | "sdm_repr" => pure (str (sdmReprE W (a 0)))
  | "get_repr" => pure (str (getReprE W (a 0)))
  | "get_getattr" => pure (ref (getGetattrE W (a 0) op))
  | "get_call" => pure (ref (getCallE W (a 0) (rest 1) kw))
  | "partial_new" => pure (ref (partialNewE W (a 0) (a 1) (rest 2) kw))
  | "partial_repr" => pure (str (partialReprE W (a 0) 200))
  | "setstate" => pure (unit (setstateE W (a 0) (a 1)))
  | "sd_odd" =>
    let tn := args.getD 0 ""
    let arg := match op with
      | "noweakref" => DArg.noWeakref tn
      | "unhashable" => .unhashable tn
      | _ => .plain tn
    let d : Dispatcher Nat := ⟨[(0, 1)], [(5, some 1)], if args.getD 1 "" = "none" then none else some 0, "f"⟩
    let W : World := ⟨fun _ => [], fun c => [c, 0], fun _ _ => .ok true, fun _ => false, fun _ => [], fun _ => true, fun _ => false⟩
    let r := dispatchAny W 5 (if args.getD 1 "" = "changed" then 1 else 0) d arg
    pure (out (fun _ => Json.null) (r.1, [toString r.2.cache.length, toString r.2.registry.length]))
  | "unwrap_pm" => pure (ref (unwrapPmE W 200 (a 0)))
  | _ => throw s!"unknown fn functools.eff_{fn}"

def runC3 (fn : String) (j : Json) : Except String Json := do
  let g (k : String) := do natss (← field j k)
  let n (k : String) := do nats (← field j k)
  let W := ctape (← g "bases") (← g "mro") (← g "subs") (← n "nomro") (← n "badmro")
  let types ← n "types"
  let cls ← getNat j "cls"
  let s0 : CS := ⟨← n "tape", []⟩
  let enc : List Nat → Json := fun l => toJson l
  let r := match fn with
    | "c3_mro" => c3MroE W 30 cls types s0
    | _ => composeMroE W 30 cls types s0
  pure (out enc (r.1, r.2.log))

/-- A `singledispatch` function and calls of its `register` and `dispatch`, with the variables after each. -/
def runSd (j : Json) : Except String Json := do
  let g (k : String) := do natss (← field j k)
  let funcs ← (← (← field j "funcs").getArr?).toList.mapM (fun f => do
    let h ← field f "hints"
    let hints ← if h.isNull then pure none else do
      pure (some ((← natss h).map (fun p => (p.getD 0 0, p.getD 1 0))))
    pure (Annotated.mk (← getStr f "ann") hints))
  let hooks ← (← g "hooks").mapM (fun h => match h with
    | [0, c, f] => pure (Hook.register c f)
    | [1, c] => pure (Hook.dispatch c)
    | [2] => pure Hook.bump
    | _ => throw "hook")
  let T : Table := ⟨← g "bases", ← g "mro", ← g "subs", ← g "unions", funcs, hooks⟩
  let W := sdDeep T 2
  let ops ← g "ops"
  let mut s : DS := ⟨⟨[(0, 100)], [], none⟩, 0, (← g "tape").map (fun p => (p.getD 0 0, p.getD 1 0)), []⟩
  let mut res : List Json := []
  for op in ops do
    let m : EM DS Ref := match op with
      | [0, c, f] => registerE W c f
      | [0, c, f, g] => do
        let r ← registerE W c f
        if 20000 ≤ r then registerWithE W (r - 20000) g else pure r
      | [1, c] => dispatchE W sdFuel c
      | _ => fun s => (.ok 0, { s with tok := s.tok + 1 })
    let (r, s') := m s
    s := s'
    let o : Json := match r with
      | .ok v => toJson v
      | .error e => toJson [e.className, e.message]
    let reg : Registry Ref → Json := fun l => toJson (l.map (fun p => [p.1, p.2]))
    res := Json.arr #[o, reg s.vars.registry, reg s.vars.cache, toJson s.vars.token] :: res
  pure (Json.mkObj [("ok", Json.arr #[Json.arr res.reverse.toArray, toJson s.log.reverse])])

/-- The cases `functools.eff_*`; the area prefix is already off. -/
def runEffRow (fn : String) (j : Json) : Option (Except String Json) :=
  if fn = "eff_c3_mro" ∨ fn = "eff_compose" then some (runC3 (fn.drop 4).toString j)
  else if fn = "eff_sd_ops" then some (runSd j)
  else if startsWith fn "eff_" then some (runEff (fn.drop 4).toString j)
  else none

end PyLean.CoreLibs.Functools.Eff.Tape
