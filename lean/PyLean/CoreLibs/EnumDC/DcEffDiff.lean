import PyLean.DiffCore
import PyLean.CoreLibs.EnumDC.DcEffTape

/-! The difftest cases `enumdc.df_*`: the bodies of `DcEff.lean` in the world of `DcEffTape.lean`. -/

namespace PyLean.CoreLibs.EnumDC.Eff.Tape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools.Eff

def strsJ (j : Json) : Except String (List String) := do (← j.getArr?).toList.mapM (·.getStr?)
def pairJ (j : Json) : Except String (String × Json) := do
  let a ← j.getArr?
  pure (← (a.getD 0 Json.null).getStr?, a.getD 1 Json.null)

def heapJ (j : Json) : Except String HObj := do
  let (k, v) ← pairJ j
  if k = "dict" then
    let l ← (← v.getArr?).toList.mapM fun p => do
      let a ← strsJ p
      pure (L (a.getD 0 ""), L (a.getD 1 ""))
    pure (.dict l)
  else if k = "field" then
    let l ← (← v.getArr?).toList.mapM fun p => do
      let a ← strsJ p
      pure (a.getD 0 "", L (a.getD 1 ""))
    pure (.field l)
  else
    let l := (← strsJ v).map fun x => L x
    pure (if k = "tuple" then .tuple l else .list l)

/-- The outcome, and the log with the objects of the case as they are at the end. -/
def outD (n : Nat) (r : Py String × DS) : Json :=
  let log := r.2.log.reverse ++ (List.range n).map fun i => rend r.2.heap 40 (L ("n" ++ digits i))
  match r.1 with
  | .ok v => Json.mkObj [("ok", toJson [toJson v, toJson log])]
  | .error e => Json.mkObj [("exc", toJson ("; ".intercalate (e.className :: log))), ("msg", toJson e.message)]

def run (fn : String) (j : Json) : Except String Json := do
  let tapeL ← (← (← field j "tape").getArr?).toList.mapM (·.getNat?)
  let vals ← (← (← field j "vals").getArr?).toList.mapM fun p => do
    let (k, v) ← pairJ p
    pure (k, ← strsJ v)
  let heap ← (← (← field j "heap").getArr?).toList.mapM heapJ
  let args ← strsJ (← field j "args")
  let a (i : Nat) : Ref := L (args.getD i "None")
  let s0 : DS := ⟨vals, tapeL, [], heap⟩
  let n := heap.length
  let ref (m : EM DS Ref) : Json := outD n ((do show' (← m) : EM DS String) s0)
  let unit (m : EM DS Unit) : Json := outD n ((do m; pure "None" : EM DS String) s0)
  let W := tape
  let opt (i : Nat) : Option Ref := if args.getD i "" = "" then none else some (a i)
  match fn with
  | "df_field" => do
    let kw ← (← (← field j "kw").getArr?).toList.mapM fun p => do
      let q ← strsJ p
      pure (q.getD 0 "", L (q.getD 1 ""))
    pure (ref (fieldE W kw))
  | "df_field_init" =>
    pure (outD n ((do
      match ← fieldInitE W (a 0) (a 1) (a 2) (args.getD 3 "") (a 4) with
      | none => pure "None"
      | some t => pure ("str:" ++ t) : EM DS String) s0))
  | "df_init_fn" => do
    let l (k : String) : Except String (List Ref) := do pure ((← strsJ (← field j k)).map fun x => L x)
    pure (unit (initFnE W (← l "fields") (← l "std") (← l "kwo") (a 0) (args.getD 1 "" = "True") (args.getD 2 "") (a 3) (a 4)))
  | "df_get_type" => pure (ref (getTypeE W (a 0) (a 1)))
  | "df_get_field" => pure (ref (getFieldE W (a 0) (a 1) (a 2) (a 3)))
  | "df_doc" => pure (ref (autoDocE W (a 0)))
  | "df_asdict" => pure (ref (asdictE W 70 70 (a 0) (opt 1)))
  | "df_asdict_inner" => pure (ref (asdictInnerE W 70 (a 1) 70 (a 0)))
  | "df_astuple" => pure (ref (astupleE W 70 70 (a 0) (opt 1)))
  | "df_astuple_inner" => pure (ref (astupleInnerE W 70 (a 1) 70 (a 0)))
  | "df_replace" => pure (ref (replaceE W 70 (a 0) (a 1)))
  | _ => throw s!"unknown fn {fn}"

end PyLean.CoreLibs.EnumDC.Eff.Tape
