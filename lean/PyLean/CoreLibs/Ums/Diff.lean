import PyLean.DiffCore
import PyLean.CoreLibs.Ums.Model

/-! The cases of difftest/corelibs_ums.py: one call, in which one of the calls that can fail does. -/

namespace PyLean.CoreLibs.Ums.Diff
open Lean PyLean.Diff

def ob (o : Nat) : String := if o < 10 then s!"m{o}" else if o < 20 then s!"t{o - 10}" else s!"o{o - 20}"
def opt (o : Option Nat) : String := match o with | none => "NULL" | some o => ob o
def ev : Ev → String
  | .typeOf m s b => s!"PyType_FromModuleAndSpec {ob m} {s} {opt b}"
  | .typeAlone s => s!"PyType_FromSpec {s}"
  | .addString m n v => s!"PyModule_AddStringConstant {ob m} {n} {v}"
  | .addType m t => s!"PyModule_AddType {ob m} {ob t}"
  | .gcNew t => s!"PyObject_GC_New {ob t}"
  | .track o h => s!"PyObject_GC_Track {ob o} {ob h.type} {h.name} {h.getrecord} {h.normalization}"
  | .add m n v => s!"PyModule_Add {ob m} {n} {opt v}"
  | .capsule a b n d => s!"PyCapsule_New {a} {b} {n} {d.getD "NULL"}"
  | .decref o => s!"Py_DECREF {ob o}"
  | .defInit d => s!"PyModuleDef_Init {d.name} {d.size} {d.methods} {d.traverse} {d.clear} {d.free} {", ".intercalate (d.slots.map fun s => s.1 ++ " " ++ s.2)} {d.doc}"
def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let num (k : String) := do pure (← (← j.getObjVal? k).getInt?)
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let refuse ← num "refuse"
  let ans : Nat → Option Nat := fun k => if (k : Int) = refuse then none else some (k + 20)
  let m := (← num "m").toNat
  let old : Option Nat := if (← num "used") = 1 then some 9 else none
  let w : World := { mdState := (· + 100), mem := fun _ => ⟨old, old⟩ }
  let show' (r : String) (w : World) : String := "; ".intercalate (r :: (match w.exc with | none => "no exception" | some k => s!"exception {k}") :: [0, 1].map (fun p => s!"{opt (w.mem (100 + p)).segment} {opt (w.mem (100 + p)).iterator}") ++ w.log.map ev)
  let r ← (match ← str "f" with
    | "state" => pure s!"{getState w m - 100}"
    | "old" => do let (r, w) := newOld ans (10 + (← num "t").toNat) (← str "name") (← str "getrecord") (← str "normalization") w; pure (show' (opt r) w)
    | "capi" => let (r, w) := createCapi ans w; pure (show' (opt r) w)
    | "exec" => let (r, w) := exec ans m w; pure (show' (toString r) w)
    | "init" => let (r, w) := init ans w; pure (show' (opt r) w)
    | f => throw s!"no function {f}" : Except String String)
  pure (Json.mkObj [("ok", toJson r)])

end PyLean.CoreLibs.Ums.Diff
