import PyLean.DiffCore
import PyLean.LongObj.BoolObjAny

/-! Difftest handler for `difftest/longobj_bool_diff.py`: the bodies of `BoolObjAny.lean` over scripted objects. An object
is its JSON description. The state is the log. -/

namespace PyLean.LongObj.BoolAny

open Lean PyLean PyLean.Diff PyLean.EffObj

abbrev Lg := List String

def sfld (j : Json) (k : String) : String := ((j.getObjValAs? String k).toOption).getD ""
def kind (o : Json) : String := sfld o "k"
def sub? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A call of a scripted method: it logs its name, and answers or raises. -/
def script (name : String) (sc : Json) : SM Lg (String × String) Json := fun s =>
  let s := s ++ [name]
  match sub? sc "x" with
  | some x => (.error (x.getStr?.toOption.getD "", name), s)
  | none => (.ok ((sub? sc "r").getD .null), s)

def tp (o : Json) : String :=
  match kind o with
  | "bool" | "int" | "float" | "str" | "list" => kind o
  | "none" => "NoneType"
  | _ => sfld o "name"

def intV (o : Json) : Option Int :=
  match kind o with
  | "bool" | "int" | "isub" => (sfld o "v").toInt?
  | _ => none

def world (act : String) : World Lg Json (String × String) where
  new c m := (c, m)
  tpName := tp
  fqName o := if ["obj", "isub"].contains (kind o) then "pf." ++ tp o else tp o
  longVal := intV
  exactInt o := kind o == "int"
  indexSlot o := (sub? o "index").map (script "index")
  warn c t l s :=
    let e := s!"w:{c}:{t}:{l}"
    match act with
    | "error" => (.error (c, t), s)
    | "raise" => (.error ("ValueError", "w"), s ++ [e])
    | "ignore" => (.ok (), s)
    | _ => (.ok (), s ++ [e])
  copyOom _ := none
  isTrueObj o := kind o == "bool" && sfld o "v" == "1"
  isFalseObj o := kind o == "bool" && sfld o "v" == "0"
  isNoneObj o := kind o == "none" && sfld o "v" == ""
  false_ := .mkObj [("k", "bool"), ("v", "0")]
  nbBool o :=
    match sub? o "bool" with
    | some .null => some (raise ("TypeError", s!"'{cut200 (tp o)}' cannot be interpreted as a boolean"))
    | some sc => some (do
      let v ← script "bool" sc
      if kind v == "bool" then pure (if sfld v "v" == "1" then 1 else 0)
      else raise ("TypeError", s!"pf.{tp o}.__bool__() must return a bool, not {if ["obj", "isub"].contains (kind v) then "pf." ++ tp v else tp v}"))
    | none => match kind o with
      | "int" | "isub" => some (pure ((intV o).getD 0).natAbs)
      | "float" => some (pure 1)
      | _ => none
  mpLength o := match kind o with
    | "str" | "list" => some (pure (sfld o "v").length)
    | _ => none
  sqLength _ := none
  false_false := by decide +kernel
  false_not_true o h := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.2]
  none_not_true o h := by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1]

/-- With the slots of a class whose methods are `slotNbBool` and `slotLength` themselves. -/
def userWorld (act : String) : World Lg Json (String × String) :=
  let W := world act
  { W with
    nbBool := fun o => match sub? o "bool" with
      | some .null => W.nbBool o
      | some sc => some (slotNbBool W o (script "bool" sc))
      | none => W.nbBool o
    mpLength := fun o => match sub? o "len" with
      | some sc => some (slotLength W (script "len" sc))
      | none => W.mpLength o }

def outcome {β : Type} (enc : β → Json) (r : Except (String × String) β × Lg) : Json :=
  let v := match r.1 with
    | .ok b => Json.mkObj [("ret", enc b)]
    | .error (c, m) => Json.mkObj [("exc", c), ("msg", m)]
  Json.mkObj [("ok", .arr #[v, toJson r.2])]

def runBool (fn : String) (j : Json) : Option (Except String Json) :=
  let act := sfld j "act"
  match fn with
  | "bool_call" => some do
    let args := (← (← field j "args").getArr?).toList
    let nkw ← getNat j "nkw"
    let F := if sfld j "via" == "new" then boolNew (userWorld act) else boolVectorcall (userWorld act)
    return outcome toJson (F args (if nkw = 0 then none else some nkw) [])
  | "bool_invert_warn" => some do
    return outcome (fun i : Int => toJson (toString i)) (boolInvert (world act) (← getBool j "a") [])
  | _ => none

end PyLean.LongObj.BoolAny
