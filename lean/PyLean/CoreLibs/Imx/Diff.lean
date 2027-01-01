import PyLean.DiffCore
import PyLean.CoreLibs.Imx.Model

/-! Difftest of Imx, difftest/corelibs_imx.py -/

namespace PyLean.CoreLibs.Imx.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
/-- Objects are numbers, 0 is None; the definitions are 0, 1, ... -/
def handler : Handler := fun fn j => some do
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let ints (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM fun x => x.getInt?
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getNat?
  let slots ← ints "slots"
  let index ← ints "index"
  let defs ← ints "defs"
  let fails ← ints "fails"
  let modules ← match ← j.getObjVal? "modules" with | .null => pure none | _ => some <$> ints "modules"
  let n := index.length
  -- fails: the new list, the append to a list of this length or -1, the slice; the exceptions have the numbers 1, 2 and 3
  let W : World Nat Nat := ⟨0, fun d => slots.getD d 0 != 0, if fails.getD 0 0 != 0 then some 1 else none, fun k => if fails.getD 1 (-1) == Int.ofNat k then some 2 else none, if fails.getD 2 0 != 0 then some 3 else none,
    fun o => defs.getD o (-2) != -2, fun o => let d := defs.getD o (-2); if d < 0 then none else some d.toNat⟩
  let s : St Nat Nat := ⟨none, modules.map fun l => l.map Int.toNat, ← int "last", fun d => index.getD d 0, fun d => some d, []⟩
  let text (e : Exc Nat) : String := match e with
    | .told .systemError t => "SystemError: " ++ String.ofList t
    | .told .indexError t => "IndexError: " ++ String.ofList t
    | .other e => s!"MemoryError: {e}"
  let st (s : St Nat Nat) : List Json := [.str (s.exc.elim "-" text), match s.modules with | none => .null | some l => .arr (l.map toJson).toArray, toJson s.last, .arr ((List.range n).map fun d => toJson (s.index d)).toArray,
    .arr ((List.range n).map fun d => toJson (s.copy d).isSome).toArray, .arr (s.unraisable.map fun x => .str (x.1.elim "-" text ++ "; " ++ String.ofList x.2)).toArray]
  let out (r : Json) (s : St Nat Nat) : Json := Json.mkObj [("ok", .arr (r :: st s).toArray)]
  let obj (o : Option Nat) : Json := match o with | none => .null | some o => toJson o
  let res (r : Res Int Nat Nat) : Json := match r with
    | .val a s => out (toJson a) s
    | .fatal f t o s => out (.str (String.ofList f ++ ": " ++ (match o with | none => String.ofList t | some o => (String.ofList t).replace "%p" s!"{o}"))) s
  let i ← int "i"
  let m := (← int "m").toNat
  let d ← opt "d"
  let d0 := d.getD 0
  match fn with
    | "next" => let r := next_ s; return out (toJson r.1) r.2
    | "getIndex" => return out (toJson (getIndex_ d0 s)) s
    | "setIndex" => return out .null (setIndex_ d0 i s)
    | "check" => return out (match check_ i s with | none => .null | some t => .str (String.ofList t)) s
    | "get" => return out (obj (get_ W i s)) s
    | "set" => let r := set_ W i m s; return out (toJson r.1) r.2
    | "clearOne" => return res (clearOne_ W i s)
    | "find" => let r := find_ W d0 s; return out (obj r.1) r.2
    | "addOld" => let r := addOld_ W m d s; return out (toJson r.1) r.2
    | "add" => return res (add_ W m d s)
    | "remove" => return res (remove_ W d0 s)
    | "clear" => return out .null (clear_ W s)
    | _ => throw "?"
end PyLean.CoreLibs.Imx.Diff
