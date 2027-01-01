import PyLean.DiffCore
import PyLean.CoreLibs.Cst.Model

/-! Difftest of Cst, difftest/corelibs_cst.py. Names are strings; a set is known by its members among the names that occur in the case. -/

namespace PyLean.CoreLibs.Cst.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
abbrev J := Except String
def strs (j : Json) : J (List String) := do (← j.getArr?).toList.mapM (·.getStr?)
def dig (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def unhex : List Char → Array (Nat × Nat) → Array (Nat × Nat)
  | a :: b :: c :: d :: l, r => unhex l (r.push (16 * dig a + dig b, 16 * dig c + dig d))
  | _, r => r
/-- An object that is no set is its class of exception, and its repr() or the text of the exception. -/
def argOf (j : Json) : J (Arg String (String × String)) := do
  match ← getStr j "k" with
  | "null" => pure .null
  | "set" => let l ← strs (← j.getObjVal? "v"); pure (.set fun n => l.contains n)
  | _ => pure (.other (← getStr j "c", ← getStr j "v"))
def space (j : Json) : J (Option (String → Bool)) := match j with | .null => pure none | j => do let l ← strs j; pure (some fun n => l.contains n)
/-- The state is the number of sets that can still be made; 99 for any number. -/
def W : World (String × String) Nat where
  newSet n := (n != 0, if n = 99 then n else n - 1)
  format c f o n := (if o.1 = "TypeError" then (c, cs ((String.ofList f).replace "%R" o.2)) else (o.1, cs o.2), n)
def unb (u : Unbound) : String := s!"[{u.total}, {u.globals}, {u.known}, {u.builtin}, {u.neither}, {u.attrs}, {u.unknown}]"
def all (c : Counts) : String :=
  let l := c.locals
  s!"[{c.total}, [{l.total}, {l.args}, {l.posonly}, {l.posorkw}, {l.kwonly}, {l.varargs}, {l.varkwargs}, {l.pure}, {l.cells}, {l.cellArgs}, {l.cellOthers}, {l.hidden}, {l.hiddenPure}, {l.hiddenCells}], {c.free}, {unb c.unbound}]"
def ok (l : List String) : Json := Json.mkObj [("ok", .arr (l.map Json.str).toArray)]
def check (fn : String) (j : Json) : J Json := do
  let p : Option (Option T) ← match ← j.getObjVal? "p" with | .null => pure none | x => do let t ← x.getStr?; pure (some (if t = "-" then none else some (cs t)))
  let n ← (← (← j.getObjVal? "nums").getArr?).mapM (·.getInt?)
  let extra ← (← j.getObjVal? "extra").getBool?
  let r := if fn = "internal" then internal_ extra p else external_ { free := n[0]!, unbound := { known := n[1]!, builtin := n[2]!, neither := n[3]! } } p
  return ok [toString r.1, match r.2 with | none => "no pointer" | some none => "-" | some (some t) => String.ofList t]
def go (fn : String) (j : Json) : J Json := do
  if fn = "internal" ∨ fn = "external" then return ← check fn j
  let names ← strs (← j.getObjVal? "names")
  let kinds ← (← (← j.getObjVal? "kinds").getArr?).toList.mapM (·.getNat?)
  let caches ← (← (← j.getObjVal? "caches").getArr?).mapM (·.getNat?)
  let grow ← (← (← j.getObjVal? "grow").getArr?).toList.mapM (·.getNat?)
  let base := unhex (← getStr j "base").toList #[]
  let word (k : String) : J (List String) := do let a ← j.getObjVal? k; if (← getStr a "k") = "set" then strs (← a.getObjVal? "v") else pure []
  let univ := (names ++ (← word "gn") ++ (← word "an")).eraseDups.mergeSort (fun a b => a ≤ b)
  let arr := names.toArray
  let co : Code String := { caches := fun op => caches.getD op 0, base := fun i => if i < 0 then (0, 0) else base.getD i.toNat (0, 0), len := base.size, name := fun i => arr.getD i "?", room := fun _ m _ => grow.isEmpty || !grow.contains (univ.filter m).length }
  let gn ← argOf (← j.getObjVal? "gn"); let an ← argOf (← j.getObjVal? "an")
  let gns ← space (← j.getObjVal? "gns"); let bns ← space (← j.getObjVal? "bns")
  let how ← getNat j "how"
  let x := if how ≥ 2 then how - 2 else 99
  let show_ (m : String → Bool) := " ".intercalate (univ.filter m)
  let showA (a : Arg String (String × String)) := match a with | .set m => show_ m | _ => ""
  let err (e : Err) := s!"{e.1}: {String.ofList e.2}"
  match fn with
  | "identify" =>
    let both := (← getNat j "both") = 1
    let get (a : Arg String (String × String)) := match a with | .set m => m | _ => fun _ => false
    let r := unbound_ co gns bns ⟨get gn, get an⟩ (if both then some ⟨77, 77, 77, 77, 77, 77, 77⟩ else none) (if both then some 77 else none)
    return ok [s!"({r.1}, {unb (r.2.1.getD ⟨77, 77, 77, 77, 77, 77, 77⟩)}, {r.2.2.1.getD 77})", show_ r.2.2.2.globals, show_ r.2.2.2.attrs]
  | "set" =>
    let c := varCounts_ kinds names.length
    let r := setUnbound_ W co c gn an gns bns x
    return ok [all c, all r.2.1, match r.1 with | .ok _ => "0" | .error e => err e, showA r.2.2.1, showA r.2.2.2.1]
  | "stateless" =>
    let r := stateless_ W co kinds names.length (← (← j.getObjVal? "extra").getBool?) gn gns bns x
    return ok [match r.1 with | .ok _ => "0" | .error e => err e, showA r.2.1, ""]
  | _ => throw fn
def handler : Handler := fun fn j => if ["identify", "set", "stateless", "internal", "external"].contains fn then some (go fn j) else none
end PyLean.CoreLibs.Cst.Diff
