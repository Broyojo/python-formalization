import PyLean.DiffCore
import PyLean.CoreLibs.Tlo.Model

/-! The cases of difftest/corelibs_tlo.py: one call of a function of _thread._local. An object is its name. -/

namespace PyLean.CoreLibs.Tlo.Diff
open Lean PyLean.Diff

structure R where
  log : List String
  tape : List (Int × String × Option (Int × Option String))
abbrev M := Mem String R
def o : Option String → String | none => "NULL" | some s => s
def line : Call String → String
  | .alloc t => s!"alloc {t}"
  | .newDict => "newdict"
  | .newSet => "newset"
  | .weakref a b => s!"weakref {o a} {o b}"
  | .pair a b => s!"pair {a} {o b}"
  | .clearLocals a => s!"clearlocals {a}"
  | .setItem d k v => s!"setitem {o d} {o k} {v}"
  | .delItem d k => s!"delitem {o d} {o k}"
  | .find d k => s!"find {o d} {o k}"
  | .pop d k => s!"pop {d} {k}"
  | .add s x => s!"add {o s} {x}"
  | .discard s x => s!"discard {o s} {x}"
  | .isTrue x => s!"istrue {x}"
  | .isDict x => s!"isdict {x}"
  | .init s a k => s!"init {s} {o a} {o k}"
  | .get s n d => s!"get {s} {n} {d}"
  | .set s n v d => s!"set {s} {n} {o v} {d}"
  | .error c f _ n => s!"error {c} {f} {n}"
  | .raise c t => s!"raise {c} {t}"
  | .unraisable f s => s!"unraisable {f} {s}"
  | .deref r => s!"deref {r}"
  | .clearWeakrefs s => s!"clearweakrefs {s}"
  | .untrack s => s!"untrack {s}"
  | .decref s => s!"decref {s}"
  | .free s => s!"free {s}"
  | .decrefType s => s!"decreftype {s}"
def call (t : String) (m : M) : (Int × String) × M :=
  let m := { m with rest := { m.rest with log := t :: m.rest.log } }
  match m.rest.tape with
  | [] => ((0, "o"), m)
  | (n, x, c) :: l =>
    let m := { m with rest := { m.rest with tape := l } }
    ((n, x), match c with
      | some (0, v) => { m with key := v }
      | some (1, v) => { m with sentinel := v }
      | some (2, v) => { m with args := v }
      | some (3, v) => { m with kw := v }
      | some (4, v) => { m with dicts := v }
      | some (_, v) => { m with dogs := v }
      | none => m)
def world (init exact_ : Bool) : World String String R where
  int c m := let (a, m) := call (line c) m; (a.1, m)
  obj c m := let (a, m) := call (line c) m; (if a.1 < 0 then none else some (match c with | .alloc "t" | .deref _ => "self" | _ => a.2), m)
  find c m := let (a, m) := call (line c) m; (if a.1 < 0 then (-1, none) else if a.1 = 0 then (0, none) else (1, some a.2), m)
  act c m := (call (line c) m).2
  getExc m := ("exc", (call "getexc" m).2)
  setExc e m := (call s!"setexc {e}" m).2
  hasInit := init
  exact := exact_

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let get (k : String) := j.getObjVal? k
  let text (j : Json) : Except String (Option String) := match j with | .null => pure none | j => do pure (some (← j.getStr?))
  let arr (j : Json) := do (← j.getArr?).toList.mapM text
  let flag (k : String) := do pure (decide ((← (← get k).getInt?) ≠ 0))
  let tape ← (← (← get "tape").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    let c ← match p[2]! with | .null => pure none | c => do let c ← c.getArr?; pure (some (← c[0]!.getInt?, ← text c[1]!))
    pure (← p[0]!.getInt?, ← p[1]!.getStr?, c)
  let W := world (← flag "init") (← flag "exact")
  let f ← arr (← get "fields")
  let a ← arr (← get "args")
  let x := o a[0]!; let y := o a[1]!; let z := o a[2]!
  let m : M := ⟨f[0]!, f[1]!, ← flag "weak", f[2]!, f[3]!, f[4]!, f[5]!, ⟨[], tape⟩⟩
  let num (r : Int × M) : String × M := (toString r.1, r.2)
  let ob (r : Option String × M) : String × M := (o r.1, r.2)
  let (r, m) ← (show Except String (String × M) from do match ← (← get "f").getStr? with
    | "dummydealloc" => pure ("void", dummyDealloc W "self" m)
    | "watch" => pure (ob (sentinelWr W "self" m))
    | "dummies" => pure (num (localdummies W m))
    | "made" => let r := localsdict W "self" m; pure (match r.1 with | none => "NULL" | some (a, b) => s!"{a} {b}", r.2)
    | "new" => pure (ob (localNew W "t" a[0]! a[1]! m))
    | "clear" => pure (num (localClear W m))
    | "dealloc" => pure ("void", localDealloc W "self" m)
    | "dict" => pure (ob (ldict W "self" m))
    | "setattro" => pure (num (setattro W "self" x a[1]! m))
    | "getattro" => pure (ob (getattro W "self" x m))
    | "callback" => pure ("void", clearLocals W x y z m)
    | f => throw s!"no function {f}")
  pure (Json.mkObj [("ok", toJson ([r, " ".intercalate ([m.key, m.sentinel, m.args, m.kw, m.dicts, m.dogs].map o)] ++ m.rest.log.reverse))])

end PyLean.CoreLibs.Tlo.Diff
