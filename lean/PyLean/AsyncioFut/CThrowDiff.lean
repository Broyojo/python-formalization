import PyLean.DiffCore
import PyLean.AsyncioFut.CThrow

/-! Handler for `"mod": "asynciofut", "fn": "iterthrow"`: `throw` of the iterator of a C future, with classes whose code follows a script. See `difftest/asyncio_throw_diff.py`. -/

namespace PyLean.AsyncioFut.CThrow.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.CThrow

/-- Classes 0 to 2 have code of the script; 3 ValueError, 4 TypeError, 5 RecursionError, 6 DeprecationWarning. An exception that C code made has no number. -/
structure Ex where
  num : Option Nat
  cls : Nat
  args : String
  tb : Option String
structure Wo where
  log : List String
  sub : List String
  new : List String
  count : Nat
  tbs : Option String

def name (x : Ex) : String := match x.num with | some n => s!"e{n}" | none => "e-"
def argsOf : Val Ex String → String | .none_ => "" | .exn x => name x | .obj o => o
/-- An answer "raise k", "give k" -/
def cls (s : String) : Nat := ((s.splitOn " ").getD 1 "").toNat!
def raised (s : String) (w : Wo) : Ex × Wo := (⟨some w.count, cls s, "", some s!"code {w.count}"⟩, { w with count := w.count + 1 })
def clsName (c : Nat) : String := s!"<class '__main__.K{c}'>"
def env (filter : Bool) : Env Wo Nat Ex String String where
  warn w := if filter then (some ⟨none, 6, "'the (type, exc, tb) signature of throw() is deprecated, use the single-arg signature instead.'", none⟩, w) else (none, { w with log := w.log ++ ["warn"] })
  clsOf := (·.cls)
  isSub x c w :=
    if c < 3 then
      let w1 := { w with log := w.log ++ [s!"sub {x.cls} {c}"], sub := w.sub.tail }
      match w.sub.head? with
      | none => (.ok (x.cls = c), w1)
      | some "true" => (.ok true, w1)
      | some "false" => (.ok false, w1)
      | some s => let r := raised s w1; (.error r.1, r.2)
    else (.ok (x.cls = c), w)
  create c v w :=
    if c < 3 then
      let w1 := { w with log := w.log ++ [s!"new {c} ({argsOf v})"], new := w.new.tail }
      match w.new.head? with
      | none => (.ok ⟨some w1.count, c, argsOf v, none⟩, { w1 with count := w1.count + 1 })
      | some "int" => (.error ⟨none, 4, s!"\"calling {clsName c} should have returned an instance of BaseException, not int\"", none⟩, w1)
      | some s => if s.startsWith "give" then (.ok ⟨some w1.count, cls s, if cls s = c then argsOf v else "", none⟩, { w1 with count := w1.count + 1 }) else let r := raised s w1; (.error r.1, r.2)
    else (.ok ⟨none, c, argsOf v, none⟩, w)
  tbOf x _ := x.tb
  setTb _ t w := { w with tbs := some t }
  recErr w := (⟨none, 5, "'maximum recursion depth exceeded while normalizing an exception'", none⟩, w)
  clear w := { w with log := w.log ++ ["clear"] }

def exOf (j : Json) (n : Nat) : Except String Ex := do
  return ⟨some n, ← (← j.getObjVal? "cls").getNat?, "", if (j.getObjValD "tb").getBool?.toOption.getD false then some s!"code {n}" else none⟩
def throwCase (j : Json) : Except String Json := do
  let n ← (← j.getObjVal? "n").getNat?
  let strs := fun k => do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)
  let t ← j.getObjVal? "typ"
  let typ ← match ← (← t.getObjVal? "k").getStr? with
    | "cls" => pure (Typ.cls (← (← t.getObjVal? "cls").getNat?) : Typ Nat Ex)
    | "inst" => pure (Typ.inst (← exOf t 0) : Typ Nat Ex)
    | _ => pure (Typ.other : Typ Nat Ex)
  let v ← j.getObjVal? "value"
  let value ← if n < 2 then pure (Val.none_ : Val Ex String) else match ← (← v.getObjVal? "k").getStr? with
    | "none" => pure (Val.none_ : Val Ex String)
    | "inst" => pure (Val.exn (← exOf v 1) : Val Ex String)
    | _ => pure (Val.obj (← (← v.getObjVal? "args").getStr?) : Val Ex String)
  let tb ← if n < 3 then pure (Tb.none_ : Tb String) else match ← (← j.getObjVal? "tb").getStr? with
    | "none" => pure (Tb.none_ : Tb String)
    | "given" => pure (Tb.tb "given" : Tb String)
    | _ => pure (Tb.other : Tb String)
  let (o, w) := throw (env ((j.getObjValD "filter").getBool?.toOption.getD false)) n ⟨typ, value, tb⟩ ⟨[], ← strs "sub", ← strs "new", 10, none⟩
  let x : Ex := match o with | .typeError m => ⟨none, 4, s!"'{m}'", none⟩ | .exn x => x
  return Json.mkObj [("ok", Json.arr #[toJson w.log, toJson (name x), toJson x.cls, toJson x.args, toJson (w.tbs.or x.tb)])]

end PyLean.AsyncioFut.CThrow.Diff
