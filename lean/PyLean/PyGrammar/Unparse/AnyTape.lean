import PyLean.JsonMod.AnyTape
import PyLean.PyGrammar.Unparse.AnyLaw

/-! The tape world of AnyObj.lean (JsonMod/AnyTape.lean). -/

namespace PyLean.PyGrammar.Unparse.Any

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The value last stored in the global `_Unparser`, which the log has; `init` before a store. -/
def globalOf (init : Option V) (s : St) : Option V :=
  match s.log.find? fun | .cons (.glob "global") _ => true | _ => false with
  | some (.cons _ (.cons v .nil)) => some v
  | _ => init

def tapeRepr : V → JM St V V
  | .none => pure (S "None")
  | .bool b => pure (S (if b then "True" else "False"))
  | .int i => pure (.str (intRepr i))
  | .str t => pure (.str (strRepr t))
  | .bytes t => pure (.str (bytesRepr t))
  | v@(.ext _) => do
    match ← step "repr" [v] with
    | .str t => pure (.str t)
    | r => typeErr s!"{v.typeName}.__repr__() must return a str, not {r.typeName}"
  | _ => outside

def astTape (lim : Nat) (init : Option V) : AstWorld St V where
  toOWorld := { tape lim with
    op := fun o l => match o, l with
      | .meth "replace", [.str t, .str a, .str b] => pure (.str (strReplace a b t))
      | .meth "replace", [.bytes _, .str _, .str _] => typeErr "a bytes-like object is required, not 'str'"
      | _, _ => (tape lim).op o l }
  repr := tapeRepr
  callKw f args k v := tapeCall f (args ++ [.glob k, v])
  loadGlobal _ s := match globalOf init s with
    | some v => (.ok v, s)
    | none => (.error (.py (.named "NameError" "name '_Unparser' is not defined")), s)
  storeGlobal _ v s := (.ok (), { s with log := .cons (.glob "global") (.chain [v]) :: s.log })
  importFrom m n := step "import" [.glob m, .glob n]

def joinTape : JoinWorld (List Act × PStr) where
  build _ s := match s.1 with
    | .ret (.str t) :: _ => (.ok t, s)
    | .exc c m :: _ => (.error (.py (excOf c m)), s)
    | _ => (.ok [], s)
  repr t s := (.ok (strRepr t), s)
  write t s := (.ok (), (s.1, s.2 ++ t))

end PyLean.PyGrammar.Unparse.Any
