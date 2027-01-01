import PyLean.CoreLibs.Gkw.Real
import PyLean.CoreLibs.Stf.Model

/-! PyArg_ParseTupleAndKeywords() for sys.set_asyncgen_hooks(), as the model of Python/getargs.c has it (Gkw), and what it says for each kind of call -/

namespace PyLean.CoreLibs.Stf.Parse
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Gta.Real (Val)

def toErr : Gta.Exc Nat → Err
  | .new c t => (c, t)
  | _ => ("?", [])
/-- The call for the objects of this table: the two hooks are the targets 1 and 2, which begin as NULL. -/
def real (tab : List Val) (args : Nat) (kwds : Option Nat) (format : T) (names : List T) : Except Err (Option Nat × Option Nat) :=
  let r := Gkw.parseTupleAndKeywords_ (Gkw.Real.world {}) (some args) kwds (some format) (some names) [.adr 1, .adr 2] { cur := none, mem := [], out := { tab := tab } }
  let at_ (i : Nat) : Option Nat := match r.2.get i with | .obj o => some o | _ => none
  match r.1, r.2.cur with
    | true, _ => .ok (at_ 1, at_ 2)
    | _, some e => .error (toErr e)
    | _, _ => .error ("?", [])
def str (t : String) : Val := .str none (t.toList.map Char.toNat)
/-- 1 and 2 are two objects; 3 'firstiter', 4 'finalizer', 5 'first'; 6 to 9 the tuples (), (1,), (1, 2), (1, 2, 1); then dicts: 10 {'finalizer': 2}, 11 {'firstiter': 1}, 12 both, 13 {'first': 2} -/
def tab : List Val := [.none, .int 1, .int 2, str "firstiter", str "finalizer", str "first", .tup none [], .tup none [1], .tup none [1, 2], .tup none [1, 2, 1], .dict none [(4, 2)], .dict none [(3, 1)], .dict none [(4, 2), (3, 1)], .dict none [(5, 2)]]
def ask (args : Nat) (kwds : Option Nat) : Except Err (Option Nat × Option Nat) := real tab args kwds (cs "|OO") hookNames
deriving instance DecidableEq for Except
/-- No argument; both by position; one by position and one by name; each one alone by its name; both by name -/
theorem given : ask 6 none = .ok (none, none) ∧ ask 8 none = .ok (some 1, some 2) ∧ ask 7 (some 10) = .ok (some 1, some 2) ∧ ask 6 (some 10) = .ok (none, some 2) ∧ ask 6 (some 11) = .ok (some 1, none) ∧ ask 6 (some 12) = .ok (some 1, some 2) := by decide +kernel
/-- Three arguments, another name, one argument twice -/
theorem refused :
    ask 9 none = .error ("TypeError", cs "function takes at most 2 arguments (3 given)") ∧
    ask 6 (some 13) = .error ("TypeError", cs "this function got an unexpected keyword argument 'first'") ∧
    ask 7 (some 11) = .error ("TypeError", cs "argument for function given by name ('firstiter') and position (1)") := by decide +kernel
end PyLean.CoreLibs.Stf.Parse
