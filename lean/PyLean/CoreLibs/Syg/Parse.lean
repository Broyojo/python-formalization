import PyLean.CoreLibs.Gkw.Real
import PyLean.CoreLibs.Syg.Model

/-! PyArg_ParseTupleAndKeywords() for sys.getsizeof(), as the model of Python/getargs.c has it (Gkw), and what it says for each kind of call -/

namespace PyLean.CoreLibs.Syg.Parse
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Gta.Real (Val)

def toErr : Gta.Exc Nat → Err
  | .new c t => (c, t)
  | _ => ("?", [])
/-- World.parse for the objects of this table: o and dflt are the targets 1 and 2, which begin as NULL. -/
def real {S : Type} (tab : List Val) (args : Nat) (kwds : Option Nat) (format : T) (names : List T) (x : S) : Except Err (Nat × Option Nat) × S :=
  let r := Gkw.parseTupleAndKeywords_ (Gkw.Real.world {}) (some args) kwds (some format) (some names) [.adr 1, .adr 2] { cur := none, mem := [], out := { tab := tab } }
  (match r.1, r.2.cur, r.2.get 1, r.2.get 2 with
    | true, _, .obj o, .obj d => .ok (o, some d)
    | true, _, .obj o, _ => .ok (o, none)
    | _, some e, _, _ => .error (toErr e)
    | _, _, _, _ => .error ("?", []), x)
def str (t : String) : Val := .str none (t.toList.map Char.toNat)
/-- 1 and 2 are two objects; 3 'object', 4 'default', 5 'dflt'; 6 to 9 the tuples (), (1,), (1, 2), (1, 2, 1); then dicts: 10 {'default': 2}, 11 {'object': 1}, 12 both, 13 {'dflt': 2}, 14 {'object': 2, 'default': 2, 'dflt': 2} -/
def tab : List Val := [.none, .int 1, .int 2, str "object", str "default", str "dflt", .tup none [], .tup none [1], .tup none [1, 2], .tup none [1, 2, 1], .dict none [(4, 2)], .dict none [(3, 1)], .dict none [(4, 2), (3, 1)], .dict none [(5, 2)], .dict none [(3, 2), (4, 2), (5, 2)]]
def ask (args : Nat) (kwds : Option Nat) : Except Err (Nat × Option Nat) := (real tab args kwds (cs "O|O:getsizeof") sizeNames ()).1
deriving instance DecidableEq for Except
/-- getsizeof(1), getsizeof(1, 2), getsizeof(1, default=2), getsizeof(object=1), getsizeof(default=2, object=1) -/
theorem given : ask 7 none = .ok (1, none) ∧ ask 8 none = .ok (1, some 2) ∧ ask 7 (some 10) = .ok (1, some 2) ∧ ask 6 (some 11) = .ok (1, none) ∧ ask 6 (some 12) = .ok (1, some 2) := by decide +kernel
/-- getsizeof() and getsizeof(default=2); getsizeof(1, 2, 1); three keywords; getsizeof(1, dflt=2); getsizeof(1, object=1); getsizeof(1, 2, default=2) -/
theorem refused :
    ask 6 none = .error ("TypeError", cs "getsizeof() missing required argument 'object' (pos 1)") ∧ ask 6 (some 10) = .error ("TypeError", cs "getsizeof() missing required argument 'object' (pos 1)") ∧
    ask 9 none = .error ("TypeError", cs "getsizeof() takes at most 2 arguments (3 given)") ∧ ask 6 (some 14) = .error ("TypeError", cs "getsizeof() takes at most 2 keyword arguments (3 given)") ∧
    ask 7 (some 13) = .error ("TypeError", cs "getsizeof() got an unexpected keyword argument 'dflt'") ∧ ask 7 (some 11) = .error ("TypeError", cs "argument for getsizeof() given by name ('object') and position (1)") ∧
    ask 8 (some 10) = .error ("TypeError", cs "getsizeof() takes at most 2 arguments (3 given)") := by decide +kernel
end PyLean.CoreLibs.Syg.Parse
