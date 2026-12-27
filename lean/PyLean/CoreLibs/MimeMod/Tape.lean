import PyLean.CoreLibs.MimeMod.Model
import PyLean.CoreLibs.GettextMod.Tape

/-! A scripted world: a call writes a line to the log and takes its outcome from a tape of its kind; it may change the module first. -/

namespace PyLean.CoreLibs.MimeMod.Tape

open PyLean PyLean.CoreLibs.MimeMod
open PyLean.CoreLibs.GettextMod (Str cs ofStr)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.GettextMod.Tape (exc)
open PyLean.CoreLibs.Functools.Eff (EM raise)

/-- What the call does to the module, and its outcome, which may be the number of an exception. -/
abbrev Items (A : Type) := List (Nat × Except Nat A)
structure TS where
  log : List String := []
  path : Items Str := []
  url : Items (Str × Str) := []
  line : Items Str := []
  flag : Items Bool := []
  args : Bool × Bool × List Str := (false, false, [])
abbrev M := Mod TS String

/-- 1: `_db = None`; 2: `knownfiles = knownfiles + ['/act']`; 3: `_db.types_map[True]['.act'] = 'x/act'`. -/
def act (k : Nat) (s : M) : M := match k, s.db with
  | 1, _ => { s with db := none }
  | 2, _ => { s with known := s.known ++ ["/act"] }
  | 3, some r => set r { s.heap r with types := at_ true (put (cs ".act") (cs "x/act") ((s.heap r).types true)) (s.heap r).types } s
  | _, _ => s
def say (line : String) (s : M) : M := { s with ext := { s.ext with log := line :: s.ext.log } }
def pop {A : Type} (line : String) (g : TS → Items A) (p : Items A → TS → TS) (dflt : A) : EM M A := fun s =>
  let s := say line s
  match g s.ext with
  | [] => (.ok dflt, s)
  | (k, r) :: t => (match r with | .ok a => .ok a | .error k => .error (exc k), act k { s with ext := p t s.ext })
def path (line : String) (dflt : Str) : EM M Str := pop line (·.path) (fun t s => { s with path := t }) dflt
def flag (line : String) : EM M Bool := pop line (·.flag) (fun t s => { s with flag := t }) true

/-- `posixpath.splitext`. -/
def splitext (p : Str) : Str × Str :=
  let name := (p.reverse.takeWhile (· ≠ 47)).reverse
  let ext := (name.reverse.takeWhile (· ≠ 46)).reverse
  if 46 ∈ name ∧ (name.take (name.length - ext.length - 1)).any (· ≠ 46) then (p.take (p.length - ext.length - 1), 46 :: ext) else (p, [])
def isSpace (c : Nat) : Bool := (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 32)
def lower (s : Str) : Str := s.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- `s.split()` for ASCII. -/
def words : Str → Str → List Str
  | acc, [] => if acc = [] then [] else [acc]
  | acc, c :: s => if isSpace c then (if acc = [] then words [] s else acc :: words [] s) else words (acc ++ [c]) s
theorem words_ne : ∀ (s acc w : Str), w ∈ words acc s → w ≠ []
  | [], acc, w => by
    unfold words
    by_cases h : acc = []
    · simp [h]
    · rw [ite_eq_right h]; simp; rintro rfl; exact h
  | c :: s, acc, w => by
    unfold words
    by_cases h : isSpace c = true
    · rw [ite_eq_left h]
      by_cases h : acc = []
      · rw [ite_eq_left h]; exact words_ne s [] w
      · rw [ite_eq_right h]; intro hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact h
        · exact words_ne s [] w hw
    · rw [ite_eq_right h]; exact words_ne s _ w

def world : Ops TS String String where
  str := ofStr
  lower := lower
  split := words []
  split_ne s := words_ne s []
  fspath v := path s!"fspath {v}" (cs v)
  urlparse u := pop s!"urlparse {ofStr u}" (·.url) (fun t s => { s with url := t }) ([], u)
  fsdecode v := path s!"fsdecode {v}" (cs v)
  nodrive p := path s!"splitdrive {ofStr p}" p
  splitext p := fun s => (.ok (splitext p), say s!"splitext {ofStr p}" s)
  psplitext p := fun s => (.ok (splitext p), say s!"psplitext {ofStr p}" s)
  warn m := do let _ ← flag s!"warn {m}"; pure ()
  open_ v := do let _ ← flag s!"open {v}"; pure v
  readline f := pop s!"readline {f}" (·.line) (fun t s => { s with line := t }) []
  close f := do let _ ← flag s!"close {f}"; pure ()
  isfile v := flag s!"isfile {v}"
  isOS e := e.className = "OSError"
  parseArgs := fun s => (.ok s.ext.args, s)

structure Dump where
  encodings : Dict Str
  suffixes : Dict Str
  types : Dict Str
  common : Dict Str
  inv : Dict (List Str)
  invCommon : Dict (List Str)
  deriving DecidableEq
def dump (d : DB) : Dump := ⟨d.encodings, d.suffixes, d.types true, d.types false, d.inv true, d.inv false⟩
/-- The outcome, the log, `inited`, `_db`, the object that the names are bound to, and the objects. -/
structure View (A : Type) where
  out : A ⊕ String
  log : List String
  inited : Bool
  db : Option Nat
  maps : Option Nat
  heap : List Dump
  deriving DecidableEq
def view {A : Type} (r : Py A × M) : View A :=
  ⟨match r.1 with | .ok a => .inl a | .error e => .inr (e.className ++ e.message), r.2.ext.log, r.2.inited, r.2.db, r.2.maps,
    [dump (r.2.heap 0), dump (r.2.heap 1), dump (r.2.heap 2)]⟩
end PyLean.CoreLibs.MimeMod.Tape
