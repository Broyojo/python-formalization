import PyLean.CoreLibs.MimeMod.Spec
import PyLean.CoreLibs.MimeMod.Tape

/-! The rows of Lib/mimetypes.py: the outcome, that no other function has it, and wrong functions, run in the scripted world, that do not. -/

namespace PyLean.CoreLibs.MimeMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.GettextMod (Str cs)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.GettextMod.Locale (addNew)
open PyLean.CoreLibs.Functools.Eff (EM Then raise)
open Tape (TS M world view)

/-- All arguments that a function here can have. `posix` chooses the function that `_guess_file_type` gets. -/
structure Args (F V : Type) where
  v : V
  fp : F
  a : Str := []
  b : Str := []
  strict : Bool := true
  posix : Bool := false
  files : List V := []
  given : Bool := false
  n : Nat := 9
  r : Nat := 0
abbrev Fn (A : Type) := {ω F V : Type} → Ops ω F V → Args F V → EM (Mod ω V) A
abbrev Outcome (A : Type) := {ω F V : Type} → Ops ω F V → Args F V → Mod ω V → Py A × Mod ω V → Prop
def Is {A : Type} (P : Outcome A) (f : Fn A) : Prop := ∀ (ω F V : Type) (O : Ops ω F V) (x : Args F V) (s : Mod ω V) (out : Py A × Mod ω V), P O x s out ↔ out = f O x s
abbrev X := Args String String
theorem no {A : Type} {P : Outcome A} {f g : Fn A} (h : Is P f) (x : X) (s : M) (ne : view (g world x s) ≠ view (f world x s)) : ¬ Is P g := fun hg =>
  ne (congrArg view ((h _ _ _ world x s _).1 ((hg _ _ _ world x s _).2 rfl)))
def splitOf {ω F V : Type} (O : Ops ω F V) (posix : Bool) := if posix then O.psplitext else O.splitext

/-- An object and a module for the runs. -/
def someDB : DB := (((({ encodings := [(cs ".gz", cs "gzip")], suffixes := [(cs ".tgz", cs ".tar.gz")] } : DB).add (cs "a/tar") (cs ".tar") true).add
  (cs "a/b") (cs ".b") true).add (cs "a/b") (cs ".c") false).add (cs "a/b") (cs ".b") false
def someMod (t : TS := {}) (inited : Bool := true) (db : Option Nat := some 0) : M :=
  { heap := fun i => if i = 0 then someDB else {}, next := 1, inited, db, maps := db,
    defaults := { suffixes := [(cs ".tgz", cs ".tar.gz")], encodings := [(cs ".gz", cs "gzip")], types := [(cs ".t", cs "t/t")], common := [(cs ".u", cs "u/u")] }
    known := ["k"], ext := t }
def x0 : X := { v := "f", fp := "f" }

/-! ### `add_type` -/

def AddTypeRow : Prop :=
  let P : Outcome Unit := fun O x => AddTypeIs O x.r x.a x.b x.strict
  Is P (fun O x => addType O x.r x.a x.b x.strict) ∧
  ¬ Is P (fun _ x s => (.ok (), if x.a = [] then s else set x.r ((s.heap x.r).add x.a x.b x.strict) s)) ∧
  ¬ Is P (fun O x => addType O x.r x.a x.b (!x.strict)) ∧
  ¬ Is P (fun O x => do
    if x.b ≠ [] ∧ x.b.head? ≠ some 46 then O.warn undotted else pure ()
    fun s => (.ok (), set x.r ((s.heap x.r).add x.a x.b x.strict) s)) ∧
  ¬ Is P (fun O x => do
    addType O x.r x.a x.b x.strict
    -- the extension leaves the other lists
    fun s => (.ok (), set x.r { s.heap x.r with inv := fun c => if c = x.strict then ((s.heap x.r).inv c).map fun (t, l) => (t, if t = x.a then l else l.filter (· ≠ x.b)) else (s.heap x.r).inv c } s))
theorem addTypeRow_proven : AddTypeRow := by
  have h : Is (fun O x => AddTypeIs O x.r x.a x.b x.strict) (fun O x => addType O x.r x.a x.b x.strict) := fun _ _ _ O x s out => addType_iff O _ _ _ _ s out
  exact ⟨h, no h { x0 with a := cs "a/b", b := cs "b" } (someMod) (by decide +kernel), no h { x0 with a := cs "n/n", b := cs ".b" } (someMod) (by decide +kernel),
    no h { x0 with b := cs ".b" } (someMod) (by decide +kernel), no h { x0 with a := cs "n/n", b := cs ".b" } (someMod) (by decide +kernel)⟩

/-! ### The guesses -/

namespace Wrong
section
variable {ω F V : Type} (O : Ops ω F V)
/-- The rest of `_guess_file_type` with another step for the encoding. -/
def path (loop : Nat → Nat) (low : Str → Str) (again : Bool) (n r : Nat) (p : Str) (strict : Bool) (sp : Str → EM (Mod ω V) (Str × Str)) : EM (Mod ω V) Guess := do
  let (base, ext) ← sp p
  let (base, ext) ← suffixLoop O sp r (loop n) base ext
  match ← get fun s => (s.heap r).encodings.lookup (low ext) with
  | some e => if again then do let (_, ext) ← sp base; look O r ext strict (some e) else look O r ext strict (some e)
  | none => look O r ext strict none
/-- A drive counts as a scheme; a data: URL is a file; the whole URL is the path. -/
def type (least : Nat) (data whole : Bool) (n r : Nat) (url : V) (strict : Bool) : EM (Mod ω V) Guess := do
  let url ← O.fspath url
  let (scheme, path) ← O.urlparse url
  if least < scheme.length then
    if data ∧ scheme = cs "data" then pure (dataGuess path) else guessPath O n r (if whole then url else path) strict O.psplitext
  else guessFile O n r (O.str url) strict
end
end Wrong

def GuessPathRow : Prop :=
  let P : Outcome Guess := fun O x => GuessPathIs O x.n x.r x.a x.strict (splitOf O x.posix)
  Is P (fun O x => guessPath O x.n x.r x.a x.strict (splitOf O x.posix)) ∧
  ¬ Is P (fun O x => Wrong.path O id O.lower true x.n x.r x.a x.strict (splitOf O x.posix)) ∧
  ¬ Is P (fun O x => Wrong.path O id id false x.n x.r x.a x.strict (splitOf O x.posix)) ∧
  ¬ Is P (fun O x => guessPath O x.n x.r x.a true (splitOf O x.posix)) ∧
  ¬ Is P (fun O x => guessPath O x.n x.r (O.lower x.a) x.strict (splitOf O x.posix)) ∧
  ¬ Is P (fun O x => do let (_, ext) ← splitOf O x.posix x.a; look O x.r ext x.strict none)
theorem guessPathRow_proven : GuessPathRow := by
  have h : Is (fun O x => GuessPathIs O x.n x.r x.a x.strict (splitOf O x.posix)) (fun O x => guessPath O x.n x.r x.a x.strict (splitOf O x.posix)) :=
    fun _ _ _ O x s out => guessPath_iff O _ _ _ _ _ s out
  exact ⟨h, no h { x0 with a := cs "f.GZ" } (someMod) (by decide +kernel), no h { x0 with a := cs "f.tar.gz" } (someMod) (by decide +kernel),
    no h { x0 with a := cs "f.c", strict := false } (someMod) (by decide +kernel), no h { x0 with a := cs "F.b" } (someMod) (by decide +kernel),
    no h { x0 with a := cs "f.TGZ" } (someMod) (by decide +kernel)⟩

def GuessFileRow : Prop :=
  let P : Outcome Guess := fun O x => GuessFileIs O x.n x.r x.v x.strict
  Is P (fun O x => guessFile O x.n x.r x.v x.strict) ∧
  ¬ Is P (fun O x => do let p ← O.fsdecode x.v; guessPath O x.n x.r p x.strict O.splitext) ∧
  ¬ Is P (fun O x => do let p ← O.fsdecode x.v; let p ← O.nodrive p; guessPath O x.n x.r p x.strict O.psplitext) ∧
  ¬ Is P (fun O x => do let p ← O.fspath x.v; let p ← O.nodrive p; guessPath O x.n x.r p x.strict O.splitext)
theorem guessFileRow_proven : GuessFileRow := by
  have h : Is (fun O x => GuessFileIs O x.n x.r x.v x.strict) (fun O x => guessFile O x.n x.r x.v x.strict) := fun _ _ _ O x s out => guessFile_iff O _ _ _ _ s out
  exact ⟨h, no h x0 someMod (by decide +kernel), no h x0 someMod (by decide +kernel), no h x0 someMod (by decide +kernel)⟩

def GuessTypeRow : Prop :=
  let P : Outcome Guess := fun O x => GuessTypeIs O x.n x.r x.v x.strict
  Is P (fun O x => guessType O x.n x.r x.v x.strict) ∧
  ¬ Is P (fun O x => Wrong.type O 0 true false x.n x.r x.v x.strict) ∧ ¬ Is P (fun O x => Wrong.type O 1 false false x.n x.r x.v x.strict) ∧
  ¬ Is P (fun O x => Wrong.type O 1 true true x.n x.r x.v x.strict) ∧ ¬ Is P (fun O x => guessFile O x.n x.r x.v x.strict)
theorem guessTypeRow_proven : GuessTypeRow := by
  have h : Is (fun O x => GuessTypeIs O x.n x.r x.v x.strict) (fun O x => guessType O x.n x.r x.v x.strict) := fun _ _ _ O x s out => guessType_iff O _ _ _ _ s out
  exact ⟨h, no h x0 (someMod { url := [(0, .ok (cs "c", cs "f.b"))] }) (by decide +kernel), no h x0 (someMod { url := [(0, .ok (cs "data", cs ",a.b"))] }) (by decide +kernel),
    no h x0 (someMod { url := [(0, .ok (cs "http", cs "a.b"))] }) (by decide +kernel), no h x0 someMod (by decide +kernel)⟩

/-! ### The extensions -/

def GuessAllRow : Prop :=
  let P : Outcome (List Str) := fun O x => GuessAllIs O x.r x.a x.strict
  Is P (fun O x => guessAll O x.r x.a x.strict) ∧
  ¬ Is P (fun _ x => get fun s => (s.heap x.r).extensions x.a x.strict) ∧
  ¬ Is P (fun O x => guessAll O x.r x.a true) ∧
  ¬ Is P (fun O x => get fun s => ((((s.heap x.r).inv true).lookup (O.lower x.a)).getD []) ++ (if x.strict then [] else (((s.heap x.r).inv false).lookup (O.lower x.a)).getD []))
theorem guessAllRow_proven : GuessAllRow := by
  have h : Is (fun O x => GuessAllIs O x.r x.a x.strict) (fun O x => guessAll O x.r x.a x.strict) := fun _ _ _ O x s out => guessAll_iff O _ _ _ s out
  exact ⟨h, no h { x0 with a := cs "A/b" } someMod (by decide +kernel), no h { x0 with a := cs "a/b", strict := false } someMod (by decide +kernel),
    no h { x0 with a := cs "a/b", strict := false } someMod (by decide +kernel)⟩
def GuessExtRow : Prop :=
  let P : Outcome (Option Str) := fun O x => GuessExtIs O x.r x.a x.strict
  Is P (fun O x => guessExt O x.r x.a x.strict) ∧
  ¬ Is P (fun O x => do pure (← guessAll O x.r x.a x.strict).getLast?) ∧ ¬ Is P (fun O x => guessExt O x.r x.a true) ∧
  ¬ Is P (fun O x => do match ← guessAll O x.r x.a x.strict with | [] => raise (.indexError "list index out of range") | e :: _ => pure (some e))
theorem guessExtRow_proven : GuessExtRow := by
  have h : Is (fun O x => GuessExtIs O x.r x.a x.strict) (fun O x => guessExt O x.r x.a x.strict) := fun _ _ _ O x s out => guessExt_iff O _ _ _ s out
  exact ⟨h, no h { x0 with a := cs "a/b", strict := false } someMod (by decide +kernel),
    no h { x0 with a := cs "u/u", strict := false } { someMod with heap := fun _ => ({} : DB).add (cs "u/u") (cs ".u") false } (by decide +kernel),
    no h x0 someMod (by decide +kernel)⟩

/-! ### The files -/

namespace Wrong
section
variable {ω F V : Type} (O : Ops ω F V)
/-- A comment only where the line begins with it; an extension without the dot; the end at a line without words. -/
def readfp (line : Str → List Str) (dot : Str) (blank : Bool) : Nat → Nat → F → Bool → EM (Mod ω V) Unit
  | 0, _, _, _ => raise .modelFuel
  | n + 1, r, fp, strict => do
    let l ← O.readline fp
    if l = [] ∨ (blank ∧ O.split l = []) then pure () else do
      match line l with | [] => pure () | t :: es => each (fun e => addType O r t (dot ++ e) strict) es
      readfp line dot blank n r fp strict
def noComment (w : Str) : Bool := decide (w.head? ≠ some 35)
end
end Wrong
def ReadfpRow : Prop :=
  let P : Outcome Unit := fun O x => ReadfpIs O x.r x.fp x.strict x.n
  Is P (fun O x => readfp O x.n x.r x.fp x.strict) ∧
  ¬ Is P (fun O x => Wrong.readfp O (fun l => if (O.split l).head?.all Wrong.noComment then O.split l else []) [46] false x.n x.r x.fp x.strict) ∧
  ¬ Is P (fun O x => Wrong.readfp O (fun l => (O.split l).takeWhile Wrong.noComment) [] false x.n x.r x.fp x.strict) ∧
  ¬ Is P (fun O x => Wrong.readfp O (fun l => (O.split l).takeWhile Wrong.noComment) [46] true x.n x.r x.fp x.strict) ∧
  ¬ Is P (fun O x => readfp O x.n x.r x.fp true)
def lines (l : List String) : TS := { line := l.map fun s => (0, .ok (cs s)) }
theorem readfpRow_proven : ReadfpRow := by
  have h : Is (fun O x => ReadfpIs O x.r x.fp x.strict x.n) (fun O x => readfp O x.n x.r x.fp x.strict) := fun _ _ _ O x s out => readfp_iff O _ _ _ _ s out
  exact ⟨h, no h x0 (someMod (lines ["a/a b # c\n"])) (by decide +kernel), no h x0 (someMod (lines ["a/a b\n"])) (by decide +kernel),
    no h x0 (someMod (lines [" \n", "a/a b\n"])) (by decide +kernel), no h { x0 with strict := false } (someMod (lines ["a/a b\n"])) (by decide +kernel)⟩
def ReadRow : Prop :=
  let P : Outcome Unit := fun O x => ReadIs O x.n x.r x.v x.strict
  Is P (fun O x => read O x.n x.r x.v x.strict) ∧
  -- not closed after an exception; never closed; always strict; an OSError of the opening is caught
  ¬ Is P (fun O x => do let fp ← O.open_ x.v; readfp O x.n x.r fp x.strict; O.close fp) ∧
  ¬ Is P (fun O x => do let fp ← O.open_ x.v; readfp O x.n x.r fp x.strict) ∧
  ¬ Is P (fun O x => read O x.n x.r x.v true) ∧
  ¬ Is P (fun O x s => match read O x.n x.r x.v x.strict s with | (.error e, s) => if O.isOS e then (.ok (), s) else (.error e, s) | r => r)
theorem readRow_proven : ReadRow := by
  have h : Is (fun O x => ReadIs O x.n x.r x.v x.strict) (fun O x => read O x.n x.r x.v x.strict) := fun _ _ _ O x s out => read_iff O _ _ _ _ s out
  exact ⟨h, no h x0 (someMod { line := [(0, .error 3)] }) (by decide +kernel), no h x0 someMod (by decide +kernel),
    no h { x0 with strict := false } (someMod (lines ["a/a b\n"])) (by decide +kernel), no h x0 (someMod { flag := [(0, .error 2)] }) (by decide +kernel)⟩

/-! ### Objects and globals -/

def ConstructRow : Prop :=
  let P : Outcome Unit := fun O x => ConstructIs O x.n x.r x.files x.strict
  Is P (fun O x => construct O (init O x.n none) x.n x.r x.files x.strict) ∧
  ¬ Is P (fun O x => construct O (pure ()) x.n x.r x.files x.strict) ∧ ¬ Is P (fun O x => construct O (init O x.n none) x.n x.r x.files true) ∧
  ¬ Is P (fun O x => construct O (init O x.n none) x.n x.r [] x.strict) ∧
  ¬ Is P (fun O x => do
    if ← get (!·.inited) then init O x.n none else pure ()
    let known ← get (·.known)
    fresh O x.n x.r (known ++ x.files) x.strict)
theorem constructRow_proven : ConstructRow := by
  have h : Is (fun O x => ConstructIs O x.n x.r x.files x.strict) (fun O x => construct O (init O x.n none) x.n x.r x.files x.strict) :=
    fun _ _ _ O x s out => construct_iff O _ _ _ _ s out
  exact ⟨h, no h x0 (someMod {} false none) (by decide +kernel), no h { x0 with strict := false, files := ["g"] } (someMod (lines ["a/a b\n"])) (by decide +kernel),
    no h { x0 with files := ["g"] } someMod (by decide +kernel), no h x0 someMod (by decide +kernel)⟩

def filesOf {F V : Type} (x : Args F V) : Option (List V) := if x.given then some x.files else none
def InitRow : Prop :=
  let P : Outcome Unit := fun O x => InitIs O x.n (filesOf x)
  Is P (fun O x => init O x.n (filesOf x)) ∧
  -- None as no files; always a new object; always the object there is; every file read, found or not; the names not bound
  ¬ Is P (fun O x => init O x.n (some x.files)) ∧
  ¬ Is P (fun O x s => init O x.n (filesOf x) { s with db := none }) ∧
  ¬ Is P (fun O x => init { O with isfile := fun _ => pure true } x.n (filesOf x)) ∧
  ¬ Is P (fun O x s => match init O x.n (filesOf x) s with | (r, t) => (r, { t with maps := s.maps })) ∧
  ¬ Is P (fun O x s => match init O x.n (filesOf x) s with | (.error e, t) => (.error e, { t with db := none }) | r => r)
theorem initRow_proven : InitRow := by
  have h : Is (fun O x => InitIs O x.n (filesOf x)) (fun O x => init O x.n (filesOf x)) := fun _ _ _ O x s out => init_iff O _ _ s out
  exact ⟨h, no h x0 someMod (by decide +kernel), no h { x0 with given := true } someMod (by decide +kernel), no h x0 someMod (by decide +kernel),
    no h x0 (someMod {} false none) (by decide +kernel), no h x0 (someMod { flag := [(0, .error 2)] }) (by decide +kernel)⟩

namespace Wrong
section
variable {ω F V : Type} (O : Ops ω F V) {α : Type}
/-- `init()` at every call; `init()` if `inited` is not true; no `init()`. -/
def always (n : Nat) (m : Nat → EM (Mod ω V) α) : EM (Mod ω V) α := do init O n none; onDb O n m
def byFlag (n : Nat) (m : Nat → EM (Mod ω V) α) : EM (Mod ω V) α := do
  if ← get (!·.inited) then init O n none else pure ()
  match ← get (·.db) with | some r => m r | none => raise (.named "AttributeError" "~")
def never (m : Nat → EM (Mod ω V) α) : EM (Mod ω V) α := do
  match ← get (·.db) with | some r => m r | none => raise (.named "AttributeError" "~")
end
end Wrong
def MGuessTypeRow : Prop :=
  let P : Outcome Guess := fun O x => OnDbIs O x.n fun r => GuessTypeIs O x.n r x.v x.strict
  Is P (fun O x => mGuessType O x.n x.v x.strict) ∧ ¬ Is P (fun O x => Wrong.always O x.n fun r => guessType O x.n r x.v x.strict) ∧
  ¬ Is P (fun O x => Wrong.byFlag O x.n fun r => guessType O x.n r x.v x.strict) ∧ ¬ Is P (fun O x => mGuessType O x.n x.v true) ∧
  ¬ Is P (fun O x => mGuessFile O x.n x.v x.strict)
theorem mGuessTypeRow_proven : MGuessTypeRow := by
  have h : Is (fun O x => OnDbIs O x.n fun r => GuessTypeIs O x.n r x.v x.strict) (fun O x => mGuessType O x.n x.v x.strict) :=
    fun _ _ _ O x s out => onDb_iff O (fun r s out => guessType_iff O _ r _ _ s out) _ s out
  exact ⟨h, no h x0 someMod (by decide +kernel), no h x0 (someMod {} true none) (by decide +kernel), no h { x0 with v := "f.c", strict := false } someMod (by decide +kernel),
    no h x0 someMod (by decide +kernel)⟩
def MGuessFileRow : Prop :=
  let P : Outcome Guess := fun O x => OnDbIs O x.n fun r => GuessFileIs O x.n r x.v x.strict
  Is P (fun O x => mGuessFile O x.n x.v x.strict) ∧ ¬ Is P (fun O x => Wrong.always O x.n fun r => guessFile O x.n r x.v x.strict) ∧
  ¬ Is P (fun O x => Wrong.byFlag O x.n fun r => guessFile O x.n r x.v x.strict) ∧ ¬ Is P (fun O x => mGuessFile O x.n x.v true) ∧
  ¬ Is P (fun O x => mGuessType O x.n x.v x.strict)
theorem mGuessFileRow_proven : MGuessFileRow := by
  have h : Is (fun O x => OnDbIs O x.n fun r => GuessFileIs O x.n r x.v x.strict) (fun O x => mGuessFile O x.n x.v x.strict) :=
    fun _ _ _ O x s out => onDb_iff O (fun r s out => guessFile_iff O _ r _ _ s out) _ s out
  exact ⟨h, no h x0 someMod (by decide +kernel), no h x0 (someMod {} true none) (by decide +kernel), no h { x0 with v := "f.c", strict := false } someMod (by decide +kernel),
    no h x0 someMod (by decide +kernel)⟩
def MGuessAllRow : Prop :=
  let P : Outcome (List Str) := fun O x => OnDbIs O x.n fun r => GuessAllIs O r x.a x.strict
  Is P (fun O x => mGuessAll O x.n x.a x.strict) ∧ ¬ Is P (fun O x => Wrong.always O x.n fun r => guessAll O r x.a x.strict) ∧
  ¬ Is P (fun O x => Wrong.byFlag O x.n fun r => guessAll O r x.a x.strict) ∧ ¬ Is P (fun O x => mGuessAll O x.n x.a true)
theorem mGuessAllRow_proven : MGuessAllRow := by
  have h : Is (fun O x => OnDbIs O x.n fun r => GuessAllIs O r x.a x.strict) (fun O x => mGuessAll O x.n x.a x.strict) :=
    fun _ _ _ O x s out => onDb_iff O (fun r s out => guessAll_iff O r _ _ s out) _ s out
  exact ⟨h, no h x0 someMod (by decide +kernel), no h x0 (someMod {} true none) (by decide +kernel), no h { x0 with a := cs "a/b", strict := false } someMod (by decide +kernel)⟩
def MGuessExtRow : Prop :=
  let P : Outcome (Option Str) := fun O x => OnDbIs O x.n fun r => GuessExtIs O r x.a x.strict
  Is P (fun O x => mGuessExt O x.n x.a x.strict) ∧ ¬ Is P (fun O x => Wrong.always O x.n fun r => guessExt O r x.a x.strict) ∧
  ¬ Is P (fun O x => Wrong.byFlag O x.n fun r => guessExt O r x.a x.strict) ∧ ¬ Is P (fun O x => mGuessExt O x.n x.a true)
theorem mGuessExtRow_proven : MGuessExtRow := by
  have h : Is (fun O x => OnDbIs O x.n fun r => GuessExtIs O r x.a x.strict) (fun O x => mGuessExt O x.n x.a x.strict) :=
    fun _ _ _ O x s out => onDb_iff O (fun r s out => guessExt_iff O r _ _ s out) _ s out
  exact ⟨h, no h x0 someMod (by decide +kernel), no h x0 (someMod {} true none) (by decide +kernel),
    no h { x0 with a := cs "u/u", strict := false } { someMod with heap := fun _ => ({} : DB).add (cs "u/u") (cs ".u") false } (by decide +kernel)⟩
def MAddTypeRow : Prop :=
  let P : Outcome Unit := fun O x => OnDbIs O x.n fun r => AddTypeIs O r x.a x.b x.strict
  Is P (fun O x => mAddType O x.n x.a x.b x.strict) ∧ ¬ Is P (fun O x => Wrong.always O x.n fun r => addType O r x.a x.b x.strict) ∧
  ¬ Is P (fun O x => Wrong.never fun r => addType O r x.a x.b x.strict) ∧ ¬ Is P (fun O x => mAddType O x.n x.a x.b true)
theorem mAddTypeRow_proven : MAddTypeRow := by
  have h : Is (fun O x => OnDbIs O x.n fun r => AddTypeIs O r x.a x.b x.strict) (fun O x => mAddType O x.n x.a x.b x.strict) :=
    fun _ _ _ O x s out => onDb_iff O (fun r s out => addType_iff O r _ _ _ s out) _ s out
  exact ⟨h, no h { x0 with a := cs "a/a", b := cs ".b" } someMod (by decide +kernel), no h { x0 with a := cs "a/a", b := cs ".b" } (someMod {} true none) (by decide +kernel),
    no h { x0 with a := cs "a/a", b := cs ".b", strict := false } someMod (by decide +kernel)⟩

def ReadMimeTypesRow : Prop :=
  let P : Outcome (Option Nat) := fun O x => ReadMimeTypesIs O x.n x.v
  Is P (fun O x => readMimeTypes O x.n x.v) ∧
  -- every exception of the opening gives None; also an OSError of the reading; the module's object is read into; the file stays open
  ¬ Is P (fun O x => readMimeTypes { O with isOS := fun _ => true } x.n x.v) ∧
  ¬ Is P (fun O x s => match readMimeTypes O x.n x.v s with | (.error e, s) => if O.isOS e then (.ok none, s) else (.error e, s) | r => r) ∧
  ¬ Is P (fun O x => onDb O x.n fun r => do read O x.n r x.v true; pure (some r)) ∧
  ¬ Is P (fun O x => readMimeTypes { O with close := fun _ => pure () } x.n x.v)
theorem readMimeTypesRow_proven : ReadMimeTypesRow := by
  have h : Is (fun O x => ReadMimeTypesIs O x.n x.v) (fun O x => readMimeTypes O x.n x.v) := fun _ _ _ O x s out => readMimeTypes_iff O _ _ s out
  exact ⟨h, no h x0 (someMod { flag := [(0, .error 3)] }) (by decide +kernel), no h x0 (someMod { line := [(0, .error 2)] }) (by decide +kernel),
    no h x0 someMod (by decide +kernel), no h x0 someMod (by decide +kernel)⟩

def MainRow : Prop :=
  let P : Outcome (List Str) := fun O x => MainIs O x.n
  Is P (fun O x => main O x.n) ∧
  -- lenient as strict; the other question; the first type only
  ¬ Is P (fun O x => main { O with parseArgs := do let (e, l, t) ← O.parseArgs; pure (e, !l, t) } x.n) ∧
  ¬ Is P (fun O x => main { O with parseArgs := do let (e, l, t) ← O.parseArgs; pure (!e, l, t) } x.n) ∧
  ¬ Is P (fun O x => main { O with parseArgs := do let (e, l, t) ← O.parseArgs; pure (e, l, t.take 1) } x.n)
theorem mainRow_proven : MainRow := by
  have h : Is (fun O x => MainIs O x.n) (fun O x => main O x.n) := fun _ _ _ O x s out => main_iff O _ s out
  exact ⟨h, no h x0 (someMod { args := (false, true, [cs "f.c"]) }) (by decide +kernel), no h x0 (someMod { args := (true, false, [cs "a/b"]) }) (by decide +kernel),
    no h x0 (someMod { args := (true, false, [cs "a/b", cs "b/b"]) }) (by decide +kernel)⟩
end PyLean.CoreLibs.MimeMod
