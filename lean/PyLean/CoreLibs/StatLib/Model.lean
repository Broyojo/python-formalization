import PyLean.CoreLibs.CBisect.Spec

/-!
Lib/stat.py, CPython 3.15.2, on any objects: `&`, `==` and truth are operations of a world, and may change the state, raise and give any
object. Modules/_stat.c, which replaces these functions where it is built, on any int.
-/

namespace PyLean.CoreLibs.StatLib

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

structure World (σ V : Type) where
  /-- `o & mask`. -/
  band : V → Nat → EM σ V
  /-- `o == n`. -/
  eq : V → Nat → EM σ V
  truth : V → EM σ Bool

section
variable {σ V : Type} (W : World σ V)

/-- Lib/stat.py:21-25. -/
def imode (mode : V) : EM σ V := W.band mode 0o7777
/-- Lib/stat.py:27-31. -/
def ifmt (mode : V) : EM σ V := W.band mode 0o170000

def ifdir := 0o040000
def ifchr := 0o020000
def ifblk := 0o060000
def ifreg := 0o100000
def ififo := 0o010000
def iflnk := 0o120000
def ifsock := 0o140000

/-- Lib/stat.py:50-52. -/
def isdir (mode : V) : EM σ V := do W.eq (← ifmt W mode) ifdir
/-- :54-56. -/
def ischr (mode : V) : EM σ V := do W.eq (← ifmt W mode) ifchr
/-- :58-60. -/
def isblk (mode : V) : EM σ V := do W.eq (← ifmt W mode) ifblk
/-- :62-64. -/
def isreg (mode : V) : EM σ V := do W.eq (← ifmt W mode) ifreg
/-- :66-68. -/
def isfifo (mode : V) : EM σ V := do W.eq (← ifmt W mode) ififo
/-- :70-72. -/
def islnk (mode : V) : EM σ V := do W.eq (← ifmt W mode) iflnk
/-- :74-76. -/
def issock (mode : V) : EM σ V := do W.eq (← ifmt W mode) ifsock

/-- `_filemode_table`, :133-161. -/
def table : List (List (Nat × Char)) := [
  [(iflnk, 'l'), (ifsock, 's'), (ifreg, '-'), (ifblk, 'b'), (ifdir, 'd'), (ifchr, 'c'), (ififo, 'p')],
  [(0o0400, 'r')], [(0o0200, 'w')], [(0o0100 ||| 0o4000, 's'), (0o4000, 'S'), (0o0100, 'x')],
  [(0o0040, 'r')], [(0o0020, 'w')], [(0o0010 ||| 0o2000, 's'), (0o2000, 'S'), (0o0010, 'x')],
  [(0o0004, 'r')], [(0o0002, 'w')], [(0o0001 ||| 0o1000, 't'), (0o1000, 'T'), (0o0001, 'x')]]

/-- The inner loop with its `else`. -/
def column (test : Nat → EM σ Bool) (other : Char) : List (Nat × Char) → EM σ Char
  | [] => pure other
  | (bit, char) :: l => do if ← test bit then pure char else column test other l

def typeTest (mode : V) (bit : Nat) : EM σ Bool := do W.truth (← W.eq (← ifmt W mode) bit)
def permTest (mode : V) (bit : Nat) : EM σ Bool := do W.truth (← W.eq (← W.band mode bit) bit)

/-- One character. -/
def one (mode : V) (first : Bool) (t : List (Nat × Char)) : EM σ Char :=
  if first then column (typeTest W mode) '?' t else column (permTest W mode) '-' t

/-- The outer loop; `first` is `index == 0`. -/
def columns (mode : V) (first : Bool) : List (List (Nat × Char)) → EM σ (List Char)
  | [] => pure []
  | t :: l => do
    let c ← one W mode first t
    let cs ← columns mode false l
    pure (c :: cs)

/-- `filemode`, :164-183: the characters of the text. -/
def filemode (mode : V) : EM σ (List Char) := columns W mode true table

/-! ### The statements -/

def ImodeIs (mode : V) (s : σ) (r : Py V × σ) : Prop := r = W.band mode 4095 s
def IfmtIs (mode : V) (s : σ) (r : Py V × σ) : Prop := r = W.band mode 61440 s
/-- `(mode & 0o170000) == code`, and the object that `==` gives, unchanged. -/
def TestIs (code : Nat) (mode : V) (s : σ) (r : Py V × σ) : Prop := Then (W.band mode 61440 s) r fun a s => r = W.eq a code s

/-- The first of the alternatives, in order, whose test is true gives its character, and no later one is tested; none gives `d`. -/
def FirstOf (d : Char) (test : Nat → σ → (Py Bool × σ → Prop)) (l : List (Nat × Char)) (s : σ) (r : Py Char × σ) : Prop :=
  match l with
  | [] => r = (.ok d, s)
  | (bit, c) :: l => ∃ b, test bit s b ∧ Then b r fun yes s => (yes = true → r = (.ok c, s)) ∧ (yes = false → FirstOf d test l s r)

/-- The truth of `(mode & mask) == bit`. -/
def Matches (mode : V) (mask bit : Nat) (s : σ) (r : Py Bool × σ) : Prop :=
  Then (W.band mode mask s) r fun a s => Then (W.eq a bit s) r fun e s => r = W.truth e s

/-- The alternatives of the first character. -/
def types : List (Nat × Char) := [(40960, 'l'), (49152, 's'), (32768, '-'), (24576, 'b'), (16384, 'd'), (8192, 'c'), (4096, 'p')]
/-- Those of the nine others: read, write and execute of the owner, the group and the rest; the third of each three has a second bit, set-uid,
set-gid and sticky. -/
def perms : List (List (Nat × Char)) := [(64, 2048, 's', 'S'), (8, 1024, 's', 'S'), (1, 512, 't', 'T')].flatMap fun (x, sp, both, only) =>
  [[(4 * x, 'r')], [(2 * x, 'w')], [(x + sp, both), (sp, only), (x, 'x')]]

/-- One character after another. -/
def Chars (mode : V) : List (List (Nat × Char)) → σ → (Py (List Char) × σ → Prop)
  | [], s, r => r = (.ok [], s)
  | t :: l, s, r => ∃ c, FirstOf '-' (fun bit => Matches W mode bit bit) t s c ∧ Then c r fun c s =>
      ∃ cs, Chars mode l s cs ∧ Then cs r fun cs s => r = (.ok (c :: cs), s)

def FilemodeIs (mode : V) (s : σ) (r : Py (List Char) × σ) : Prop :=
  ∃ c, FirstOf '?' (Matches W mode 61440) types s c ∧ Then c r fun c s => ∃ cs, Chars W mode perms s cs ∧ Then cs r fun cs s => r = (.ok (c :: cs), s)

theorem test_iff (code : Nat) (mode : V) (s : σ) (r : Py V × σ) : TestIs W code mode s r ↔ r = (ifmt W mode >>= fun a => W.eq a code) s :=
  then_iff fun _ _ => Iff.rfl

theorem matches_iff (mode : V) (mask bit : Nat) (s : σ) (r : Py Bool × σ) :
    Matches W mode mask bit s r ↔ r = (W.band mode mask >>= fun a => W.eq a bit >>= W.truth) s :=
  then_iff fun _ _ => then_iff fun _ _ => Iff.rfl

theorem firstOf_iff {d : Char} {test : Nat → σ → (Py Bool × σ → Prop)} {f : Nat → EM σ Bool} (h : ∀ bit s r, test bit s r ↔ r = f bit s) :
    ∀ (l : List (Nat × Char)) (s : σ) (r : Py Char × σ), FirstOf d test l s r ↔ r = column f d l s
  | [], _, _ => by unfold FirstOf; exact Iff.rfl
  | (bit, c) :: l, s, r => by
    unfold FirstOf
    refine (ex_iff fun b => h bit s b).trans (then_iff fun yes s => ?_)
    cases yes with
    | true => simp [pure_run]
    | false => simpa using firstOf_iff h l s r

theorem chars_iff (mode : V) : ∀ (l : List (List (Nat × Char))) (s : σ) (r : Py (List Char) × σ), Chars W mode l s r ↔ r = columns W mode false l s
  | [], _, _ => Iff.rfl
  | t :: l, s, r => by
    refine (ex_iff fun c => firstOf_iff (f := permTest W mode) (fun bit s r => matches_iff W mode bit bit s r) t s c).trans (then_iff fun c s => ?_)
    exact (ex_iff fun cs => chars_iff mode l s cs).trans (then_iff fun cs s => Iff.rfl)

theorem filemode_iff (mode : V) (s : σ) (r : Py (List Char) × σ) : FilemodeIs W mode s r ↔ r = filemode W mode s := by
  refine (ex_iff fun c => firstOf_iff (f := typeTest W mode) (fun bit s r => matches_iff W mode 61440 bit s r) types s c).trans (then_iff fun c s => ?_)
  exact (ex_iff fun cs => chars_iff W mode perms s cs).trans (then_iff fun cs s => Iff.rfl)

end

/-! ### The objects of Python -/

/-- An int, a bool, or an object whose operations are scripted. -/
inductive Obj where
  | int (n : Int)
  | bool (b : Bool)
  | obj (k : Nat)
  deriving DecidableEq

structure Tape where
  tape : List (Option Obj)
  /-- Newest first. -/
  log : List String

/-- `n & mask` for a mask below `2 ** 16`: the bits of a negative int are those of its remainder. -/
def land (n : Int) (mask : Nat) : Nat := (n % 65536).toNat &&& mask

def Obj.name : Obj → String | .int n => toString n | .bool b => if b then "True" else "False" | .obj k => s!"S{k}"
def Tape.take (what : String) (s : Tape) : Py Obj × Tape :=
  let s := { s with log := what :: s.log }
  match s.tape with
  | [] => (.ok (.int 0), s)
  | a :: l => ((match a with | some o => .ok o | none => .error (.valueError "S")), { s with tape := l })
def Obj.num : Obj → Option Int | .int n => some n | .bool b => some b.toNat | .obj _ => none

def objW : World Tape Obj where
  band o m := match o.num with | some n => pure (.int (land n m)) | none => fun s => s.take s!"{o.name}&{m}"
  eq o m := match o.num with | some n => pure (.bool (n = m)) | none => fun s => s.take s!"{o.name}=={m}"
  truth o := match o.num with
    | some n => pure (n ≠ 0)
    | none => fun s => match s.take s!"bool {o.name}" with | (.ok r, s) => (.ok (r.num.getD 1 ≠ 0), s) | (.error e, s) => (.error e, s)

/-! ### Modules/_stat.c -/

/-- `_PyLong_AsMode_t`, :292-320, of an int, for a `mode_t` of `w` bits. -/
def asMode (w : Nat) (n : Int) : Py Nat :=
  if n < 0 then .error (.overflowError "can't convert negative value to unsigned int")
  else if n ≥ 2 ^ 64 then .error (.overflowError "Python int too large to convert to C unsigned long")
  else if n.toNat % 2 ^ w ≠ n.toNat then .error (.overflowError "mode out of range")
  else .ok n.toNat

def cIfmt (w : Nat) (n : Int) : Py Nat := do let m ← asMode w n; pure (m &&& 61440)
def cImode (w : Nat) (n : Int) : Py Nat := do let m ← asMode w n; pure (m &&& 4095)
def cIs (code w : Nat) (n : Int) : Py Bool := do let m ← asMode w n; pure (m &&& 61440 = code)

/-- `filetype`, :403-421, where the platform has no doors, event ports and whiteouts. -/
def filetype (m : Nat) : Char :=
  let is code := m &&& 61440 = code
  if is ifreg then '-' else if is ifdir then 'd' else if is iflnk then 'l' else if is ifblk then 'b' else if is ifchr then 'c'
  else if is ififo then 'p' else if is ifsock then 's' else '?'

/-- `fileperm`, :423-447. -/
def fileperm (m : Nat) : List Char :=
  let on bit := m &&& bit ≠ 0
  [if on 0o0400 then 'r' else '-', if on 0o0200 then 'w' else '-',
   if on 0o4000 then (if on 0o0100 then 's' else 'S') else (if on 0o0100 then 'x' else '-'),
   if on 0o0040 then 'r' else '-', if on 0o0020 then 'w' else '-',
   if on 0o2000 then (if on 0o0010 then 's' else 'S') else (if on 0o0010 then 'x' else '-'),
   if on 0o0004 then 'r' else '-', if on 0o0002 then 'w' else '-',
   if on 0o1000 then (if on 0o0001 then 't' else 'T') else (if on 0o0001 then 'x' else '-')]

/-- `stat_filemode`, :452-465. -/
def cFilemode (w : Nat) (n : Int) : Py (List Char) := do let m ← asMode w n; pure (filetype m :: fileperm m)

end PyLean.CoreLibs.StatLib
