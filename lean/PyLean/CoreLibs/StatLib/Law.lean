import PyLean.CoreLibs.StatLib.Model

/-! The rows of Lib/stat.py with their wrong functions, and what the functions mean on ints. -/

namespace PyLean.CoreLibs.StatLib

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

abbrev Fn := {σ V : Type} → World σ V → V → EM σ V
abbrev TextFn := {σ V : Type} → World σ V → V → EM σ (List Char)
abbrev Spec := {σ V : Type} → World σ V → V → σ → (Py V × σ → Prop)
def Is (P : Spec) (f : Fn) : Prop := ∀ (σ V : Type) (W : World σ V) (mode : V) (s : σ) r, P W mode s r ↔ r = f W mode s
def IsText (f : TextFn) : Prop := ∀ (σ V : Type) (W : World σ V) (mode : V) (s : σ) r, FilemodeIs W mode s r ↔ r = f W mode s

namespace Wrong
/-- No set-uid, set-gid and sticky bit. -/
def imode777 : Fn := fun W m => W.band m 0o777
def imodeId : Fn := fun _ m => pure m
/-- The mask of the type bits less one. -/
def ifmt7 : Fn := fun W m => W.band m 0o70000
/-- `mode & code == code`: a socket is a directory then. -/
def bits (code : Nat) : Fn := fun W m => do W.eq (← W.band m code) code
/-- `mode == code`. -/
def whole (code : Nat) : Fn := fun W m => W.eq m code
/-- Another type. -/
def other (code : Nat) : Fn := fun W m => do W.eq (← ifmt W m) code
/-- A test that gives the masked mode. -/
def masked : Fn := fun W m => ifmt W m

/-- The types by `mode & bit == bit`, like the permissions. -/
def typeBits : TextFn := fun W m => columns W m false table
/-- No `S` and `T`. -/
def noCapitals : TextFn := fun W m => columns W m true (table.map fun t => t.filter fun p => p.2 ≠ 'S' ∧ p.2 ≠ 'T')
/-- `x` tested first. -/
def xFirst : TextFn := fun W m => columns W m true (match table with | t :: l => t :: l.map List.reverse | [] => [])
/-- An unknown type is `-`. -/
def unknownDash : TextFn := fun W m => do let s ← filemode W m; pure (s.take 10 |>.map fun c => if c = '?' then '-' else c)

def on (f : Fn) (m : Int) : Option Obj := match (f objW (.int m) ⟨[], []⟩).1 with | .ok o => some o | _ => none
def text (f : TextFn) (m : Int) : Option (List Char) := match (f objW (.int m) ⟨[], []⟩).1 with | .ok o => some o | _ => none
end Wrong

open Wrong
theorem no {P : Spec} {f g : Fn} (h : Is P f) (m : Int) (ne : on g m ≠ on f m) : ¬ Is P g := fun hg => ne (by
  have := (h _ _ objW (.int m) ⟨[], []⟩ _).1 ((hg _ _ objW (.int m) ⟨[], []⟩ _).2 rfl)
  exact congrArg (fun r : Py Obj × Tape => match r.1 with | .ok o => some o | _ => none) this)
theorem noText {g : TextFn} (m : Int) (ne : text g m ≠ text filemode m) : ¬ IsText g := fun hg => ne (by
  have := (filemode_iff objW (.int m) ⟨[], []⟩ _).1 ((hg _ _ objW (.int m) ⟨[], []⟩ _).2 rfl)
  exact congrArg (fun r : Py (List Char) × Tape => match r.1 with | .ok o => some o | _ => none) this)

def ImodeRow : Prop := Is ImodeIs imode ∧ ¬ Is ImodeIs imode777 ∧ ¬ Is ImodeIs imodeId ∧ ¬ Is ImodeIs ifmt
theorem imodeRow_proven : ImodeRow :=
  have h : Is ImodeIs imode := fun _ _ _ _ _ _ => Iff.rfl
  ⟨h, no h 0o4755 (by decide +kernel), no h 0o100644 (by decide +kernel), no h 0o100644 (by decide +kernel)⟩
def IfmtRow : Prop := Is IfmtIs ifmt ∧ ¬ Is IfmtIs ifmt7 ∧ ¬ Is IfmtIs imodeId ∧ ¬ Is IfmtIs imode
theorem ifmtRow_proven : IfmtRow :=
  have h : Is IfmtIs ifmt := fun _ _ _ _ _ _ => Iff.rfl
  ⟨h, no h 0o100644 (by decide +kernel), no h 0o100644 (by decide +kernel), no h 0o100644 (by decide +kernel)⟩

/-- The row of a type test `f` with the code `code`; `next` is another code. -/
def TestRow (f : Fn) (code next : Nat) : Prop := Is (fun W => TestIs W code) f ∧ ¬ Is (fun W => TestIs W code) (bits code) ∧
  ¬ Is (fun W => TestIs W code) (whole code) ∧ ¬ Is (fun W => TestIs W code) (other next) ∧ ¬ Is (fun W => TestIs W code) masked
theorem isdirRow_proven : TestRow isdir 16384 24576 :=
  have h : Is (fun W => TestIs W 16384) isdir := fun _ _ W m s r => test_iff W _ m s r
  ⟨h, no h 0o140000 (by decide +kernel), no h 0o040755 (by decide +kernel), no h 0o040755 (by decide +kernel), no h 0o040755 (by decide +kernel)⟩
theorem ischrRow_proven : TestRow ischr 8192 24576 :=
  have h : Is (fun W => TestIs W 8192) ischr := fun _ _ W m s r => test_iff W _ m s r
  ⟨h, no h 0o060000 (by decide +kernel), no h 0o020644 (by decide +kernel), no h 0o020644 (by decide +kernel), no h 0o020644 (by decide +kernel)⟩
theorem isblkRow_proven : TestRow isblk 24576 8192 :=
  have h : Is (fun W => TestIs W 24576) isblk := fun _ _ W m s r => test_iff W _ m s r
  ⟨h, no h 0o160000 (by decide +kernel), no h 0o060644 (by decide +kernel), no h 0o060644 (by decide +kernel), no h 0o060644 (by decide +kernel)⟩
theorem isregRow_proven : TestRow isreg 32768 40960 :=
  have h : Is (fun W => TestIs W 32768) isreg := fun _ _ W m s r => test_iff W _ m s r
  ⟨h, no h 0o120000 (by decide +kernel), no h 0o100644 (by decide +kernel), no h 0o100644 (by decide +kernel), no h 0o100644 (by decide +kernel)⟩
theorem isfifoRow_proven : TestRow isfifo 4096 8192 :=
  have h : Is (fun W => TestIs W 4096) isfifo := fun _ _ W m s r => test_iff W _ m s r
  ⟨h, no h 0o030000 (by decide +kernel), no h 0o010644 (by decide +kernel), no h 0o010644 (by decide +kernel), no h 0o010644 (by decide +kernel)⟩
theorem islnkRow_proven : TestRow islnk 40960 32768 :=
  have h : Is (fun W => TestIs W 40960) islnk := fun _ _ W m s r => test_iff W _ m s r
  ⟨h, no h 0o160000 (by decide +kernel), no h 0o120777 (by decide +kernel), no h 0o120777 (by decide +kernel), no h 0o120777 (by decide +kernel)⟩
theorem issockRow_proven : TestRow issock 49152 32768 :=
  have h : Is (fun W => TestIs W 49152) issock := fun _ _ W m s r => test_iff W _ m s r
  ⟨h, no h 0o160000 (by decide +kernel), no h 0o140755 (by decide +kernel), no h 0o140755 (by decide +kernel), no h 0o140755 (by decide +kernel)⟩

/-- `S_ISDIR`, `S_ISCHR`, `S_ISBLK`, `S_ISREG`, `S_ISFIFO`, `S_ISLNK`, `S_ISSOCK`, each with its code. -/
def TestRows : Prop := TestRow isdir 0o040000 0o060000 ∧ TestRow ischr 0o020000 0o060000 ∧ TestRow isblk 0o060000 0o020000 ∧
  TestRow isreg 0o100000 0o120000 ∧ TestRow isfifo 0o010000 0o020000 ∧ TestRow islnk 0o120000 0o100000 ∧ TestRow issock 0o140000 0o100000
theorem testRows_proven : TestRows :=
  ⟨isdirRow_proven, ischrRow_proven, isblkRow_proven, isregRow_proven, isfifoRow_proven, islnkRow_proven, issockRow_proven⟩

def FilemodeRow : Prop := IsText filemode ∧ ¬ IsText typeBits ∧ ¬ IsText noCapitals ∧ ¬ IsText xFirst ∧ ¬ IsText unknownDash
theorem filemodeRow_proven : FilemodeRow :=
  ⟨fun _ _ W m s r => filemode_iff W m s r, noText 0o150000 (by decide +kernel), noText 0o104644 (by decide +kernel),
    noText 0o104755 (by decide +kernel), noText 0 (by decide +kernel)⟩

/-! ### Ints -/

theorem and_low (n m : Nat) (k : Nat) (hm : m < 2 ^ k) : n &&& m = n % 2 ^ k &&& m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases h : i < k
  · simp [h]
  · have : m.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

theorem and_type {k : Nat} (h : k < 65536) : k &&& 61440 = k / 4096 * 4096 := by
  have e : (61440 : Nat) = (k / 4096 * 4096 + 0) * 0 + 15 * 2 ^ 12 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show k / 4096 * 4096 = k / 2 ^ 12 * 2 ^ 12 from rfl, show (61440 : Nat) = 15 * 2 ^ 12 from rfl, Nat.testBit_and, Nat.testBit_mul_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : 12 ≤ i
  · rw [show i - 12 + 12 = i by omega]
    by_cases h2 : i < 16
    · have : Nat.testBit 15 (i - 12) = true := by
        have : ∀ j : Fin 4, Nat.testBit 15 j = true := by decide
        exact this ⟨i - 12, by omega⟩
      simp [h1, this]
    · have : k.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide) (show 16 ≤ i by omega)))
      simp [this]
  · simp [h1]

/-- The file type of an int, 0 to 15, and its permission bits, 0 to 4095. -/
def typ (n : Int) : Nat := (n % 65536).toNat / 4096
def prm (n : Int) : Nat := (n % 65536).toNat % 4096
theorem typ_lt (n : Int) : typ n < 16 := by unfold typ; omega
theorem prm_lt (n : Int) : prm n < 4096 := by unfold prm; omega
theorem land_type (n : Int) : land n 61440 = typ n * 4096 := and_type (by omega)
theorem land_perm (n : Int) {m : Nat} (h : m < 4096) : land n m = prm n &&& m := and_low _ m 12 h

def pureFirst (t : Nat → Bool) (d : Char) : List (Nat × Char) → Char
  | [] => d
  | (b, c) :: l => if t b then c else pureFirst t d l
theorem column_pure {σ : Type} {f : Nat → EM σ Bool} {t : Nat → Bool} {d : Char} (s : σ) :
    ∀ l : List (Nat × Char), (∀ p ∈ l, f p.1 s = (.ok (t p.1), s)) → column f d l s = (.ok (pureFirst t d l), s)
  | [], _ => rfl
  | (b, c) :: l, h => by
    rw [column, bind_run, h (b, c) (by simp)]
    dsimp only
    cases ht : t b with
    | true => simp [pureFirst, ht, pure_run]
    | false => simpa [pureFirst, ht] using column_pure s l fun p hp => h p (by simp [hp])

def typeChar (t : Nat) : Char := pureFirst (fun b => t * 4096 = b) '?' types
def permChars (p : Nat) : List Char := perms.map (pureFirst (fun b => p &&& b = b) '-')

theorem typeTest_int (n : Int) (b : Nat) (s : Tape) : typeTest objW (.int n) b s = (.ok (decide (typ n * 4096 = b)), s) := by
  have : typeTest objW (.int n) b s = (.ok (decide ((Obj.bool (decide ((land n 61440 : Int) = b))).num.getD 0 ≠ 0)), s) := rfl
  rw [this, land_type]
  by_cases h : typ n * 4096 = b
  · subst h; simp [Obj.num]
  · have : ¬ ((typ n * 4096 : Nat) : Int) = b := by omega
    rw [decide_eq_false this, decide_eq_false h]; rfl
theorem permTest_int (n : Int) {b : Nat} (hb : b < 4096) (s : Tape) : permTest objW (.int n) b s = (.ok (decide (prm n &&& b = b)), s) := by
  have : permTest objW (.int n) b s = (.ok (decide ((Obj.bool (decide ((land n b : Int) = b))).num.getD 0 ≠ 0)), s) := rfl
  rw [this, land_perm n hb]
  by_cases h : prm n &&& b = b
  · rw [h]; simp [Obj.num]
  · have : ¬ ((prm n &&& b : Nat) : Int) = b := by omega
    simp [Obj.num, h, this]

theorem columns_int (n : Int) (s : Tape) : ∀ l : List (List (Nat × Char)), (∀ t ∈ l, ∀ p ∈ t, p.1 < 4096) →
    columns objW (.int n) false l s = (.ok (l.map (pureFirst (fun b => prm n &&& b = b) '-')), s)
  | [], _ => rfl
  | t :: l, h => by
    rw [columns, bind_run, show one objW (.int n) false t s = _ from column_pure (t := fun b => decide (prm n &&& b = b)) s t fun p hp => permTest_int n (h t (by simp) p hp) s]
    dsimp only
    rw [bind_run, columns_int n s l fun t ht => h t (by simp [ht])]
    rfl

theorem filemode_int (n : Int) (s : Tape) : filemode objW (.int n) s = (.ok (typeChar (typ n) :: permChars (prm n)), s) := by
  rw [show filemode objW (.int n) = columns objW (.int n) true (types :: perms) from rfl, columns, bind_run,
    show one objW (.int n) true types s = _ from column_pure (t := fun b => decide (typ n * 4096 = b)) s types fun p _ => typeTest_int n p.1 s]
  dsimp only
  rw [bind_run, columns_int n s perms (by decide +kernel)]
  rfl

/-- The number that the nine characters stand for: `r`, `w`, `x` are 4, 2 and 1 in each three, `s` and `t` are `x` with the second bit, `S` and
`T` that bit alone. -/
def readPerms : List Char → Nat
  | [a, b, c, d, e, f, g, h, i] =>
    let x (c : Char) := if c = 'x' ∨ c = 's' ∨ c = 't' then 1 else 0
    let sp (c : Char) := if c = 's' ∨ c = 'S' ∨ c = 't' ∨ c = 'T' then 1 else 0
    let rw (r w : Char) := (if r = 'r' then 4 else 0) + if w = 'w' then 2 else 0
    ((sp c * 4 + sp f * 2 + sp i) * 512) + (rw a b + x c) * 64 + (rw d e + x f) * 8 + (rw g h + x i)
  | _ => 0

def is (f : World Tape Obj → Obj → EM Tape Obj) (n : Int) : Prop := ∀ s, f objW (.int n) s = (.ok (.bool true), s)

/-- For every int, negative and huge ones too, with the state left alone: `S_IMODE` is the mode modulo 4096 and `S_IFMT` its next four bits, so
the two add up to a mode below `2 ** 16`; each type test gives a bool, and at most one gives True; `filemode` gives ten characters, of which the
first is the letter of the one test that is True, or `?` if none is, and the others are a way to write `S_IMODE`: it can be read back. -/
def IntLaw : Prop := ∀ (n : Int) (s : Tape),
  imode objW (.int n) s = (.ok (.int (n % 4096)), s) ∧ ifmt objW (.int n) s = (.ok (.int (n % 65536 - n % 4096)), s) ∧
  (∀ p ∈ [(isdir, 4), (ischr, 2), (isblk, 6), (isreg, 8), (isfifo, 1), (islnk, 10), (issock, 12)],
    (p : ((World Tape Obj → Obj → EM Tape Obj) × Int)).1 objW (.int n) s = (.ok (.bool (n / 4096 % 16 = p.2)), s)) ∧
  ∃ (c : Char) (l : List Char), filemode objW (.int n) s = (.ok (c :: l), s) ∧ l.length = 9 ∧ (readPerms l : Int) = n % 4096 ∧
    (c = 'd' ↔ is isdir n) ∧ (c = 'c' ↔ is ischr n) ∧ (c = 'b' ↔ is isblk n) ∧ (c = '-' ↔ is isreg n) ∧ (c = 'p' ↔ is isfifo n) ∧
    (c = 'l' ↔ is islnk n) ∧ (c = 's' ↔ is issock n) ∧
    (c = '?' ↔ ¬ (is isdir n ∨ is ischr n ∨ is isblk n ∨ is isreg n ∨ is isfifo n ∨ is islnk n ∨ is issock n))

theorem perms_back : ∀ p, p < 4096 → readPerms (permChars p) = p := by
  have h : ((List.range 64).all fun a => (List.range 64).all fun b => readPerms (permChars (a * 64 + b)) == a * 64 + b) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 (List.all_eq_true.1 h (p / 64) (List.mem_range.2 (by omega))) (p % 64) (List.mem_range.2 (by omega))
  rw [show p / 64 * 64 + p % 64 = p by omega] at this
  simpa using this

theorem test_int (n : Int) (t : Nat) (f : World Tape Obj → Obj → EM Tape Obj) (hf : f objW (.int n) = (ifmt objW (.int n) >>= fun a => objW.eq a (t * 4096)))
    (s : Tape) : f objW (.int n) s = (.ok (.bool (typ n = t)), s) := by
  rw [hf]
  have : (ifmt objW (.int n) >>= fun a => objW.eq a (t * 4096)) s = (.ok (.bool (decide ((land n 61440 : Int) = (t * 4096 : Nat)))), s) := rfl
  rw [this, land_type]
  have : ((typ n * 4096 : Nat) : Int) = (t * 4096 : Nat) ↔ typ n = t := by omega
  simp only [this]

theorem intLaw_proven : IntLaw := by
  intro n s
  have tn : (typ n : Int) = n / 4096 % 16 := by unfold typ; omega
  have q (t : Nat) (f : World Tape Obj → Obj → EM Tape Obj) (hf : f objW (.int n) = (ifmt objW (.int n) >>= fun a => objW.eq a (t * 4096))) (s : Tape) :
      f objW (.int n) s = (.ok (.bool (n / 4096 % 16 = (t : Int))), s) := by
    rw [test_int n t f hf s]
    have : typ n = t ↔ n / 4096 % 16 = (t : Int) := by omega
    simp only [this]
  have w (t : Nat) (f : World Tape Obj → Obj → EM Tape Obj) (hf : f objW (.int n) = (ifmt objW (.int n) >>= fun a => objW.eq a (t * 4096))) : is f n ↔ typ n = t := by
    unfold is
    constructor
    · intro h
      have := h s
      rw [test_int n t f hf s] at this
      simpa using this
    · intro h s
      rw [test_int n t f hf s]
      simp [h]
  refine ⟨?_, ?_, ?_, typeChar (typ n), permChars (prm n), filemode_int n s, rfl, ?_, ?_⟩
  · have : imode objW (.int n) s = (.ok (.int (land n 4095)), s) := rfl
    rw [this, land_perm n (by decide), show prm n &&& 4095 = prm n % 2 ^ 12 from Nat.and_two_pow_sub_one_eq_mod _ 12]
    have : ((prm n % 2 ^ 12 : Nat) : Int) = n % 4096 := by unfold prm; omega
    rw [this]
  · have : ifmt objW (.int n) s = (.ok (.int (land n 61440)), s) := rfl
    rw [this, land_type]
    have : ((typ n * 4096 : Nat) : Int) = n % 65536 - n % 4096 := by unfold typ; omega
    rw [this]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨q 4 _ rfl s, q 2 _ rfl s, q 6 _ rfl s, q 8 _ rfl s, q 1 _ rfl s, q 10 _ rfl s, q 12 _ rfl s⟩
  · rw [perms_back _ (prm_lt n)]; unfold prm; omega
  · rw [w 4 isdir rfl, w 2 ischr rfl, w 6 isblk rfl, w 8 isreg rfl, w 1 isfifo rfl, w 10 islnk rfl, w 12 issock rfl]
    have h := typ_lt n
    generalize typ n = t at h
    have : ∀ t : Fin 16, (typeChar t = 'd' ↔ t.val = 4) ∧ (typeChar t = 'c' ↔ t.val = 2) ∧ (typeChar t = 'b' ↔ t.val = 6) ∧
      (typeChar t = '-' ↔ t.val = 8) ∧ (typeChar t = 'p' ↔ t.val = 1) ∧ (typeChar t = 'l' ↔ t.val = 10) ∧ (typeChar t = 's' ↔ t.val = 12) ∧
      (typeChar t = '?' ↔ ¬ (t.val = 4 ∨ t.val = 2 ∨ t.val = 6 ∨ t.val = 8 ∨ t.val = 1 ∨ t.val = 10 ∨ t.val = 12)) := by decide +kernel
    exact this ⟨t, h⟩

/-! ### The C twin -/

/-- Lib/stat.py against Modules/_stat.c on ints, for a `mode_t` of 16 to 64 bits, on a platform without doors, event ports and whiteouts: for
`0 <= n < 2 ** w` each C function gives what the Python one gives; every other int is OverflowError in C, where Python gives a result. -/
def Twins : Prop := ∀ (w : Nat), 16 ≤ w → w ≤ 64 → ∀ (n : Int) (s : Tape),
  (0 ≤ n → n < 2 ^ w →
    imode objW (.int n) s = (((cImode w n).map fun m => .int m), s) ∧ ifmt objW (.int n) s = (((cIfmt w n).map fun m => .int m), s) ∧
    isdir objW (.int n) s = (((cIs 0o040000 w n).map .bool), s) ∧ ischr objW (.int n) s = (((cIs 0o020000 w n).map .bool), s) ∧
    isblk objW (.int n) s = (((cIs 0o060000 w n).map .bool), s) ∧ isreg objW (.int n) s = (((cIs 0o100000 w n).map .bool), s) ∧
    isfifo objW (.int n) s = (((cIs 0o010000 w n).map .bool), s) ∧ islnk objW (.int n) s = (((cIs 0o120000 w n).map .bool), s) ∧
    issock objW (.int n) s = (((cIs 0o140000 w n).map .bool), s) ∧ filemode objW (.int n) s = (cFilemode w n, s)) ∧
  (n < 0 ∨ 2 ^ w ≤ n → ∃ msg, cImode w n = .error (.overflowError msg) ∧ cIfmt w n = .error (.overflowError msg) ∧
    (∀ code, cIs code w n = .error (.overflowError msg)) ∧ cFilemode w n = .error (.overflowError msg) ∧
    ∃ l, filemode objW (.int n) s = (.ok l, s))

theorem fileperm_eq (m : Nat) : fileperm m = permChars (m % 4096) := by
  have e : fileperm m = fileperm (m % 4096) := by
    unfold fileperm
    simp only [and_low m _ 12 (show 256 < 2 ^ 12 by decide), and_low m _ 12 (show 128 < 2 ^ 12 by decide), and_low m _ 12 (show 64 < 2 ^ 12 by decide),
      and_low m _ 12 (show 32 < 2 ^ 12 by decide), and_low m _ 12 (show 16 < 2 ^ 12 by decide), and_low m _ 12 (show 8 < 2 ^ 12 by decide),
      and_low m _ 12 (show 4 < 2 ^ 12 by decide), and_low m _ 12 (show 2 < 2 ^ 12 by decide), and_low m _ 12 (show 1 < 2 ^ 12 by decide),
      and_low m _ 12 (show 2048 < 2 ^ 12 by decide), and_low m _ 12 (show 1024 < 2 ^ 12 by decide), and_low m _ 12 (show 512 < 2 ^ 12 by decide),
      Nat.mod_mod, show 2 ^ 12 = 4096 from rfl]
  rw [e]
  have hp : m % 4096 < 4096 := by omega
  generalize m % 4096 = p at hp
  have h : ((List.range 64).all fun a => (List.range 64).all fun b => fileperm (a * 64 + b) == permChars (a * 64 + b)) = true := by decide +kernel
  have := List.all_eq_true.1 (List.all_eq_true.1 h (p / 64) (List.mem_range.2 (by omega))) (p % 64) (List.mem_range.2 (by omega))
  rw [show p / 64 * 64 + p % 64 = p by omega] at this
  simpa using this

theorem twins_proven : Twins := by
  intro w h16 h64 n s
  have p1 : (2 : Nat) ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h16
  have p2 : (2 : Nat) ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h64
  have cast : ((2 : Int) ^ w) = ((2 ^ w : Nat) : Int) := by push_cast; rfl
  refine ⟨fun h0 h1 => ?_, fun h => ?_⟩
  · rw [cast] at h1
    have e : asMode w n = .ok n.toNat := by
      have : n.toNat % 2 ^ w = n.toNat := Nat.mod_eq_of_lt (by omega)
      unfold asMode
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by simp [this])]
    have t : n.toNat &&& 61440 = typ n * 4096 := by
      rw [and_low _ 61440 16 (by decide), and_type (by omega)]; unfold typ; omega
    have T (c : Nat) (f : World Tape Obj → Obj → EM Tape Obj) (hf : f objW (.int n) = (ifmt objW (.int n) >>= fun a => objW.eq a (c * 4096))) :
        f objW (.int n) s = (((cIs (c * 4096) w n).map .bool), s) := by
      rw [test_int n c f hf s, cIs, e]
      have : (typ n = c) ↔ (typ n * 4096 = c * 4096) := by omega
      change _ = ((Except.ok (Obj.bool (decide (n.toNat &&& 61440 = c * 4096)))), s)
      simp only [t, this]
    refine ⟨?_, ?_, T 4 _ rfl, T 2 _ rfl, T 6 _ rfl, T 8 _ rfl, T 1 _ rfl, T 10 _ rfl, T 12 _ rfl, ?_⟩
    · rw [cImode, e]
      change (Except.ok (Obj.int (land n 4095)), s) = (Except.ok (Obj.int (n.toNat &&& 4095 : Nat)), s)
      rw [land, and_low n.toNat 4095 16 (by decide), show (n % 65536).toNat = n.toNat % 2 ^ 16 by omega]
    · rw [cIfmt, e]
      change (Except.ok (Obj.int (land n 61440)), s) = (Except.ok (Obj.int (n.toNat &&& 61440 : Nat)), s)
      rw [t, land_type]
    · rw [cFilemode, e, filemode_int]
      change _ = (Except.ok (filetype n.toNat :: fileperm n.toNat), s)
      rw [fileperm_eq, show n.toNat % 4096 = prm n by unfold prm; omega]
      have : filetype n.toNat = typeChar (typ n) := by
        have ht := typ_lt n
        unfold filetype
        simp only [t]
        generalize typ n = t at ht
        have : ∀ t : Fin 16, (if t.val * 4096 = ifreg then '-' else if t.val * 4096 = ifdir then 'd' else if t.val * 4096 = iflnk then 'l'
          else if t.val * 4096 = ifblk then 'b' else if t.val * 4096 = ifchr then 'c' else if t.val * 4096 = ififo then 'p'
          else if t.val * 4096 = ifsock then 's' else '?') = typeChar t := by decide +kernel
        exact this ⟨t, ht⟩
      rw [this]
  · rw [cast] at h
    have : ∃ msg, asMode w n = .error (.overflowError msg) := by
      unfold asMode
      by_cases h0 : n < 0
      · exact ⟨_, ite_eq_left h0⟩
      rw [ite_eq_right h0]
      by_cases h1 : n ≥ 2 ^ 64
      · exact ⟨_, ite_eq_left h1⟩
      rw [ite_eq_right h1, ite_eq_left (by have := Nat.mod_lt n.toNat (show 0 < 2 ^ w by omega); omega)]
      exact ⟨_, rfl⟩
    obtain ⟨msg, e⟩ := this
    exact ⟨msg, by rw [cImode, e]; rfl, by rw [cIfmt, e]; rfl, fun code => by rw [cIs, e]; rfl, by rw [cFilemode, e]; rfl, _, filemode_int n s⟩

end PyLean.CoreLibs.StatLib
