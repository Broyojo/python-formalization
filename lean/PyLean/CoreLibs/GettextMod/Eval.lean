import PyLean.CoreLibs.GettextMod.Complete
import PyLean.CoreLibs.GettextMod.Lex

/-!
What the function that `c2py` makes does: the value of the expression by the rules of Python, on any objects; on ints; and in C.
-/

namespace PyLean.CoreLibs.GettextMod

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise bind_run pure_run)

/-- The operations of Python objects `V` that the text of an expression uses; an operator may run any code. The truth of an object is a function of
it: CPython does not ask an object again for a truth that it knows by then, as in `a and b and c`, so how often `__bool__` runs is not said here. -/
structure Num (σ V : Type) where
  int : Nat → V
  bool : Bool → V
  truth : V → Bool
  /-- `a <op> b`, for an operator other than `or` and `and`. -/
  binop : Op → V → V → EM σ V

/-- The value of an expression in Python, from left to right: `or` and `and` give one of their operands, and do not evaluate the second if the
first decides; `a if c else b` evaluates `c` first and then one of the others. -/
def Ex.py {σ V : Type} (N : Num σ V) (n : V) : Ex → EM σ V
  | .n => pure n
  | .num k => pure (N.int k)
  | .paren a => a.py N n
  | .not a => do let a ← a.py N n; pure (N.bool !N.truth a)
  | .bin .or a b => do let a ← a.py N n; if N.truth a then pure a else b.py N n
  | .bin .and a b => do let a ← a.py N n; if N.truth a then b.py N n else pure a
  | .bin o a b => do let a ← a.py N n; let b ← b.py N n; N.binop o a b
  | .cond c a b => do let c ← c.py N n; if N.truth c then a.py N n else b.py N n

def zeroDiv : PyExc := .zeroDivisionError "division by zero"
def ofBool (b : Bool) : Int := if b then 1 else 0
/-- An operator on ints; `True` is 1. -/
def intOp (o : Op) (a b : Int) : Py Int := match o with
  | .eq => .ok (ofBool (a = b)) | .ne => .ok (ofBool (a ≠ b)) | .lt => .ok (ofBool (a < b)) | .gt => .ok (ofBool (a > b)) | .le => .ok (ofBool (a ≤ b))
  | .ge => .ok (ofBool (a ≥ b)) | .add => .ok (a + b) | .sub => .ok (a - b) | .mul => .ok (a * b)
  | .div => if b = 0 then .error zeroDiv else .ok (a.fdiv b)
  | .mod => if b = 0 then .error zeroDiv else .ok (a.fmod b)
  | .or => .ok (if a = 0 then b else a) | .and => .ok (if a = 0 then a else b)
/-- The ints. -/
def ints : Num Unit Int where
  int k := k
  bool := ofBool
  truth a := a ≠ 0
  binop o a b := fun s => (intOp o a b, s)

/-- The value for an int. -/
def Ex.val (n : Int) (e : Ex) : Py Int := (e.py ints n ()).1

/-! ### C -/

/-- An operator other than `||` and `&&` on `unsigned long int`, of 64 bits. -/
def cOp (o : Op) (a b : Nat) : Option Nat := match o with
  | .add => some ((a + b) % 2 ^ 64)
  | .sub => some ((a + 2 ^ 64 - b) % 2 ^ 64)
  | .mul => some (a * b % 2 ^ 64)
  | .div => if b = 0 then none else some (a / b)
  | .mod => if b = 0 then none else some (a % b)
  | .eq => some (if a = b then 1 else 0)
  | .ne => some (if a ≠ b then 1 else 0)
  | .lt => some (if a < b then 1 else 0)
  | .gt => some (if a > b then 1 else 0)
  | .le => some (if a ≤ b then 1 else 0)
  | .ge => some (if a ≥ b then 1 else 0)
  | .or | .and => none
/-- The value in C for `unsigned long int n`, of 64 bits: `!`, comparisons, `||` and `&&` give 0 or 1. A division by zero has no value. -/
def Ex.c (n : Nat) : Ex → Option Nat
  | .n => some n
  | .num k => some (k % 2 ^ 64)
  | .paren a => a.c n
  | .not a => do let a ← a.c n; some (if a = 0 then 1 else 0)
  | .cond c a b => do let c ← c.c n; if c ≠ 0 then a.c n else b.c n
  | .bin .or a b => do let a ← a.c n; if a ≠ 0 then some 1 else do let b ← b.c n; some (if b ≠ 0 then 1 else 0)
  | .bin .and a b => do let a ← a.c n; if a = 0 then some 0 else do let b ← b.c n; some (if b ≠ 0 then 1 else 0)
  | .bin o a b => do let a ← a.c n; let b ← b.c n; cOp o a b

/-- No step of the evaluation for `n` leaves the numbers from 0 to 2^64 - 1. -/
def Ex.fits (n : Nat) : Ex → Prop
  | .n => n < 2 ^ 64
  | .num k => k < 2 ^ 64
  | .paren a => a.fits n
  | .not a => a.fits n
  | .cond c a b => c.fits n ∧ (∀ x, c.c n = some x → (x ≠ 0 → a.fits n) ∧ (x = 0 → b.fits n))
  | .bin .or a b => a.fits n ∧ (a.c n = some 0 → b.fits n)
  | .bin .and a b => a.fits n ∧ (∀ x, a.c n = some x → x ≠ 0 → b.fits n)
  | .bin o a b => a.fits n ∧ (∀ x, a.c n = some x → b.fits n ∧ ∀ y, b.c n = some y →
      (o = .add → x + y < 2 ^ 64) ∧ (o = .sub → y ≤ x) ∧ (o = .mul → x * y < 2 ^ 64))

/-- An expression that is 0 or 1 in both languages. -/
def Ex.isTruth : Ex → Bool
  | .not _ => true
  | .num k => k ≤ 1
  | .paren a => a.isTruth
  | .bin .or a b | .bin .and a b => a.isTruth && b.isTruth
  | .bin o _ _ => o.level = 3 || o.level = 4
  | .cond _ a b => a.isTruth && b.isTruth
  | .n => false

/-- Where a number is wanted, `||` and `&&` are only between truth values. `test` says that only the truth of the value is asked for, as in
`c` of `c ? a : b`, after `!`, and between `||` and `&&` there. -/
def Ex.clean (test : Bool) : Ex → Bool
  | .n | .num _ => true
  | .paren a => a.clean test
  | .not a => a.clean true
  | .bin .or a b | .bin .and a b => a.clean test && b.clean test && (test || a.isTruth && b.isTruth)
  | .bin _ a b => a.clean false && b.clean false
  | .cond c a b => c.clean true && a.clean test && b.clean test

/-- For every expression in which `||` and `&&` give a number only between truth values, and every `n` for which no step leaves the unsigned
64-bit numbers, the function that `c2py` makes gives the value that C gives, or raises ZeroDivisionError where C divides by zero. -/
def CValueLaw : Prop := ∀ (e : Ex) (n : Nat), e.clean false = true → e.fits n →
  e.val n = match e.c n with | some v => .ok (v : Int) | none => .error zeroDiv

theorem val_bin {o : Op} (h1 : o ≠ .or) (h2 : o ≠ .and) (a b : Ex) (n : Int) : (Ex.bin o a b).val n = match a.val n with
    | .error e => .error e
    | .ok x => match b.val n with | .error e => .error e | .ok y => intOp o x y := by
  unfold Ex.val
  have e : (Ex.bin o a b).py ints n = (do let a ← a.py ints n; let b ← b.py ints n; ints.binop o a b) := by
    cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (simp only [Ex.py])
  rw [e, bind_run]
  rcases a.py ints n () with ⟨_ | x, ⟨⟩⟩
  · rfl
  · dsimp only
    rw [bind_run]
    rcases b.py ints n () with ⟨_ | y, ⟨⟩⟩ <;> rfl
theorem val_not (a : Ex) (n : Int) : (Ex.not a).val n = match a.val n with | .error e => .error e | .ok x => .ok (if x = 0 then 1 else 0) := by
  unfold Ex.val
  rw [Ex.py, bind_run]
  rcases a.py ints n () with ⟨_ | x, ⟨⟩⟩
  · rfl
  · show Except.ok (ofBool (!decide (x ≠ 0))) = Except.ok _
    by_cases h : x = 0 <;> simp [ofBool, h]
theorem test_run (f g : EM Unit Int) (x : Int) :
    (if ints.truth x then f else g : EM Unit Int) () = if x = 0 then g () else f () := by
  show (if decide (x ≠ 0) = true then f else g) () = _
  by_cases h : x = 0 <;> simp [h]
theorem val_cond (c a b : Ex) (n : Int) : (Ex.cond c a b).val n = match c.val n with
    | .error e => .error e | .ok x => if x = 0 then b.val n else a.val n := by
  unfold Ex.val
  rw [Ex.py, bind_run]
  rcases c.py ints n () with ⟨_ | x, ⟨⟩⟩
  · rfl
  · exact (congrArg Prod.fst (test_run _ _ x)).trans (apply_ite Prod.fst _ _ _)
theorem val_or (a b : Ex) (n : Int) : (Ex.bin .or a b).val n = match a.val n with
    | .error e => .error e | .ok x => if x = 0 then b.val n else .ok x := by
  unfold Ex.val
  rw [Ex.py, bind_run]
  rcases a.py ints n () with ⟨_ | x, ⟨⟩⟩
  · rfl
  · exact (congrArg Prod.fst (test_run _ _ x)).trans (apply_ite Prod.fst _ _ _)
theorem val_and (a b : Ex) (n : Int) : (Ex.bin .and a b).val n = match a.val n with
    | .error e => .error e | .ok x => if x = 0 then .ok x else b.val n := by
  unfold Ex.val
  rw [Ex.py, bind_run]
  rcases a.py ints n () with ⟨_ | x, ⟨⟩⟩
  · rfl
  · exact (congrArg Prod.fst (test_run _ _ x)).trans (apply_ite Prod.fst _ _ _)

/-- The two values agree as numbers, or, for a test, in being 0. -/
def Agree (test : Bool) (p : Py Int) : Option Nat → Prop
  | none => p = .error zeroDiv
  | some v => v < 2 ^ 64 ∧ ∃ x : Int, p = .ok x ∧ (if test then (x = 0 ↔ v = 0) else x = v)

theorem Agree.weak {test : Bool} {p : Py Int} {q : Option Nat} (h : Agree false p q) : Agree test p q := by
  cases q with
  | none => exact h
  | some v =>
    obtain ⟨h1, x, h2, h3⟩ := h
    have h3 : x = v := h3
    refine ⟨h1, x, h2, ?_⟩
    cases test <;> simp <;> omega

theorem c_bin {o : Op} (h1 : o ≠ .or) (h2 : o ≠ .and) (a b : Ex) (n : Nat) :
    (Ex.bin o a b).c n = (a.c n).bind fun x => (b.c n).bind fun y => cOp o x y := by
  cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem truth_val {e : Ex} {n : Nat} : ∀ {v : Nat}, e.isTruth = true → e.c n = some v → v ≤ 1 := by
  induction e with
  | n => intro v h; cases h
  | num k => intro v h h'; simp [Ex.isTruth] at h; simp [Ex.c] at h'; omega
  | paren a ih => exact fun h h' => ih h h'
  | not a _ => intro v _ h; simp only [Ex.c, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
               obtain ⟨a, _, h⟩ := h; split at h <;> cases h <;> decide
  | cond c a b _ iha ihb =>
    intro v h h'
    simp only [Ex.isTruth, Bool.and_eq_true] at h
    simp only [Ex.c, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'
    obtain ⟨x, _, h'⟩ := h'
    split at h'
    · exact iha h.1 h'
    · exact ihb h.2 h'
  | bin o a b iha ihb =>
    intro v h h'
    by_cases o1 : o = .or
    · subst o1
      simp only [Ex.c, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'
      obtain ⟨x, _, h'⟩ := h'
      split at h'
      · cases h'; decide
      · obtain ⟨y, _, h'⟩ := Option.bind_eq_some_iff.1 h'; split at h' <;> cases h' <;> decide
    by_cases o2 : o = .and
    · subst o2
      simp only [Ex.c, Option.bind_eq_bind, Option.bind_eq_some_iff] at h'
      obtain ⟨x, _, h'⟩ := h'
      split at h'
      · cases h'; decide
      · obtain ⟨y, _, h'⟩ := Option.bind_eq_some_iff.1 h'; split at h' <;> cases h' <;> decide
    rw [c_bin o1 o2] at h'
    obtain ⟨x, _, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨y, _, h'⟩ := Option.bind_eq_some_iff.1 h'
    have ho : o.level = 3 ∨ o.level = 4 := by cases o <;> first | exact absurd rfl o1 | exact absurd rfl o2 | simpa [Ex.isTruth] using h
    cases o <;> first
      | exact absurd ho (by decide)
      | (simp only [cOp, Option.some.injEq] at h'; split at h' <;> omega)

theorem op_agree {o : Op} (h1 : o ≠ .or) (h2 : o ≠ .and) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : (o = .add → x + y < 2 ^ 64) ∧ (o = .sub → y ≤ x) ∧ (o = .mul → x * y < 2 ^ 64)) : Agree false (intOp o x y) (cOp o x y) := by
  have cmp : ∀ (p : Prop) [Decidable p] (q : Prop) [Decidable q], (p ↔ q) → Agree false (.ok (ofBool (decide p))) (some (if q then 1 else 0)) := by
    intro p _ q _ hpq
    refine ⟨by split <;> decide, _, rfl, ?_⟩
    by_cases c : q <;> simp [ofBool, hpq, c]
  cases o with
  | or => exact absurd rfl h1
  | and => exact absurd rfl h2
  | eq => exact cmp _ _ (by omega)
  | ne => exact cmp _ _ (by omega)
  | lt => exact cmp _ _ (by omega)
  | gt => exact cmp _ _ (by omega)
  | le => exact cmp _ _ (by omega)
  | ge => exact cmp _ _ (by omega)
  | add =>
    have := h.1 rfl
    exact ⟨Nat.mod_lt _ (by decide), _, rfl, by simp only [Nat.mod_eq_of_lt this]; exact (Int.natCast_add x y).symm⟩
  | sub =>
    have := h.2.1 rfl
    have e : (x + 2 ^ 64 - y) % 2 ^ 64 = x - y := by rw [show x + 2 ^ 64 - y = (x - y) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.mod_lt _ (by decide), _, rfl, by rw [e]; exact (Int.natCast_sub this).symm⟩
  | mul =>
    have := h.2.2 rfl
    exact ⟨Nat.mod_lt _ (by decide), _, rfl, by simp only [Nat.mod_eq_of_lt this]; exact (Int.natCast_mul x y).symm⟩
  | div =>
    by_cases c : y = 0
    · subst c; rfl
    · have e1 : intOp .div x y = .ok ((x : Int).fdiv y) := ite_eq_right (by omega)
      have e2 : cOp .div x y = some (x / y) := ite_eq_right c
      rw [e1, e2]
      exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx, _, rfl, by rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl⟩
  | mod =>
    by_cases c : y = 0
    · subst c; rfl
    · have e1 : intOp .mod x y = .ok ((x : Int).fmod y) := ite_eq_right (by omega)
      have e2 : cOp .mod x y = some (x % y) := ite_eq_right c
      rw [e1, e2]
      exact ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx, _, rfl, by rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]; rfl⟩

theorem agree_all (n : Nat) (e : Ex) : ∀ test, e.clean test = true → e.fits n → Agree test (e.val n) (e.c n) := by
  induction e with
  | n => exact fun test _ h => Agree.weak ⟨h, n, rfl, rfl⟩
  | num k => exact fun test _ h => Agree.weak ⟨Nat.mod_lt _ (by decide), k, rfl, by show (k : Int) = ((k % 2 ^ 64 : Nat) : Int); rw [Nat.mod_eq_of_lt h]⟩
  | paren a ih => exact fun test h hf => ih test h hf
  | not a ih =>
    intro test h hf
    apply Agree.weak
    have := ih true h hf
    rw [val_not]
    unfold Ex.c
    rcases q : a.c n with _ | v <;> rw [q] at this
    · rw [this]; rfl
    · obtain ⟨_, x, h2, h3⟩ := this
      rw [h2]
      have h3 : x = 0 ↔ v = 0 := h3
      refine ⟨by split <;> decide, _, rfl, ?_⟩
      by_cases c : v = 0 <;> simp [c, h3]
  | cond c a b ihc iha ihb =>
    intro test h hf
    simp only [Ex.clean, Bool.and_eq_true] at h
    have := ihc true h.1.1 hf.1
    rw [val_cond]
    unfold Ex.c
    rcases q : c.c n with _ | v <;> rw [q] at this
    · rw [this]; rfl
    · obtain ⟨_, x, h2, h3⟩ := this
      rw [h2]
      have h3 : x = 0 ↔ v = 0 := h3
      show Agree test (if x = 0 then _ else _) (if v ≠ 0 then _ else _)
      by_cases c : v = 0
      · rw [ite_eq_left (h3.2 c), ite_eq_right (fun h => h c)]; exact ihb test h.2 ((hf.2 v q).2 c)
      · rw [ite_eq_right (fun h => c (h3.1 h)), ite_eq_left c]; exact iha test h.1.2 ((hf.2 v q).1 c)
  | bin o a b iha ihb =>
    intro test h hf
    by_cases o1 : o = .or
    · subst o1
      simp only [Ex.clean, Bool.and_eq_true, Bool.or_eq_true] at h
      have A := iha test h.1.1 hf.1
      rw [val_or]
      unfold Ex.c
      rcases q : a.c n with _ | v <;> rw [q] at A
      · rw [A]; rfl
      obtain ⟨_, x, h2, h3⟩ := A
      have hz : x = 0 ↔ v = 0 := by cases test <;> simp at h3 <;> omega
      rw [h2]
      show Agree test (if x = 0 then _ else _) (if v ≠ 0 then _ else _)
      by_cases c : v = 0
      · rw [ite_eq_left (hz.2 c), ite_eq_right (fun h => h c)]
        have B := ihb test h.1.2 (hf.2 (c ▸ q))
        rcases q' : b.c n with _ | w <;> rw [q'] at B
        · rw [B]; rfl
        obtain ⟨_, y, h5, h6⟩ := B
        refine ⟨by split <;> decide, y, h5, ?_⟩
        cases test with
        | true => by_cases d : w = 0 <;> simp [d] at h6 ⊢ <;> omega
        | false =>
          have := truth_val (by simpa using (h.2.resolve_left nofun).2) q'
          by_cases d : w = 0 <;> simp [d] at h6 ⊢ <;> omega
      · rw [ite_eq_right (fun h => c (hz.1 h)), ite_eq_left c]
        refine ⟨by decide, x, rfl, ?_⟩
        cases test with
        | true => simp; omega
        | false =>
          have := truth_val (by simpa using (h.2.resolve_left nofun).1) q
          simp at h3 ⊢; omega
    by_cases o2 : o = .and
    · subst o2
      simp only [Ex.clean, Bool.and_eq_true, Bool.or_eq_true] at h
      have A := iha test h.1.1 hf.1
      rw [val_and]
      unfold Ex.c
      rcases q : a.c n with _ | v <;> rw [q] at A
      · rw [A]; rfl
      obtain ⟨_, x, h2, h3⟩ := A
      have hz : x = 0 ↔ v = 0 := by cases test <;> simp at h3 <;> omega
      rw [h2]
      show Agree test (if x = 0 then _ else _) (if v = 0 then _ else _)
      by_cases c : v = 0
      · rw [ite_eq_left (hz.2 c), ite_eq_left c]
        exact ⟨by decide, x, rfl, by have := hz.2 c; cases test <;> simp [this]⟩
      · rw [ite_eq_right (fun h => c (hz.1 h)), ite_eq_right c]
        have B := ihb test h.1.2 (hf.2 v q c)
        rcases q' : b.c n with _ | w <;> rw [q'] at B
        · rw [B]; rfl
        obtain ⟨_, y, h5, h6⟩ := B
        refine ⟨by split <;> decide, y, h5, ?_⟩
        cases test with
        | true => by_cases d : w = 0 <;> simp [d] at h6 ⊢ <;> omega
        | false =>
          have := truth_val (by simpa using (h.2.resolve_left nofun).2) q'
          by_cases d : w = 0 <;> simp [d] at h6 ⊢ <;> omega
    apply Agree.weak
    have hc : a.clean false = true ∧ b.clean false = true := by
      cases o <;> first | exact absurd rfl o1 | exact absurd rfl o2 | simpa [Ex.clean] using h
    have hf' : a.fits n ∧ (∀ x, a.c n = some x → b.fits n ∧ ∀ y, b.c n = some y →
        (o = .add → x + y < 2 ^ 64) ∧ (o = .sub → y ≤ x) ∧ (o = .mul → x * y < 2 ^ 64)) := by
      cases o <;> first | exact absurd rfl o1 | exact absurd rfl o2 | exact hf
    have A := iha false hc.1 hf'.1
    rw [val_bin o1 o2]
    rw [c_bin o1 o2]
    rcases q : a.c n with _ | v <;> rw [q] at A
    · rw [A]; rfl
    obtain ⟨hv, x, h2, h3⟩ := A
    obtain ⟨hb, hs⟩ := hf'.2 v q
    have B := ihb false hc.2 hb
    rw [h2]
    show Agree false (match b.val n with | .error e => .error e | .ok y => intOp o x y) ((b.c n).bind fun y => cOp o v y)
    rcases q' : b.c n with _ | w <;> rw [q'] at B
    · rw [B]; rfl
    obtain ⟨hw, y, h5, h6⟩ := B
    rw [h5, show x = v from h3, show y = w from h6]
    exact op_agree o1 o2 hv hw (hs w q')

theorem cValueLaw_proven : CValueLaw := by
  intro e n h hf
  have := agree_all n e false h hf
  rcases q : e.c n with _ | v <;> rw [q] at this
  · exact this
  · obtain ⟨_, x, h1, h2⟩ := this
    rw [h1, show x = v from h2]

end PyLean.CoreLibs.GettextMod
