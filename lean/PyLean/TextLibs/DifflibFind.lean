import PyLean.TextLibs.DifflibScan
import PyLean.TextLibs.DifflibSetupLaw

/-!
`find_longest_match` (`Lib/difflib.py:306-420`), whole body: any elements, any matcher whose places increase, any box of
nonnegative positions, the defaults, and every exception. Then its docstring on lawful elements, with junk and popular
elements.
-/

namespace PyLean.TextLibs.Difflib

open PyLean

variable {α : Type}

/-- `find_longest_match(alo=0, ahi=None, blo=0, bhi=None)`: an argument left out is `none`, and `ahi` and `bhi` can be `None`,
`Lib/difflib.py:306` and `:365-368`. -/
def findM (o : Ops α) (s : SMO α) (alo : Option Nat) (ahi : Option (Option Nat)) (blo : Option Nat)
    (bhi : Option (Option Nat)) : Py Best :=
  let hi (x : Option (Option Nat)) (l : List α) : Nat :=
    match x.getD none with
    | none => l.length
    | some n => n
  findLongestO o s (alo.getD 0) (hi ahi s.a) (blo.getD 0) (hi bhi s.b)

/-! ### The statement -/

/-- `b2j.get(a[i], nothing)`. -/
def rowO (o : Ops α) (s : SMO α) (i : Nat) : Py (List Nat) :=
  match atO s.a s.enda i with
  | .error e => .error e
  | .ok x =>
    match o.dictHash x with
    | .error e => .error e
    | .ok h =>
      match dget o x h s.b2j with
      | .error e => .error e
      | .ok none => .ok []
      | .ok (some l) => .ok l

/-- A loop whose condition at step `t` is `T t` makes `n` steps, and ends as `Q` says: with the exception of the condition,
or with a false condition. There is only one such `n`. -/
def Loops (T : Nat → Py Bool) (n : Nat) : Prop := (∀ t, t < n → T t = .ok true) ∧ T n ≠ .ok true

/-- The conditions of the four extension loops, `t` steps after they start with the block `(i, j, k)`. -/
def leftC (o : Ops α) (s : SMO α) (junk : Bool) (alo blo i j t : Nat) : Py Bool :=
  if alo < i - t ∧ blo < j - t then extTestO o s junk (i - t - 1) (j - t - 1) else .ok false
def rightC (o : Ops α) (s : SMO α) (junk : Bool) (ahi bhi i j k t : Nat) : Py Bool :=
  if i + (k + t) < ahi ∧ j + (k + t) < bhi then extTestO o s junk (i + (k + t)) (j + (k + t)) else .ok false

/-- `R` is the outcome after a loop with the conditions `T`: its exception, or what `Q` says after `n` steps. -/
def After (T : Nat → Py Bool) (R : Py Best) (Q : Nat → Prop) : Prop :=
  ∃ n, Loops T n ∧ (∀ e, T n = .error e → R = .error e) ∧ (T n = .ok false → Q n)

/-- What `find_longest_match` does on the box: the first row that raises decides. When every row is there, the best run of
the table, then four extensions: left and right over elements that are not in `bjunk`, then left and right over those
that are, each as far as `==` holds in the box, and the first condition that raises comes out. -/
def FindSteps (o : Ops α) (s : SMO α) (alo ahi blo bhi : Nat) (R : Py Best) : Prop :=
  (∀ i e, alo ≤ i → i < ahi → (∀ m, alo ≤ m → m < i → ∃ l, rowO o s m = .ok l) → rowO o s i = .error e → R = .error e) ∧
  ∀ r : Nat → List Nat, (∀ i, alo ≤ i → i < ahi → rowO o s i = .ok (r i)) → (∀ i, ¬(alo ≤ i ∧ i < ahi) → r i = []) →
    ∃ i j k, BestRun r alo ahi blo bhi i j k ∧
      After (leftC o s false alo blo i j) R fun p =>
      After (rightC o s false ahi bhi (i - p) (j - p) (k + p)) R fun q =>
      After (leftC o s true alo blo (i - p) (j - p)) R fun u =>
      After (rightC o s true ahi bhi (i - p - u) (j - p - u) (k + p + q + u)) R fun v =>
        R = .ok (i - p - u, j - p - u, k + p + q + u + v)

/-- The places of each element increase, as `__chain_b` stores them. -/
def Incr (s : SMO α) : Prop := ∀ e ∈ s.b2j, e.2.2.Pairwise (· < ·)

/-- `f` is `find_longest_match`: positions left out are the ends of the sequences, and so is `None` for `ahi` or `bhi`. -/
def FindIs (f : ∀ {α : Type}, Ops α → SMO α → Option Nat → Option (Option Nat) → Option Nat → Option (Option Nat) → Py Best) : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α), Incr s →
    (∀ alo ahi blo bhi : Nat, FindSteps o s alo ahi blo bhi (f o s (some alo) (some (some ahi)) (some blo) (some (some bhi)))) ∧
    ∀ (alo blo : Option Nat) (ahi bhi : Option (Option Nat)),
      f o s none ahi blo bhi = f o s (some 0) ahi blo bhi ∧ f o s alo ahi none bhi = f o s alo ahi (some 0) bhi ∧
      f o s alo none blo bhi = f o s alo (some (some s.a.length)) blo bhi ∧
      f o s alo (some none) blo bhi = f o s alo (some (some s.a.length)) blo bhi ∧
      f o s alo ahi blo none = f o s alo ahi blo (some (some s.b.length)) ∧
      f o s alo ahi blo (some none) = f o s alo ahi blo (some (some s.b.length))

/-! ### The proof -/

theorem loops_unique {T : Nat → Py Bool} {n m : Nat} (h : Loops T n) (h' : Loops T m) : n = m := by
  rcases Nat.lt_trichotomy n m with hlt | he | hlt
  · exact absurd (h'.1 n hlt) h.2
  · exact he
  · exact absurd (h.1 m hlt) h'.2

theorem outer_scan (o : Ops α) (s : SMO α) (blo bhi ahi : Nat) (r : Nat → List Nat) : ∀ (f i : Nat) (old : List (Nat × Nat)) (best : Best),
    (∀ m, i ≤ m → m < i + f → rowO o s m = .ok (r m)) → outerO o s blo bhi ahi f i old best = .ok (scanP r blo bhi f i old best) := by
  intro f
  induction f with
  | zero => intro i old best _; rfl
  | succ f ih =>
    intro i old best h
    have h0 := h i (Nat.le_refl _) (by omega)
    simp only [rowO] at h0
    simp only [outerO, scanP]
    split at h0
    · cases h0
    · rename_i e1
      split at h0
      · cases h0
      · rename_i e2
        split at h0
        · cases h0
        · rename_i e3
          simp only [Except.ok.injEq] at h0
          simp only [e1, e2, e3, ← h0]
          exact ih (i + 1) _ _ (fun m h1 h2 => h m (by omega) (by omega))
        · rename_i e3
          simp only [Except.ok.injEq] at h0
          simp only [e1, e2, e3, ← h0]
          exact ih (i + 1) _ _ (fun m h1 h2 => h m (by omega) (by omega))

theorem outer_raise (o : Ops α) (s : SMO α) (blo bhi ahi i : Nat) (e : PyExc) (he : rowO o s i = .error e) :
    ∀ (f c : Nat) (old : List (Nat × Nat)) (best : Best), c ≤ i → i < c + f →
      (∀ m, c ≤ m → m < i → ∃ l, rowO o s m = .ok l) → outerO o s blo bhi ahi f c old best = .error e := by
  intro f
  induction f with
  | zero => intro c _ _ h1 h2; omega
  | succ f ih =>
    intro c old best h1 h2 h3
    simp only [outerO]
    by_cases hc : c = i
    · subst hc
      simp only [rowO] at he
      split at he
      · rename_i h4; simp only [h4]; simpa using he
      · rename_i h4
        simp only [h4]
        split at he
        · rename_i h5; simp only [h5]; simpa using he
        · rename_i h5
          simp only [h5]
          split at he
          · rename_i h6; simp only [h6]; simpa using he
          · cases he
          · cases he
    · obtain ⟨l, hl⟩ := h3 c (Nat.le_refl _) (by omega)
      simp only [rowO] at hl
      split at hl
      · cases hl
      · rename_i h4
        simp only [h4]
        split at hl
        · cases hl
        · rename_i h5
          simp only [h5]
          split at hl
          · cases hl
          · rename_i h6; simp only [h6]
            exact ih (c + 1) _ _ (by omega) (by omega) (fun m a b => h3 m (by omega) b)
          · rename_i h6; simp only [h6]
            exact ih (c + 1) _ _ (by omega) (by omega) (fun m a b => h3 m (by omega) b)

theorem loops_shift {T : Nat → Py Bool} {n : Nat} (h0 : T 0 = .ok true) (h : Loops (fun t => T (t + 1)) n) : Loops T (n + 1) := by
  refine ⟨fun t ht => ?_, h.2⟩
  cases t with
  | zero => exact h0
  | succ t => exact h.1 t (by omega)

theorem left_loop (o : Ops α) (s : SMO α) (junk : Bool) (alo blo : Nat) : ∀ (f i j k : Nat), i < alo + f →
    ∃ n, Loops (leftC o s junk alo blo i j) n ∧ n ≤ i ∧
      extendLeftO o s junk alo blo f (i, j, k) = match leftC o s junk alo blo i j n with
        | .error e => .error e
        | .ok _ => .ok (i - n, j - n, k + n) := by
  intro f
  induction f with
  | zero =>
    intro i j k h
    have e0 : leftC o s junk alo blo i j 0 = .ok false := by
      simp only [leftC]
      rw [ite_eq_right (by omega)]
    exact ⟨0, ⟨fun t h => by omega, by rw [e0]; simp⟩, by omega, by rw [e0]; simp [extendLeftO]⟩
  | succ f ih =>
    intro i j k h
    have e0 : leftC o s junk alo blo i j 0 = if alo < i ∧ blo < j then extTestO o s junk (i - 1) (j - 1) else .ok false := by
      simp [leftC]
    have hstep : ∀ t, leftC o s junk alo blo (i - 1) (j - 1) t = leftC o s junk alo blo i j (t + 1) := by
      intro t
      have e1 : i - 1 - t = i - (t + 1) := by omega
      have e2 : j - 1 - t = j - (t + 1) := by omega
      simp only [leftC, e1, e2]
    simp only [extendLeftO, gt_iff_lt, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hc : alo < i ∧ blo < j
    · rw [ite_eq_left hc]
      rw [ite_eq_left hc] at e0
      cases ht : extTestO o s junk (i - 1) (j - 1) with
      | error e => exact ⟨0, ⟨fun t h => by omega, by rw [e0, ht]; simp⟩, by omega, by rw [e0, ht]⟩
      | ok b =>
        cases b with
        | false => exact ⟨0, ⟨fun t h => by omega, by rw [e0, ht]; simp⟩, by omega, by rw [e0, ht]; simp⟩
        | true =>
          obtain ⟨n, h1, h2, h3⟩ := ih (i - 1) (j - 1) (k + 1) (by omega)
          have hf : leftC o s junk alo blo (i - 1) (j - 1) = fun t => leftC o s junk alo blo i j (t + 1) := funext hstep
          rw [hf] at h1 h3
          refine ⟨n + 1, loops_shift (by rw [e0, ht]) h1, by omega, ?_⟩
          simp only [h3]
          have e1 : i - 1 - n = i - (n + 1) := by omega
          have e2 : j - 1 - n = j - (n + 1) := by omega
          have e3 : k + 1 + n = k + (n + 1) := by omega
          rw [e1, e2, e3]
    · rw [ite_eq_right hc]
      rw [ite_eq_right hc] at e0
      exact ⟨0, ⟨fun t h => by omega, by rw [e0]; simp⟩, by omega, by rw [e0]; simp⟩

theorem right_loop (o : Ops α) (s : SMO α) (junk : Bool) (ahi bhi i j : Nat) : ∀ (f k : Nat), ahi < i + k + f →
    ∃ n, Loops (rightC o s junk ahi bhi i j k) n ∧
      extendRightO o s junk ahi bhi f (i, j, k) = match rightC o s junk ahi bhi i j k n with
        | .error e => .error e
        | .ok _ => .ok (i, j, k + n) := by
  intro f
  induction f with
  | zero =>
    intro k h
    have e0 : rightC o s junk ahi bhi i j k 0 = .ok false := by
      simp only [rightC]
      rw [ite_eq_right (by omega)]
    exact ⟨0, ⟨fun t h => by omega, by rw [e0]; simp⟩, by rw [e0]; simp [extendRightO]⟩
  | succ f ih =>
    intro k h
    have e0 : rightC o s junk ahi bhi i j k 0 = if i + k < ahi ∧ j + k < bhi then extTestO o s junk (i + k) (j + k) else .ok false := by
      simp [rightC]
    simp only [extendRightO, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hc : i + k < ahi ∧ j + k < bhi
    · rw [ite_eq_left hc]
      rw [ite_eq_left hc] at e0
      cases ht : extTestO o s junk (i + k) (j + k) with
      | error e => exact ⟨0, ⟨fun t h => by omega, by rw [e0, ht]; simp⟩, by rw [e0, ht]⟩
      | ok b =>
        cases b with
        | false => exact ⟨0, ⟨fun t h => by omega, by rw [e0, ht]; simp⟩, by rw [e0, ht]; simp⟩
        | true =>
          obtain ⟨n, h1, h3⟩ := ih (k + 1) (by omega)
          have hf : rightC o s junk ahi bhi i j (k + 1) = fun t => rightC o s junk ahi bhi i j k (t + 1) := by
            funext t
            have e1 : k + 1 + t = k + (t + 1) := by omega
            simp only [rightC, e1]
          rw [hf] at h1 h3
          refine ⟨n + 1, loops_shift (by rw [e0, ht]) h1, ?_⟩
          simp only [h3]
          have e3 : k + 1 + n = k + (n + 1) := by omega
          rw [e3]
    · rw [ite_eq_right hc]
      rw [ite_eq_right hc] at e0
      exact ⟨0, ⟨fun t h => by omega, by rw [e0]; simp⟩, by rw [e0]; simp⟩

theorem dget_mem (o : Ops α) {V : Type} (x : α) (h : Nat) (v : V) : ∀ m : DictO α V, dget o x h m = .ok (some v) → ∃ e ∈ m, e.2.2 = v := by
  intro m
  induction m with
  | nil => intro hd; simp [dget] at hd
  | cons e q ih =>
    intro hd
    obtain ⟨k, h', v'⟩ := e
    simp only [dget] at hd
    split at hd
    · cases hd
    · simp only [Except.ok.injEq, Option.some.injEq] at hd
      exact ⟨_, List.mem_cons_self .., hd⟩
    · obtain ⟨e, he, hv⟩ := ih hd
      exact ⟨e, List.mem_cons_of_mem _ he, hv⟩

theorem row_incr {o : Ops α} {s : SMO α} (hs : Incr s) {i : Nat} {l : List Nat} (h : rowO o s i = .ok l) : l.Pairwise (· < ·) := by
  simp only [rowO] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp only [Except.ok.injEq] at h; subst h; exact List.Pairwise.nil
      · rename_i hd
        simp only [Except.ok.injEq] at h; subst h
        obtain ⟨e, he, hv⟩ := dget_mem o _ _ _ _ hd
        rw [← hv]; exact hs e he

theorem after_of {T : Nat → Py Bool} {n : Nat} {R : Py Best} {Q : Nat → Prop} (h : Loops T n) (h1 : ∀ e, T n = .error e → R = .error e)
    (h2 : T n = .ok false → Q n) : After T R Q := ⟨n, h, h1, h2⟩

theorem findLongestO_steps (o : Ops α) (s : SMO α) (hs : Incr s) (alo ahi blo bhi : Nat) :
    FindSteps o s alo ahi blo bhi (findLongestO o s alo ahi blo bhi) := by
  constructor
  · intro i e h1 h2 h3 h4
    have := outer_raise o s blo bhi ahi i e h4 (ahi - alo) alo [] (alo, blo, 0) h1 (by omega) h3
    simp only [findLongestO, this]
  · intro r hr hr0
    have h1 := outer_scan o s blo bhi ahi r (ahi - alo) alo [] (alo, blo, 0) (fun m a b => hr m a (by omega))
    have h2 := scan_best r (fun i => by
      by_cases hi : alo ≤ i ∧ i < ahi
      · exact row_incr hs (hr i hi.1 hi.2)
      · rw [hr0 i hi]; exact List.Pairwise.nil) alo ahi blo bhi
    simp only [findLongestO, h1]
    generalize scanP r blo bhi (ahi - alo) alo [] (alo, blo, 0) = b at h2
    obtain ⟨i, j, k⟩ := b
    simp only at h2 ⊢
    have hik := h2.2.1
    refine ⟨i, j, k, h2, ?_⟩
    obtain ⟨p, a1, a2, a3⟩ := left_loop o s false alo blo (ahi + bhi + 1) i j k (by omega)
    refine after_of a1 (fun e he => by rw [a3, he]) (fun hf => ?_)
    rw [a3, hf]
    simp only
    obtain ⟨q, b1, b3⟩ := right_loop o s false ahi bhi (i - p) (j - p) (ahi + bhi + 1) (k + p) (by omega)
    refine after_of b1 (fun e he => by rw [b3, he]) (fun hf => ?_)
    rw [b3, hf]
    simp only
    obtain ⟨u, c1, c2, c3⟩ := left_loop o s true alo blo (ahi + bhi + 1) (i - p) (j - p) (k + p + q) (by omega)
    refine after_of c1 (fun e he => by rw [c3, he]) (fun hf => ?_)
    rw [c3, hf]
    simp only
    obtain ⟨v, d1, d3⟩ := right_loop o s true ahi bhi (i - p - u) (j - p - u) (ahi + bhi + 1) (k + p + q + u) (by omega)
    refine after_of d1 (fun e he => by rw [d3, he]) (fun hf => ?_)
    rw [d3, hf]

theorem findM_eq (o : Ops α) (s : SMO α) (alo ahi blo bhi : Nat) :
    findM o s (some alo) (some (some ahi)) (some blo) (some (some bhi)) = findLongestO o s alo ahi blo bhi := rfl

def FindBody : Prop := FindIs findM
theorem findBody_proven : FindBody := by
  intro α o s hs
  refine ⟨fun alo ahi blo bhi => findLongestO_steps o s hs alo ahi blo bhi, ?_⟩
  intro alo blo ahi bhi
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem after_det {T : Nat → Py Bool} {R R' : Py Best} {Q Q' : Nat → Prop} (h : After T R Q) (h' : After T R' Q')
    (hQ : ∀ n, Q n → Q' n → R = R') : R = R' := by
  obtain ⟨n, a1, a2, a3⟩ := h
  obtain ⟨m, b1, b2, b3⟩ := h'
  have := loops_unique a1 b1
  subst this
  cases ht : T n with
  | error e => rw [a2 e ht, b2 e ht]
  | ok b =>
    cases b with
    | true => exact absurd ht a1.2
    | false => exact hQ n (a3 ht) (b3 ht)

/-- Either every row of a range is there, or a first one raises. -/
theorem rows_or (o : Ops α) (s : SMO α) (alo : Nat) : ∀ n,
    (∀ i, alo ≤ i → i < alo + n → ∃ l, rowO o s i = .ok l) ∨
    ∃ i e, alo ≤ i ∧ i < alo + n ∧ (∀ m, alo ≤ m → m < i → ∃ l, rowO o s m = .ok l) ∧ rowO o s i = .error e := by
  intro n
  induction n with
  | zero => left; intro i h1 h2; omega
  | succ n ih =>
    rcases ih with h | ⟨i, e, h1, h2, h3, h4⟩
    · cases hr : rowO o s (alo + n) with
      | error e => exact .inr ⟨alo + n, e, by omega, by omega, fun m a b => h m a b, hr⟩
      | ok l =>
        left
        intro i h1 h2
        by_cases hi : i = alo + n
        · subst hi; exact ⟨l, hr⟩
        · exact h i h1 (by omega)
    · exact .inr ⟨i, e, h1, by omega, h3, h4⟩

/-- One outcome satisfies the steps. -/
theorem findSteps_unique {o : Ops α} {s : SMO α} {alo ahi blo bhi : Nat} {R R' : Py Best} (h : FindSteps o s alo ahi blo bhi R)
    (h' : FindSteps o s alo ahi blo bhi R') : R = R' := by
  rcases rows_or o s alo (ahi - alo) with hr | ⟨i, e, h1, h2, h3, h4⟩
  · let r : Nat → List Nat := fun i => if alo ≤ i ∧ i < ahi then (match rowO o s i with | .ok l => l | .error _ => []) else []
    have r1 : ∀ i, alo ≤ i → i < ahi → rowO o s i = .ok (r i) := by
      intro i a b
      obtain ⟨l, hl⟩ := hr i a (by omega)
      simp only [r, a, b, and_self, ite_true, hl]
    have r2 : ∀ i, ¬(alo ≤ i ∧ i < ahi) → r i = [] := fun i hi => ite_eq_right hi
    obtain ⟨i, j, k, b1, c1⟩ := h.2 r r1 r2
    obtain ⟨i', j', k', b2, c2⟩ := h'.2 r r1 r2
    obtain ⟨rfl, rfl, rfl⟩ := bestRun_unique b1 b2
    refine after_det c1 c2 fun p d1 d2 => after_det d1 d2 fun q e1 e2 => after_det e1 e2 fun u f1 f2 =>
      after_det f1 f2 fun v g1 g2 => ?_
    rw [g1, g2]
  · rw [h.1 i e h1 (by omega) h3 h4, h'.1 i e h1 (by omega) h3 h4]

theorem find_unique {f : ∀ {α : Type}, Ops α → SMO α → Option Nat → Option (Option Nat) → Option Nat → Option (Option Nat) → Py Best}
    (h : FindIs f) (o : Ops α) (s : SMO α) (hs : Incr s) (alo blo : Option Nat) (ahi bhi : Option (Option Nat)) :
    f o s alo ahi blo bhi = findM o s alo ahi blo bhi := by
  have key : ∀ (alo blo : Nat) (ahi bhi : Option (Option Nat)), f o s (some alo) ahi (some blo) bhi = findM o s (some alo) ahi (some blo) bhi := by
    intro alo blo ahi bhi
    have H := h α o s hs
    have F : ∀ ahi bhi : Nat, f o s (some alo) (some (some ahi)) (some blo) (some (some bhi)) =
        findM o s (some alo) (some (some ahi)) (some blo) (some (some bhi)) := fun ahi bhi =>
      findSteps_unique (H.1 alo ahi blo bhi) ((findBody_proven α o s hs).1 alo ahi blo bhi)
    have G : ∀ (ahi : Nat) (bhi : Option (Option Nat)), f o s (some alo) (some (some ahi)) (some blo) bhi =
        findM o s (some alo) (some (some ahi)) (some blo) bhi := by
      intro ahi bhi
      rcases bhi with _ | _ | bhi
      · exact (H.2 (some alo) (some blo) (some (some ahi)) none).2.2.2.2.1.trans (F ahi s.b.length)
      · exact (H.2 (some alo) (some blo) (some (some ahi)) none).2.2.2.2.2.trans (F ahi s.b.length)
      · exact F ahi bhi
    rcases ahi with _ | _ | ahi
    · exact (H.2 (some alo) (some blo) none bhi).2.2.1.trans (G s.a.length bhi)
    · exact (H.2 (some alo) (some blo) none bhi).2.2.2.1.trans (G s.a.length bhi)
    · exact G ahi bhi
  have H := h α o s hs
  rcases alo with _ | alo <;> rcases blo with _ | blo
  · exact (H.2 none none ahi bhi).1.trans ((H.2 (some 0) none ahi bhi).2.1.trans (key 0 0 ahi bhi))
  · exact (H.2 none (some blo) ahi bhi).1.trans (key 0 blo ahi bhi)
  · exact (H.2 (some alo) none ahi bhi).2.1.trans (key alo 0 ahi bhi)
  · exact key alo blo ahi bhi

/-! ### The docstring, with junk and popular elements -/

/-- Is `y` junk: does `isjunk` hold of the first element of `b` that equals it? -/
def Junk (o : Ops α) (b : List α) (g : α → Bool) (y : α) : Bool := (distinct o b).any fun z => g z && isT (o.eq z y)

/-- The matcher `s` is on `a` and `b`, with the `b2j` and `bjunk` that `__chain_b` leaves for an `isjunk` that answers `g`
(`ChainLaw`). -/
def SetUp (o : Ops α) (a b : List α) (g : α → Bool) (auto : Bool) (s : SMO α) : Prop :=
  s.a = a ∧ s.b = b ∧
  s.b2j = ((distinct o b).filter fun x => !g x && !Popular o auto b x).map (fun x => (x, hashOf o x, places o b x)) ∧
  s.bjunk = ((distinct o b).filter g).map fun x => (x, hashOf o x)

/-- `a[i] == b[j]`, where `b[j]` has the property `P`. -/
def SameAt (o : Ops α) (a b : List α) (P : α → Prop) (i j : Nat) : Prop :=
  ∃ x y, a[i]? = some x ∧ b[j]? = some y ∧ o.eq x y = .ok true ∧ P y

/-- `C` holds for the steps before `n` and not for `n`. -/
def Most (C : Nat → Prop) (n : Nat) : Prop := (∀ t, t < n → C t) ∧ ¬C n

/-- The docstring and the comments of `find_longest_match` on lawful elements, for a box in range. First, of all blocks of the
box that match and hold no junk and no popular element, the longest, the first in `a` of those, the first in `b` of those,
or `(alo, blo, 0)`. That block grows to the left and then to the right over matching elements that are not junk, so the popular
ones count here; then to the left and to the right over matching junk; each time as far as it goes in the box. -/
def FindDoc : Prop :=
  ∀ (α : Type) (o : Ops α) (a b : List α) (g : α → Bool) (auto : Bool) (s : SMO α) (alo ahi blo bhi : Nat), Lawful o (a ++ b) →
    SetUp o a b g auto s → alo ≤ ahi → ahi ≤ a.length → blo ≤ bhi → bhi ≤ b.length →
    let plain := SameAt o a b fun y => Junk o b g y = false ∧ Popular o auto b y = false
    let clean := SameAt o a b fun y => Junk o b g y = false
    let junk := SameAt o a b fun y => Junk o b g y = true
    let left := fun (C : Nat → Nat → Prop) i j t => alo < i - t ∧ blo < j - t ∧ C (i - t - 1) (j - t - 1)
    let right := fun (C : Nat → Nat → Prop) i j t => i + t < ahi ∧ j + t < bhi ∧ C (i + t) (j + t)
    ∃ i j k p q u v,
      (alo ≤ i ∧ i + k ≤ ahi ∧ blo ≤ j ∧ j + k ≤ bhi ∧ (∀ t, t < k → plain (i + t) (j + t)) ∧ (k = 0 → i = alo ∧ j = blo) ∧
        ∀ i' j' k', 1 ≤ k' → alo ≤ i' → i' + k' ≤ ahi → blo ≤ j' → j' + k' ≤ bhi → (∀ t, t < k' → plain (i' + t) (j' + t)) →
          k' < k ∨ (k' = k ∧ (i < i' ∨ (i = i' ∧ j ≤ j')))) ∧
      Most (left clean i j) p ∧ Most (right clean (i + k) (j + k)) q ∧
      Most (left junk (i - p) (j - p)) u ∧ Most (right junk (i + k + q) (j + k + q)) v ∧
      findLongestO o s alo ahi blo bhi = .ok (i - p - u, j - p - u, k + p + q + u + v)

section
variable {o : Ops α} {xs : List α} (L : Lawful o xs)
include L

theorem keyIs_isT (k x : α) (hk : k ∈ xs) (hx : x ∈ xs) : keyIs o k (hashOf o k) x (hashOf o x) = .ok (isT (o.eq k x)) := by
  rw [keyIs_val L k x _ _ hk hx (hash_of L hk) (hash_of L hx), isT_val L k x hk hx]

theorem dget_tab {V : Type} (v : α → V) (x : α) (hx : x ∈ xs) : ∀ l : List α, (∀ z ∈ l, z ∈ xs) →
    dget o x (hashOf o x) (l.map fun z => (z, hashOf o z, v z)) = .ok ((l.find? fun z => isT (o.eq z x)).map v) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons z q ih =>
    intro h
    simp only [List.map_cons, dget, keyIs_isT L z x (h z (by simp)) hx, List.find?_cons]
    cases isT (o.eq z x) with
    | true => rfl
    | false => exact ih fun y hy => h y (by simp [hy])

theorem scontains_tab (x : α) (hx : x ∈ xs) : ∀ l : List α, (∀ z ∈ l, z ∈ xs) →
    scontains o x (hashOf o x) (l.map fun z => (z, hashOf o z)) = .ok (l.any fun z => isT (o.eq z x)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons z q ih =>
    intro h
    simp only [List.map_cons, scontains, keyIs_isT L z x (h z (by simp)) hx, List.any_cons]
    cases isT (o.eq z x) with
    | true => rfl
    | false => simpa using ih fun y hy => h y (by simp [hy])

theorem places_eq (b : List α) (hb : ∀ y ∈ b, y ∈ xs) (x z : α) (hx : x ∈ xs) (hz : z ∈ xs) (h : isT (o.eq z x) = true) :
    places o b z = places o b x := by
  apply List.filter_congr
  intro i hi
  cases hy : b[i]? with
  | none => rfl
  | some y =>
    have := hb y (List.mem_of_getElem? hy)
    simp only [Option.any_some, isT_val L _ _ this hz, isT_val L _ _ this hx]
    rw [isT_val L z x hz hx] at h
    have h : cls o xs z = cls o xs x := by simpa using h
    rw [h]
end

theorem setUp_incr {o : Ops α} {a b : List α} {g : α → Bool} {auto : Bool} {s : SMO α} (h : SetUp o a b g auto s) : Incr s := by
  intro e he
  rw [h.2.2.1] at he
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
  exact List.Pairwise.filter _ List.pairwise_lt_range

section
variable {o : Ops α} {a b : List α} (L : Lawful o (a ++ b)) {g : α → Bool} {auto : Bool} {s : SMO α} (S : SetUp o a b g auto s)
include L S

theorem junk_test (y : α) (hy : y ∈ a ++ b) : scontains o y (hashOf o y) s.bjunk = .ok (Junk o b g y) := by
  rw [S.2.2.2, scontains_tab L y hy _ fun z hz => mem_right (mem_distinct o b z (List.mem_filter.mp hz).1)]
  simp only [Junk, List.any_filter]

theorem row_val (i : Nat) (x : α) (hx : a[i]? = some x) :
    rowO o s i = .ok (if Junk o b g x = false ∧ Popular o auto b x = false then places o b x else []) := by
  have hX : x ∈ a ++ b := mem_left (List.mem_of_getElem? hx)
  have hb : ∀ y ∈ b, y ∈ a ++ b := fun y hy => mem_right hy
  have hd : ∀ z ∈ distinct o b, z ∈ a ++ b := fun z hz => hb z (mem_distinct o b z hz)
  obtain ⟨d1, d2⟩ := distinct_ok L b.length b rfl hb
  have ha : atO s.a s.enda i = .ok x := by rw [S.1]; simp only [atO, hx]
  simp only [rowO, ha, Ops.dictHash_ok (hash_of L hX)]
  rw [S.2.2.1, dget_tab L (places o b) x hX _ fun z hz => hd z (List.mem_filter.mp hz).1]
  cases hf : ((distinct o b).filter fun x => !g x && !Popular o auto b x).find? fun z => isT (o.eq z x) with
  | some z =>
    have hz := List.mem_filter.mp (List.mem_of_find?_eq_some hf)
    have he : isT (o.eq z x) = true := by simpa using List.find?_some hf
    have hp := places_eq L b hb x z hX (hd z hz.1) he
    have hz2 := hz.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz2
    have j0 : Junk o b g x = false := by
      simp only [Junk, List.any_eq_false, Bool.and_eq_true, not_and]
      intro w hw hg hwx
      rw [isT_val L w x (hd w hw) hX] at hwx
      rw [isT_val L z x (hd z hz.1) hX] at he
      have hwz : cls o (a ++ b) w = cls o (a ++ b) z := by
        simp only [beq_iff_eq] at hwx he
        omega
      have hww : w = z := by
        have hne : ∀ u ∈ distinct o b, ∀ v ∈ distinct o b, cls o (a ++ b) u = cls o (a ++ b) v → u = v := by
          intro u hu v hv huv
          obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hu
          obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
          rw [List.pairwise_iff_getElem] at d2
          rcases Nat.lt_trichotomy m n with h | h | h
          · exact absurd huv (d2 m n hm hn h)
          · subst h; rfl
          · exact absurd huv.symm (d2 n m hn hm h)
        exact hne w hw z hz.1 hwz
      rw [hww, hz2.1] at hg
      cases hg
    have p0 : Popular o auto b x = false := by
      have := hz2.2
      simp only [Popular, hp] at this ⊢
      exact this
    simp only [Option.map_some, j0, p0, and_self, ite_true, hp]
  | none =>
    simp only [Option.map_none]
    congr 1
    split
    · rename_i hc
      symm
      apply places_nil
      rw [← d1 x hX, List.any_eq_false]
      intro z hz hzx
      have := List.find?_eq_none.mp hf z
      apply this ?_ hzx
      refine List.mem_filter.mpr ⟨hz, ?_⟩
      have g0 : g z = false := by
        cases hg : g z with
        | false => rfl
        | true =>
          have : Junk o b g x = true := List.any_eq_true.mpr ⟨z, hz, by simp [hg, hzx]⟩
          rw [hc.1] at this
          cases this
      have hp := places_eq L b hb x z hX (hd z hz) hzx
      have : Popular o auto b z = false := by
        have := hc.2
        simp only [Popular, hp] at this ⊢
        exact this
      simp [g0, this]
    · rfl

theorem test_val (junk : Bool) (i j : Nat) (hi : i < a.length) (hj : j < b.length) :
    ∃ c, extTestO o s junk i j = .ok c ∧ (c = true ↔ SameAt o a b (fun y => Junk o b g y = junk) i j) := by
  have hY : b[j] ∈ a ++ b := mem_right (List.getElem_mem hj)
  have hX : a[i] ∈ a ++ b := mem_left (List.getElem_mem hi)
  have e1 : atO s.b s.endb j = .ok b[j] := by rw [S.2.1]; simp only [atO, List.getElem?_eq_getElem hj]
  have e2 : atO s.a s.enda i = .ok a[i] := by rw [S.1]; simp only [atO, List.getElem?_eq_getElem hi]
  have e3 := junk_test L S b[j] hY
  obtain ⟨c, hc⟩ := L.eq_ok a[i] hX b[j] hY
  refine ⟨(Junk o b g b[j] == junk) && c, ?_, ?_⟩
  · simp only [extTestO, e1, Ops.setHash_ok (hash_of L hY), e3, e2, hc]
    cases Junk o b g b[j] <;> cases junk <;> simp
  · simp only [Bool.and_eq_true, beq_iff_eq, SameAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, _, rfl, rfl, by rw [hc, h2], h1⟩
    · rintro ⟨x, y, rfl, rfl, h1, h2⟩
      rw [hc] at h1
      exact ⟨h2, by simpa using h1⟩

end

theorem findDoc_proven : FindDoc := by
  intro α o a b g auto s alo ahi blo bhi L S h1 h2 h3 h4 plain clean junk left right
  let r : Nat → List Nat := fun i => if alo ≤ i ∧ i < ahi then
    (match a[i]? with
      | some x => if Junk o b g x = false ∧ Popular o auto b x = false then places o b x else []
      | none => []) else []
  have r1 : ∀ i, alo ≤ i → i < ahi → rowO o s i = .ok (r i) := by
    intro i c d
    have hi : a[i]? = some a[i] := List.getElem?_eq_getElem (by omega)
    rw [row_val L S i _ hi]
    simp only [r, c, d, and_self, ite_true, hi]
  have r2 : ∀ i, ¬(alo ≤ i ∧ i < ahi) → r i = [] := fun i hi => ite_eq_right hi
  have rm : ∀ i j, alo ≤ i → i < ahi → (j ∈ r i ↔ plain i j) := by
    intro i j c d
    have hi : a[i]? = some a[i] := List.getElem?_eq_getElem (by omega)
    have hX : a[i] ∈ a ++ b := mem_left (List.getElem_mem _)
    have hcong : ∀ y ∈ a ++ b, isT (o.eq y a[i]) = true → Junk o b g y = Junk o b g a[i] ∧ Popular o auto b y = Popular o auto b a[i] := by
      intro y hy he
      have hp := places_eq L b (fun _ h => mem_right h) a[i] y hX hy he
      refine ⟨?_, by simp only [Popular, hp]⟩
      rw [isT_val L y a[i] hy hX] at he
      have he : cls o (a ++ b) y = cls o (a ++ b) a[i] := by simpa using he
      simp only [Junk]
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor <;> rintro ⟨z, hz, hw⟩ <;> refine ⟨z, hz, ?_⟩ <;>
        (have hZ : z ∈ a ++ b := mem_right (mem_distinct o b z hz)
         rw [isT_val L z _ hZ (by assumption)] at hw ⊢
         rw [he] at *
         exact hw)
    simp only [r, c, d, and_self, ite_true, hi, plain, SameAt]
    constructor
    · intro hj
      split at hj
      · rename_i hc
        simp only [places, List.mem_filter, List.mem_range] at hj
        obtain ⟨hj1, hj2⟩ := hj
        rw [List.getElem?_eq_getElem hj1] at hj2
        simp only [Option.any_some] at hj2
        have hY : b[j] ∈ a ++ b := mem_right (List.getElem_mem hj1)
        obtain ⟨c1, c2⟩ := hcong _ hY hj2
        refine ⟨a[i], b[j], rfl, List.getElem?_eq_getElem hj1, ?_, c1 ▸ hc.1, c2 ▸ hc.2⟩
        rw [L.symm _ hX _ hY]
        exact (isT_iff _).mp hj2
      · simp at hj
    · rintro ⟨x, y, hx, hy, he, hP1, hP2⟩
      simp only [Option.some.injEq] at hx
      subst hx
      have hY : y ∈ a ++ b := mem_right (List.mem_of_getElem? hy)
      have he' : isT (o.eq y a[i]) = true := by rw [L.symm _ hY _ hX, he]; rfl
      obtain ⟨c1, c2⟩ := hcong y hY he'
      rw [← c1, ← c2, ite_eq_left ⟨hP1, hP2⟩]
      simp only [places, List.mem_filter, List.mem_range]
      refine ⟨?_, by rw [hy]; exact he'⟩
      rcases List.getElem?_eq_some_iff.mp hy with ⟨h, _⟩
      exact h
  obtain ⟨i, j, k, hb, hA⟩ := (findLongestO_steps o s (setUp_incr S) alo ahi blo bhi).2 r r1 r2
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  have hik : i + k ≤ ahi := by omega
  have hjk : j + k ≤ bhi := by
    by_cases hk : k = 0
    · have := b6 hk; omega
    · exact b4 hk
  have toMost : ∀ (T : Nat → Py Bool) (C : Nat → Prop) (R : Py Best) (Q : Nat → Prop), (∀ t, ∃ c, T t = .ok c ∧ (c = true ↔ C t)) →
      After T R Q → ∃ n, Most C n ∧ Q n := by
    intro T C R Q hT hA
    obtain ⟨n, ⟨n1, n2⟩, _, n4⟩ := hA
    have hn : ¬C n := by
      obtain ⟨c, c1, c2⟩ := hT n
      intro h
      exact n2 (by rw [c1, c2.mpr h])
    refine ⟨n, ⟨fun t ht => ?_, hn⟩, n4 ?_⟩
    · obtain ⟨c, c1, c2⟩ := hT t
      rw [n1 t ht] at c1
      exact c2.mp (by simpa using c1.symm)
    · obtain ⟨c, c1, c2⟩ := hT n
      cases c with
      | true => exact absurd (c2.mp rfl) hn
      | false => exact c1
  have hL : ∀ (jk : Bool) (i j : Nat), i ≤ ahi → j ≤ bhi → ∀ t, ∃ c, leftC o s jk alo blo i j t = .ok c ∧
      (c = true ↔ left (SameAt o a b fun y => Junk o b g y = jk) i j t) := by
    intro jk i j hi hj t
    simp only [leftC, left]
    by_cases hc : alo < i - t ∧ blo < j - t
    · rw [ite_eq_left hc]
      obtain ⟨c, c1, c2⟩ := test_val L S jk (i - t - 1) (j - t - 1) (by omega) (by omega)
      exact ⟨c, c1, by rw [c2]; simp [hc.1, hc.2]⟩
    · rw [ite_eq_right hc]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => hc ⟨h.1, h.2.1⟩
  have hR : ∀ (jk : Bool) (i j k i' j' : Nat), i' = i + k → j' = j + k → ∀ t, ∃ c, rightC o s jk ahi bhi i j k t = .ok c ∧
      (c = true ↔ right (SameAt o a b fun y => Junk o b g y = jk) i' j' t) := by
    intro jk i j k i' j' hi hj t
    subst hi hj
    simp only [rightC, right, Nat.add_assoc]
    by_cases hc : i + (k + t) < ahi ∧ j + (k + t) < bhi
    · rw [ite_eq_left hc]
      obtain ⟨c, c1, c2⟩ := test_val L S jk (i + (k + t)) (j + (k + t)) (by omega) (by omega)
      exact ⟨c, c1, by rw [c2]; simp [hc.1, hc.2]⟩
    · rw [ite_eq_right hc]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact fun h => hc ⟨h.1, h.2.1⟩
  have most_le : ∀ (C : Nat → Nat → Prop) (i j n : Nat), alo ≤ i → blo ≤ j → Most (left C i j) n → alo ≤ i - n ∧ blo ≤ j - n ∧ n ≤ i ∧ n ≤ j := by
    intro C i j n hi hj hm
    cases n with
    | zero => omega
    | succ n =>
      have := hm.1 n (by omega)
      have h1 := this.1
      have h2 := this.2.1
      omega
  obtain ⟨p, p1, hA⟩ := toMost _ _ _ _ (hL false i j (by omega) (by omega)) hA
  have p2 := most_le _ _ _ _ b1 b3 p1
  obtain ⟨q, q1, hA⟩ := toMost _ _ _ _ (hR false (i - p) (j - p) (k + p) (i + k) (j + k) (by omega) (by omega)) hA
  obtain ⟨u, u1, hA⟩ := toMost _ _ _ _ (hL true (i - p) (j - p) (by omega) (by omega)) hA
  have u2 := most_le _ _ _ _ p2.1 p2.2.1 u1
  obtain ⟨v, v1, hA⟩ := toMost _ _ _ _ (hR true (i - p - u) (j - p - u) (k + p + q + u) (i + k + q) (j + k + q) (by omega) (by omega)) hA
  refine ⟨i, j, k, p, q, u, v, ⟨b1, hik, b3, hjk, ?_, b6, ?_⟩, p1, q1, u1, v1, hA⟩
  · intro t ht
    exact (rm (i + t) (j + t) (by omega) (by omega)).mp (b5 t ht)
  · intro i' j' k' c1 c2 c3 c4 c5 c6
    exact b7 i' j' k' c1 c2 c3 c4 c5 fun t ht => (rm (i' + t) (j' + t) (by omega) (by omega)).mpr (c6 t ht)

end PyLean.TextLibs.Difflib
