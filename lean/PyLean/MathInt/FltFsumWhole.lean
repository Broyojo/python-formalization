import PyLean.MathInt.FltFsumPaths
import PyLean.MathInt.FltGammaWhole

/-!
# `math.fsum` over finite floats: the partials are exact

`math_fsum` (Modules/mathmodule.c:1280-1396) keeps a list of partials `p[0..n)`. For each item
`x`, the loop at :1309-1320 adds `x` into every partial with the swap `if (fabs(x) < fabs(y))`
and the three operations `hi = x + y; yr = hi - x; lo = y - yr`, keeping each nonzero `lo` and
appending the final `x` when nonzero (:1322-1343). With the swap that is Dekker's Fast2Sum, so
each step is error-free: whenever no `OverflowError('intermediate overflow in fsum')` is raised,
the partials are finite nonzero doubles whose exact sum is the exact sum of the items so far.
The end of `math_fsum` (`fsumEnd`, :1347-1385) then reads the result off the partials.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-- The exact sum of a list of doubles. -/
def qsum (l : List F64) : Rat := (l.map F64.toRat).sum

theorem qsum_nil : qsum [] = 0 := rfl
theorem qsum_cons (x : F64) (l : List F64) : qsum (x :: l) = x.toRat + qsum l := by
  simp [qsum]
theorem qsum_append (a b : List F64) : qsum (a ++ b) = qsum a + qsum b := by
  simp [qsum, List.sum_append]
theorem qsum_reverse (l : List F64) : qsum l.reverse = qsum l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, qsum_append, ih, qsum_cons, qsum_cons, qsum_nil]; grind

/-- A partial as `math_fsum` keeps it: finite and nonzero. -/
def PartOk (l : List F64) : Prop := ∀ p ∈ l, p.isFinite = true ∧ p.toRat ≠ 0

/-- `math.fsum` over a list of finite floats (the iterator's own exception `err` after them).

* If processing the items raises, it is `OverflowError('intermediate overflow in fsum')` or
  `MemoryError('math.fsum partials')`, and `math.fsum` raises it.
* Otherwise the partials left are finite nonzero doubles whose exact sum equals the exact sum of
  the items (the inner loop at :1309-1320 with its swap loses nothing), the special sums are
  untouched, and `math.fsum` raises `err` if there is one and otherwise returns `fsumEnd` of
  that state: the top-down `sum_exact` and the half-even correction of :1355-1385. -/
def FsumWhole : Prop :=
  ∀ (xs : List F64), (∀ x ∈ xs, x.isFinite = true) → ∀ err : Option PyExc,
    (∀ e, xs.foldlM fsumStep ({} : FsumSt) = .error e →
      isStepErr e = true ∧ math_fsum ⟨xs.map .float, err⟩ = .error e) ∧
    (∀ st, xs.foldlM fsumStep ({} : FsumSt) = .ok st →
      PartOk st.p ∧ qsum st.p = qsum xs ∧ st.special_sum = c0 ∧ st.inf_sum = c0 ∧
      math_fsum ⟨xs.map .float, err⟩ = (match err with | some e => .error e | none => fsumEnd st))

/-! ## One addition into the partials -/

theorem abs_le_of_not_lt {x y : F64} (fx : x.isFinite = true) (fy : y.isFinite = true)
    (h : F64.lt (F64.abs x) (F64.abs y) = false) : Rat.abs y.toRat ≤ Rat.abs x.toRat := by
  rw [lt_of_finite (by rw [abs_isFinite]; exact fx) (by rw [abs_isFinite]; exact fy), abs_toRat,
    abs_toRat] at h
  simp only [decide_eq_false_iff_not] at h
  grind

theorem abs_lt_of_lt {x y : F64} (fx : x.isFinite = true) (fy : y.isFinite = true)
    (h : F64.lt (F64.abs x) (F64.abs y) = true) : Rat.abs x.toRat < Rat.abs y.toRat := by
  rw [lt_of_finite (by rw [abs_isFinite]; exact fx) (by rw [abs_isFinite]; exact fy), abs_toRat,
    abs_toRat] at h
  simpa using h

/-- Fast2Sum as the loop writes it: `hi = a + b; yr = hi - a; lo = b - yr` with `|b| <= |a|` and
`hi` finite gives `hi + lo == a + b` exactly, `lo` finite. -/
theorem fast2sum_loop {a b : F64} (fa : a.isFinite = true) (fb : b.isFinite = true)
    (hab : Rat.abs b.toRat ≤ Rat.abs a.toRat) (fh : (F64.add a b).isFinite = true) :
    (F64.sub b (F64.sub (F64.add a b) a)).isFinite = true ∧
    (F64.add a b).toRat + (F64.sub b (F64.sub (F64.add a b) a)).toRat = a.toRat + b.toRat := by
  obtain ⟨h1, h2⟩ := add_facts fa fb
  have fS : (ofRat (a.toRat + b.toRat)).isFinite = true := by rw [← h2]; exact fh
  obtain ⟨r1, b1⟩ := fts (toRat_rep fa) (toRat_rep fb) hab fS
  obtain ⟨eR, _, eB⟩ := add_err (toRat_rep fa) (toRat_rep fb) fS
  obtain ⟨fyr, vyr⟩ := sub_exact fh fa (by rw [h1]; exact r1)
    (by rw [h1]; have := abs_toRat_lt fa; grind)
  rw [h1] at vyr
  obtain ⟨flo, vlo⟩ := sub_exact fb fyr
    (by rw [vyr, show b.toRat - (rnd (a.toRat + b.toRat) - a.toRat) =
      a.toRat + b.toRat - rnd (a.toRat + b.toRat) by grind]; exact eR)
    (by rw [vyr, show b.toRat - (rnd (a.toRat + b.toRat) - a.toRat) =
      a.toRat + b.toRat - rnd (a.toRat + b.toRat) by grind]; have := abs_toRat_lt fb; grind)
  refine ⟨flo, ?_⟩
  rw [vlo, vyr, h1]; grind

theorem partOk_rev {acc : List F64} (h : PartOk acc) : PartOk acc.reverse :=
  fun p hp => h p (List.mem_reverse.1 hp)

theorem fsumInner_exact : ∀ (ps acc : List F64) (x : F64), x.isFinite = true →
    (∀ p ∈ ps, p.isFinite = true) → PartOk acc → (fsumInner x ps acc).1.isFinite = true →
    PartOk (fsumInner x ps acc).2 ∧
      (fsumInner x ps acc).1.toRat + qsum (fsumInner x ps acc).2 = x.toRat + qsum ps + qsum acc
  | [], acc, x, _, _, hacc, _ => by
    simp only [fsumInner]
    exact ⟨partOk_rev hacc, by rw [qsum_reverse, qsum_nil]; grind⟩
  | y :: ys, acc, x, fx, hps, hacc, hfin => by
    have fy : y.isFinite = true := hps y (by simp)
    have hys : ∀ p ∈ ys, p.isFinite = true := fun p h => hps p (by simp [h])
    -- the swap: `a` has the larger magnitude
    obtain ⟨a, b, hswap, fa, fb, hab, hsum⟩ : ∃ a b : F64,
        (if F64.lt (F64.abs x) (F64.abs y) then (y, x) else (x, y)) = (a, b) ∧
        a.isFinite = true ∧ b.isFinite = true ∧ Rat.abs b.toRat ≤ Rat.abs a.toRat ∧
        a.toRat + b.toRat = x.toRat + y.toRat := by
      cases hl : F64.lt (F64.abs x) (F64.abs y)
      · exact ⟨x, y, by simp, fx, fy, abs_le_of_not_lt fx fy hl, rfl⟩
      · exact ⟨y, x, by simp, fy, fx, Rat.le_of_lt (abs_lt_of_lt fx fy hl), by grind⟩
    unfold fsumInner at hfin ⊢
    rw [hswap] at hfin ⊢
    dsimp only at hfin ⊢
    have fh : (F64.add a b).isFinite = true := by
      cases h : (F64.add a b).isFinite
      · rw [fsumInner_nonfinite _ _ _ h] at hfin; cases hfin
      · rfl
    obtain ⟨flo, vlo⟩ := fast2sum_loop fa fb hab fh
    generalize F64.sub b (F64.sub (F64.add a b) a) = lo at flo vlo hfin ⊢
    generalize F64.add a b = hi at fh flo vlo hfin ⊢
    have heq : F64.eq lo c0 = decide (lo.toRat = 0) := by
      rw [eq_of_finite flo c0_facts.1, c0_facts.2.2.1]
    by_cases h0 : lo.toRat = 0
    · simp only [heq, h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
      obtain ⟨p1, p2⟩ := fsumInner_exact ys acc hi fh hys hacc hfin
      refine ⟨p1, ?_⟩
      rw [p2, qsum_cons]; grind
    · simp only [heq, h0, decide_false, Bool.not_false, ↓reduceIte] at hfin ⊢
      have hacc' : PartOk (lo :: acc) := by
        intro p hp
        rcases List.mem_cons.1 hp with h | h
        · subst h; exact ⟨flo, h0⟩
        · exact hacc p h
      obtain ⟨p1, p2⟩ := fsumInner_exact ys (lo :: acc) hi fh hys hacc' hfin
      refine ⟨p1, ?_⟩
      rw [p2, qsum_cons, qsum_cons]; grind

theorem fsumStep_exact {st st' : FsumSt} {x : F64} (hx : x.isFinite = true) (hp : PartOk st.p)
    (h : fsumStep st x = .ok st') :
    PartOk st'.p ∧ qsum st'.p = x.toRat + qsum st.p ∧ st'.special_sum = st.special_sum ∧
      st'.inf_sum = st.inf_sum := by
  have hps : ∀ p ∈ st.p, p.isFinite = true := fun p h => (hp p h).1
  obtain ⟨hs1, hs2⟩ := fsumStep_finite hx h
  unfold fsumStep at h
  have key := fsumInner_exact st.p [] x hx hps (fun _ h => by cases h)
  generalize fsumInner x st.p [] = r at h key
  obtain ⟨x', ps⟩ := r
  simp only [qsum_nil, Rat.add_zero] at h key
  by_cases hz : isZeroC x' = true
  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h
    have hz' : x'.isZero = true := by rwa [isZeroC_eq] at hz
    have fx' : x'.isFinite = true := isFinite_of_isZero hz'
    obtain ⟨p1, p2⟩ := key fx'
    rw [toRat_of_isZero hz'] at p2
    exact ⟨p1, by simp only; grind, hs1, hs2⟩
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.not_false, ↓reduceIte] at h
    by_cases hf : x'.isFinite = true
    · obtain ⟨p1, p2⟩ := key hf
      have hne : x'.toRat ≠ 0 := by
        intro h0; rw [isZeroC_eq, (isZero_iff_toRat hf).2 h0] at hz; cases hz
      have hok : PartOk (ps ++ [x']) := by
        intro p hp
        rcases List.mem_append.1 hp with h | h
        · exact p1 p h
        · simp at h; subst h; exact ⟨hf, hne⟩
      have hsum : qsum (ps ++ [x']) = x.toRat + qsum st.p := by
        rw [qsum_append, qsum_cons, qsum_nil]; grind
      simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · cases h; exact ⟨hok, hsum, hs1, hs2⟩
        · cases h
      · cases h; exact ⟨hok, hsum, hs1, hs2⟩
    · simp only [Bool.not_eq_true] at hf
      simp [hf, hx] at h

theorem fold_exact : ∀ (xs : List F64) (st st' : FsumSt), (∀ x ∈ xs, x.isFinite = true) →
    PartOk st.p → xs.foldlM fsumStep st = .ok st' →
    PartOk st'.p ∧ qsum st'.p = qsum xs + qsum st.p ∧ st'.special_sum = st.special_sum ∧
      st'.inf_sum = st.inf_sum
  | [], st, st', _, hp, h => by
    simp only [List.foldlM, pure, Except.pure] at h
    cases h; exact ⟨hp, by rw [qsum_nil]; grind, rfl, rfl⟩
  | x :: xs, st, st', hf, hp, h => by
    simp only [List.foldlM, bind, Except.bind] at h
    cases h1 : fsumStep st x with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨p1, q1, s1a, s1b⟩ := fsumStep_exact (hf x (by simp)) hp h1
      obtain ⟨p2, q2, s2a, s2b⟩ := fold_exact xs s1 st' (fun y hy => hf y (by simp [hy])) p1 h
      refine ⟨p2, ?_, by rw [s2a, s1a], by rw [s2b, s1b]⟩
      rw [q2, q1, qsum_cons]; grind

theorem fold_floats : ∀ (xs : List F64) (st : FsumSt),
    (xs.map Arg.float).foldlM fsumF st = xs.foldlM fsumStep st
  | [], _ => rfl
  | x :: xs, st => by
    simp only [List.map_cons, List.foldlM, fsumF, assignDouble_eq', asDouble, bind, Except.bind]
    cases fsumStep st x with
    | error e => rfl
    | ok s => exact fold_floats xs s

theorem fsumWhole_proven : FsumWhole := by
  intro xs hf err
  refine ⟨fun e he => ⟨?_, ?_⟩, fun st hst => ?_⟩
  · exact fold_err xs {} e (by rw [fold_floats]; exact he)
  · rw [math_fsum_eq, fold_floats, he]; rfl
  · obtain ⟨p1, q1, s1, s2⟩ := fold_exact xs {} st hf (fun _ h => by cases h) hst
    refine ⟨p1, by rw [q1, qsum_nil]; grind, s1, s2, ?_⟩
    rw [math_fsum_eq, fold_floats, hst]
    cases err <;> rfl

end PyLean.MathInt
