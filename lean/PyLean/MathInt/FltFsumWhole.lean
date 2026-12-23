import PyLean.MathInt.FltFsumPaths
import PyLean.MathInt.FltGammaWhole

/-!
# `math.fsum`, the whole body

`math_fsum` (Modules/mathmodule.c:1280-1396) first calls `PyObject_GetIter(seq)` and returns
NULL if it fails (:1290-1292). It then keeps a list of partials `p[0..n)`. For each item it runs
`ASSIGN_DOUBLE` (:1305: exact float as is, exact int by `PyLong_AsDouble`, else
`PyFloat_AsDouble`, i.e. `__float__`, then `__index__`), and the loop at :1309-1320 adds `x`
into every partial with the swap `if (fabs(x) < fabs(y))` and the three operations
`hi = x + y; yr = hi - x; lo = y - yr`, keeping each nonzero `lo` and appending the final `x`
when nonzero (:1322-1343). With the swap that is Dekker's Fast2Sum, so each step is error-free:
whenever no `OverflowError('intermediate overflow in fsum')` is raised, the partials are finite
nonzero doubles whose exact sum is the exact sum of the items so far. The end (:1347-1385) is
`fsum_tail_c`, a line-by-line transcription (special values, the top-down `sum_exact` that stops
at the first inexact addition, the half-even correction); concrete witnesses pin each of its
branches against CPython 3.15.2.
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

/-- A double from its bits, as an exact `float` item. -/
abbrev fb (b : Nat) : Arg := .float (F64.ofBits b)

/-- `math.fsum`, the whole body (mathmodule.c:1280-1396).

* `PyObject_GetIter(seq)` failing (:1290-1292): a non-iterable raises
  `TypeError("'<tp_name cut to 200 bytes>' object is not iterable")`, an `__iter__` that raises
  propagates its exception, an `__iter__` returning a non-iterator raises
  `TypeError('<T>.__iter__() must return an iterator, not <R>')`.
* An item that fails `ASSIGN_DOUBLE` (:1305, :1393-1395) after finite floats whose processing did
  not raise: its exception is raised, whatever follows. `ASSIGN_DOUBLE` tries `__float__` first
  (its exception wins even when `__index__` exists), then `__index__`, else
  `TypeError('must be real number, not <tp_name>')`.
* Finite floats: if processing them raises, it is `OverflowError('intermediate overflow in
  fsum')` or `MemoryError('math.fsum partials')` and `math.fsum` raises it; otherwise the partials
  left are finite nonzero doubles whose exact sum equals the exact sum of the items, the special
  sums are untouched, and `math.fsum` raises the iterator's exception if there is one and
  otherwise returns `fsum_tail_c` (the C transcription of :1347-1385) of those partials, for
  every value `lo` holds on entry.
* Witnesses, each checked with `float.hex` on python3 3.15.2: the half-even correction applied
  (`fsum([1e-16, 1.0, 1e16])` is `0x1.1c37937e08001p+53`, one ulp above the uncorrected sum),
  refused by the sign test (`fsum([1.0, 2**-53, -2**-200])` is `1.0`), refused by `y == yr`
  (`fsum([1.0, -1.5*2**-55, -2**-200])` is `1.0`), the top-down sum with cancellation
  (`fsum([1.0, 1e100, 1.0, -1e100])` is `2.0`), `fsum([-0.0])` and `fsum([])` are `+0.0`,
  `ValueError('-inf + inf in fsum')`, `OverflowError('intermediate overflow in fsum')`, `inf`,
  and the iterator's exception after the items.

All of it holds for every NaN choice `na` of the platform's `+` that satisfies `NanRule` (the
IEEE-754 guarantee that the result is a NaN); the special-value results, NaN sign and payload
included, are stated in `FsumPaths`. -/
def FsumWhole : Prop := ∀ na : NaNPick, NanRule na →
  -- PyObject_GetIter, :1290-1292
  (∀ tp : String, math_fsum na (.noIter tp) =
      .error (.typeError s!"'{tpNameCut 200 tp}' object is not iterable")) ∧
  (∀ e : PyExc, math_fsum na (.iterRaises e) = .error e) ∧
  (∀ fq r : String, math_fsum na (.iterBad fq r) =
      .error (.typeError s!"{fq}.__iter__() must return an iterator, not {r}")) ∧
  math_fsum na (.noIter "int") = .error (.typeError "'int' object is not iterable") ∧
  -- ASSIGN_DOUBLE failing, :1305
  (∀ (xs : List F64) (st : FsumSt), xs.foldlM (fsumStep na) ({} : FsumSt) = .ok st →
    ∀ (o : Arg) (rest : List Arg) (err : Option PyExc) (ex : PyExc), assignDouble o = .error ex →
      math_fsum na (.iter ⟨xs.map .float ++ o :: rest, err⟩) = .error ex) ∧
  (∀ ty fq e di fl ce tr, assignDouble (.other ty fq (some (.error e)) di fl ce tr) = .error e) ∧
  (∀ ty fq e fl ce tr, assignDouble (.other ty fq none (some (.error e)) fl ce tr) = .error e) ∧
  (∀ ty fq fl ce tr, assignDouble (.other ty fq none none fl ce tr) =
      .error (.typeError s!"must be real number, not {tpNameCut 50 ty}")) ∧
  -- finite floats: the partials loop, then the transcribed end
  (∀ (xs : List F64), (∀ x ∈ xs, x.isFinite = true) → ∀ err : Option PyExc,
    (∀ e, xs.foldlM (fsumStep na) ({} : FsumSt) = .error e →
      isStepErr e = true ∧ math_fsum na (.iter ⟨xs.map .float, err⟩) = .error e) ∧
    (∀ st, xs.foldlM (fsumStep na) ({} : FsumSt) = .ok st →
      PartOk st.p ∧ qsum st.p = qsum xs ∧ st.special_sum = c0 ∧ st.inf_sum = c0 ∧
      ∀ lo : F64, math_fsum na (.iter ⟨xs.map .float, err⟩) =
        (match err with
         | some e => .error e
         | none => fsum_tail_c st.special_sum st.inf_sum st.p lo))) ∧
  -- witnesses (CPython 3.15.2, float.hex)
  math_fsum na (.iter ⟨[fb 0x3c9cd2b297d889bc, fb 0x3ff0000000000000, fb 0x4341c37937e08000], none⟩) =
    .ok (F64.ofBits 0x4341c37937e08001) ∧
  math_fsum na (.iter ⟨[fb 0x3ff0000000000000, fb 0x3ca0000000000000, fb 0xb370000000000000], none⟩) =
    .ok (F64.ofBits 0x3ff0000000000000) ∧
  math_fsum na (.iter ⟨[fb 0x3ff0000000000000, fb 0xbc88000000000000, fb 0xb370000000000000], none⟩) =
    .ok (F64.ofBits 0x3ff0000000000000) ∧
  math_fsum na (.iter ⟨[fb 0x3ff0000000000000, fb 0x54b249ad2594c37d, fb 0x3ff0000000000000,
      fb 0xd4b249ad2594c37d], none⟩) = .ok (F64.ofBits 0x4000000000000000) ∧
  math_fsum na (.iter ⟨[fb 0x8000000000000000], none⟩) = .ok (F64.ofBits 0) ∧
  math_fsum na (.iter ⟨[], none⟩) = .ok (F64.ofBits 0) ∧
  math_fsum na (.iter ⟨[fb 0x7ff0000000000000, fb 0xfff0000000000000], none⟩) =
    .error (.valueError "-inf + inf in fsum") ∧
  math_fsum na (.iter ⟨[fb 0x7fe1ccf385ebc8a0, fb 0x7fe1ccf385ebc8a0], none⟩) =
    .error (.overflowError "intermediate overflow in fsum") ∧
  math_fsum na (.iter ⟨[fb 0x7ff0000000000000, fb 0x3ff0000000000000], none⟩) =
    .ok (F64.ofBits 0x7ff0000000000000) ∧
  math_fsum na (.iter ⟨[fb 0x3ff0000000000000], some (.valueError "iter boom")⟩) =
    .error (.valueError "iter boom")

/-! ## The end does not read the stale `lo` -/

/-- `lo` on entry to the end is left over from the partials loop; it is overwritten by the first
pass of the `while` loop, and when that loop does not run `n == 0` and the half-even test
`n > 0 && ...` (:1376) short-circuits, so the value never matters. -/
theorem fsum_tail_c_lo (ss is : F64) (p : List F64) (lo : F64) :
    fsum_tail_c ss is p lo = fsum_tail_c ss is p c0 := by
  unfold fsum_tail_c
  split
  · rfl
  · split
    · generalize p.length - 1 = n
      generalize p.getD n c0 = hi
      cases n with
      | zero => simp [fsumWhile]
      | succ k => rfl
    · rfl

theorem math_fsum_iter (na : NaNPick) (it : It) : math_fsum na (.iter it) = fsumIter na it := rfl

/-- A result computed with the pod's NaN choice that is not a NaN is the result for every NaN
choice satisfying `NanRule` (`fsum_indep`). -/
theorem fsum_wit {na : NaNPick} (hna : NanRule na) {seq : Seq} {v : Py F64}
    (h : math_fsum podNa seq = v) (hv : ∀ x, v = .ok x → x.isNaN = false) : math_fsum na seq = v := by
  have r := fsum_indep hna podNa_rule seq
  rw [h] at r
  cases v with
  | error e =>
    cases hm : math_fsum na seq with
    | error e' => rw [hm] at r; exact congrArg Except.error r
    | ok _ => rw [hm] at r; cases r
  | ok x =>
    cases hm : math_fsum na seq with
    | error _ => rw [hm] at r; cases r
    | ok y =>
      rw [hm] at r
      rcases r with rfl | ⟨_, b⟩
      · rfl
      · rw [hv x rfl] at b; cases b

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

theorem fsumStep_exact {na : NaNPick} {st st' : FsumSt} {x : F64} (hx : x.isFinite = true) (hp : PartOk st.p)
    (h : fsumStep na st x = .ok st') :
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

theorem fold_exact {na : NaNPick} : ∀ (xs : List F64) (st st' : FsumSt), (∀ x ∈ xs, x.isFinite = true) →
    PartOk st.p → xs.foldlM (fsumStep na) st = .ok st' →
    PartOk st'.p ∧ qsum st'.p = qsum xs + qsum st.p ∧ st'.special_sum = st.special_sum ∧
      st'.inf_sum = st.inf_sum
  | [], st, st', _, hp, h => by
    simp only [List.foldlM, pure, Except.pure] at h
    cases h; exact ⟨hp, by rw [qsum_nil]; grind, rfl, rfl⟩
  | x :: xs, st, st', hf, hp, h => by
    simp only [List.foldlM, bind, Except.bind] at h
    cases h1 : fsumStep na st x with
    | error e => rw [h1] at h; cases h
    | ok s1 =>
      rw [h1] at h
      obtain ⟨p1, q1, s1a, s1b⟩ := fsumStep_exact (hf x (by simp)) hp h1
      obtain ⟨p2, q2, s2a, s2b⟩ := fold_exact xs s1 st' (fun y hy => hf y (by simp [hy])) p1 h
      refine ⟨p2, ?_, by rw [s2a, s1a], by rw [s2b, s1b]⟩
      rw [q2, q1, qsum_cons]; grind

theorem fold_floats {na : NaNPick} : ∀ (xs : List F64) (st : FsumSt),
    (xs.map Arg.float).foldlM (fsumF na) st = xs.foldlM (fsumStep na) st
  | [], _ => rfl
  | x :: xs, st => by
    simp only [List.map_cons, List.foldlM, fsumF, assignDouble_eq', asDouble, bind, Except.bind]
    cases fsumStep na st x with
    | error e => rfl
    | ok s => exact fold_floats xs s

theorem fsumWhole_proven : FsumWhole := by
  intro na hna
  have W := fun {seq : Seq} {v : Py F64} (h : math_fsum podNa seq = v)
      (hv : ∀ x, v = .ok x → x.isNaN = false) => fsum_wit hna h hv
  refine ⟨fun tp => rfl, fun e => rfl, fun fq r => rfl,
    W (by decide +kernel) (fun _ h => by cases h),
    fun xs st hst o rest err ex ho => ?_, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun xs hf err => ?_,
    W (by decide +kernel) (fun _ h => by cases h; decide +kernel),
    W (by decide +kernel) (fun _ h => by cases h; decide +kernel),
    W (by decide +kernel) (fun _ h => by cases h; decide +kernel),
    W (by decide +kernel) (fun _ h => by cases h; decide +kernel),
    W (by decide +kernel) (fun _ h => by cases h; decide +kernel),
    W (by decide +kernel) (fun _ h => by cases h; decide +kernel),
    W (by decide +kernel) (fun _ h => by cases h),
    W (by decide +kernel) (fun _ h => by cases h),
    W (by decide +kernel) (fun _ h => by cases h; decide +kernel),
    W (by decide +kernel) (fun _ h => by cases h)⟩
  · rw [math_fsum_iter, fsumIter_eq, List.foldlM_append, fold_floats, hst]
    simp only [bind, Except.bind, List.foldlM_cons, fsumF, ho]
  · refine ⟨fun e he => ⟨?_, ?_⟩, fun st hst => ?_⟩
    · exact fold_err xs {} e (by rw [fold_floats]; exact he)
    · rw [math_fsum_iter, fsumIter_eq, fold_floats, he]; rfl
    · obtain ⟨p1, q1, s1, s2⟩ := fold_exact xs {} st hf (fun _ h => by cases h) hst
      refine ⟨p1, by rw [q1, qsum_nil]; grind, s1, s2, fun lo => ?_⟩
      rw [fsum_tail_c_lo, math_fsum_iter, fsumIter_eq, fold_floats, hst]
      cases err <;> rfl

end PyLean.MathInt
