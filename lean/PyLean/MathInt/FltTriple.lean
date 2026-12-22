import PyLean.MathInt.FltEft

/-!
# Triple-length arithmetic and the float path of `math.sumprod`

`tl_fma` (Modules/mathmodule.c:171-180) adds the exact product `x*y` (from `dl_mul`) to a
running `(hi, lo, tiny)` with three `dl_sum`s; `tl_to_d` (:182-187) folds the total back to one
double. Using the error-free transformations of `FltEft`:

* `TlFmaExact`: away from overflow and underflow, `hi + lo` gains exactly `x*y` minus two
  doubles `e1`, `e2`, and those are what `tiny` accumulates, in that order, by float addition;
  `hi` itself is `fl(hi + fl(x*y))`.
* `TlToDExact`: `tl_to_d` is `fl(fl(tiny + l) + h)` with `h + l == hi + lo` exactly.
* `SumprodFloatPath`: for exact floats, `math_sumprod_impl` (:2137-2347) keeps the triple-length
  total while every new `hi` is finite and returns `0 + tl_to_d(total)` (`PyNumber_Add` with the
  int start); with the hypotheses of `TlFmaExact` at every step the total satisfies
  `hi + lo + sum(es) == sum(x_i*y_i)` exactly and `tiny` is the left-to-right float sum of `es`.
* `SumprodFloatNoNaN` (refuted): the `isfinite(new_flt_total.hi)` check (:2283) does not keep
  the path finite: `sumprod([-3 * 2**970, DBL_MAX], [1.0, 1.0])` is `nan`.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

theorem rnd_abs_le {q : Rat} (hf : (ofRat q).isFinite = true) : Rat.abs (rnd q) ≤ 2 * Rat.abs q := by
  have hn := rnd_nearest hf rep_zero
  rw [show q - 0 = q by grind] at hn
  have := abs_sub_ge (rnd q) q
  rw [show rnd q - q = -(q - rnd q) by grind, abs_neg] at this
  grind

theorem err_le {q : Rat} (hf : (ofRat q).isFinite = true) : Rat.abs (q - rnd q) ≤ Rat.abs q := by
  have hn := rnd_nearest hf rep_zero
  rwa [show q - 0 = q by grind] at hn

/-- `tl_fma(x, y, total)` for finite doubles and a finite `total.hi`, `total.lo`, when the
product's error is a double (the exponents of the lowest set bits of `x` and `y` sum to at least
`-1074`) and `|hi| + 2|lo| + 4|x*y|` is below the overflow limit: the new `hi` is
`fl(hi + fl(x*y))`, the new `hi` and `lo` are finite, and for two finite doubles `e1`, `e2`
(the errors `r1.lo`, `r2.lo`) `new.hi + new.lo + e1 + e2 == hi + lo + x*y` exactly and
`new.tiny == (tiny + e1) + e2` in C arithmetic. -/
def TlFmaExact : Prop :=
  ∀ (x y : F64) (T : TripleLength), x.isFinite = true → y.isFinite = true →
    T.hi.isFinite = true → T.lo.isFinite = true →
    -1074 ≤ x.lsbExp + y.lsbExp →
    Rat.abs T.hi.toRat + 2 * Rat.abs T.lo.toRat + 4 * Rat.abs (x.toRat * y.toRat) < overflowLimit →
    (tl_fma x y T).hi = F64.add T.hi (F64.mul x y) ∧
    (tl_fma x y T).hi.isFinite = true ∧ (tl_fma x y T).lo.isFinite = true ∧
    ∃ e1 e2 : F64, e1.isFinite = true ∧ e2.isFinite = true ∧
      (tl_fma x y T).hi.toRat + (tl_fma x y T).lo.toRat + e1.toRat + e2.toRat =
        T.hi.toRat + T.lo.toRat + x.toRat * y.toRat ∧
      (tl_fma x y T).tiny = x86Add (x86Add T.tiny e1) e2

theorem tlFmaExact_proven : TlFmaExact := by
  intro x y T fx fy fh fl hk hb
  have a1 := abs_nonneg T.hi.toRat
  have a2 := abs_nonneg T.lo.toRat
  have a3 := abs_nonneg (x.toRat * y.toRat)
  have hxy : Rat.abs (x.toRat * y.toRat) < overflowLimit := by grind
  obtain ⟨m1, m2, _⟩ := mul_facts fx fy
  have fq := fin_of hxy
  have fz : (F64.mul x y).isFinite = true := by rw [m2]; exact fq
  obtain ⟨_, hmul, _⟩ := dlMulExact_proven x y fx fy
  obtain ⟨fzz, vzz, _, hex⟩ := hmul fz
  have hpr := hex hk
  -- bounds on the two halves of the product
  have bz : Rat.abs (F64.mul x y).toRat ≤ 2 * Rat.abs (x.toRat * y.toRat) := by
    rw [m1]; exact rnd_abs_le fq
  have bzz : Rat.abs (dl_mul x y).lo.toRat ≤ Rat.abs (x.toRat * y.toRat) := by
    have : (dl_mul x y).lo.toRat = x.toRat * y.toRat - (F64.mul x y).toRat := by
      have : (dl_mul x y).hi = F64.mul x y := rfl
      rw [this] at hpr; grind
    rw [this, m1]; exact err_le fq
  have hhi : (dl_mul x y).hi = F64.mul x y := rfl
  have fz' : (dl_mul x y).hi.isFinite = true := by rw [hhi]; exact fz
  -- `sm = dl_sum(total.hi, pr.hi)`
  obtain ⟨esm, fsm, fsml, vsm⟩ := dlSumExact_proven T.hi (dl_mul x y).hi fh fz'
    (by rw [hhi]; grind)
  -- `r1 = dl_sum(total.lo, pr.lo)`
  obtain ⟨er1, fr1, fr1l, vr1⟩ := dlSumExact_proven T.lo (dl_mul x y).lo fl fzz (by grind)
  -- bounds for `r2`
  have bsml : Rat.abs (dl_sum T.hi (dl_mul x y).hi).lo.toRat ≤ Rat.abs (F64.mul x y).toRat := by
    have hs : (dl_sum T.hi (dl_mul x y).hi).hi = F64.add T.hi (dl_mul x y).hi := esm
    obtain ⟨s1, s2⟩ := add_facts fh fz'
    have fS : (ofRat (T.hi.toRat + (dl_mul x y).hi.toRat)).isFinite = true := by
      rw [← s2, ← hs]; exact fsm
    obtain ⟨_, _, eB⟩ := add_err (toRat_rep fh) (toRat_rep fz') fS
    have : (dl_sum T.hi (dl_mul x y).hi).lo.toRat =
        T.hi.toRat + (dl_mul x y).hi.toRat - rnd (T.hi.toRat + (dl_mul x y).hi.toRat) := by
      rw [← s1, ← hs]; grind
    rw [this, ← hhi]; exact eB
  have br1 : Rat.abs (dl_sum T.lo (dl_mul x y).lo).hi.toRat ≤
      2 * (Rat.abs T.lo.toRat + Rat.abs (x.toRat * y.toRat)) := by
    have hs : (dl_sum T.lo (dl_mul x y).lo).hi = F64.add T.lo (dl_mul x y).lo := er1
    obtain ⟨s1, s2⟩ := add_facts fl fzz
    have fS : (ofRat (T.lo.toRat + (dl_mul x y).lo.toRat)).isFinite = true := by
      rw [← s2, ← hs]; exact fr1
    have := rnd_abs_le fS
    have := abs_add_le T.lo.toRat (dl_mul x y).lo.toRat
    rw [hs, s1]; grind
  obtain ⟨_, fr2, fr2l, vr2⟩ := dlSumExact_proven (dl_sum T.lo (dl_mul x y).lo).hi
    (dl_sum T.hi (dl_mul x y).hi).lo fr1 fsml (by grind)
  refine ⟨esm, fsm, fr2, (dl_sum T.lo (dl_mul x y).lo).lo, (dl_sum (dl_sum T.lo (dl_mul x y).lo).hi
    (dl_sum T.hi (dl_mul x y).hi).lo).lo, fr1l, fr2l, ?_, rfl⟩
  simp only [tl_fma]
  rw [hhi] at hpr vsm
  grind

/-- `tl_to_d(total)` for a finite `hi` and `lo` with `|lo| + |hi|` below the overflow limit:
`fl(fl(tiny + l) + h)` where `h = fl(lo + hi)` and `l` is finite with `h + l == hi + lo`
exactly. -/
def TlToDExact : Prop :=
  ∀ T : TripleLength, T.hi.isFinite = true → T.lo.isFinite = true →
    Rat.abs T.lo.toRat + Rat.abs T.hi.toRat < overflowLimit →
    ∃ h l : F64, h = F64.add T.lo T.hi ∧ h.isFinite = true ∧ l.isFinite = true ∧
      h.toRat + l.toRat = T.hi.toRat + T.lo.toRat ∧
      tl_to_d T = x86Add (x86Add T.tiny l) h

theorem tlToDExact_proven : TlToDExact := by
  intro T fh fl hb
  obtain ⟨e, f1, f2, v⟩ := dlSumExact_proven T.lo T.hi fl fh hb
  exact ⟨_, _, e, f1, f2, by rw [v]; grind, rfl⟩

/-! ## The float path of `math_sumprod_impl` -/

/-- The triple-length total after the pairs of `xs` and `ys`, from `T`. -/
def tlFold : TripleLength → List F64 → List F64 → TripleLength
  | T, x :: xs, y :: ys => tlFold (tl_fma x y T) xs ys
  | T, _, _ => T

/-- Every new `hi` along the way is finite (the check at mathmodule.c:2283). -/
def tlHiOk : TripleLength → List F64 → List F64 → Prop
  | T, x :: xs, y :: ys => (tl_fma x y T).hi.isFinite = true ∧ tlHiOk (tl_fma x y T) xs ys
  | _, _, _ => True

/-- The hypotheses of `TlFmaExact` at every step. -/
def tlCond : TripleLength → List F64 → List F64 → Prop
  | T, x :: xs, y :: ys =>
    (x.isFinite = true ∧ y.isFinite = true ∧ -1074 ≤ x.lsbExp + y.lsbExp ∧
      Rat.abs T.hi.toRat + 2 * Rat.abs T.lo.toRat + 4 * Rat.abs (x.toRat * y.toRat) < overflowLimit) ∧
    tlCond (tl_fma x y T) xs ys
  | _, _, _ => True

/-- The sum of the products, exactly. -/
def dotQ : List F64 → List F64 → Rat
  | x :: xs, y :: ys => x.toRat * y.toRat + dotQ xs ys
  | _, _ => 0

/-- `math.sumprod(p, q)` on two lists of exact floats of the same nonzero length.

* While every new `hi` is finite, the result is `0 + tl_to_d(total)` (`PyNumber_Add` of the
  int start and the float total, mathmodule.c:2293-2310) with `total` the `tl_fma` fold.
* When the hypotheses of `TlFmaExact` hold at every step, the fold's `hi` and `lo` are finite and
  `hi + lo + sum(es) == sum(p_i * q_i)` exactly for finite doubles `es` whose left-to-right float
  sum starting at `0.0` is `tiny`. -/
def SumprodFloatPath : Prop :=
  ∀ xs ys : List F64, xs.length = ys.length → xs ≠ [] →
    (tlHiOk tl_zero xs ys →
      math_sumprod (.ok ⟨xs.map .float, none⟩) (.ok ⟨ys.map .float, none⟩) =
        pyAddX (.int 0) (.float (tl_to_d (tlFold tl_zero xs ys)))) ∧
    (tlCond tl_zero xs ys →
      (tlFold tl_zero xs ys).hi.isFinite = true ∧ (tlFold tl_zero xs ys).lo.isFinite = true ∧
      ∃ es : List F64, (∀ e ∈ es, e.isFinite = true) ∧
        (tlFold tl_zero xs ys).hi.toRat + (tlFold tl_zero xs ys).lo.toRat +
          (es.map (·.toRat)).sum = dotQ xs ys ∧
        (tlFold tl_zero xs ys).tiny = es.foldl x86Add c0)

theorem spFinish_flt (st : SpState) (hu : st.intUse = false) (hf : st.fltOn = true) :
    spFinish st = if st.fltUse then pyAddX st.total (.float (tl_to_d st.fltTotal)) else .ok st.total := by
  unfold spFinish
  cases hi : st.intOn <;> cases hu2 : st.fltUse <;>
    simp only [hi, hu, hf, hu2, finInt, finFlt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      bind, Except.bind] <;>
    (try cases pyAddX st.total (.float (tl_to_d st.fltTotal))) <;> rfl

theorem spLoop_flt : ∀ (xs ys : List F64) (st : SpState), xs.length = ys.length →
    st.intUse = false → st.fltOn = true → tlHiOk st.fltTotal xs ys →
    spLoop none none st (xs.map .float) (ys.map .float) =
      if st.fltUse || !xs.isEmpty then pyAddX st.total (.float (tl_to_d (tlFold st.fltTotal xs ys)))
      else .ok st.total
  | [], [], st, _, hu, hf, _ => by
    simp only [List.map_nil, spLoop, List.isEmpty_nil, Bool.not_true, Bool.or_false]
    rw [spFinish_flt st hu hf]; rfl
  | x :: xs, y :: ys, st, hl, hu, hf, ⟨hok, hrest⟩ => by
    have hst : spStep st (.float x) (.float y) =
        .ok { st with intOn := false, fltTotal := tl_fma x y st.fltTotal, fltUse := true } := by
      unfold spStep
      cases hi : st.intOn
      · simp only [Bool.false_eq_true, ↓reduceIte, spFlt, hf, fltOperands, hok]
        cases st; simp_all
      · simp only [↓reduceIte, intStep, finInt, hu, Bool.false_eq_true, pure, Except.pure, bind,
          Except.bind, spFlt, hf, fltOperands, hok]
    simp only [List.map_cons, spLoop, hst, bind, Except.bind]
    rw [spLoop_flt xs ys { st with intOn := false, fltTotal := tl_fma x y st.fltTotal, fltUse := true }
      (by simpa using hl) hu hf hrest]
    simp [tlFold]
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl

theorem tlCond_fold : ∀ (xs ys : List F64) (T : TripleLength) (es0 : List F64),
    T.hi.isFinite = true → T.lo.isFinite = true → (∀ e ∈ es0, e.isFinite = true) →
    T.tiny = es0.foldl x86Add c0 → tlCond T xs ys →
    (tlFold T xs ys).hi.isFinite = true ∧ (tlFold T xs ys).lo.isFinite = true ∧
      ∃ es : List F64, (∀ e ∈ es, e.isFinite = true) ∧
        (tlFold T xs ys).hi.toRat + (tlFold T xs ys).lo.toRat + (es.map (·.toRat)).sum =
          T.hi.toRat + T.lo.toRat + (es0.map (·.toRat)).sum + dotQ xs ys ∧
        (tlFold T xs ys).tiny = es.foldl x86Add c0
  | x :: xs, y :: ys, T, es0, fh, fl, fe, ht, ⟨⟨fx, fy, hk, hb⟩, hrest⟩ => by
    obtain ⟨_, fh', fl', e1, e2, f1, f2, v, vt⟩ := tlFmaExact_proven x y T fx fy fh fl hk hb
    have fe' : ∀ e ∈ es0 ++ [e1, e2], e.isFinite = true := by
      intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at he
      rcases he with h | h | h | h
      · exact fe e h
      · rw [h]; exact f1
      · rw [h]; exact f2
      · exact absurd h (by simp)
    have ht' : (tl_fma x y T).tiny = (es0 ++ [e1, e2]).foldl x86Add c0 := by
      rw [vt, List.foldl_append, ← ht]; rfl
    obtain ⟨a, b, es, c, d, e⟩ := tlCond_fold xs ys (tl_fma x y T) (es0 ++ [e1, e2]) fh' fl' fe' ht' hrest
    refine ⟨a, b, es, c, ?_, e⟩
    simp only [tlFold, dotQ]
    rw [d]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    grind
  | [], _, T, es0, fh, fl, fe, ht, _ => by
    refine ⟨fh, fl, es0, fe, ?_, ht⟩
    simp only [tlFold, dotQ]; grind
  | _ :: _, [], T, es0, fh, fl, fe, ht, _ => by
    refine ⟨fh, fl, es0, fe, ?_, ht⟩
    simp only [tlFold, dotQ]; grind

theorem sumprodFloatPath_proven : SumprodFloatPath := by
  intro xs ys hl hne
  refine ⟨fun hok => ?_, fun hc => ?_⟩
  · have := spLoop_flt xs ys SpState.init hl rfl rfl hok
    have hne' : xs.isEmpty = false := by cases xs <;> simp_all
    simp only [hne', Bool.not_false, Bool.or_true, ↓reduceIte] at this
    simp only [math_sumprod, bind, Except.bind]
    exact this
  · have := tlCond_fold xs ys tl_zero [] (by decide +kernel) (by decide +kernel) (by simp)
      (by rfl) hc
    obtain ⟨a, b, es, c, d, e⟩ := this
    refine ⟨a, b, es, c, ?_, e⟩
    rw [d]
    have : tl_zero.hi.toRat = 0 ∧ tl_zero.lo.toRat = 0 := by decide +kernel
    rw [this.1, this.2]; simp only [List.map_nil, List.sum_nil]; grind

/-- The broad reading of the float path: for exact floats, whenever every new `hi` is finite
(the only check, mathmodule.c:2283), `math.sumprod` returns a non-NaN float. Refuted by
`sumprod([-3 * 2**970, DBL_MAX], [1.0, 1.0])`: `hi` is the finite `fl(a + b)`, but `dl_sum`'s
`z = x - a` overflows (`DlSumFiniteLo`), so `lo` is a NaN that `tl_to_d` returns, while the
exact sum rounds to the finite `(2**53 - 2) * 2**971`, which `sum` and `fsum` return. -/
def SumprodFloatNoNaN : Prop :=
  ∀ xs ys : List F64, xs.length = ys.length → xs ≠ [] → (∀ x ∈ xs ++ ys, x.isFinite = true) →
    tlHiOk tl_zero xs ys →
    ∃ r, math_sumprod (.ok ⟨xs.map .float, none⟩) (.ok ⟨ys.map .float, none⟩) = .ok (.float r) ∧
      r.isNaN = false

theorem sumprodFloatNoNaN_refuted : ¬SumprodFloatNoNaN := by
  intro h
  have hok : tlHiOk tl_zero [tsA, tsB] [F64.one, F64.one] := by
    simp only [tlHiOk]; exact ⟨by decide +kernel, by decide +kernel, trivial⟩
  obtain ⟨r, hr, hn⟩ := h [tsA, tsB] [F64.one, F64.one] rfl (by simp)
    (by intro x hx; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hx
        rcases hx with rfl | rfl | rfl | rfl | h
        all_goals first | decide +kernel | exact absurd h (by simp))
    hok
  have hv := (sumprodFloatPath_proven [tsA, tsB] [F64.one, F64.one] rfl (by simp)).1 hok
  rw [hv] at hr
  have e0 : PyLong_AsDouble 0 = .ok (F64.ofInt 0) := by
    unfold PyLong_AsDouble; simp only [show (F64.ofInt 0).isInf = false by decide +kernel]; rfl
  have e : ∀ V, pyAddX (.int 0) (.float V) = .ok (.float (x86Add (F64.ofInt 0) V)) := by
    intro V; simp only [pyAddX, pyBinX, Ret.num, e0, bind, Except.bind, pure, Except.pure]
  rw [e] at hr
  injection hr with hr
  injection hr with hr
  subst hr
  revert hn
  decide +kernel

end PyLean.MathInt
