import PyLean.MathInt.FltTriple

/-!
# `math.sumprod`: the int path and its hand-over

`math_sumprod_impl` (Modules/mathmodule.c:2137-2347) starts on the C `long` path (:2207-2231).
At the first pair that path does not take, `finalize_int_path` (:2233-2250) adds `int_total`
to `total` with `PyNumber_Add` (so `total` becomes the int `int_total`), and the same pair goes
on to the float path (:2253), whose own total starts at `tl_zero`; at `finalize_flt_path`
(:2293-2310) `tl_to_d` of that total is added to the int `total` with `PyNumber_Add`, i.e.
`float(int_total) + tl_to_d(flt_total)` in C doubles.

`SumprodIntPath` pins every input of the shape "pairs the int path takes, then pairs the float
path takes, then the rest": the int total exactly, the value at the end, and the hand-over of
`int_total` (with or without float pairs after it) to the generic loop.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64

/-- The int path over pairs (mathmodule.c:2207-2231): `int_total` after it took every pair
starting from `t`, or `none` if it rejects one (or the lists differ in length). -/
def intRun : Int → List Arg → List Arg → Option Int
  | t, [], [] => some t
  | t, p :: ps, q :: qs =>
    match intStep t p q with
    | some t' => intRun t' ps qs
    | none => none
  | _, _, _ => none

/-- The sum of products of two int lists. -/
def intDot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + intDot as bs
  | _, _ => 0

/-- `math.sumprod(p, q)` from the int path through the float path to the generic loop
(mathmodule.c:2205-2326), for iterators that may raise at their end (`pe`, `qe`). Let the int
path take every pair of `ps`, `qs` (`intRun 0 ps qs = some t`; possibly none):

1. the int path is exact: `ps`, `qs` are exact ints `as`, `bs`, and `t = sum(a*b)` fits a C long;
2. at the end of the input: the iterators' error, else the int `t`;
3. followed by pairs the float path takes (`FltPairs`, at least one) with every new `hi`
   finite, to the end: the iterators' error, else the float `float(t) + tl_to_d(total)`
   (`PyLong_FromLong(int_total)` added to `0` at :2237-2245, then `PyNumber_Add` of that int and
   `PyFloat_FromDouble(tl_to_d(flt_total))` at :2297-2305, `float_add` converting the int with
   `PyLong_AsDouble`), with `total` the `tl_fma` fold from `tl_zero` over the converted doubles;
4. followed by pairs the float path takes (possibly none) with every new `hi` finite, then a pair
   `p`, `q` the float path does not keep (it does not take it, or the new `hi` is not finite,
   :2284), which the int path does not take either when no float pair came between
   (`intStep t p q = none`): the generic loop `total = total + p_i * q_i` (:2318-2326) restarts
   at `p`, `q` from the int `t` when no float pair came between, else from the float
   `float(t) + tl_to_d(total)`. -/
def SumprodIntPath : Prop :=
  (∀ ps qs t, intRun 0 ps qs = some t →
    LONG_MIN ≤ t ∧ t ≤ LONG_MAX ∧
    ∃ as bs : List Int, ps = as.map .int ∧ qs = bs.map .int ∧ as.length = bs.length ∧
      t = intDot as bs) ∧
  (∀ ps qs t (pe qe : Option PyExc), intRun 0 ps qs = some t →
    math_sumprod (.ok ⟨ps, pe⟩) (.ok ⟨qs, qe⟩) =
      match pe, qe with
      | some e, _ => .error e
      | none, some e => .error e
      | none, none => .ok (.int t)) ∧
  (∀ ps qs t (fs gs : List Arg) (xs ys : List F64) (pe qe : Option PyExc),
    intRun 0 ps qs = some t → FltPairs fs gs xs ys → xs ≠ [] → tlHiOk tl_zero xs ys →
    math_sumprod (.ok ⟨ps ++ fs, pe⟩) (.ok ⟨qs ++ gs, qe⟩) =
      match pe, qe with
      | some e, _ => .error e
      | none, some e => .error e
      | none, none => .ok (.float (x86Add (F64.ofInt t) (tl_to_d (tlFold tl_zero xs ys))))) ∧
  (∀ ps qs t (fs gs : List Arg) (xs ys : List F64) (p q : Arg) (rp rq : List Arg)
      (pe qe : Option PyExc),
    intRun 0 ps qs = some t → FltPairs fs gs xs ys → tlHiOk tl_zero xs ys →
    (xs = [] → intStep t p q = none) →
    (∀ x y, FltPair p q x y → (tl_fma x y (tlFold tl_zero xs ys)).hi.isFinite = false) →
    math_sumprod (.ok ⟨ps ++ fs ++ p :: rp, pe⟩) (.ok ⟨qs ++ gs ++ q :: rq, qe⟩) =
      genLoop pe qe
        (if xs.isEmpty then .int t
         else .float (x86Add (F64.ofInt t) (tl_to_d (tlFold tl_zero xs ys))))
        (p :: rp) (q :: rq))

/-! ## Proof -/

theorem intRun_exact : ∀ (ps qs : List Arg) (t0 t : Int), LONG_MIN ≤ t0 → t0 ≤ LONG_MAX →
    intRun t0 ps qs = some t →
    LONG_MIN ≤ t ∧ t ≤ LONG_MAX ∧
    ∃ as bs : List Int, ps = as.map .int ∧ qs = bs.map .int ∧ as.length = bs.length ∧
      t = t0 + intDot as bs
  | [], [], t0, t, h1, h2, h => by
    simp only [intRun, Option.some.injEq] at h
    subst h
    exact ⟨h1, h2, [], [], rfl, rfl, rfl, by simp [intDot]⟩
  | p :: ps, q :: qs, t0, t, h1, h2, h => by
    simp only [intRun] at h
    cases hs : intStep t0 p q with
    | none => rw [hs] at h; cases h
    | some t1 =>
      rw [hs] at h
      obtain ⟨a, b, rfl, rfl, ht1, r1, r2⟩ := intStep_some h1 h2 hs
      obtain ⟨k1, k2, as, bs, rfl, rfl, hl, ht⟩ := intRun_exact ps qs t1 t r1 r2 h
      refine ⟨k1, k2, a :: as, b :: bs, rfl, rfl, by simp [hl], ?_⟩
      simp only [intDot]; rw [ht, ht1, Int.add_assoc]
  | [], _ :: _, _, _, _, _, h => by simp [intRun] at h
  | _ :: _, [], _, _, _, _, h => by simp [intRun] at h

theorem intRun_len : ∀ (ps qs : List Arg) (t0 t : Int), intRun t0 ps qs = some t →
    (ps = [] ↔ qs = []) ∧ (ps = [] → t = t0)
  | [], [], _, _, h => by simp [intRun] at h; exact ⟨Iff.rfl, fun _ => h.symm⟩
  | _ :: _, _ :: _, _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp [intRun] at h
  | _ :: _, [], _, _, h => by simp [intRun] at h

/-- The int path over a prefix (mathmodule.c:2207-2231, `continue` at :2230). -/
theorem spLoop_int (pe qe : Option PyExc) (rp rq : List Arg) :
    ∀ (ps qs : List Arg) (st : SpState) (t : Int), st.intOn = true →
    intRun st.intTotal ps qs = some t →
    spLoop pe qe st (ps ++ rp) (qs ++ rq) =
      spLoop pe qe (if ps = [] then st else { st with intTotal := t, intUse := true }) rp rq
  | [], [], st, t, _, _ => by simp
  | p :: ps, q :: qs, st, t, hi, h => by
    simp only [intRun] at h
    cases hs : intStep st.intTotal p q with
    | none => rw [hs] at h; cases h
    | some t1 =>
      rw [hs] at h
      have hstep : spStep st p q = .ok { st with intTotal := t1, intUse := true } := by
        simp [spStep, hi, hs]
      rw [List.cons_append, List.cons_append, spLoop_cons, hstep]
      simp only
      rw [spLoop_int pe qe rp rq ps qs { st with intTotal := t1, intUse := true } t hi h]
      obtain ⟨hl, ht⟩ := intRun_len ps qs t1 t h
      by_cases hp : ps = []
      · have hq := hl.1 hp
        subst hp hq
        rw [ht rfl]; simp
      · simp [hp]
  | [], _ :: _, _, _, _, h => by simp [intRun] at h
  | _ :: _, [], _, _, _, h => by simp [intRun] at h

/-- The state after `finalize_int_path` (mathmodule.c:2233-2250): `total` is the int
`int_total`, the int path off, the float path untouched. -/
def afterInt (t : Int) : SpState := { SpState.init with total := .int t, intOn := false }

/-- The loop over the rest once the int path rejects its first pair (or the input ends): the
state of `afterInt`. -/
theorem spLoop_intExit (pe qe : Option PyExc) (ps qs rp rq : List Arg) (t : Int)
    (h : intRun 0 ps qs = some t)
    (hx : ∀ p q rp' rq', rp = p :: rp' → rq = q :: rq' → intStep t p q = none) :
    spLoop pe qe SpState.init (ps ++ rp) (qs ++ rq) = spLoop pe qe (afterInt t) rp rq := by
  rw [spLoop_int pe qe rp rq ps qs SpState.init t rfl h]
  have hfin : finInt (if ps = [] then SpState.init
      else { SpState.init with intTotal := t, intUse := true }) = .ok (afterInt t) := by
    by_cases hp : ps = []
    · have := (intRun_len ps qs 0 t h).2 hp
      subst this
      simp [hp, finInt, SpState.init, afterInt, pure, Except.pure]
    · simp [hp, finInt, SpState.init, afterInt, pyAddX_int, bind, Except.bind, pure, Except.pure]
  have hon : (if ps = [] then SpState.init
      else { SpState.init with intTotal := t, intUse := true }).intOn = true := by
    split <;> rfl
  have htot : (if ps = [] then SpState.init
      else { SpState.init with intTotal := t, intUse := true }).intTotal = t := by
    by_cases hp : ps = []
    · have := (intRun_len ps qs 0 t h).2 hp
      simp [hp, this, SpState.init]
    · simp [hp]
  generalize (if ps = [] then SpState.init
      else { SpState.init with intTotal := t, intUse := true }) = S at hfin hon htot
  cases rp with
  | nil =>
    cases rq with
    | nil =>
      have : spFinish S = spFinish (afterInt t) := by
        simp only [spFinish, hon, ↓reduceIte, hfin, bind, Except.bind]
        rfl
      simp only [spLoop, this]
    | cons q rq => rfl
  | cons p rp =>
    cases rq with
    | nil => rfl
    | cons q rq =>
      have hi := hx p q rp rq rfl rfl
      rw [spLoop_cons, spLoop_cons]
      have : spStep S p q = spStep (afterInt t) p q := by
        simp only [spStep, hon, ↓reduceIte, htot, hi, hfin, bind, Except.bind]
        rfl
      rw [this]

theorem afterFltInt_facts (t : Int) (xs ys : List F64) :
    (afterFlt (afterInt t) xs ys).intUse = false ∧ (afterFlt (afterInt t) xs ys).fltOn = true ∧
    (afterFlt (afterInt t) xs ys).intOn = false ∧
    (afterFlt (afterInt t) xs ys).total = .int t ∧
    (afterFlt (afterInt t) xs ys).fltTotal = tlFold tl_zero xs ys ∧
    (afterFlt (afterInt t) xs ys).fltUse = !xs.isEmpty := by
  cases xs <;> simp [afterFlt, afterInt, SpState.init, tlFold]

theorem pyAddX_long_float_eq {t : Int} (h1 : LONG_MIN ≤ t) (h2 : t ≤ LONG_MAX) (x : F64) :
    pyAddX (.int t) (.float x) = .ok (.float (x86Add (F64.ofInt t) x)) := by
  simp only [pyAddX, pyBinX, Ret.num, longAsDouble_long h1 h2, bind, Except.bind, pure,
    Except.pure]

theorem fltPairs_head {fs gs : List Arg} {xs ys : List F64} (h : FltPairs fs gs xs ys) (t : Int) :
    ∀ p q rp' rq', fs = p :: rp' → gs = q :: rq' → intStep t p q = none := by
  intro p q rp' rq' hf hg
  subst hf hg
  cases xs <;> cases ys <;> simp only [FltPairs] at h
  exact fltPair_intStep h.1 t

theorem fltPairs_nil {fs gs : List Arg} {xs ys : List F64} (h : FltPairs fs gs xs ys)
    (hx : xs = []) : fs = [] ∧ gs = [] := by
  subst hx
  cases fs <;> cases gs <;> cases ys <;> simp_all [FltPairs]

theorem sumprodIntPath_proven : SumprodIntPath := by
  refine ⟨fun ps qs t h => ?_, fun ps qs t pe qe h => ?_,
    fun ps qs t fs gs xs ys pe qe h hp hne hok => ?_,
    fun ps qs t fs gs xs ys p q rp rq pe qe h hp hok hx hnf => ?_⟩
  · obtain ⟨k1, k2, as, bs, h1, h2, h3, h4⟩ :=
      intRun_exact ps qs 0 t (by unfold LONG_MIN; omega) (by unfold LONG_MAX; omega) h
    exact ⟨k1, k2, as, bs, h1, h2, h3, by simpa using h4⟩
  · have e := spLoop_intExit pe qe ps qs [] [] t h (by intro _ _ _ _ h; cases h)
    simp only [List.append_nil] at e
    simp only [math_sumprod, bind, Except.bind]
    rw [e]
    have : spFinish (afterInt t) = .ok (.int t) := by
      simp [spFinish, afterInt, SpState.init, finFlt, pure, Except.pure, bind, Except.bind]
    cases pe <;> cases qe <;> simp [spLoop, this]
  · obtain ⟨k1, k2, -⟩ :=
      intRun_exact ps qs 0 t (by unfold LONG_MIN; omega) (by unfold LONG_MAX; omega) h
    have e := spLoop_intExit pe qe ps qs fs gs t h (fltPairs_head hp t)
    obtain ⟨hu, hf, -, ht, hT, hU⟩ := afterFltInt_facts t xs ys
    have hpre := spLoop_prefix pe qe [] [] fs gs xs ys (afterInt t) hp rfl rfl hok
    simp only [List.append_nil] at hpre
    have hfin := spFinish_flt (afterFlt (afterInt t) xs ys) hu hf
    have hne' : xs.isEmpty = false := by cases xs <;> simp_all
    rw [hU, hne', Bool.not_false, ht, hT] at hfin
    simp only [↓reduceIte, pyAddX_long_float_eq k1 k2] at hfin
    simp only [math_sumprod, bind, Except.bind]
    rw [e, hpre]
    cases pe <;> cases qe <;> simp [spLoop, hfin]
  · obtain ⟨k1, k2, -⟩ :=
      intRun_exact ps qs 0 t (by unfold LONG_MIN; omega) (by unfold LONG_MAX; omega) h
    have hhead : ∀ p' q' rp' rq', fs ++ p :: rp = p' :: rp' → gs ++ q :: rq = q' :: rq' →
        intStep t p' q' = none := by
      intro p' q' rp' rq' h1 h2
      cases xs with
      | nil =>
        obtain ⟨rfl, rfl⟩ := fltPairs_nil hp rfl
        simp only [List.nil_append, List.cons.injEq] at h1 h2
        rw [← h1.1, ← h2.1]; exact hx rfl
      | cons x xs' =>
        cases fs with
        | nil => cases gs <;> cases ys <;> simp [FltPairs] at hp
        | cons f fs' =>
          cases gs with
          | nil => cases ys <;> simp [FltPairs] at hp
          | cons g gs' =>
            simp only [List.cons_append, List.cons.injEq] at h1 h2
            rw [← h1.1, ← h2.1]
            exact fltPairs_head hp t f g fs' gs' rfl rfl
    have e := spLoop_intExit pe qe ps qs (fs ++ p :: rp) (gs ++ q :: rq) t h hhead
    have hpre := spLoop_prefix pe qe (p :: rp) (q :: rq) fs gs xs ys (afterInt t) hp rfl rfl hok
    obtain ⟨hu, hf, hI, ht, hT, hU⟩ := afterFltInt_facts t xs ys
    have hd : spFlt { afterFlt (afterInt t) xs ys with intOn := false } p q =
        (do spGeneric (← finFlt { afterFlt (afterInt t) xs ys with intOn := false }) p q) := by
      have hst : { afterFlt (afterInt t) xs ys with intOn := false } =
          afterFlt (afterInt t) xs ys := by
        cases xs <;> simp [afterFlt, afterInt]
      rw [hst]
      unfold spFlt
      rw [hf]
      simp only [↓reduceIte]
      cases ho : fltOperands p q with
      | none => rfl
      | some v =>
        obtain ⟨x, y⟩ := v
        have hpq := (fltOperands_iff p q x y).1 ho
        simp only [hT, hnf x y hpq]
        rfl
    have hh := spStep_handover hu hf (fun h' => by rw [hI] at h'; cases h') hd pe qe rp rq
    simp only [math_sumprod, bind, Except.bind]
    rw [List.append_assoc, List.append_assoc, e, hpre, hh, hU, ht, hT]
    cases xs with
    | nil => rfl
    | cons x xs' =>
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, pyAddX_long_float_eq k1 k2,
        Bool.false_eq_true]
      rfl

end PyLean.MathInt
