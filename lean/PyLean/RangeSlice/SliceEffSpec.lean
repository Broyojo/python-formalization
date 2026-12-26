import PyLean.RangeSlice.SliceEff

/-!
The exact outcomes of the functions of `SliceEff.lean`, written without them: `Then r R k` (CoreLibs/Functools/Eff.lean)
says that an exception of the operation `r` is the outcome `R`, in the state it leaves, and that `k` holds after a value.
Each statement fixes the outcome on every input and in every world (`SliceEffWrong.lean`).
-/

namespace PyLean.RangeSlice.SliceEff

open PyLean PyLean.BytesObj.Seq
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops then_run bind_run pure_run raise_run ite_run)

section
variable {σ β : Type}

/-! ### Conversions -/

/-- `R` starts with `operator.index(o)`, and goes on as `k` says with its value: an `int` is itself and runs nothing; without
`__index__` it is a `TypeError`; else `__index__` is called, once, and has to give an `int`, with a warning for a subclass. -/
def IndexThen (W : World σ) (o : Ref) (s : σ) (R : Py β × σ) (k : Int → σ → Prop) : Prop :=
  (∀ v, W.int? o = some v → k v s) ∧
  (W.int? o = none → W.hasIndex o s = false → R = (.error (notInteger (W.typeName o s)), s)) ∧
  (W.int? o = none → W.hasIndex o s = true → Then (W.index o s) R fun res s =>
    (∀ v, res = .exact v → k v s) ∧
    (∀ tp, res = .other tp → R = (.error (badIndex (W.typeName o s) tp), s)) ∧
    (∀ v tp, res = .sub v tp → Then (W.warn (subIndexText (W.typeName o s) tp) s) R fun _ s => k v s))

/-- `R` starts with the conversion of a part of a slice: `None` is `none` and runs nothing. -/
def PartThen (W : World σ) (o : Ref) (s : σ) (R : Py β × σ) (k : Option Int → σ → Prop) : Prop :=
  (o = W.none → k none s) ∧
  (o ≠ W.none → W.hasIndex o s = false → R = (.error sliceIdxErrLong, s)) ∧
  (o ≠ W.none → W.hasIndex o s = true → IndexThen W o s R fun v s => k (some v) s)

/-- Where an index `v` points in a sequence of length `n`, cut to `lo .. hi`. -/
def cut (n lo hi v : Int) : Int := max lo (min hi (if v < 0 then v + n else v))

/-- `start` for the step `c`: cut to `0 .. n`, or to `-1 .. n - 1` going backwards. -/
def startOf (n c : Int) : Option Int → Int
  | none => if c < 0 then n - 1 else 0
  | some v => if c < 0 then cut n (-1) (n - 1) v else cut n 0 n v

def stopOf (n c : Int) : Option Int → Int
  | none => if c < 0 then -1 else n
  | some v => if c < 0 then cut n (-1) (n - 1) v else cut n 0 n v

/-- The outcome of the conversion of the three parts for the length `n`: the step first, which may not be 0, then the start,
then the stop. -/
def LongThen (W : World σ) (r : SliceOf Ref) (n : Int) (s : σ) (R : Py (Int × Int × Int) × σ) : Prop :=
  PartThen W r.step s R fun c s =>
    (c = some 0 → R = (.error stepZeroErr, s)) ∧
    (c ≠ some 0 →
      PartThen W r.start s R fun a s => PartThen W r.stop s R fun b s =>
        R = (.ok (startOf n (c.getD 1) a, stopOf n (c.getD 1) b, c.getD 1), s))

/-- `n` is the length of a sequence (the comment at sliceobject.c:392-394: "Assumes that `len` is a nonnegative instance of
PyLong"). -/
def GetLongIs (f : {σ : Type} → World σ → SliceOf Ref → Int → EM σ (Int × Int × Int)) : Prop :=
  ∀ (σ : Type) (W : World σ) (r : SliceOf Ref) (n : Int) (s : σ), 0 ≤ n → LongThen W r n s (f W r n s)

def GetLongBody : Prop := GetLongIs getLongE

def IndicesIs (f : {σ : Type} → World σ → SliceOf Ref → Ref → EM σ (Int × Int × Int)) : Prop :=
  ∀ (σ : Type) (W : World σ) (r : SliceOf Ref) (len : Ref) (s : σ),
    IndexThen W len s (f W r len s) fun n s1 =>
      (n < 0 → f W r len s = (.error negLenErr, s1)) ∧
      (0 ≤ n → LongThen W r n s1 (f W r len s))

def IndicesBody : Prop := IndicesIs indicesE

theorem numberIndex_then {W : World σ} {o : Ref} {f : Int → EM σ β} {s : σ} {R : Py β × σ} {k : Int → σ → Prop}
    (hR : R = (numberIndexE W o >>= f) s) (h : ∀ v s', R = f v s' → k v s') : IndexThen W o s R k := by
  simp only [bind_run, numberIndexE] at hR
  refine ⟨fun v hv => h v s ?_, fun h1 h2 => ?_, fun h1 h2 => ⟨fun e s' he => ?_, fun res s' hr => ⟨?_, ?_, ?_⟩⟩⟩
  · simpa [hv] using hR
  · simpa [h1, h2] using hR
  · simpa [h1, h2, he] using hR
  · rintro v rfl
    exact h v s' (by simpa [h1, h2, hr] using hR)
  · rintro tp rfl
    simpa [h1, h2, hr] using hR
  · rintro v tp rfl
    refine ⟨fun e s2 he => ?_, fun _ s2 he => h v s2 ?_⟩
    · simpa [h1, h2, hr, he] using hR
    · simpa [h1, h2, hr, he] using hR

theorem evaluate_then {W : World σ} {o : Ref} {f : Int → EM σ β} {s : σ} {R : Py β × σ} {k : Option Int → σ → Prop}
    (ho : o ≠ W.none) (hR : R = (evaluateE W o >>= f) s) (h : ∀ v s', R = f v s' → k (some v) s') :
    PartThen W o s R k := by
  refine ⟨fun hn => absurd hn ho, fun _ hi => ?_, fun _ hi => numberIndex_then (f := f) ?_ h⟩
  · simpa [bind_run, evaluateE, hi] using hR
  · simpa [bind_run, evaluateE, hi] using hR

theorem part_none {W : World σ} {o : Ref} {s : σ} {R : Py β × σ} {k : Option Int → σ → Prop} (ho : o = W.none)
    (h : k none s) : PartThen W o s R k :=
  ⟨fun _ => h, fun hn => absurd ho hn, fun hn => absurd ho hn⟩

theorem bind_assoc_run {α γ : Type} (m : EM σ α) (f : α → EM σ β) (g : β → EM σ γ) :
    (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s
  simp only [bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem pure_bind_run {α : Type} (a : α) (f : α → EM σ β) : (pure a : EM σ α) >>= f = f a := rfl

/-- The part of `_PySlice_GetLongIndices` after the step. -/
def restE (W : World σ) (r : SliceOf Ref) (length step : Int) (neg : Bool) : EM σ (Int × Int × Int) := do
  let lower : Int := if neg then -1 else 0
  let upper : Int := if neg then length + lower else length
  let start ← boundE W r.start (if neg then upper else lower) length lower upper
  let stop ← boundE W r.stop (if neg then lower else upper) length lower upper
  return (start, stop, step)

theorem clip_eq (W : World σ) (o : Ref) (n lo hi : Int) (h : lo ≤ hi + 1) (hn : hi - n = -1 ∧ lo = -1 ∨ hi = n ∧ lo = 0)
    (h0 : 0 ≤ n) : clipE W o n lo hi = (evaluateE W o >>= fun x => pure (cut n lo hi x)) := by
  funext s
  simp only [clipE, bind_run]
  rcases evaluateE W o s with ⟨e | x, s'⟩
  · rfl
  · simp only [ite_run, pure_run, cut]
    split <;> split <;> (congr 2; omega)

theorem bound_then {W : World σ} {o : Ref} {n step dflt : Int} (h0 : 0 ≤ n) {f : Int → EM σ β} {s : σ} {R : Py β × σ}
    {pos : Option Int → Int} (hn : pos none = dflt)
    (hs : ∀ v, pos (some v) = if step < 0 then cut n (-1) (n - 1) v else cut n 0 n v)
    (hR : R = (boundE W o dflt n (if decide (step < 0) = true then -1 else 0)
      (if decide (step < 0) = true then n + (if decide (step < 0) = true then -1 else 0) else n) >>= f) s)
    {k : Option Int → σ → Prop} (h : ∀ a s', R = f (pos a) s' → k a s') : PartThen W o s R k := by
  by_cases ho : o = W.none
  · refine part_none ho (h none s ?_)
    rw [boundE, if_pos ho, pure_bind_run] at hR
    rw [hn]; exact hR
  · have hc : clipE W o n (if decide (step < 0) = true then -1 else 0)
        (if decide (step < 0) = true then n + (if decide (step < 0) = true then -1 else 0) else n) =
        (evaluateE W o >>= fun x => pure (pos (some x))) := by
      by_cases hs' : step < 0
      · simp only [hs, hs', decide_true, if_true]
        exact clip_eq W o n (-1) (n + -1) (by omega) (by omega) h0
      · simp only [hs, hs', decide_false, if_false, Bool.false_eq_true]
        exact clip_eq W o n 0 n (by omega) (by omega) h0
    rw [boundE, if_neg ho, hc, bind_assoc_run] at hR
    exact evaluate_then ho hR fun v s' hv => h _ _ hv

theorem rest_then (W : World σ) (r : SliceOf Ref) (n step : Int) (h0 : 0 ≤ n) (s : σ) (R : Py (Int × Int × Int) × σ)
    (hR : R = restE W r n step (decide (step < 0)) s) :
    PartThen W r.start s R fun a s => PartThen W r.stop s R fun b s =>
        R = (.ok (startOf n step a, stopOf n step b, step), s) := by
  refine bound_then h0 (pos := startOf n step) ?_ (fun v => rfl) hR fun a s1 h1 =>
    bound_then h0 (pos := stopOf n step) ?_ (fun v => rfl) h1 fun b s2 h2 => h2
  · by_cases hs : step < 0 <;> simp [startOf, hs]
    omega
  · by_cases hs : step < 0 <;> simp [stopOf, hs]

theorem getLong_then (W : World σ) (r : SliceOf Ref) (n : Int) (s : σ) (h0 : 0 ≤ n) : LongThen W r n s (getLongE W r n s) := by
  by_cases h : r.step = W.none
  · refine part_none h ⟨fun h => (nomatch h), fun _ => rest_then W r n 1 h0 s _ ?_⟩
    simp only [getLongE, if_pos h]
    rfl
  · have hR : getLongE W r n s = (evaluateE W r.step >>= fun step =>
        if step = 0 then raise stepZeroErr else restE W r n step (decide (step < 0))) s := by
      simp only [getLongE, if_neg h, bind_run]
      rcases evaluateE W r.step s with ⟨e | x, s'⟩
      · rfl
      · by_cases hx : x = 0 <;> simp only [hx, if_true, if_false] <;> rfl
    refine evaluate_then h hR fun v s' hv => ⟨fun h0 => ?_, fun hne => ?_⟩
    · cases h0; exact hv
    · have hne : v ≠ 0 := fun h => hne (by rw [h])
      rw [if_neg hne] at hv
      exact rest_then W r n v h0 s' _ hv

theorem getLongBody_proven : GetLongBody := fun _ W r n s h => getLong_then W r n s h

theorem indicesBody_proven : IndicesBody := by
  intro σ W r len s
  refine numberIndex_then (f := fun length => if length < 0 then raise negLenErr else getLongE W r length) rfl
    fun v s' hv => ⟨fun h => ?_, fun h => ?_⟩
  · rw [hv, if_pos h]; rfl
  · rw [hv, if_neg (by omega)]
    exact getLong_then W r v s' h

/-! ### `PySlice_GetIndices` -/

def Fits (v : Int) : Prop := -(2 ^ 63) ≤ v ∧ v < 2 ^ 63

instance (v : Int) : Decidable (Fits v) := inferInstanceAs (Decidable (_ ∧ _))

/-- The step that is written: an int that does not fit is -1. -/
def cStep (W : World σ) (o : Ref) : Int :=
  match W.int? o with
  | none => 1
  | some v => if Fits v then v else -1

/-- The start or stop that is written for a length `n`: `dflt` for `None`, and one that does not fit is `-1 + n`. -/
def cPos (W : World σ) (n dflt : Int) (o : Ref) : Int :=
  match W.int? o with
  | none => dflt
  | some v => if Fits v then (if v < 0 then v + n else v) else n - 1

/-- The exception that is left pending when these parts were converted. -/
def cExc (W : World σ) (l : List Ref) : Option PyExc :=
  if ∃ o ∈ l, ∃ v, W.int? o = some v ∧ ¬Fits v then some ssizeOverflow else none

/-- `None` or an `int`. -/
def Usable (W : World σ) (o : Ref) : Prop := o = W.none ∨ (W.int? o).isSome

/-- The whole outcome, for a length `0 <= n <= PY_SSIZE_T_MAX`, which is what the function takes. -/
def GetIndicesIs (f : {σ : Type} → World σ → SliceOf Ref → Int → COut) : Prop :=
  ∀ (σ : Type) (W : World σ) (r : SliceOf Ref) (n : Int), 0 ≤ n → n < 2 ^ 63 →
    let step := cStep W r.step
    let start := cPos W n (if step < 0 then n - 1 else 0) r.start
    let stop := cPos W n (if step < 0 then -1 else n) r.stop
    (¬Usable W r.step → f W r n = ⟨-1, none, none, none, none⟩) ∧
    (Usable W r.step → ¬Usable W r.start → f W r n = ⟨-1, cExc W [r.step], none, none, some step⟩) ∧
    (Usable W r.step → Usable W r.start → ¬Usable W r.stop →
      f W r n = ⟨-1, cExc W [r.step, r.start], some start, none, some step⟩) ∧
    (Usable W r.step → Usable W r.start → Usable W r.stop →
      f W r n = ⟨if stop ≤ n ∧ start < n ∧ step ≠ 0 then 0 else -1, cExc W [r.step, r.start, r.stop],
        some start, some stop, some step⟩)

def GetIndicesBody : Prop := GetIndicesIs getIndicesC

theorem usable_cases {W : World σ} {o : Ref} : (o = W.none ∧ W.int? o = none ∧ Usable W o) ∨
    (o ≠ W.none ∧ W.int? o = none ∧ ¬Usable W o) ∨ (∃ v, o ≠ W.none ∧ W.int? o = some v ∧ Usable W o) := by
  by_cases h : o = W.none
  · exact Or.inl ⟨h, h ▸ W.int_none, Or.inl h⟩
  · cases hv : W.int? o with
    | none => exact Or.inr (Or.inl ⟨h, rfl, by simp [Usable, h, hv]⟩)
    | some v => exact Or.inr (Or.inr ⟨v, h, rfl, by simp [Usable, hv]⟩)

theorem asSsizeC_fits (v : Int) : asSsizeC v = if Fits v then (v, none) else (-1, some ssizeOverflow) := by
  by_cases h : Fits v
  · rw [if_pos h, asSsizeC, if_pos (by unfold Fits at h; unfold ssizeMin ssizeMax; omega)]
  · rw [if_neg h, asSsizeC, if_neg (by unfold Fits at h; unfold ssizeMin ssizeMax; omega)]

theorem wrap_small (x : Int) (h1 : -(2 ^ 63) ≤ x) (h2 : x < 2 ^ 63) : wrap x = x := by
  unfold wrap two64 longMax
  split <;> omega

theorem getIndicesBody_proven : GetIndicesBody := by
  intro σ W r n h0 h1
  obtain ⟨a, b, c⟩ := r
  have un : Usable W W.none := Or.inl rfl
  have pos : ∀ v : Int, (if (asSsizeC v).1 < 0 then wrap ((asSsizeC v).1 + n) else (asSsizeC v).1) =
      if Fits v then (if v < 0 then v + n else v) else n - 1 := by
    intro v
    rw [asSsizeC_fits]
    by_cases hv : Fits v
    · simp only [if_pos hv]
      unfold Fits at hv
      split
      · exact wrap_small _ (by omega) (by omega)
      · rfl
    · simp only [if_neg hv]
      rw [if_pos (by omega), wrap_small _ (by omega) (by omega)]; omega
  have exc : ∀ v : Int, (asSsizeC v).2 = if Fits v then none else some ssizeOverflow := by
    intro v; rw [asSsizeC_fits]; split <;> rfl
  have stp : ∀ v : Int, (asSsizeC v).1 = if Fits v then v else -1 := by
    intro v; rw [asSsizeC_fits]; split <;> rfl
  have fin : ∀ (start stop step : Int) (e : Option PyExc), (if stop > n then (⟨-1, e, some start, some stop, some step⟩ : COut)
      else if start ≥ n then ⟨-1, e, some start, some stop, some step⟩ else if step = 0 then
      ⟨-1, e, some start, some stop, some step⟩ else ⟨0, e, some start, some stop, some step⟩) =
      ⟨if stop ≤ n ∧ start < n ∧ step ≠ 0 then 0 else -1, e, some start, some stop, some step⟩ := by
    intro start stop step e
    by_cases h1 : stop > n
    · rw [if_pos h1, if_neg (by omega)]
    · by_cases h2 : start ≥ n
      · rw [if_neg h1, if_pos h2, if_neg (by omega)]
      · by_cases h3 : step = 0
        · rw [if_neg h1, if_neg h2, if_pos h3, if_neg (by omega)]
        · rw [if_neg h1, if_neg h2, if_neg h3, if_pos (by omega)]
  rcases usable_cases (W := W) (o := c) with ⟨hc, ic, uc⟩ | ⟨hc, ic, uc⟩ | ⟨vc, hc, ic, uc⟩ <;>
  rcases usable_cases (W := W) (o := a) with ⟨ha, ia, ua⟩ | ⟨ha, ia, ua⟩ | ⟨va, ha, ia, ua⟩ <;>
  rcases usable_cases (W := W) (o := b) with ⟨hb, ib, ub⟩ | ⟨hb, ib, ub⟩ | ⟨vb, hb, ib, ub⟩ <;>
    simp only [uc, ua, ub, un, not_true_eq_false, not_false_eq_true, false_implies, true_implies, true_and, and_true,
      getIndicesC, fin, hc, ha, hb, if_true, if_false, Option.map_some, Option.map_none, cStep, cPos, cExc, ic, ia, ib,
      pos, W.int_none, COut.mk.injEq, implies_true] <;>
    (try refine ⟨?_, ?_⟩) <;>
    simp [W.int_none, ic, ia, ib, un, stp, exc] <;>
    (try by_cases f1 : Fits vc) <;> (try by_cases f2 : Fits va) <;> (try by_cases f3 : Fits vb) <;>
    (try simp [*])

/-! ### `slice_richcompare` -/

/-- `R` starts with the test whether `x` and `y` are equal, as containers do it: an object is equal to itself; else the truth
of what `x == y` gives. -/
def EqThen (W : World σ) (x y : Ref) (s : σ) (R : Py β × σ) (k : Bool → σ → Prop) : Prop :=
  (x = y → k true s) ∧
  (x ≠ y → Then (W.rich .eq x y s) R fun res s => Then (W.truth res s) R k)

/-- `x` and `y` are the first parts that are not equal, and decide. -/
def Decides (W : World σ) (op : Op) (x y : Ref) (s : σ) (R : Py Ref × σ) : Prop :=
  (op = .eq → R = (.ok W.fls, s)) ∧
  (op = .ne → R = (.ok W.tru, s)) ∧
  (op ≠ .eq → op ≠ .ne → R = W.rich op x y s)

def RichIs (f : {σ : Type} → World σ → Ref → Ref → Op → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : World σ) (v w : Ref) (op : Op) (s : σ),
    ((W.slice? v = none ∨ W.slice? w = none) → f W v w op s = (.ok W.notImplemented, s)) ∧
    ∀ a b, W.slice? v = some a → W.slice? w = some b →
      let R := f W v w op s
      (v = w → R = (.ok (if op = .eq ∨ op = .le ∨ op = .ge then W.tru else W.fls), s)) ∧
      (v ≠ w →
        EqThen W a.start b.start s R fun e s =>
          (e = false → Decides W op a.start b.start s R) ∧
          (e = true → EqThen W a.stop b.stop s R fun e s =>
            (e = false → Decides W op a.stop b.stop s R) ∧
            (e = true → EqThen W a.step b.step s R fun e s =>
              (e = false → Decides W op a.step b.step s R) ∧
              (e = true → R = (.ok (if op = .eq ∨ op = .le ∨ op = .ge then W.tru else W.fls), s)))))

def RichBody : Prop := RichIs richcompareE

theorem eqBool_run (W : World σ) (x y : Ref) (s : σ) : eqBoolE W x y s =
    if x = y then (.ok true, s) else (W.rich .eq x y >>= W.truth) s := by
  by_cases h : x = y
  · simp only [eqBoolE, if_pos h]; rfl
  · simp only [eqBoolE, if_neg h]
    show (W.rich .eq x y >>= _) s = _
    simp only [bind_run]
    rcases W.rich .eq x y s with ⟨e | r, s'⟩
    · rfl
    · by_cases ht : r = W.tru
      · subst ht
        simp only [if_true, W.truth_tru]
        try rfl
      · by_cases hf : r = W.fls
        · subst hf
          simp only [if_neg ht, if_true, W.truth_fls]
          try rfl
        · simp only [if_neg ht, if_neg hf]
          try rfl

theorem eqBool_then {W : World σ} {x y : Ref} {f : Bool → EM σ β} {s : σ} {R : Py β × σ} {k : Bool → σ → Prop}
    (hR : R = (eqBoolE W x y >>= f) s) (h : ∀ b s', R = f b s' → k b s') : EqThen W x y s R k := by
  rw [bind_run, eqBool_run] at hR
  refine ⟨fun hxy => h _ _ ?_, fun hxy => ?_⟩
  · simpa [hxy] using hR
  · rw [if_neg hxy] at hR
    refine ⟨fun e s' he => ?_, fun res s' hr => ⟨fun e s2 he => ?_, fun b s2 hb => h b s2 ?_⟩⟩
    · simpa [bind_run, he] using hR
    · simpa [bind_run, hr, he] using hR
    · simpa [bind_run, hr, hb] using hR

theorem cmp_step {W : World σ} {op : Op} {x y : Ref} {l : List (Ref × Ref)} {s : σ} {R : Py Ref × σ} {k : σ → Prop}
    (hR : R = tupleCmpE W op ((x, y) :: l) s) (h : ∀ s', R = tupleCmpE W op l s' → k s') :
    EqThen W x y s R fun e s => (e = false → Decides W op x y s R) ∧ (e = true → k s) := by
  refine eqBool_then (f := fun b => if b = true then tupleCmpE W op l else differE W op x y) hR fun b s' hb => ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact hb
    · rintro rfl; exact hb
    · intro h1 h2
      cases op
      · exact hb
      · exact hb
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hb
      · exact hb
  · rintro rfl
    exact h s' hb

theorem richBody_proven : RichBody := by
  intro σ W v w op s
  refine ⟨fun h => ?_, fun a b ha hb => ⟨fun hvw => ?_, fun hvw => ?_⟩⟩
  · show richcompareE W v w op s = _
    rcases h with h | h
    · simp only [richcompareE, h]; rfl
    · simp only [richcompareE, h]; cases W.slice? v <;> rfl
  · show richcompareE W v w op s = _
    simp only [richcompareE, ha, hb, if_pos hvw]
    cases op <;> rfl
  · have hR : richcompareE W v w op s =
        tupleCmpE W op [(a.start, b.start), (a.stop, b.stop), (a.step, b.step)] s := by
      simp only [richcompareE, ha, hb, if_neg hvw]
    refine cmp_step hR fun s1 h1 => cmp_step h1 fun s2 h2 => cmp_step h2 fun s3 h3 => h3.trans ?_
    cases op <;> rfl

/-! ### `slice_hash` -/

/-- One round of the hash, in the arithmetic of integers modulo `2 ** 64`: add the hash of the part times the second prime,
rotate left by 31 bits, multiply by the first prime. -/
def roundOf (acc h : Int) : Int :=
  let x := (acc + h * 14029467366897019727) % 2 ^ 64
  (x * 2 ^ 31 % 2 ^ 64 + x / 2 ^ 33) * 11400714785074694791 % 2 ^ 64

/-- The hash of a slice whose parts have the hashes `a`, `b` and `c`. -/
def hashOf (a b c : Int) : Int :=
  let acc := roundOf (roundOf (roundOf 2870177450012600261 a) b) c
  if acc = 2 ^ 64 - 1 then 1546275796 else if acc < 2 ^ 63 then acc else acc - 2 ^ 64

def HashIs (f : {σ : Type} → World σ → SliceOf Ref → EM σ Int) : Prop :=
  ∀ (σ : Type) (W : World σ) (r : SliceOf Ref) (s : σ),
    Then (W.hash r.start s) (f W r s) fun a s1 => Then (W.hash r.stop s1) (f W r s) fun b s2 =>
      Then (W.hash r.step s2) (f W r s) fun c s3 => f W r s = (.ok (hashOf a b c), s3)

def HashBody : Prop := HashIs hashE

theorem rotate_eq (x : Nat) (h : x < 2 ^ 64) : xxRotate x = x * 2 ^ 31 % 2 ^ 64 + x / 2 ^ 33 := by
  unfold xxRotate U64
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 : x * 2 ^ 31 % 2 ^ 64 = 2 ^ 31 * (x % 2 ^ 33) := by omega
  have h2 : x / 2 ^ 33 < 2 ^ 31 := by omega
  rw [h1, Nat.two_pow_add_eq_or_of_lt h2]

theorem round_eq (acc : Nat) (h : Int) : (hashRound acc (toUhash h) : Int) = roundOf acc h := by
  have hx : ((((acc + toUhash h * XXP2) % U64 : Nat)) : Int) = (acc + h * 14029467366897019727) % 2 ^ 64 := by
    unfold toUhash XXP2 U64
    omega
  have hlt : (acc + toUhash h * XXP2) % U64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  unfold hashRound roundOf
  simp only
  rw [rotate_eq _ hlt, ← hx]
  unfold XXP1 U64
  omega

theorem uhash_ne {h : Int} (h1 : -(2 ^ 63) ≤ h ∧ h < 2 ^ 63 ∧ h ≠ -1) : toUhash h ≠ U64 - 1 := by
  unfold toUhash U64
  omega

theorem hashPart_then {W : World σ} {o : Ref} {acc : Nat} {f : Nat → EM σ β} {s : σ} {R : Py β × σ} {k : Int → σ → Prop}
    (hR : R = (hashPartE W o acc >>= f) s) (h : ∀ v s', R = f (hashRound acc (toUhash v)) s' → k v s') :
    Then (W.hash o s) R k := by
  refine ⟨fun e s' he => ?_, fun v s' hv => h v s' ?_⟩
  · simpa [bind_run, hashPartE, he] using hR
  · have := uhash_ne (W.hash_range _ _ _ _ hv)
    simpa [bind_run, hashPartE, hv, ite_run, this, pure_run] using hR

theorem hashBody_proven : HashBody := by
  intro σ W r s
  refine hashPart_then rfl fun a s1 h1 => hashPart_then h1 fun b s2 h2 => hashPart_then h2 fun c s3 h3 => h3.trans ?_
  have e' : (hashRound (hashRound (hashRound XXP5 (toUhash a)) (toUhash b)) (toUhash c) : Int) =
      roundOf (roundOf (roundOf 2870177450012600261 a) b) c := by
    rw [round_eq, round_eq, round_eq]; rfl
  generalize hashRound (hashRound (hashRound XXP5 (toUhash a)) (toUhash b)) (toUhash c) = acc at e'
  unfold hashOf
  rw [← e', ite_run]
  have hU : U64 = 2 ^ 64 := rfl
  by_cases h1 : acc = U64 - 1
  · rw [if_pos h1, if_pos (by omega)]; rfl
  · rw [if_neg h1, if_neg (by omega), pure_run, toHash]
    by_cases h2 : acc ≥ 2 ^ 63
    · rw [if_pos h2, if_neg (by omega)]; rfl
    · rw [if_neg h2, if_pos (by omega)]

end

end PyLean.RangeSlice.SliceEff
