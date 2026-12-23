import PyLean.MathInt.FltOpen
import PyLean.MathInt.FltNext
import PyLean.MathInt.FltLogProps
import PyLean.MathInt.FltMinMax

/-!
# Properties: the failure and special-value paths of `math.fsum`

`math_fsum` (Modules/mathmodule.c:1280-1396) converts each item as it is reached
(`ASSIGN_DOUBLE`), so an item that fails to convert, or the iterator's own exception, is raised
only if processing the items before it did not raise first (`OverflowError("intermediate
overflow in fsum")`, or `MemoryError` from `_fsum_realloc`). Non-finite items are summed apart
(`special_sum`, `inf_sum`, :1323-1338) and decide the result: `ValueError("-inf + inf in fsum")`
when both infinities occur (:1347-1350), else `special_sum` itself (:1351-1352): a NaN when a NaN
occurs, whose sign and payload are the platform's choice for `+` (`NaNPick`), else the infinity.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-- The step `math_fsum` folds over the items. -/
abbrev fsumF (na : NaNPick) (st : FsumSt) (item : Arg) : Py FsumSt := do
  fsumStep na st (← assignDouble item)

/-- The exceptions processing an item can raise. -/
def isStepErr (e : PyExc) : Bool :=
  e == .overflowError "intermediate overflow in fsum" || e == .named "MemoryError" "math.fsum partials"

/-- `special_sum` at the end, as C computes it: `0.0`, then `special_sum += xsave` (:1336) for
each non-finite item in order, with the platform's `+`. -/
def specFold (na : NaNPick) (xs : List F64) : F64 :=
  (xs.filter (fun x => !x.isFinite)).foldl (cAdd na) c0

/-- Two doubles that are equal or both NaN. -/
def NaNEq (a b : F64) : Prop := a = b ∨ (a.isNaN = true ∧ b.isNaN = true)

/-- Two results that are the same exception, or doubles equal up to which NaN. -/
def PyNaNEq : Py F64 → Py F64 → Prop
  | .ok a, .ok b => NaNEq a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- `math.fsum`'s failure and special-value paths, for every NaN choice `na` of the platform's `+`
(the second to fifth parts assume only what IEEE 754 guarantees, `NanRule`).

* the iterator's exception is raised after the items, unless processing them raised first;
* an item whose conversion raises is raised likewise, after the items before it;
* for floats with a non-finite item, unless a partial sum of the finite items overflows (or the
  partials cannot grow): `ValueError('-inf + inf in fsum')` when both infinities occur, else
  when a NaN occurs `special_sum` itself (`specFold`: `0.0 + x1 + x2 + ...` over the non-finite
  items with the platform's `+`), which is a NaN, else the infinity that occurs;
* the NaN choice changes at most which NaN `math.fsum` returns: any two choices give the same
  exception or doubles that are equal or both NaN;
* the pod's measured choice `podNa` satisfies `NanRule`, and with it (python3 3.15.2, x86-64,
  bits checked): `fsum([-nan])` and `fsum([1.0, -nan])` are `-nan` (`0xfff8000000000000`),
  `fsum([-nan, nan])` is `+nan`, `fsum([nan, -nan])` is `-nan`, and NaN payloads are kept and
  quieted (`fsum([0x7ff8000000000123, 0xfff8000000000456])` is the second,
  `fsum([0x7ff0000000000789])` is `0x7ff8000000000789`). -/
def FsumPaths : Prop :=
  (∀ (na : NaNPick) (xs : List F64) (e : PyExc), fsumIter na ⟨xs.map .float, some e⟩ =
    match fsumIter na ⟨xs.map .float, none⟩ with
    | .error e' => if isStepErr e' then .error e' else .error e
    | .ok _ => .error e) ∧
  (∀ (na : NaNPick) (xs : List F64) (o : Arg) (rest : List Arg) (err : Option PyExc) (ex : PyExc),
    asDouble o = .error ex →
    fsumIter na ⟨xs.map .float ++ o :: rest, err⟩ =
      match fsumIter na ⟨xs.map .float, none⟩ with
      | .error e' => if isStepErr e' then .error e' else .error ex
      | .ok _ => .error ex) ∧
  (∀ na : NaNPick, NanRule na → ∀ xs : List F64, xs.any (fun x => !x.isFinite) = true →
    (∃ e, fsumIter na ⟨xs.map .float, none⟩ = .error e ∧ isStepErr e = true) ∨
    fsumIter na ⟨xs.map .float, none⟩ =
      (if F64.inf false ∈ xs ∧ F64.inf true ∈ xs then .error (.valueError "-inf + inf in fsum")
       else if xs.any (·.isNaN) then .ok (specFold na xs)
       else if F64.inf false ∈ xs then .ok (F64.inf false) else .ok (F64.inf true))) ∧
  (∀ na : NaNPick, NanRule na → ∀ xs : List F64, xs.any (·.isNaN) = true →
    (specFold na xs).isNaN = true) ∧
  (∀ na na' : NaNPick, NanRule na → NanRule na' → ∀ seq : Seq,
    PyNaNEq (math_fsum na seq) (math_fsum na' seq)) ∧
  NanRule podNa ∧
  fsumIter podNa ⟨[F64.ofBits 0xfff8000000000000].map .float, none⟩ =
    .ok (F64.ofBits 0xfff8000000000000) ∧
  fsumIter podNa ⟨[F64.ofBits 0x3ff0000000000000, F64.ofBits 0xfff8000000000000].map .float, none⟩ =
    .ok (F64.ofBits 0xfff8000000000000) ∧
  fsumIter podNa ⟨[F64.ofBits 0xfff8000000000000, F64.ofBits 0x7ff8000000000000].map .float, none⟩ =
    .ok (F64.ofBits 0x7ff8000000000000) ∧
  fsumIter podNa ⟨[F64.ofBits 0x7ff8000000000000, F64.ofBits 0xfff8000000000000].map .float, none⟩ =
    .ok (F64.ofBits 0xfff8000000000000) ∧
  fsumIter podNa ⟨[F64.ofBits 0x7ff8000000000123, F64.ofBits 0xfff8000000000456].map .float, none⟩ =
    .ok (F64.ofBits 0xfff8000000000456) ∧
  fsumIter podNa ⟨[F64.ofBits 0x7ff0000000000789].map .float, none⟩ =
    .ok (F64.ofBits 0x7ff8000000000789)

/-! ## Errors -/

theorem assignDouble_eq' (o : Arg) : assignDouble o = asDouble o := by cases o <;> rfl

theorem fsumStep_err {na : NaNPick} {st : FsumSt} {x : F64} {e : PyExc}
    (h : fsumStep na st x = .error e) :
    isStepErr e = true := by
  unfold fsumStep at h
  generalize fsumInner x st.p [] = r at h
  obtain ⟨x', ps⟩ := r
  simp only at h
  split at h
  · split at h
    · split at h
      · cases h; decide
      · cases h
    · split at h
      · split at h
        · cases h
        · cases h; decide
      · cases h
  · cases h

theorem fold_err {na : NaNPick} : ∀ (xs : List F64) (st : FsumSt) (e : PyExc),
    (xs.map Arg.float).foldlM (fsumF na) st = .error e → isStepErr e = true := by
  intro xs
  induction xs with
  | nil => intro st e h; cases h
  | cons x xs ih =>
    intro st e h
    simp only [List.map_cons, List.foldlM_cons, fsumF, assignDouble, bind, Except.bind] at h
    cases hs : fsumStep na st x with
    | error e' => rw [hs] at h; cases h; exact fsumStep_err hs
    | ok st' => rw [hs] at h; exact ih st' e h

theorem fsumEnd_err {st : FsumSt} {e : PyExc} (h : fsumEnd st = .error e) :
    isStepErr e = false := by
  unfold fsumEnd fsum_tail_c at h
  by_cases h1 : isZeroC st.special_sum = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · generalize fsumWhile _ _ _ _ = t at h
      obtain ⟨n, hi, lo⟩ := t
      simp only at h
      split at h
      · split at h <;> cases h
      · cases h
    · cases h
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.not_false, ↓reduceIte] at h
    split at h
    · cases h; decide
    · cases h

theorem fsumIter_eq (na : NaNPick) (items : List Arg) (err : Option PyExc) :
    fsumIter na ⟨items, err⟩ = (do
      let st ← items.foldlM (fsumF na) {}
      let st ← (It.finish ⟨items, err⟩ st : Py FsumSt)
      fsumEnd st) := rfl

theorem fsum_tail (na : NaNPick) (xs : List F64) (err : Option PyExc) (e : PyExc)
    (htail : ∀ st, (do let st ← (It.finish ⟨xs.map .float, err⟩ st : Py FsumSt); fsumEnd st) =
      .error e) :
    fsumIter na ⟨xs.map .float, err⟩ =
      match fsumIter na ⟨xs.map .float, none⟩ with
      | .error e' => if isStepErr e' then .error e' else .error e
      | .ok _ => .error e := by
  rw [fsumIter_eq, fsumIter_eq]
  cases hf : (xs.map Arg.float).foldlM (fsumF na) {} with
  | error e' =>
    simp only [bind, Except.bind]
    simp only [fold_err xs {} e' hf, ↓reduceIte]
  | ok st =>
    have h1 := htail st
    simp only [bind, Except.bind] at h1 ⊢
    rw [h1]
    simp only [It.finish]
    cases hend : fsumEnd st with
    | ok v => rfl
    | error e' => simp only [fsumEnd_err hend, Bool.false_eq_true, ↓reduceIte]

/-! ## Non-finite items -/

/-- The value of `special_sum` (or `inf_sum`) when no NaN has arisen, by which kinds occurred. -/
def specOf (p n nan : Bool) : F64 :=
  if nan || (p && n) then F64.qnan else if p then F64.inf false else if n then F64.inf true else c0

/-- `inf_sum` when no NaN has arisen. -/
def infOf (p n : Bool) : F64 :=
  if p && n then F64.qnan else if p then F64.inf false else if n then F64.inf true else c0

/-- What is known about `special_sum` after items with these kinds: some NaN once a NaN or both
infinities occurred, else exactly `specOf`. -/
def SpecIs (s : F64) (p n nan : Bool) : Prop :=
  if (nan || (p && n)) = true then s.isNaN = true else s = specOf p n nan

/-- What is known about `inf_sum`. -/
def InfIs (s : F64) (p n : Bool) : Prop :=
  if (p && n) = true then s.isNaN = true else s = infOf p n

theorem fs_add_nan_l {x y : F64} (h : x.isNaN = true) : (F64.add x y).isNaN = true := by
  simp only [F64.add, h, Bool.true_or, ↓reduceIte]; decide +kernel

theorem fs_add_nan_r {x y : F64} (h : y.isNaN = true) : (F64.add x y).isNaN = true := by
  simp only [F64.add, h, Bool.or_true, ↓reduceIte]; decide +kernel

theorem isZeroC_of_nan {x : F64} (h : x.isNaN = true) : isZeroC x = false := by
  rw [isZeroC_eq]
  cases hz : x.isZero
  · rfl
  · have := isNaN_false_of_finite (isFinite_of_isZero hz); rw [h] at this; cases this

theorem cAdd_num {na : NaNPick} {a b : F64} (h : (F64.add a b).isNaN = false) :
    cAdd na a b = F64.add a b := by
  simp [cAdd, h]

theorem cAdd_nan {na : NaNPick} (hna : NanRule na) {a b : F64} (h : (F64.add a b).isNaN = true) :
    (cAdd na a b).isNaN = true := by
  simp only [cAdd, h, ↓reduceIte]; exact hna a b h

theorem lt_abs_nonfinite {x : F64} (hx : x.isFinite = false) (y : F64) :
    F64.lt (F64.abs x) (F64.abs y) = false := by
  rcases classify x with h | h | h
  · rw [hx] at h; cases h
  · have hai : (F64.abs x).isInf = true := by
      unfold isInf; rw [(abs_fields x).2.1, (abs_fields x).2.2]; exact h
    rw [eq_inf_of_isInf hai, (abs_fields x).1]
    unfold F64.lt
    have : (F64.inf false).isNaN = false ∧ (F64.inf false).isInf = true ∧
      (F64.inf false).sign = false := by decide +kernel
    simp [this]
  · have : (F64.abs x).isNaN = true := by rw [abs_isNaN]; exact h
    unfold F64.lt; simp [this]

theorem add_nonfinite {x : F64} (hx : x.isFinite = false) (y : F64) :
    (F64.add x y).isFinite = false := by
  unfold F64.add
  rcases classify x with h | h | h
  · rw [hx] at h; cases h
  · simp only [not_nan_of_inf h, h, Bool.false_or, ↓reduceIte]
    split
    · exact (by decide +kernel : F64.qnan.isFinite = false)
    · split
      · exact (by decide +kernel : F64.qnan.isFinite = false)
      · exact hx
  · simp only [h, Bool.true_or, ↓reduceIte]; decide +kernel

theorem fsumInner_nonfinite : ∀ (ps acc : List F64) (x : F64), x.isFinite = false →
    (fsumInner x ps acc).1.isFinite = false := by
  intro ps
  induction ps with
  | nil => intro acc x hx; exact hx
  | cons y ys ih =>
    intro acc x hx
    simp only [fsumInner, lt_abs_nonfinite hx, Bool.false_eq_true, ↓reduceIte]
    exact ih _ _ (add_nonfinite hx y)

theorem fsumStep_nonfinite (na : NaNPick) (st : FsumSt) {x : F64} (hx : x.isFinite = false) :
    fsumStep na st x =
      .ok { st with p := [], special_sum := cAdd na st.special_sum x,
                    inf_sum := (if x.isInf then cAdd na st.inf_sum x else st.inf_sum) } := by
  have h1 := fsumInner_nonfinite st.p [] x hx
  unfold fsumStep
  generalize fsumInner x st.p [] = r at h1
  obtain ⟨x', ps⟩ := r
  simp only at h1
  have hz : isZeroC x' = false := by
    rw [isZeroC_eq]; cases h : x'.isZero
    · rfl
    · rw [isFinite_of_isZero h] at h1; cases h1
  simp [hz, h1, hx]

theorem fsumStep_finite {na : NaNPick} {st st' : FsumSt} {x : F64} (hx : x.isFinite = true)
    (h : fsumStep na st x = .ok st') :
    st'.special_sum = st.special_sum ∧ st'.inf_sum = st.inf_sum := by
  unfold fsumStep at h
  generalize fsumInner x st.p [] = r at h
  obtain ⟨x', ps⟩ := r
  simp only at h
  by_cases hz : isZeroC x' = true
  · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.not_false, ↓reduceIte] at h
    by_cases hf : x'.isFinite = true
    · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · cases h; exact ⟨rfl, rfl⟩
        · cases h
      · cases h; exact ⟨rfl, rfl⟩
    · simp only [Bool.not_eq_true] at hf
      simp [hf, hx] at h

/-- The special sums after the items are the C folds of `+=` over the non-finite items. -/
theorem fold_special_eq {na : NaNPick} : ∀ (xs : List F64) (st st' : FsumSt),
    (xs.map Arg.float).foldlM (fsumF na) st = .ok st' →
    st'.special_sum = (xs.filter (fun x => !x.isFinite)).foldl (cAdd na) st.special_sum ∧
    st'.inf_sum = (xs.filter (·.isInf)).foldl (cAdd na) st.inf_sum := by
  intro xs
  induction xs with
  | nil => intro st st' h; cases h; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    intro st st' h
    simp only [List.map_cons, List.foldlM_cons, fsumF, assignDouble, bind, Except.bind] at h
    cases hs : fsumStep na st x with
    | error e => rw [hs] at h; cases h
    | ok st1 =>
      rw [hs] at h
      obtain ⟨a1, a2⟩ := ih st1 st' h
      by_cases hx : x.isFinite = true
      · obtain ⟨e1, e2⟩ := fsumStep_finite hx hs
        rw [List.filter_cons, List.filter_cons]
        simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isInf_false_of_finite hx]
        rw [a1, a2, e1, e2]; exact ⟨rfl, rfl⟩
      · have hx' : x.isFinite = false := by simpa using hx
        rw [fsumStep_nonfinite na st hx'] at hs
        cases hs
        rw [List.filter_cons, List.filter_cons]
        simp only [hx', Bool.not_false, ↓reduceIte, List.foldl_cons]
        refine ⟨a1, ?_⟩
        rw [a2]
        cases hi : x.isInf <;> simp

theorem specOf_isNaN (p n nan : Bool) : (specOf p n nan).isNaN = (nan || (p && n)) := by
  cases p <;> cases n <;> cases nan <;> decide +kernel

theorem infOf_nan (a b : Bool) : (infOf a b).isNaN = (a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem spec_step (p n nan : Bool) {x : F64} (hx : x.isFinite = false) :
    F64.add (specOf p n nan) x =
      specOf (p || F64.inf false == x) (n || F64.inf true == x) (nan || x.isNaN) ∧
    (x.isInf = true → F64.add (infOf p n) x =
      infOf (p || F64.inf false == x) (n || F64.inf true == x)) := by
  rcases classify x with h | h | h
  · rw [hx] at h; cases h
  · have hn := not_nan_of_inf h
    rw [eq_inf_of_isInf h]
    cases x.sign <;> cases p <;> cases n <;> cases nan <;> decide +kernel
  · have hi := not_inf_of_nan h
    have hne1 : (F64.inf false == x) = false := by
      cases hh : (F64.inf false == x)
      · rfl
      · have := beq_iff_eq.1 hh; subst this; exact absurd h (by decide +kernel)
    have hne2 : (F64.inf true == x) = false := by
      cases hh : (F64.inf true == x)
      · rfl
      · have := beq_iff_eq.1 hh; subst this; exact absurd h (by decide +kernel)
    simp only [hne1, hne2, h, hi, Bool.or_false, Bool.or_true, Bool.false_eq_true,
      false_implies, and_true]
    unfold F64.add specOf
    simp [h]

theorem ne_inf_of_finite {x : F64} (hx : x.isFinite = true) (s : Bool) :
    (F64.inf s == x) = false := by
  cases hh : (F64.inf s == x)
  · rfl
  · have := beq_iff_eq.1 hh; subst this; cases s <;> exact absurd hx (by decide +kernel)

theorem ne_inf_of_nan {x : F64} (hx : x.isNaN = true) (s : Bool) :
    (F64.inf s == x) = false := by
  cases hh : (F64.inf s == x)
  · rfl
  · have := beq_iff_eq.1 hh; subst this; cases s <;> exact absurd hx (by decide +kernel)

/-- One non-finite `special_sum += xsave`. -/
theorem specIs_step {na : NaNPick} (hna : NanRule na) {s x : F64} {p n nan : Bool}
    (hs : SpecIs s p n nan) (hx : x.isFinite = false) :
    SpecIs (cAdd na s x) (p || F64.inf false == x) (n || F64.inf true == x) (nan || x.isNaN) := by
  unfold SpecIs at hs ⊢
  by_cases hb : (nan || (p && n)) = true
  · rw [if_pos hb] at hs
    have hb' : ((nan || x.isNaN) || ((p || F64.inf false == x) && (n || F64.inf true == x))) = true := by
      revert hb; cases nan <;> cases p <;> cases n <;> simp
    rw [if_pos hb']
    exact cAdd_nan hna (fs_add_nan_l hs)
  · rw [if_neg hb] at hs
    subst hs
    have e := (spec_step p n nan hx).1
    by_cases hb' : ((nan || x.isNaN) || ((p || F64.inf false == x) && (n || F64.inf true == x))) = true
    · rw [if_pos hb']
      apply cAdd_nan hna
      rw [e, specOf_isNaN]; exact hb'
    · rw [if_neg hb', cAdd_num (by rw [e, specOf_isNaN]; simpa using hb'), e]

/-- One `inf_sum += xsave` for an infinite `xsave`. -/
theorem infIs_step {na : NaNPick} (hna : NanRule na) {s x : F64} {p n : Bool}
    (hs : InfIs s p n) (hx : x.isInf = true) :
    InfIs (cAdd na s x) (p || F64.inf false == x) (n || F64.inf true == x) := by
  have hxf : x.isFinite = false := by
    rcases classify x with h | h | h
    · rw [isInf_false_of_finite h] at hx; cases hx
    · cases hf : x.isFinite
      · rfl
      · rw [isInf_false_of_finite hf] at hx; cases hx
    · rw [not_inf_of_nan h] at hx; cases hx
  unfold InfIs at hs ⊢
  by_cases hb : (p && n) = true
  · rw [if_pos hb] at hs
    have hb' : ((p || F64.inf false == x) && (n || F64.inf true == x)) = true := by
      revert hb; cases p <;> cases n <;> simp
    rw [if_pos hb']
    exact cAdd_nan hna (fs_add_nan_l hs)
  · rw [if_neg hb] at hs
    subst hs
    have e := (spec_step p n false hxf).2 hx
    by_cases hb' : ((p || F64.inf false == x) && (n || F64.inf true == x)) = true
    · rw [if_pos hb']
      apply cAdd_nan hna
      rw [e, infOf_nan]; exact hb'
    · rw [if_neg hb', cAdd_num (by rw [e, infOf_nan]; simpa using hb'), e]

theorem spec_fold {na : NaNPick} (hna : NanRule na) : ∀ (xs : List F64) (s : F64) (p n nan : Bool),
    SpecIs s p n nan →
    SpecIs ((xs.filter (fun x => !x.isFinite)).foldl (cAdd na) s)
      (p || xs.contains (F64.inf false)) (n || xs.contains (F64.inf true))
      (nan || xs.any (·.isNaN)) := by
  intro xs
  induction xs with
  | nil => intro s p n nan h; simpa using h
  | cons x xs ih =>
    intro s p n nan h
    rw [List.filter_cons]
    by_cases hx : x.isFinite = true
    · simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.contains_cons,
        List.any_cons, isNaN_false_of_finite hx, Bool.false_or]
      have := ih s p n nan h
      simpa [ne_inf_of_finite hx] using this
    · have hx' : x.isFinite = false := by simpa using hx
      simp only [hx', Bool.not_false, ↓reduceIte, List.foldl_cons, List.contains_cons, List.any_cons]
      have := ih _ _ _ _ (specIs_step hna h hx')
      simpa [BEq.comm, Bool.or_assoc] using this

theorem inf_fold {na : NaNPick} (hna : NanRule na) : ∀ (xs : List F64) (s : F64) (p n : Bool),
    InfIs s p n →
    InfIs ((xs.filter (·.isInf)).foldl (cAdd na) s)
      (p || xs.contains (F64.inf false)) (n || xs.contains (F64.inf true)) := by
  intro xs
  induction xs with
  | nil => intro s p n h; simpa using h
  | cons x xs ih =>
    intro s p n h
    rw [List.filter_cons]
    by_cases hx : x.isInf = true
    · simp only [hx, ↓reduceIte, List.foldl_cons, List.contains_cons]
      have := ih _ _ _ (infIs_step hna h hx)
      simpa [BEq.comm, Bool.or_assoc] using this
    · have hx' : x.isInf = false := by simpa using hx
      have e : ∀ s', (F64.inf s' == x) = false := by
        intro s'
        rcases classify x with h' | h' | h'
        · exact ne_inf_of_finite h' s'
        · rw [hx'] at h'; cases h'
        · exact ne_inf_of_nan h' s'
      simp only [hx', Bool.false_eq_true, ↓reduceIte, List.contains_cons]
      have := ih s p n h
      simpa [e] using this

theorem specOf_nz (a b c : Bool) (h : (a || b || c) = true) : isZeroC (specOf a b c) = false := by
  cases a <;> cases b <;> cases c <;> first | decide +kernel | simp at h

theorem specFold_nan {na : NaNPick} (hna : NanRule na) (xs : List F64)
    (h : xs.any (·.isNaN) = true) : (specFold na xs).isNaN = true := by
  have := spec_fold hna xs c0 false false false (by unfold SpecIs; decide +kernel)
  unfold SpecIs at this
  simp only [Bool.false_or, h, Bool.true_or, ↓reduceIte] at this
  exact this

/-! ## The NaN choice reaches only NaN results -/

/-- Two loop states that agree up to which NaN the special sums hold. -/
def StEq (s t : FsumSt) : Prop :=
  s.p = t.p ∧ s.m = t.m ∧ NaNEq s.special_sum t.special_sum ∧ NaNEq s.inf_sum t.inf_sum

/-- Two step results that are the same exception or `StEq` states. -/
def PyStEq : Py FsumSt → Py FsumSt → Prop
  | .ok a, .ok b => StEq a b
  | .error e, .error e' => e = e'
  | _, _ => False

theorem cAdd_eq {na na' : NaNPick} (h1 : NanRule na) (h2 : NanRule na') {s s' : F64} (x : F64)
    (h : NaNEq s s') : NaNEq (cAdd na s x) (cAdd na' s' x) := by
  rcases h with rfl | ⟨a, b⟩
  · by_cases hr : (F64.add s x).isNaN = true
    · exact .inr ⟨cAdd_nan h1 hr, cAdd_nan h2 hr⟩
    · have hr' : (F64.add s x).isNaN = false := by simpa using hr
      left; rw [cAdd_num hr', cAdd_num hr']
  · exact .inr ⟨cAdd_nan h1 (fs_add_nan_l a), cAdd_nan h2 (fs_add_nan_l b)⟩

theorem fsumStep_eq {na na' : NaNPick} (h1 : NanRule na) (h2 : NanRule na') {s t : FsumSt}
    (h : StEq s t) (x : F64) : PyStEq (fsumStep na s x) (fsumStep na' t x) := by
  obtain ⟨hp, hm, hs, hi⟩ := h
  by_cases hx : x.isFinite = true
  · -- the special sums are not touched; everything else reads only `p` and `m`
    have key : ∀ (na : NaNPick) (st : FsumSt), fsumStep na st x =
        (match fsumStep podNa { st with special_sum := c0, inf_sum := c0 } x with
         | .ok r => .ok { r with special_sum := st.special_sum, inf_sum := st.inf_sum }
         | .error e => .error e) := by
      intro na st
      unfold fsumStep
      generalize fsumInner x st.p [] = r
      obtain ⟨x', ps⟩ := r
      simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · rfl
        · split
          · split <;> rfl
          · rfl
      · rfl
    rw [key na s, key na' t]
    have : ({ s with special_sum := c0, inf_sum := c0 } : FsumSt) =
        { t with special_sum := c0, inf_sum := c0 } := by
      cases s; cases t; simp only at hp hm; subst hp; subst hm; rfl
    rw [this]
    cases fsumStep podNa { t with special_sum := c0, inf_sum := c0 } x with
    | ok r => exact ⟨rfl, rfl, hs, hi⟩
    | error e => rfl
  · have hx' : x.isFinite = false := by simpa using hx
    rw [fsumStep_nonfinite na s hx', fsumStep_nonfinite na' t hx']
    refine ⟨rfl, hm, cAdd_eq h1 h2 x hs, ?_⟩
    cases x.isInf
    · exact hi
    · exact cAdd_eq h1 h2 x hi

theorem fold_eq {na na' : NaNPick} (h1 : NanRule na) (h2 : NanRule na') :
    ∀ (items : List Arg) (s t : FsumSt), StEq s t →
    PyStEq (items.foldlM (fsumF na) s) (items.foldlM (fsumF na') t) := by
  intro items
  induction items with
  | nil => intro s t h; exact h
  | cons a rest ih =>
    intro s t h
    simp only [List.foldlM_cons, fsumF, bind, Except.bind]
    cases assignDouble a with
    | error e => rfl
    | ok x =>
      simp only
      have hs := fsumStep_eq h1 h2 h x
      cases e1 : fsumStep na s x with
      | error e =>
        rw [e1] at hs
        cases e2 : fsumStep na' t x with
        | error e' => rw [e2] at hs; simp only; exact hs
        | ok _ => rw [e2] at hs; cases hs
      | ok s1 =>
        rw [e1] at hs
        cases e2 : fsumStep na' t x with
        | error _ => rw [e2] at hs; cases hs
        | ok t1 => rw [e2] at hs; exact ih s1 t1 hs

theorem tail_eq {s s' i i' : F64} (p : List F64) (lo : F64) (hs : NaNEq s s') (hi : NaNEq i i') :
    PyNaNEq (fsum_tail_c s i p lo) (fsum_tail_c s' i' p lo) := by
  have hz : isZeroC s = isZeroC s' := by
    rcases hs with rfl | ⟨a, b⟩
    · rfl
    · rw [isZeroC_of_nan a, isZeroC_of_nan b]
  have hn : i.isNaN = i'.isNaN := by
    rcases hi with rfl | ⟨a, b⟩
    · rfl
    · rw [a, b]
  unfold fsum_tail_c
  rw [← hz, ← hn]
  by_cases h0 : isZeroC s = true
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize (if p.length > 0 then _ else _ : Py F64) = r
    cases r with
    | ok v => exact .inl rfl
    | error e => rfl
  · simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.not_false, ↓reduceIte]
    split
    · rfl
    · exact hs

theorem fsum_indep {na na' : NaNPick} (h1 : NanRule na) (h2 : NanRule na') (seq : Seq) :
    PyNaNEq (math_fsum na seq) (math_fsum na' seq) := by
  unfold math_fsum
  cases PyObject_GetIter seq with
  | error e => rfl
  | ok it =>
    simp only [bind, Except.bind]
    obtain ⟨items, err⟩ := it
    rw [fsumIter_eq, fsumIter_eq]
    have hf := fold_eq h1 h2 items {} {} ⟨rfl, rfl, .inl rfl, .inl rfl⟩
    cases e1 : items.foldlM (fsumF na) {} with
    | error e =>
      rw [e1] at hf
      cases e2 : items.foldlM (fsumF na') {} with
      | error e' => rw [e2] at hf; simp only [bind, Except.bind]; exact hf
      | ok _ => rw [e2] at hf; cases hf
    | ok s =>
      rw [e1] at hf
      cases e2 : items.foldlM (fsumF na') {} with
      | error _ => rw [e2] at hf; cases hf
      | ok t =>
        rw [e2] at hf
        obtain ⟨hp, -, hs, hi⟩ := hf
        simp only [bind, Except.bind, It.finish]
        cases err with
        | some e => rfl
        | none =>
          simp only
          unfold fsumEnd
          rw [hp]
          exact tail_eq t.p c0 hs hi

theorem podNa_rule : NanRule podNa := by
  intro a b _
  unfold podNa
  split
  · exact quietNaN_isNaN (by assumption)
  · split
    · exact quietNaN_isNaN (by assumption)
    · decide +kernel

theorem fsumPaths_proven : FsumPaths := by
  refine ⟨fun na xs e => ?_, fun na xs o rest err ex ho => ?_, fun na hna xs hnf => ?_,
    fun na hna xs h => specFold_nan hna xs h, fun na na' h1 h2 seq => fsum_indep h1 h2 seq,
    podNa_rule, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · apply fsum_tail
    intro st; rfl
  · rw [fsumIter_eq, fsumIter_eq, List.foldlM_append]
    cases hf : (xs.map Arg.float).foldlM (fsumF na) {} with
    | error e' =>
      simp only [bind, Except.bind]
      simp only [fold_err xs {} e' hf, ↓reduceIte]
    | ok st =>
      simp only [bind, Except.bind, List.foldlM_cons, fsumF, assignDouble_eq', ho]
      simp only [It.finish]
      cases hend : fsumEnd st with
      | ok v => rfl
      | error e' => simp only [fsumEnd_err hend, Bool.false_eq_true, ↓reduceIte]
  · rw [fsumIter_eq]
    cases hf : (xs.map Arg.float).foldlM (fsumF na) {} with
    | error e' => left; exact ⟨e', by simp [bind, Except.bind, hf], fold_err xs {} e' hf⟩
    | ok st =>
      right
      obtain ⟨s1, s2⟩ := fold_special_eq xs {} st hf
      have hS := spec_fold hna xs c0 false false false (by unfold SpecIs; decide +kernel)
      have hI := inf_fold hna xs c0 false false (by unfold InfIs; decide +kernel)
      simp only [Bool.false_or] at hS hI
      simp only [bind, Except.bind, It.finish]
      have hany : xs.contains (F64.inf false) = true ∨ xs.contains (F64.inf true) = true ∨
          xs.any (·.isNaN) = true := by
        obtain ⟨x, hxm, hxf⟩ := List.any_eq_true.1 hnf
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at hxf
        rcases classify x with h | h | h
        · rw [hxf] at h; cases h
        · rw [eq_inf_of_isInf h] at hxm
          cases hs : x.sign
          · left; rw [hs] at hxm; exact List.contains_iff_mem.2 hxm
          · right; left; rw [hs] at hxm; exact List.contains_iff_mem.2 hxm
        · right; right; exact List.any_eq_true.2 ⟨x, hxm, h⟩
      have c1 : (F64.inf false ∈ xs) = (xs.contains (F64.inf false) = true) := by
        rw [List.contains_iff_mem]
      have c2 : (F64.inf true ∈ xs) = (xs.contains (F64.inf true) = true) := by
        rw [List.contains_iff_mem]
      have e0 : ({} : FsumSt).special_sum = c0 := rfl
      have e1 : ({} : FsumSt).inf_sum = c0 := rfl
      rw [e0] at s1
      rw [e1] at s2
      unfold fsumEnd fsum_tail_c specFold
      rw [s1, s2]
      simp only [c1, c2]
      generalize (xs.filter (fun x => !x.isFinite)).foldl (cAdd na) c0 = S at hS ⊢
      generalize (xs.filter (·.isInf)).foldl (cAdd na) c0 = I at hI ⊢
      revert hany hS hI
      cases xs.contains (F64.inf false) <;> cases xs.contains (F64.inf true) <;>
        cases xs.any (·.isNaN) <;> intro hany hS hI <;>
        simp only [SpecIs, InfIs, specOf, infOf, Bool.and_true, Bool.and_false, Bool.or_true,
          Bool.or_false, Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true] at hS hI hany ⊢ <;>
        first
        | (exfalso; simp at hany; done)
        | (subst hS; subst hI
           simp [(by decide +kernel : isZeroC (F64.inf false) = false),
             (by decide +kernel : isZeroC (F64.inf true) = false),
             (by decide +kernel : (F64.inf false).isNaN = false),
             (by decide +kernel : (F64.inf true).isNaN = false)]; done)
        | (subst hI; simp [isZeroC_of_nan hS, (by decide +kernel : (F64.inf false).isNaN = false),
            (by decide +kernel : (F64.inf true).isNaN = false), (by decide +kernel : c0.isNaN = false)])
        | (simp [isZeroC_of_nan hS, hI])
        | simp at hany

end PyLean.MathInt
