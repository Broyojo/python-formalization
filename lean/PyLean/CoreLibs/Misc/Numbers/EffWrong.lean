import PyLean.CoreLibs.Misc.Numbers.EffTape

/-!
The statements of `Eff.lean` leave no choice: `x_unique` says that a function that satisfies one is the mirror, on every
input and in every world. So a wrong function is rejected by running it next to the mirror in the world of `EffTape.lean`;
here are at least three for each row, most of them ones that an earlier statement about the row let through.
-/

namespace PyLean.CoreLibs.Misc.Numbers.Eff

open PyLean PyLean.CoreLibs.Functools.Eff PyLean.Binary64

section
variable {σ α β : Type}

theorem then_det {m : Py α × σ} {R R' : Py β × σ} {k k' : α → σ → Prop} (h : Then m R k) (h' : Then m R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : m with ⟨e | a, s⟩
  · rw [h.1 e s hm, h'.1 e s hm]
  · exact hk a s (h.2 a s hm) (h'.2 a s hm)

theorem unary_det {W : NWorld σ} {m d : String} {o : Ref} {s : σ} {R R' : Py α × σ} {k k' : Ref → σ → Prop}
    (h : UnaryThen W m d o s R k) (h' : UnaryThen W m d o s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hm : W.has o m s
  · rw [h.1 hm, h'.1 hm]
  · exact then_det (h.2 hm) (h'.2 hm) hk

theorem conv_det {W : NWorld σ} {m : String} {o r : Ref} {s : σ} {R R' : Py α × σ} {k k' : Int → σ → Prop}
    (h : ConvThen W m o r s R k) (h' : ConvThen W m o r s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hr : W.kind r with
  | int n => exact hk n s (h.1 n hr) (h'.1 n hr)
  | intSub n => exact then_det (h.2.1 n hr) (h'.2.1 n hr) fun _ s => hk n s
  | _ => rw [h.2.2 (by simp [hr]), h'.2.2 (by simp [hr])]

theorem int_det {W : NWorld σ} {o : Ref} {s : σ} {R R' : Py α × σ} {k k' : Int → σ → Prop}
    (h : IntThen W o s R k) (h' : IntThen W o s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  by_cases hn : ∃ n, W.kind o = .int n
  · obtain ⟨n, hn⟩ := hn
    exact hk n s (h.1 n hn) (h'.1 n hn)
  have hn : ∀ n, W.kind o ≠ .int n := fun n e => hn ⟨n, e⟩
  obtain ⟨h1, h2⟩ := h.2 hn
  obtain ⟨h1', h2'⟩ := h'.2 hn
  cases hi : W.has o "__int__" s
  · cases hx : W.has o "__index__" s
    · exact then_det ((h2 hi).2 hx) ((h2' hi).2 hx) hk
    · by_cases hs : ∃ n, W.kind o = .intSub n
      · obtain ⟨n, hs⟩ := hs
        exact hk n s (((h2 hi).1 hx).1 n hs) (((h2' hi).1 hx).1 n hs)
      · have hs : ∀ n, W.kind o ≠ .intSub n := fun n e => hs ⟨n, e⟩
        exact then_det (((h2 hi).1 hx).2 hs) (((h2' hi).1 hx).2 hs) fun r s1 a b => conv_det a b hk
  · exact then_det (h1 hi) (h1' hi) fun r s1 a b => conv_det a b hk

theorem float_det {W : NWorld σ} {o : Ref} {s : σ} {R R' : Py α × σ} {k k' : F64 → σ → Prop}
    (h : FloatThen W o s R k) (h' : FloatThen W o s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  by_cases hn : ∃ n, W.kind o = .float n
  · obtain ⟨n, hn⟩ := hn
    exact hk n s (h.1 n hn) (h'.1 n hn)
  have hn : ∀ n, W.kind o ≠ .float n := fun n e => hn ⟨n, e⟩
  obtain ⟨h1, h2⟩ := h.2 hn
  obtain ⟨h1', h2'⟩ := h'.2 hn
  cases hi : W.has o "__float__" s
  · cases hx : W.has o "__index__" s
    · by_cases hs : ∃ n, W.kind o = .floatSub n
      · obtain ⟨n, hs⟩ := hs
        exact hk n s (((h2 hi).2 hx).1 n hs) (((h2' hi).2 hx).1 n hs)
      · have hs : ∀ n, W.kind o ≠ .floatSub n := fun n e => hs ⟨n, e⟩
        exact then_det (((h2 hi).2 hx).2 hs) (((h2' hi).2 hx).2 hs) hk
    · exact then_det ((h2 hi).1 hx) ((h2' hi).1 hx) fun n s1 a b => then_det a b hk
  · refine then_det (h1 hi) (h1' hi) fun r s1 a b => ?_
    cases hr : W.kind r with
    | float x => exact hk x s1 (a.1 x hr) (b.1 x hr)
    | floatSub x => exact then_det (a.2.1 x hr) (b.2.1 x hr) fun _ s => hk x s
    | _ => rw [a.2.2 (by simp [hr]), b.2.2 (by simp [hr])]

theorem plus_unique {f : {σ : Type} → NWorld σ → Ref → EM σ Ref} (h : PlusIs f) (W : NWorld σ) (o : Ref) (s : σ) :
    f W o s = realReal W o s :=
  unary_det (h σ W o s) (realReal_proven σ W o s) fun _ _ a b => a.trans b.symm

theorem sub_unique {f : {σ : Type} → NWorld σ → Ref → Ref → EM σ Ref} (h : SubIs f) (W : NWorld σ) (x y : Ref) (s : σ) :
    f W x y s = complexSub W x y s :=
  unary_det (h σ W x y s) (complexSub_proven σ W x y s) fun _ _ a b => a.trans b.symm

theorem rsub_unique {f : {σ : Type} → NWorld σ → Ref → Ref → EM σ Ref} (h : RsubIs f) (W : NWorld σ) (x y : Ref) (s : σ) :
    f W x y s = complexRsub W x y s :=
  unary_det (h σ W x y s) (complexRsub_proven σ W x y s) fun _ _ a b => a.trans b.symm

theorem neEnd_det {W : NWorld σ} {self r : Ref} {R R' : Py Ref × σ} {s : σ} (h : NeEnd W self r R s)
    (h' : NeEnd W self r R' s) : R = R' := by
  by_cases hr : r = W.notImplemented
  · obtain ⟨a, b⟩ := h.2 hr
    obtain ⟨a', b'⟩ := h'.2 hr
    cases hk : W.kind self with
    | int n => exact (a n (.inl hk)).trans (a' n (.inl hk)).symm
    | intSub n => exact (a n (.inr hk)).trans (a' n (.inr hk)).symm
    | _ => exact (b (by simp [hk])).trans (b' (by simp [hk])).symm
  · exact (h.1 hr).trans (h'.1 hr).symm

theorem bool_unique {f : {σ : Type} → NWorld σ → Ref → EM σ Ref} (h : BoolIs f) (W : NWorld σ) (o : Ref) (s : σ) :
    f W o s = complexBool W o s := by
  obtain ⟨a, b, _⟩ := h σ W o s
  obtain ⟨a', b', _⟩ := complexBool_proven σ W o s
  cases hm : W.has o "__ne__" s
  · refine then_det (b hm) (b' hm) fun r s1 c c' => ?_
    by_cases hr : r = W.notImplemented
    · exact neEnd_det (c.1 hr) (c'.1 hr)
    · exact then_det (c.2 hr) (c'.2 hr) fun _ _ a b => a.trans b.symm
  · exact then_det (a hm) (a' hm) fun r s1 c c' => neEnd_det c c'

theorem index_unique {f : {σ : Type} → NWorld σ → Ref → EM σ Int} (h : IndexIs f) (W : NWorld σ) (o : Ref) (s : σ) :
    f W o s = integralIndex W o s :=
  int_det (h σ W o s) (integralIndex_proven σ W o s) fun _ _ a b => a.trans b.symm

theorem integralFloat_unique {f : {σ : Type} → NWorld σ → Ref → EM σ F64} (h : IntegralFloatIs f) (W : NWorld σ) (o : Ref)
    (s : σ) : f W o s = integralFloat W o s := by
  refine int_det (h σ W o s) (integralFloat_proven σ W o s) fun n _ a b => ?_
  cases hi : (F64.ofInt n).isInf
  · exact (a.1 hi).trans (b.1 hi).symm
  · exact (a.2 hi).trans (b.2 hi).symm

theorem rationalFloat_unique {f : {σ : Type} → NWorld σ → Ref → EM σ F64} (h : RationalFloatIs f) (W : NWorld σ) (o : Ref)
    (s : σ) : f W o s = rationalFloat W o s := by
  refine then_det (h σ W o s) (rationalFloat_proven σ W o s) fun _ _ a b => int_det a b fun n _ a b =>
    then_det a b fun _ _ a b => int_det a b fun d _ a b => ?_
  by_cases hd : d = 0
  · exact (a.1 hd).trans (b.1 hd).symm
  by_cases hn : n = 0
  · exact (a.2.1 hd hn).trans (b.2.1 hd hn).symm
  cases hi : (F64.ofRat ((n : Rat) / (d : Rat))).isInf
  · exact ((a.2.2 hd hn).2 hi).trans ((b.2.2 hd hn).2 hi).symm
  · exact ((a.2.2 hd hn).1 hi).trans ((b.2.2 hd hn).1 hi).symm

theorem realComplex_unique {f : {σ : Type} → NWorld σ → Ref → EM σ (F64 × F64)} (h : RealComplexIs f) (W : NWorld σ)
    (o : Ref) (s : σ) : f W o s = realComplex W o s :=
  float_det (h σ W o s) (realComplex_proven σ W o s) fun _ _ a b => a.trans b.symm

end

/-! ### Wrong functions -/

open Tape

/-- `x` and `y` define every special method, `z` only `__eq__`. -/
abbrev x : Ref := obj 62
abbrev y : Ref := obj 126
abbrev z : Ref := obj 0
def ve : Py Ref := .error (.valueError "e")
def st (l : List (Py Ref)) : NS := ⟨l, [], true⟩

theorem wrongPlus :
    -- `self` itself, without `+`; an exception replaced by `self`; `self` when `+` gives something else; `-self`; `+` twice
    ¬PlusIs (fun {_} _ o => pure o) ∧
    ¬PlusIs (fun {_} W o => tryE (realReal W o) (fun _ => true) (pure o)) ∧
    ¬PlusIs (fun {_} W o => do let _ ← realReal W o; pure o) ∧
    ¬PlusIs (fun {_} W o => unary W "__neg__" "unary -" o) ∧
    ¬PlusIs (fun {_} W o => do let r ← realReal W o; realReal W r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (plus_unique h world x (st [.ok y])) (by decide +kernel)
  · exact absurd (plus_unique h world x (st [ve])) (by decide +kernel)
  · exact absurd (plus_unique h world x (st [.ok y])) (by decide +kernel)
  · exact absurd (plus_unique h world x (st [.ok y])) (by decide +kernel)
  · exact absurd (plus_unique h world x (st [.ok y])) (by decide +kernel)

theorem wrongSub :
    -- `-other + self`; `other + -self`; an exception of `+` swallowed; `self + other`
    ¬SubIs (fun {_} W a b => do let n ← unary W "__neg__" "unary -" b; W.add n a) ∧
    ¬SubIs (fun {_} W a b => complexSub W b a) ∧
    ¬SubIs (fun {_} W a b => do let n ← unary W "__neg__" "unary -" b; tryE (W.add a n) (fun _ => true) (pure W.notImplemented)) ∧
    ¬SubIs (fun {_} W a b => W.add a b) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (sub_unique h world x y (st [.ok z])) (by decide +kernel)
  · exact absurd (sub_unique h world x y (st [.ok z])) (by decide +kernel)
  · exact absurd (sub_unique h world x y (st [.ok z, ve])) (by decide +kernel)
  · exact absurd (sub_unique h world x y (st [.ok z])) (by decide +kernel)

theorem wrongRsub :
    -- `other + -self`, which calls `__add__` of `other`; `self + -other`; an exception of `+` swallowed; `-(self + other)`
    ¬RsubIs (fun {_} W a b => do let n ← unary W "__neg__" "unary -" a; W.add b n) ∧
    ¬RsubIs (fun {_} W a b => complexSub W a b) ∧
    ¬RsubIs (fun {_} W a b => tryE (complexRsub W a b) (fun _ => true) (pure W.notImplemented)) ∧
    ¬RsubIs (fun {_} W a b => do let n ← W.add a b; unary W "__neg__" "unary -" n) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (rsub_unique h world x y (st [.ok z])) (by decide +kernel)
  · exact absurd (rsub_unique h world x y (st [.ok z])) (by decide +kernel)
  · exact absurd (rsub_unique h world x y (st [.ok z, ve])) (by decide +kernel)
  · exact absurd (rsub_unique h world x y (st [.ok z])) (by decide +kernel)

theorem wrongBool :
    -- an exception of `__eq__` taken for "not equal"; the result of `__ne__` turned into a `bool`; `NotImplemented` returned;
    -- the truth of `__eq__` not negated; `__eq__` called although the class has a `__ne__`
    ¬BoolIs (fun {_} W o => tryE (complexBool W o) (fun _ => true) (pure (W.bool true))) ∧
    ¬BoolIs (fun {_} W o => do let r ← complexBool W o; let t ← W.truth r; pure (W.bool t)) ∧
    ¬BoolIs (fun {_} W o => fun s => if W.has o "__ne__" s then W.call o "__ne__" [W.zero] s else complexBool W o s) ∧
    ¬BoolIs (fun {_} W o => do let r ← W.call o "__eq__" [W.zero]; let t ← W.truth r; pure (W.bool t)) ∧
    ¬BoolIs (fun {_} W o => do let r ← W.call o "__eq__" [W.zero]; let t ← W.truth r; pure (W.bool (!t))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (bool_unique h world x (st [ve])) (by decide +kernel)
  · exact absurd (bool_unique h world (obj 63) (st [.ok y])) (by decide +kernel)
  · exact absurd (bool_unique h world (obj 63) (st [.ok cNI])) (by decide +kernel)
  · exact absurd (bool_unique h world x (st [.ok cTrue])) (by decide +kernel)
  · exact absurd (bool_unique h world (obj 63) (st [.ok y])) (by decide +kernel)

theorem wrongComplex :
    -- `0j` when `float()` raises; the imaginary part `x` too; `-0.0` made `0.0`; a result that is no `float` made `0j`
    ¬RealComplexIs (fun {_} W o => tryE (realComplex W o) (fun _ => true) (pure (F64.zero false, F64.zero false))) ∧
    ¬RealComplexIs (fun {_} W o => do let v ← floatOf W o; pure (v, v)) ∧
    ¬RealComplexIs (fun {_} W o => do
      let v ← floatOf W o
      pure (if v.isZero then F64.zero false else v, F64.zero false)) ∧
    ¬RealComplexIs (fun {_} W o => tryE (realComplex W o) (fun e => e.className = "TypeError")
      (pure (F64.zero false, F64.zero false))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (realComplex_unique h world x (st [.error (.overflowError "e")])) (by decide +kernel)
  · exact absurd (realComplex_unique h world x (st [.ok (ofFloat (F64.ofInt 2))])) (by decide +kernel)
  · exact absurd (realComplex_unique h world x (st [.ok (ofFloat (F64.zero true))])) (by decide +kernel)
  · exact absurd (realComplex_unique h world x (st [.ok (ofInt 1)])) (by decide +kernel)

theorem wrongIndex :
    -- `0` when `__int__` raises; a result that is no `int` taken as `0`; a subclass result without the warning; `__index__`
    -- asked instead of `__int__`
    ¬IndexIs (fun {_} W o => tryE (integralIndex W o) (fun _ => true) (pure 0)) ∧
    ¬IndexIs (fun {_} W o => tryE (integralIndex W o) (fun e => e.className = "TypeError") (pure 0)) ∧
    ¬IndexIs (fun {_} W o => tryE (integralIndex W o) (fun e => e.className = "DeprecationWarning") (pure 1)) ∧
    ¬IndexIs (fun {_} W o => indexOf W o) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (index_unique h world x (st [ve])) (by decide +kernel)
  · exact absurd (index_unique h world x (st [.ok y])) (by decide +kernel)
  · exact absurd (index_unique h world x (st [.ok cTrue])) (by decide +kernel)
  · exact absurd (index_unique h world x (st [.ok (ofInt 3)])) (by decide +kernel)

theorem wrongIntegralFloat :
    -- an infinity for a huge int; an exception of `int(self)` swallowed; `float(self)` instead; one more
    ¬IntegralFloatIs (fun {_} W o => do let n ← intOf W o; pure (F64.ofInt n)) ∧
    ¬IntegralFloatIs (fun {_} W o => tryE (integralFloat W o) (fun _ => true) (pure (F64.zero false))) ∧
    ¬IntegralFloatIs (fun {_} W o => floatOf W o) ∧
    ¬IntegralFloatIs (fun {_} W o => do let n ← intOf W o; lift (PyLong_AsDouble (n + 1))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (integralFloat_unique h world x (st [.ok (ofInt (2 ^ 1024))])) (by decide +kernel)
  · exact absurd (integralFloat_unique h world x (st [ve])) (by decide +kernel)
  · exact absurd (integralFloat_unique h world x (st [.ok (ofInt 2)])) (by decide +kernel)
  · exact absurd (integralFloat_unique h world x (st [.ok (ofInt 2)])) (by decide +kernel)

theorem wrongRationalFloat :
    -- no division; the denominator read first; the ints rounded before the division, which overflows for `2**1024 / 2**1024`;
    -- an exception of the denominator swallowed; `inf` for a denominator `0`
    ¬RationalFloatIs (fun {_} W o => do let a ← W.getattr o "numerator"; let n ← intOf W a; lift (PyLong_AsDouble n)) ∧
    ¬RationalFloatIs (fun {_} W o => do
      let b ← W.getattr o "denominator"
      let d ← intOf W b
      let a ← W.getattr o "numerator"
      let n ← intOf W a
      lift (LongObj.FloatConv.trueDivSpec n d)) ∧
    ¬RationalFloatIs (fun {_} W o => do
      let a ← W.getattr o "numerator"
      let n ← intOf W a
      let b ← W.getattr o "denominator"
      let d ← intOf W b
      let u ← lift (PyLong_AsDouble n)
      let v ← lift (PyLong_AsDouble d)
      if d = 0 then raise (.zeroDivisionError "division by zero")
      pure (u.div v)) ∧
    ¬RationalFloatIs (fun {_} W o => tryE (rationalFloat W o) (fun e => e = .valueError "e") (pure (F64.zero false))) ∧
    ¬RationalFloatIs (fun {_} W o => tryE (rationalFloat W o) (fun e => e.className = "ZeroDivisionError") (pure (F64.inf false))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (rationalFloat_unique h world x (st [.ok (ofInt 1), .ok (ofInt 2)])) (by decide +kernel)
  · exact absurd (rationalFloat_unique h world x (st [.ok (ofInt 1), .ok (ofInt 2)])) (by decide +kernel)
  · exact absurd (rationalFloat_unique h world x (st [.ok (ofInt (2 ^ 1024)), .ok (ofInt (2 ^ 1024))])) (by decide +kernel)
  · exact absurd (rationalFloat_unique h world x (st [.ok (ofInt 1), ve])) (by decide +kernel)
  · exact absurd (rationalFloat_unique h world x (st [.ok (ofInt 1), .ok (ofInt 0)])) (by decide +kernel)

end PyLean.CoreLibs.Misc.Numbers.Eff
