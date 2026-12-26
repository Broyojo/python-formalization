import PyLean.Fractions.ObjPow
import PyLean.Fractions.ArithProps

/-!
`Fraction._operator_fallbacks` (fractions.py:616-724): the two functions it builds, for every
`monomorphic_operator` and `fallback_operator`, with their names and docstrings.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- `R` is `fallback(float(a), b)` from state `w`: `float(a)` may raise. -/
def FloatThen (rt : Rt) (a : Val) (w : W) (k : F64 → W → EStateM.Result PyExc W Val)
    (R : EStateM.Result PyExc W Val) : Prop :=
  (∀ e w1, toFloatV rt a w = .error e w1 → R = .error e w1) ∧
  (∀ x w1, toFloatV rt a w = .ok x w1 → R = k x w1)

/-- `R` is `mono(Fraction(x), b)` or `mono(a, Fraction(x))` (`k` is the call on the new Fraction). -/
def FracThen (rt : Rt) (D : DecTwin) (x : Val) (w : W) (k : Val → W → EStateM.Result PyExc W Val)
    (R : EStateM.Result PyExc W Val) : Prop :=
  (∀ e w1, newF rt D 0 x .none w = .error e w1 → R = .error e w1) ∧
  (∀ f w1, newF rt D 0 x .none w = .ok f w1 → R = k f w1)

/-- `forward(a, b)`: `isinstance(b, Fraction)` gives `mono(a, b)`; an int (or a bool, or an int
subclass instance) `mono(a, Fraction(b))`; a float `fallback(float(a), b)`; with
`handle_complex` a complex the same; anything else, a Decimal and a Rational that is not a
Fraction included, `NotImplemented`. -/
def ForwardBody : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (mono fb : Fn) (hc : Bool) (a : Val) (w : W),
    let F := (operatorFallbacks rt D mono fb hc).1
    F.name = "__".toList ++ fb.name ++ "__".toList ∧ F.doc = mono.doc ∧
    (∀ j, F.call a (.frac j) w = mono.call a (.frac j) w) ∧
    ((rt.cls 0).abstract = [] →
      (∀ n : Int, F.call a (.int n) w = mono.call a (.frac w.fracs.length)
        { w with fracs := w.fracs ++ [({ cls := 0, num := .int n, den := .int 1 } : FObj)] }) ∧
      (∀ b : Bool, F.call a (.bool b) w = mono.call a (.frac w.fracs.length)
        { w with fracs := w.fracs ++ [({ cls := 0, num := .int (if b then 1 else 0), den := .int 1 } : FObj)] })) ∧
    (∀ x : F64, FloatThen rt a w (fun y w1 => fb.call (.float y) (.float x) w1) (F.call a (.float x) w)) ∧
    (∀ re im : F64, (hc = true →
        FloatThen rt a w (fun y w1 => fb.call (.float y) (.complex re im) w1) (F.call a (.complex re im) w)) ∧
      (hc = false → F.call a (.complex re im) w = .ok .notImpl w)) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ x y, v = .pair x y) ∨ (∃ k, v = .cls k) ∨
        (∃ d, v = .dec d)) → F.call a v w = .ok .notImpl w) ∧
    -- an object: `Fraction`, `int`, `float`, `complex` asked in this order
    (∀ ob, (∀ e w1, rt.isFraction ob w = .error e w1 → F.call a (.obj ob) w = .error e w1) ∧
      (∀ w1, rt.isFraction ob w = .ok true w1 → F.call a (.obj ob) w = mono.call a (.obj ob) w1) ∧
      (∀ w1, rt.isFraction ob w = .ok false w1 →
        (∀ e w2, rt.isIntTy ob w1 = .error e w2 → F.call a (.obj ob) w = .error e w2) ∧
        (∀ w2, rt.isIntTy ob w1 = .ok true w2 →
          FracThen rt D (.obj ob) w2 (fun f w3 => mono.call a f w3) (F.call a (.obj ob) w)) ∧
        (∀ w2, rt.isIntTy ob w1 = .ok false w2 →
          (∀ e w3, rt.floatOf ob w2 = .error e w3 → F.call a (.obj ob) w = .error e w3) ∧
          (∀ x w3, rt.floatOf ob w2 = .ok (some x) w3 →
            FloatThen rt a w3 (fun y w4 => fb.call (.float y) (.obj ob) w4) (F.call a (.obj ob) w)) ∧
          (∀ w3, rt.floatOf ob w2 = .ok none w3 →
            (hc = false → F.call a (.obj ob) w = .ok .notImpl w3) ∧
            (hc = true →
              (∀ e w4, rt.isComplexTy ob w3 = .error e w4 → F.call a (.obj ob) w = .error e w4) ∧
              (∀ w4, rt.isComplexTy ob w3 = .ok false w4 → F.call a (.obj ob) w = .ok .notImpl w4) ∧
              (∀ w4, rt.isComplexTy ob w3 = .ok true w4 →
                FloatThen rt a w4 (fun y w5 => fb.call (.float y) (.obj ob) w5) (F.call a (.obj ob) w)))))))

/-- `reverse(b, a)`, the reflected method of `b`: a Rational `a` gives `mono(Fraction(a), b)`, a
`numbers.Real` `fallback(float(a), float(b))`, with `handle_complex` a `numbers.Complex`
`fallback(complex(a), float(b))`, anything else `NotImplemented`. The left operand stays on the
left, and is converted first. -/
def ReverseBody : Prop :=
  ∀ (rt : Rt) (D : DecTwin) (mono fb : Fn) (hc : Bool) (b : Val) (w : W),
    let F := (operatorFallbacks rt D mono fb hc).2
    F.name = "__r".toList ++ fb.name ++ "__".toList ∧ F.doc = mono.doc ∧
    ((rt.cls 0).abstract = [] →
      (∀ n : Int, F.call b (.int n) w = mono.call (.frac w.fracs.length) b
        { w with fracs := w.fracs ++ [({ cls := 0, num := .int n, den := .int 1 } : FObj)] }) ∧
      (∀ t : Bool, F.call b (.bool t) w = mono.call (.frac w.fracs.length) b
        { w with fracs := w.fracs ++ [({ cls := 0, num := .int (if t then 1 else 0), den := .int 1 } : FObj)] }) ∧
      (∀ j o, w.fracs[j]? = some o → F.call b (.frac j) w = mono.call (.frac w.fracs.length) b
        { w with fracs := w.fracs ++ [({ cls := 0, num := o.num, den := o.den } : FObj)] })) ∧
    (∀ x : F64, FloatThen rt b w (fun y w1 => fb.call (.float x) (.float y) w1) (F.call b (.float x) w)) ∧
    (∀ re im : F64, (hc = true →
        FloatThen rt b w (fun y w1 => fb.call (.complex re im) (.float y) w1) (F.call b (.complex re im) w)) ∧
      (hc = false → F.call b (.complex re im) w = .ok .notImpl w)) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ x y, v = .pair x y) ∨ (∃ k, v = .cls k) ∨
        (∃ d, v = .dec d)) → F.call b v w = .ok .notImpl w) ∧
    -- an object: `numbers.Rational`, `numbers.Real`, `numbers.Complex` asked in this order
    (∀ ob, (∀ e w1, rt.isRational ob w = .error e w1 → F.call b (.obj ob) w = .error e w1) ∧
      (∀ w1, rt.isRational ob w = .ok true w1 →
        FracThen rt D (.obj ob) w1 (fun f w2 => mono.call f b w2) (F.call b (.obj ob) w)) ∧
      (∀ w1, rt.isRational ob w = .ok false w1 →
        (∀ e w2, rt.isReal ob w1 = .error e w2 → F.call b (.obj ob) w = .error e w2) ∧
        (∀ w2, rt.isReal ob w1 = .ok true w2 →
          (∀ e w3, rt.toFloat (.obj ob) w2 = .error e w3 → F.call b (.obj ob) w = .error e w3) ∧
          (∀ x w3, rt.toFloat (.obj ob) w2 = .ok x w3 →
            FloatThen rt b w3 (fun y w4 => fb.call (.float x) (.float y) w4) (F.call b (.obj ob) w))) ∧
        (∀ w2, rt.isReal ob w1 = .ok false w2 →
          (hc = false → F.call b (.obj ob) w = .ok .notImpl w2) ∧
          (hc = true →
            (∀ e w3, rt.isComplexABC ob w2 = .error e w3 → F.call b (.obj ob) w = .error e w3) ∧
            (∀ w3, rt.isComplexABC ob w2 = .ok false w3 → F.call b (.obj ob) w = .ok .notImpl w3) ∧
            (∀ w3, rt.isComplexABC ob w2 = .ok true w3 →
              (∀ e w4, rt.toComplex (.obj ob) w3 = .error e w4 → F.call b (.obj ob) w = .error e w4) ∧
              (∀ z w4, rt.toComplex (.obj ob) w3 = .ok z w4 →
                FloatThen rt b w4 (fun y w5 => fb.call z (.float y) w5) (F.call b (.obj ob) w)))))))

/-- `_operator_fallbacks(mono, fallback, handle_complex)` for every two functions, with
`float(a)` of a Fraction `n/d` as int true division, whose too large quotient is the
`OverflowError`; and `Fraction.__add__` built from `_add` on int slots, as one instance: its
result with an int `m` is the new Fraction `_add` makes of `n/d` and `m/1`, and `m + a` keeps
the order of the operands (seen with `_sub`). -/
def OperatorFallbacksBody : Prop :=
  ForwardBody ∧ ReverseBody ∧
  (∀ (rt : Rt) (D : DecTwin) (mono fb : Fn), operatorFallbacks rt D mono fb = operatorFallbacks rt D mono fb true) ∧
  (∀ (rt : Rt) (i : Nat) (o : FObj) (w : W) (n d : Int), w.fracs[i]? = some o → o.num = .int n → o.den = .int d →
    toFloatV rt (.frac i) w = match trueDiv n d with
      | .ok x => .ok x w
      | .error e => .error e w) ∧
  (∀ n d : Int, d ≠ 0 → n ≠ 0 → (F64.ofRat ((n : Rat) / d)).isInf = true →
    trueDiv n d = .error (.overflowError "integer division result too large for a float")) ∧
  (∀ (rt : Rt) (D : DecTwin) (fb : Fn) (doc : List Char) (f : Frac → Frac → Py Frac) (i : Nat) (o : FObj)
      (w : W) (n d m : Int), (rt.cls 0).abstract = [] → w.fracs[i]? = some o → o.num = .int n → o.den = .int d →
    let P := operatorFallbacks rt D (monoF rt doc f) fb
    let w1 : W := { w with fracs := w.fracs ++ [({ cls := 0, num := .int m, den := .int 1 } : FObj)] }
    (∀ r, f ⟨n, d⟩ ⟨m, 1⟩ = .ok r → P.1.call (.frac i) (.int m) w = stored 0 (.int r.num) (.int r.den) w1) ∧
    (∀ r, f ⟨m, 1⟩ ⟨n, d⟩ = .ok r → P.2.call (.frac i) (.int m) w = stored 0 (.int r.num) (.int r.den) w1) ∧
    (∀ e, f ⟨n, d⟩ ⟨m, 1⟩ = .error e → P.1.call (.frac i) (.int m) w = .error e w1) ∧
    (∀ e, f ⟨m, 1⟩ ⟨n, d⟩ = .error e → P.2.call (.frac i) (.int m) w = .error e w1))

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem newF_int1 (rt : Rt) (D : DecTwin) (n : Int) (w : W) (h : (rt.cls 0).abstract = []) :
    newF rt D 0 (.int n) .none w = stored 0 (.int n) (.int 1) w := (newOneArg_proven rt D 0 w h).2.1 n
theorem newF_bool1 (rt : Rt) (D : DecTwin) (b : Bool) (w : W) (h : (rt.cls 0).abstract = []) :
    newF rt D 0 (.bool b) .none w = stored 0 (.int (if b then 1 else 0)) (.int 1) w :=
  (newOneArg_proven rt D 0 w h).2.2.1 b
theorem newF_frac1 (rt : Rt) (D : DecTwin) (j : Nat) (o : FObj) (w : W) (h : (rt.cls 0).abstract = [])
    (hj : w.fracs[j]? = some o) : newF rt D 0 (.frac j) .none w = stored 0 o.num o.den w :=
  (newOneArg_proven rt D 0 w h).2.2.2.1 j o hj

theorem forwardBody_proven : ForwardBody := by
  intro rt D mono fb hc a w
  refine ⟨rfl, rfl, fun j => ?_, fun h0 => ⟨fun n => ?_, fun b => ?_⟩, fun x => ⟨fun e w1 h1 => ?_, fun y w1 h1 => ?_⟩,
    fun re im => ⟨fun hc' => ⟨fun e w1 h1 => ?_, fun y w1 h1 => ?_⟩, fun hc' => ?_⟩, fun v hv => ?_, fun ob =>
    ⟨fun e w1 h1 => ?_, fun w1 h1 => ?_, fun w1 h1 => ⟨fun e w2 h2 => ?_, fun w2 h2 => ⟨fun e w3 h3 => ?_, fun f w3 h3 => ?_⟩,
      fun w2 h2 => ⟨fun e w3 h3 => ?_, fun x w3 h3 => ⟨fun e w4 h4 => ?_, fun y w4 h4 => ?_⟩, fun w3 h3 =>
        ⟨fun hc' => ?_, fun hc' => ⟨fun e w4 h4 => ?_, fun w4 h4 => ?_, fun w4 h4 =>
          ⟨fun e w5 h5 => ?_, fun y w5 h5 => ?_⟩⟩⟩⟩⟩⟩⟩
  · simp [operatorFallbacks, isFraction]
  · simp [operatorFallbacks, isFraction, isIntTy, newF_int1 rt D n w h0, stored]
  · simp [operatorFallbacks, isFraction, isIntTy, newF_bool1 rt D b w h0, stored]
  · simp [operatorFallbacks, isFraction, isIntTy, floatOf, h1]
  · simp [operatorFallbacks, isFraction, isIntTy, floatOf, h1]
  · simp [operatorFallbacks, isFraction, isIntTy, floatOf, isComplexTy, hc', h1]
  · simp [operatorFallbacks, isFraction, isIntTy, floatOf, isComplexTy, hc', h1]
  · simp [operatorFallbacks, isFraction, isIntTy, floatOf, hc']
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨x, y, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ <;> cases hc <;>
      simp [operatorFallbacks, isFraction, isIntTy, floatOf, isComplexTy]
  · simp [operatorFallbacks, isFraction, h1]
  · simp [operatorFallbacks, isFraction, h1]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, h3]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, h3]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3, h4]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3, h4]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3, hc']
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3, hc', isComplexTy, h4]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3, hc', isComplexTy, h4]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3, hc', isComplexTy, h4, h5]
  · simp [operatorFallbacks, isFraction, h1, isIntTy, h2, floatOf, h3, hc', isComplexTy, h4, h5]

theorem reverseBody_proven : ReverseBody := by
  intro rt D mono fb hc b w
  refine ⟨rfl, rfl, fun h0 => ⟨fun n => ?_, fun t => ?_, fun j o hj => ?_⟩, fun x => ⟨fun e w1 h1 => ?_, fun y w1 h1 => ?_⟩,
    fun re im => ⟨fun hc' => ⟨fun e w1 h1 => ?_, fun y w1 h1 => ?_⟩, fun hc' => ?_⟩, fun v hv => ?_, fun ob =>
    ⟨fun e w1 h1 => ?_, fun w1 h1 => ⟨fun e w2 h2 => ?_, fun f w2 h2 => ?_⟩, fun w1 h1 => ⟨fun e w2 h2 => ?_,
      fun w2 h2 => ⟨fun e w3 h3 => ?_, fun x w3 h3 => ⟨fun e w4 h4 => ?_, fun y w4 h4 => ?_⟩⟩, fun w2 h2 =>
        ⟨fun hc' => ?_, fun hc' => ⟨fun e w3 h3 => ?_, fun w3 h3 => ?_, fun w3 h3 => ⟨fun e w4 h4 => ?_, fun z w4 h4 =>
          ⟨fun e w5 h5 => ?_, fun y w5 h5 => ?_⟩⟩⟩⟩⟩⟩⟩
  · simp [operatorFallbacks, isRational, newF_int1 rt D n w h0, stored]
  · simp [operatorFallbacks, isRational, newF_bool1 rt D t w h0, stored]
  · simp [operatorFallbacks, isRational, newF_frac1 rt D j o w h0 hj, stored]
  · simp [operatorFallbacks, isRational, isReal, toFloatV.eq_1, h1]
  · simp [operatorFallbacks, isRational, isReal, toFloatV.eq_1, h1]
  · simp [operatorFallbacks, isRational, isReal, isComplexABC, toComplexV, hc', h1]
  · simp [operatorFallbacks, isRational, isReal, isComplexABC, toComplexV, hc', h1]
  · simp [operatorFallbacks, isRational, isReal, hc']
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨x, y, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ <;> cases hc <;>
      simp [operatorFallbacks, isRational, isReal, isComplexABC]
  · simp [operatorFallbacks, isRational, h1]
  · simp [operatorFallbacks, isRational, h1, h2]
  · simp [operatorFallbacks, isRational, h1, h2]
  · simp [operatorFallbacks, isRational, h1, isReal, h2]
  · have : toFloatV rt (.obj ob) w2 = .error e w3 := h3
    simp [operatorFallbacks, isRational, h1, isReal, h2, this]
  · have : toFloatV rt (.obj ob) w2 = .ok x w3 := h3
    simp [operatorFallbacks, isRational, h1, isReal, h2, this, h4]
  · have : toFloatV rt (.obj ob) w2 = .ok x w3 := h3
    simp [operatorFallbacks, isRational, h1, isReal, h2, this, h4]
  · simp [operatorFallbacks, isRational, h1, isReal, h2, hc']
  · simp [operatorFallbacks, isRational, h1, isReal, h2, hc', isComplexABC, h3]
  · simp [operatorFallbacks, isRational, h1, isReal, h2, hc', isComplexABC, h3]
  · simp [operatorFallbacks, isRational, h1, isReal, h2, hc', isComplexABC, h3, toComplexV, h4]
  · simp [operatorFallbacks, isRational, h1, isReal, h2, hc', isComplexABC, h3, toComplexV, h4, h5]
  · simp [operatorFallbacks, isRational, h1, isReal, h2, hc', isComplexABC, h3, toComplexV, h4, h5]

theorem operatorFallbacksBody_proven : OperatorFallbacksBody := by
  refine ⟨forwardBody_proven, reverseBody_proven, fun _ _ _ _ => rfl, fun rt i o w n d h hn hd => ?_,
    fun n d hd hn hi => ?_, ?_⟩
  · exact floatF_eq rt i o w n d h hn hd
  · simp [trueDiv, hd, hn, hi]
  · intro rt D fb doc f i o w n d m h0 h hn hd P w1
    have hlt : i < w.fracs.length := by
      rcases Nat.lt_or_ge i w.fracs.length with hl | hl
      · exact hl
      · simp [List.getElem?_eq_none hl] at h
    have hi' : w1.fracs[i]? = some o := by
      simp only [w1]; rw [List.getElem?_append_left hlt]; exact h
    have hm' : w1.fracs[w.fracs.length]? = some { cls := 0, num := .int m, den := .int 1 } := by simp [w1]
    have hf := (forwardBody_proven rt D (monoF rt doc f) fb true (.frac i) w).2.2.2.1 h0 |>.1 m
    have hr := (reverseBody_proven rt D (monoF rt doc f) fb true (.frac i) w).2.2.1 h0 |>.1 m
    refine ⟨fun r hr1 => hf.trans ?_, fun r hr1 => hr.trans ?_, fun e hr1 => hf.trans ?_, fun e hr1 => hr.trans ?_⟩ <;>
      (show (monoF rt doc f).call _ _ w1 = _
       simp [monoF, hi', hm', hn, hd, hr1, liftPy, newObj, h0, stored])

end

end PyLean.Fractions.Obj
