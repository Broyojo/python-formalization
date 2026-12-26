import PyLean.Fractions.ObjNew

/-!
The whole behaviour of `Fraction.__eq__` (fractions.py:1000-1019).
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- `R` is what fractions.py:1009-1019 gives for the operand `b` (after a zero imaginary part
was dropped) from state `w`: `isinstance(b, float)` is asked; a non-float is `NotImplemented`; a
NaN or an infinity gives `0.0 == b`; a finite float goes through `a.from_float(b)`, built on
`a`'s class, and then `a == F`. -/
def EqRest (rt : Rt) (a : Nat) (b : Val) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  (∀ e w1, floatOf rt b w = .error e w1 → R = .error e w1) ∧
  (∀ w1, floatOf rt b w = .ok none w1 → R = .ok .notImpl w1) ∧
  (∀ x w1, floatOf rt b w = .ok (some x) w1 →
    ((x.isNaN || x.isInf) = true → R = eqV rt (.float (F64.zero false)) b w1) ∧
    ((x.isNaN || x.isInf) = false → ∀ o1, w1.fracs[a]? = some o1 →
      (∀ e w2, fromFloat rt o1.cls b w1 = .error e w2 → R = .error e w2) ∧
      (∀ f w2, fromFloat rt o1.cls b w1 = .ok f w2 → R = eqSelf rt a f w2)))

/-- `a._numerator == b._numerator and a._denominator == b._denominator` for the Fractions `a` and
`b = j`, whatever their slots: the first `==`, its truth value, and only if that is true the
second `==`, whose slots are read then. The object the last `==` gave is the answer, when `P`
allows it. -/
def EqSlots (rt : Rt) (P : Val → Prop) (a j : Nat) (w : W) (R : EStateM.Result PyExc W Val) : Prop :=
  ∀ o o', w.fracs[a]? = some o → w.fracs[j]? = some o' →
  After (eqV rt o.num o'.num w) R fun r w1 => After (truthV rt r w1) R fun same w2 =>
    (same = false → P r → R = .ok r w2) ∧
    (same = true → ∀ o2 o2', w2.fracs[a]? = some o2 → w2.fracs[j]? = some o2' →
      After (eqV rt o2.den o2'.den w2) R fun r w3 => P r → R = .ok r w3)

/-- `a.__eq__(b)` for a Fraction `a` with slots `o`.

First, slots that are ints `n`, `d`: an int, a bool or another Fraction is compared slot by
slot; a NaN or an infinity is unequal; a finite float compares with its exact ratio `p/q`, so
for a Fraction in lowest terms the answer is whether the two numbers are equal; a complex with
zero imaginary part answers as its real part, any other complex, and every other value, is
`NotImplemented`.

Then any slots and any object: the answers are asked in the source's order, a different
numerator leaves the denominator unread, the object `==` returns is passed on as it is (its
truth value only decides whether to go on), and each exception propagates. This holds against an
int, a bool, a Fraction (`EqSlots`), a float and an object. A finite float goes through a new
Fraction `F` of `a`'s class with its exact ratio, and `a == F` compares the slots of `a` and `F`
again; there the statement leaves out an `==` between slots that gives `NotImplemented`, which the
operator never does (`do_richcompare`, Objects/object.c:1048-1094). -/
def EqIs (f : Rt → Nat → Val → M Val) : Prop :=
  ∀ (rt : Rt) (a : Nat) (o : FObj) (w : W), w.fracs[a]? = some o →
    (∀ n d : Int, o.num = .int n → o.den = .int d →
      (∀ m : Int, f rt a (.int m) w = .ok (.bool (decide (n = m ∧ d = 1))) w) ∧
      (∀ b : Bool, f rt a (.bool b) w = .ok (.bool (decide (n = (if b then 1 else 0) ∧ d = 1))) w) ∧
      (∀ j o' n' d', w.fracs[j]? = some o' → o'.num = .int n' → o'.den = .int d' →
        f rt a (.frac j) w = .ok (.bool (decide (n = n' ∧ d = d'))) w) ∧
      (∀ x : F64, (x.isNaN = true ∨ x.isInf = true) → f rt a (.float x) w = .ok (.bool false) w) ∧
      (∀ x : F64, x.isFinite = true → (rt.cls o.cls).abstract = [] →
        ∃ p q : Int, 0 < q ∧ Int.gcd p q = 1 ∧ (p : Rat) / q = x.toRat ∧
          f rt a (.float x) w = .ok (.bool (decide (n = p ∧ d = q)))
            { w with fracs := w.fracs ++ [({ cls := o.cls, num := .int p, den := .int q } : FObj)] } ∧
          (0 < d → Int.gcd n d = 1 → ((n = p ∧ d = q) ↔ (n : Rat) / d = x.toRat)))) ∧
    -- a bool, a Fraction or a float against any slots
    (∀ b : Bool, f rt a (.bool b) w = f rt a (.int (if b then 1 else 0)) w) ∧
    (∀ j, EqSlots rt (fun _ => True) a j w (f rt a (.frac j) w)) ∧
    (∀ x : F64, (x.isNaN = true ∨ x.isInf = true) → f rt a (.float x) w = .ok (.bool false) w) ∧
    (∀ x : F64, x.isFinite = true →
      ((rt.cls o.cls).abstract ≠ [] → f rt a (.float x) w =
        .error (.typeError (abstractMsg (rt.cls o.cls).name (rt.cls o.cls).abstract)) w) ∧
      ((rt.cls o.cls).abstract = [] → ∃ p q : Int, 0 < q ∧ Int.gcd p q = 1 ∧ (p : Rat) / q = x.toRat ∧
        EqSlots rt (· ≠ .notImpl) a w.fracs.length
          { w with fracs := w.fracs ++ [({ cls := o.cls, num := .int p, den := .int q } : FObj)] }
          (f rt a (.float x) w))) ∧
    (∀ re im : F64, f rt a (.complex re im) w =
      if F64.eq im (F64.zero false) then f rt a (.float re) w else .ok .notImpl w) ∧
    (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ x y, v = .pair x y) ∨ (∃ k, v = .cls k) ∨
        (∃ d, v = .dec d)) → f rt a v w = .ok .notImpl w) ∧
    -- an exact int against any slots
    (∀ m : Int,
      (∀ e w1, eqV rt o.num (.int m) w = .error e w1 → f rt a (.int m) w = .error e w1) ∧
      (∀ r w1, eqV rt o.num (.int m) w = .ok r w1 →
        (∀ e w2, truthV rt r w1 = .error e w2 → f rt a (.int m) w = .error e w2) ∧
        (∀ w2, truthV rt r w1 = .ok false w2 → f rt a (.int m) w = .ok r w2) ∧
        (∀ w2 o2, truthV rt r w1 = .ok true w2 → w2.fracs[a]? = some o2 →
          f rt a (.int m) w = eqV rt o2.den (.int 1) w2))) ∧
    -- an object
    (∀ ob, (∀ e w1, rt.isRational ob w = .error e w1 → f rt a (.obj ob) w = .error e w1) ∧
      (∀ w1 o1, rt.isRational ob w = .ok true w1 → w1.fracs[a]? = some o1 →
        (∀ e w2, rt.numerator ob w1 = .error e w2 → f rt a (.obj ob) w = .error e w2) ∧
        (∀ bn w2, rt.numerator ob w1 = .ok bn w2 →
          (∀ e w3, eqV rt o1.num bn w2 = .error e w3 → f rt a (.obj ob) w = .error e w3) ∧
          (∀ r w3, eqV rt o1.num bn w2 = .ok r w3 →
            (∀ e w4, truthV rt r w3 = .error e w4 → f rt a (.obj ob) w = .error e w4) ∧
            (∀ w4, truthV rt r w3 = .ok false w4 → f rt a (.obj ob) w = .ok r w4) ∧
            (∀ w4 o4, truthV rt r w3 = .ok true w4 → w4.fracs[a]? = some o4 →
              (∀ e w5, rt.denominator ob w4 = .error e w5 → f rt a (.obj ob) w = .error e w5) ∧
              (∀ bd w5, rt.denominator ob w4 = .ok bd w5 →
                f rt a (.obj ob) w = eqV rt o4.den bd w5))))) ∧
      (∀ w1, rt.isRational ob w = .ok false w1 →
        (∀ e w2, rt.isComplexABC ob w1 = .error e w2 → f rt a (.obj ob) w = .error e w2) ∧
        (∀ w2, rt.isComplexABC ob w1 = .ok false w2 → EqRest rt a (.obj ob) w2 (f rt a (.obj ob) w)) ∧
        (∀ w2, rt.isComplexABC ob w1 = .ok true w2 →
          (∀ e w3, rt.imag ob w2 = .error e w3 → f rt a (.obj ob) w = .error e w3) ∧
          (∀ im w3, rt.imag ob w2 = .ok im w3 →
            (∀ e w4, eqV rt im (.int 0) w3 = .error e w4 → f rt a (.obj ob) w = .error e w4) ∧
            (∀ r w4, eqV rt im (.int 0) w3 = .ok r w4 →
              (∀ e w5, truthV rt r w4 = .error e w5 → f rt a (.obj ob) w = .error e w5) ∧
              (∀ w5, truthV rt r w4 = .ok false w5 → EqRest rt a (.obj ob) w5 (f rt a (.obj ob) w)) ∧
              (∀ w5, truthV rt r w4 = .ok true w5 →
                (∀ e w6, rt.real ob w5 = .error e w6 → f rt a (.obj ob) w = .error e w6) ∧
                (∀ b w6, rt.real ob w5 = .ok b w6 → EqRest rt a b w6 (f rt a (.obj ob) w))))))))

/-- `Fraction.__eq__`; and `a == F` for two Fractions of one class, which it reaches for a finite
float (or float subclass) operand, compares their slots. -/
def EqBody : Prop :=
  EqIs eqF ∧
  ∀ (rt : Rt) (a j : Nat) (w : W), (w.fracs[a]?).map FObj.cls = (w.fracs[j]?).map FObj.cls →
    EqSlots rt (· ≠ .notImpl) a j w (eqSelf rt a (.frac j) w)

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

/-- fractions.py:1009-1019 as a program. -/
def eqTail (rt : Rt) (a : Nat) (b : Val) : M Val := do
  match ← floatOf rt b with
  | some x =>
    if x.isNaN || x.isInf then eqV rt (.float (F64.zero false)) b
    else
      let f ← fromFloat rt (← getF a).cls b
      eqSelf rt a f
  | none => return .notImpl

theorem eqTail_rest (rt : Rt) (a : Nat) (b : Val) (w : W) : EqRest rt a b w (eqTail rt a b w) := by
  refine ⟨fun e w1 h => by simp [eqTail, h], fun w1 h => by simp [eqTail, h], fun x w1 h =>
    ⟨fun hx => ?_, fun hx o1 ho => ⟨fun e w2 h2 => ?_, fun f w2 h2 => ?_⟩⟩⟩
  · simp only [eqTail, bind, EStateM.bind, h, hx, ↓reduceIte]
  · simp only [eqTail, bind, EStateM.bind, h, hx, Bool.false_eq_true, ↓reduceIte, getF, ho, h2]
  · simp only [eqTail, bind, EStateM.bind, h, hx, Bool.false_eq_true, ↓reduceIte, getF, ho, h2]

theorem eqF_eq (rt : Rt) (a : Nat) (b : Val) (hb : ∀ m, b ≠ .int m) :
    eqF rt a b = (do
      if ← isRational rt b then return ← eqRat rt a b
      let b ← do
        if ← isComplexABC rt b then
          if ← truthV rt (← eqV rt (← imagOf rt b) (.int 0)) then realOf rt b else pure b
        else pure b
      eqTail rt a b) := by
  cases b <;> first | exact absurd rfl (hb _) | rfl

theorem eqF_float (rt : Rt) (a : Nat) (x : F64) : eqF rt a (.float x) = eqTail rt a (.float x) := by
  rw [eqF_eq _ _ _ (by simp)]
  funext w
  have h0 : (F64.zero false).isNaN = false := by decide
  have h1 : (F64.zero false).isInf = false := by decide
  have hz : F64.eq (F64.zero false) (F64.zero false) = true := by simp [F64.eq, h0, h1]
  simp [isRational, isComplexABC, imagOf, eqV, hz, truthV, realOf]

theorem f64_zero_eq (x : F64) (h : x.isNaN = true ∨ x.isInf = true) :
    F64.eq (F64.zero false) x = false := by
  have h0 : (F64.zero false).isNaN = false := by decide
  have h1 : (F64.zero false).isInf = false := by decide
  rcases h with h | h
  · simp [F64.eq, h]
  · simp [F64.eq, h, h0, h1]

theorem eqRat_slots (rt : Rt) (a j : Nat) (w : W) : EqSlots rt (fun _ => True) a j w (eqRat rt a (.frac j) w) := by
  intro o o' h h'
  refine ⟨fun e w1 h1 => ?_, fun r w1 h1 => ⟨fun e w2 h2 => ?_, fun z w2 h2 => ⟨fun hz _ => ?_,
    fun hz o2 o2' ho2 ho2' => ⟨fun e w3 h3 => ?_, fun r w3 h3 _ => ?_⟩⟩⟩⟩
  · simp [eqRat, h, numeratorOf, h', h1]
  · simp [eqRat, h, numeratorOf, h', h1, h2]
  all_goals subst hz
  · simp [eqRat, h, numeratorOf, h', h1, h2]
  · simp [eqRat, h, numeratorOf, h', h1, h2, denominatorOf, ho2, ho2', h3]
  · simp [eqRat, h, numeratorOf, h', h1, h2, denominatorOf, ho2, ho2', h3]

theorem eqSelf_slots (rt : Rt) (a j : Nat) (w : W) (hc : (w.fracs[a]?).map FObj.cls = (w.fracs[j]?).map FObj.cls) :
    EqSlots rt (· ≠ .notImpl) a j w (eqSelf rt a (.frac j) w) := by
  intro o o' h h'
  have hc' : o'.cls = o.cls := by rw [h, h'] at hc; simpa using hc.symm
  refine ⟨fun e w1 h1 => ?_, fun r w1 h1 => ⟨fun e w2 h2 => ?_, fun z w2 h2 => ⟨fun hz hr => ?_,
    fun hz o2 o2' ho2 ho2' => ⟨fun e w3 h3 => ?_, fun r w3 h3 hr => ?_⟩⟩⟩⟩
  · simp [eqSelf, hc', eqRat, h, numeratorOf, h', h1]
  · simp [eqSelf, hc', eqRat, h, numeratorOf, h', h1, h2]
  all_goals subst hz
  · simp [eqSelf, hc', eqRat, h, numeratorOf, h', h1, h2, hr]
  · simp [eqSelf, hc', eqRat, h, numeratorOf, h', h1, h2, denominatorOf, ho2, ho2', h3]
  · simp [eqSelf, hc', eqRat, h, numeratorOf, h', h1, h2, denominatorOf, ho2, ho2', h3, hr]

theorem eqF_special (rt : Rt) (a : Nat) (x : F64) (hx : x.isNaN = true ∨ x.isInf = true) (w : W) :
    eqF rt a (.float x) w = .ok (.bool false) w := by
  have hni : (x.isNaN || x.isInf) = true := by simpa using hx
  rw [eqF_float]
  simp only [eqTail, bind, EStateM.bind, floatOf, pure, EStateM.pure, hni, ↓reduceIte, eqV, f64_zero_eq x hx]

theorem eqIs_proven : EqIs eqF := by
  intro rt a o w h
  refine ⟨fun n d hn hd => ⟨fun m => ?_, fun b => ?_, fun j o' n' d' hj hn' hd' => ?_, fun x hx => ?_,
    fun x hx habs => ?_⟩, fun b => ?_, fun j => ?_, fun x hx => eqF_special rt a x hx w, fun x hx =>
      ⟨fun habs => ?_, fun habs => ?_⟩, fun re im => ?_, fun v hv => ?_, fun m => ?_, fun ob => ?_⟩
  · by_cases h1 : n = m <;> simp [eqF, h, hn, hd, eqV, truthV, h1] <;> rw [Bool.eq_iff_iff] <;> simp
  · by_cases h1 : n = (if b = true then 1 else 0) <;>
      simp [eqF, isRational, eqRat, h, hn, hd, numeratorOf, denominatorOf, eqV, truthV, h1] <;> rw [Bool.eq_iff_iff] <;> simp
  · by_cases h1 : n = n' <;>
      simp [eqF, isRational, eqRat, h, hn, hd, hj, hn', hd', numeratorOf, denominatorOf, eqV, truthV, h1] <;> rw [Bool.eq_iff_iff] <;> simp
  · exact eqF_special rt a x hx w
  · obtain ⟨p, q, hr, hq0, hv, hg⟩ := float_ratio_finite hx
    refine ⟨p, q, hq0, hg, hv, ?_, fun hd0 hgn => ?_⟩
    · have hni : (x.isNaN || x.isInf) = false := by
        simp [F64.isNaN_false_of_finite hx, F64.isInf_false_of_finite hx]
      have hlt : a < w.fracs.length := by
        rcases Nat.lt_or_ge a w.fracs.length with hl | hl
        · exact hl
        · simp [List.getElem?_eq_none hl] at h
      have ha' : (w.fracs ++ [({ cls := o.cls, num := .int p, den := .int q } : FObj)])[a]? = some o := by
        rw [List.getElem?_append_left hlt]; exact h
      rw [eqF_float]
      by_cases h1 : n = p <;>
        simp [eqTail, floatOf, hni, h, fromFloat, isIntegral, ratioOf, pairOf, hr, callFCI_eq, unpackR,
          newObj, habs, eqSelf, ha', eqRat, numeratorOf, denominatorOf, hn, hd, eqV, truthV, h1] <;> rw [Bool.eq_iff_iff] <;> simp
    · rw [← hv]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro he
        have e1 := (rat_cross_le n d p q hd0 hq0).mpr (by rw [he]; exact Rat.le_refl)
        have e2 := (rat_cross_le p q n d hq0 hd0).mpr (by rw [he]; exact Rat.le_refl)
        have := normal_eq_of_cross (a := ⟨n, d⟩) (b := ⟨p, q⟩) ⟨hd0, hgn⟩ ⟨hq0, hg⟩ (by
          simp only
          rw [Int.mul_comm d p] at e1; rw [Int.mul_comm q n] at e2; omega)
        simpa using this
  · rw [eqF_eq _ _ _ (by simp)]
    rcases h1 : eqV rt o.num (.int (if b then 1 else 0)) w with ⟨r, w1⟩ | ⟨e, w1⟩
    · rcases h2 : truthV rt r w1 with ⟨z, w2⟩ | ⟨e, w2⟩
      · cases z
        · simp [eqF, isRational, eqRat, h, numeratorOf, h1, h2]
        · cases h3 : w2.fracs[a]? <;> simp [eqF, isRational, eqRat, h, numeratorOf, h1, h2, denominatorOf, h3]
      · simp [eqF, isRational, eqRat, h, numeratorOf, h1, h2]
    · simp [eqF, isRational, eqRat, h, numeratorOf, h1]
  · have := eqRat_slots rt a j w
    rw [eqF_eq _ _ _ (by simp)]
    simpa [isRational] using this
  · obtain ⟨p, q, hr, -⟩ := float_ratio_finite hx
    have hni : (x.isNaN || x.isInf) = false := by
      simp [F64.isNaN_false_of_finite hx, F64.isInf_false_of_finite hx]
    rw [eqF_float]
    simp [eqTail, floatOf, hni, h, fromFloat, isIntegral, ratioOf, pairOf, hr, callFCI_eq, unpackR, newObj, habs]
  · obtain ⟨p, q, hr, hq0, hv, hg⟩ := float_ratio_finite hx
    refine ⟨p, q, hq0, hg, hv, ?_⟩
    have hni : (x.isNaN || x.isInf) = false := by
      simp [F64.isNaN_false_of_finite hx, F64.isInf_false_of_finite hx]
    have hlt : a < w.fracs.length := by
      rcases Nat.lt_or_ge a w.fracs.length with hl | hl
      · exact hl
      · simp [List.getElem?_eq_none hl] at h
    have e : eqF rt a (.float x) w = eqSelf rt a (.frac w.fracs.length)
        { w with fracs := w.fracs ++ [({ cls := o.cls, num := .int p, den := .int q } : FObj)] } := by
      rw [eqF_float]
      simp [eqTail, floatOf, hni, h, fromFloat, isIntegral, ratioOf, pairOf, hr, callFCI_eq, unpackR, newObj, habs]
    rw [e]
    exact eqSelf_slots _ _ _ _ (by simp [List.getElem?_append_left hlt, h])
  · rw [eqF_eq _ _ _ (by simp), eqF_float]
    by_cases hi : F64.eq im (F64.zero false) = true
    · simp [isRational, isComplexABC, imagOf, eqV, truthV, realOf, hi]
    · simp [isRational, isComplexABC, imagOf, eqV, truthV, hi, eqTail, floatOf]
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨x, y, rfl⟩ | ⟨k, rfl⟩ | ⟨d, rfl⟩ <;>
      simp [eqF, isRational, isComplexABC, floatOf]
  · exact ⟨fun e w1 h1 => by simp [eqF, h, h1], fun r w1 h1 => ⟨fun e w2 h2 => by simp [eqF, h, h1, h2],
      fun w2 h2 => by simp [eqF, h, h1, h2], fun w2 o2 h2 ho2 => by simp [eqF, h, h1, h2, ho2]⟩⟩
  · rw [eqF_eq _ _ _ (by simp)]
    refine ⟨fun e w1 h1 => by simp [isRational, h1], fun w1 o1 h1 ho1 => ⟨fun e w2 h2 => ?_, fun bn w2 h2 =>
      ⟨fun e w3 h3 => ?_, fun r w3 h3 => ⟨fun e w4 h4 => ?_, fun w4 h4 => ?_, fun w4 o4 h4 ho4 =>
        ⟨fun e w5 h5 => ?_, fun bd w5 h5 => ?_⟩⟩⟩⟩, fun w1 h1 => ⟨fun e w2 h2 => ?_, fun w2 h2 => ?_,
        fun w2 h2 => ⟨fun e w3 h3 => ?_, fun im w3 h3 => ⟨fun e w4 h4 => ?_, fun r w4 h4 =>
          ⟨fun e w5 h5 => ?_, fun w5 h5 => ?_, fun w5 h5 => ⟨fun e w6 h6 => ?_, fun b w6 h6 => ?_⟩⟩⟩⟩⟩⟩
    · simp [isRational, h1, eqRat, ho1, numeratorOf, h2]
    · simp [isRational, h1, eqRat, ho1, numeratorOf, h2, h3]
    · simp [isRational, h1, eqRat, ho1, numeratorOf, h2, h3, h4]
    · simp [isRational, h1, eqRat, ho1, numeratorOf, h2, h3, h4]
    · simp [isRational, h1, eqRat, ho1, numeratorOf, h2, h3, h4, ho4, denominatorOf, h5]
    · simp [isRational, h1, eqRat, ho1, numeratorOf, h2, h3, h4, ho4, denominatorOf, h5]
    · simp [isRational, h1, isComplexABC, h2]
    · have := eqTail_rest rt a (.obj ob) w2
      simpa [isRational, h1, isComplexABC, h2] using this
    · simp [isRational, h1, isComplexABC, h2, imagOf, h3]
    · simp [isRational, h1, isComplexABC, h2, imagOf, h3, h4]
    · simp [isRational, h1, isComplexABC, h2, imagOf, h3, h4, h5]
    · have := eqTail_rest rt a (.obj ob) w5
      simpa [isRational, h1, isComplexABC, h2, imagOf, h3, h4, h5] using this
    · simp [isRational, h1, isComplexABC, h2, imagOf, h3, h4, h5, realOf, h6]
    · have := eqTail_rest rt a b w6
      simpa [isRational, h1, isComplexABC, h2, imagOf, h3, h4, h5, realOf, h6] using this

theorem eqBody_proven : EqBody := ⟨eqIs_proven, eqSelf_slots⟩

end

end PyLean.Fractions.Obj
