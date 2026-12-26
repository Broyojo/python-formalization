import PyLean.Fractions.ObjCtor

/-!
`Fraction.__lt__`, `__gt__`, `__le__`, `__ge__` (fractions.py:1043-1057), each
`a._richcmp(b, operator.<op>)`, and `_richcmp` itself (fractions.py:1021-1041).

`CmpBody op f rel frel qrel` is the whole behaviour of the method `f` with its operator spelled
out three ways: `rel` on ints (the Rational branch cross-multiplies), `frel` on doubles (an
infinite or NaN `other` is compared with `0.0`), `qrel` on rationals (a finite double is
converted exactly by `from_float`, then compared as a Fraction). Each of the four methods gets
its own instance with `<`, `>`, `<=`, `>=` written out, so passing a different operator, or
comparing the other way round, fails it.
-/

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- The whole behaviour of a comparison method `f` of `Fraction`. `a` is the receiver, with
slots `o`; its `_richcmp` is the instance's own when `rt.richcmpOf` says so. -/
def CmpBody (op : Op) (f : Rt → Nat → Val → M Val) (rel : Int → Int → Bool)
    (frel : F64 → F64 → Bool) (qrel : Rat → Rat → Bool) : Prop :=
  ∀ (rt : Rt) (a : Nat) (o : FObj) (w : W), w.fracs[a]? = some o →
    -- `a._richcmp` found on the instance: called with `b` and this operator
    (∀ g, rt.richcmpOf w a = some g → ∀ b, f rt a b w = g b op w) ∧
    (rt.richcmpOf w a = none → ∀ n d : Int, o.num = .int n → o.den = .int d →
      -- Rational: `op(n * other.denominator, d * other.numerator)`
      (∀ m : Int, f rt a (.int m) w = .ok (.bool (rel (n * 1) (d * m))) w) ∧
      (∀ b : Bool, f rt a (.bool b) w = .ok (.bool (rel (n * 1) (d * (if b then 1 else 0)))) w) ∧
      (∀ j o' nj dj, w.fracs[j]? = some o' → o'.num = .int nj → o'.den = .int dj →
        f rt a (.frac j) w = .ok (.bool (rel (n * dj) (d * nj))) w) ∧
      -- float: NaN and infinities against 0.0, a finite double exactly
      (∀ x : F64, x.isNaN = true → f rt a (.float x) w = .ok (.bool false) w) ∧
      (∀ x : F64, x.isInf = true → f rt a (.float x) w = .ok (.bool (frel (F64.zero false) x)) w) ∧
      (∀ x : F64, x.isFinite = true → 0 < d → (rt.cls o.cls).abstract = [] →
        (∀ w' j, rt.richcmpOf w' j = none) →
        ∃ p q : Int, float_as_integer_ratio x = .ok (p, q) ∧
          f rt a (.float x) w = .ok (.bool (qrel ((n : Rat) / d) x.toRat))
            { w with fracs := w.fracs ++ [({ cls := o.cls, num := .int p, den := .int q } : FObj)] }) ∧
      -- anything else the model computes: NotImplemented, nothing asked
      (∀ v, (v = .none ∨ v = .notImpl ∨ (∃ s, v = .str s) ∨ (∃ x y, v = .pair x y) ∨ (∃ x y, v = .complex x y) ∨ (∃ k, v = .cls k) ∨
          (∃ dd, v = .dec dd)) → f rt a v w = .ok .notImpl w) ∧
      -- an object: each answer in order, self's slots re-read after each call
      (∀ ob e w1, rt.isRational ob w = .error e w1 → f rt a (.obj ob) w = .error e w1) ∧
      (∀ ob w1 o1 n1, rt.isRational ob w = .ok true w1 → w1.fracs[a]? = some o1 → o1.num = .int n1 →
        (∀ e w2, rt.denominator ob w1 = .error e w2 → f rt a (.obj ob) w = .error e w2) ∧
        (∀ dd w2 o2 d2, rt.denominator ob w1 = .ok (.int dd) w2 → w2.fracs[a]? = some o2 → o2.den = .int d2 →
          (∀ e w3, rt.numerator ob w2 = .error e w3 → f rt a (.obj ob) w = .error e w3) ∧
          (∀ nn w3, rt.numerator ob w2 = .ok (.int nn) w3 →
            f rt a (.obj ob) w = .ok (.bool (rel (n1 * dd) (d2 * nn))) w3))) ∧
      (∀ ob w1, rt.isRational ob w = .ok false w1 →
        (∀ e w2, rt.floatOf ob w1 = .error e w2 → f rt a (.obj ob) w = .error e w2) ∧
        (∀ w2, rt.floatOf ob w1 = .ok none w2 → f rt a (.obj ob) w = .ok .notImpl w2) ∧
        (∀ x w2, rt.floatOf ob w1 = .ok (some x) w2 → (x.isNaN || x.isInf) = true →
          f rt a (.obj ob) w = rt.binary (.cmp op) (.float (F64.zero false)) (.obj ob) w2)))

section
attribute [local simp] bind EStateM.bind get getThe MonadStateOf.get EStateM.get set
  MonadStateOf.set EStateM.set pure EStateM.pure throw throwThe MonadExceptOf.throw EStateM.throw
  getF fci_eq

theorem op_float_nan (op : Op) {x : F64} (hx : x.isNaN = true) : op.float (F64.zero false) x = false := by
  cases op <;> simp [Op.float, F64.lt, F64.le, F64.gt, F64.ge, F64.eq, hx]

theorem cmpBody_of (op : Op) (f : Rt → Nat → Val → M Val) (rel : Int → Int → Bool)
    (frel : F64 → F64 → Bool) (qrel : Rat → Rat → Bool)
    (hf : ∀ rt a b, f rt a b = callRichcmp rt op a b) (hrel : op.int = rel) (hfrel : op.float = frel)
    (hq : ∀ n d p q : Int, 0 < d → 0 < q → rel (n * q) (d * p) = qrel ((n : Rat) / d) ((p : Rat) / q)) :
    CmpBody op f rel frel qrel := by
  intro rt a o w h
  subst hrel hfrel
  refine ⟨fun g hg b => ?_, fun hn n d hnum hden => ?_⟩
  · simp [hf, callRichcmp, hg]
  refine ⟨fun m => ?_, fun b => ?_, fun j o' nj dj hj hnj hdj => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx hd habs hno => ?_, fun v hv => ?_, fun ob e w1 h1 => ?_, fun ob w1 o1 n1 h1 ho1 hn1 => ?_,
    fun ob w1 h1 => ?_⟩
  · simp [hf, callRichcmp, hn, richcmp, isRational, richcmpRat, h, hnum, hden, denominatorOf,
      numeratorOf, mulV, cmpV]
  · simp [hf, callRichcmp, hn, richcmp, isRational, richcmpRat, h, hnum, hden, denominatorOf,
      numeratorOf, mulV, cmpV]
  · simp [hf, callRichcmp, hn, richcmp, isRational, richcmpRat, h, hnum, hden, denominatorOf,
      numeratorOf, mulV, cmpV, hj, hnj, hdj]
  · have hni : (x.isNaN || x.isInf) = true := by simp [hx]
    simp [hf, callRichcmp, hn, richcmp, isRational, floatOf, hni, cmpV, op_float_nan op hx]
  · have hni : (x.isNaN || x.isInf) = true := by simp [hx]
    simp [hf, callRichcmp, hn, richcmp, isRational, floatOf, hni, cmpV]
  · obtain ⟨p, q, hr, hq0, hv, -⟩ := float_ratio_finite hx
    refine ⟨p, q, hr, ?_⟩
    have hni : (x.isNaN || x.isInf) = false := by
      simp [F64.isNaN_false_of_finite hx, F64.isInf_false_of_finite hx]
    have hlt : a < w.fracs.length := by
      rcases Nat.lt_or_ge a w.fracs.length with hl | hl
      · exact hl
      · simp [List.getElem?_eq_none hl] at h
    have ha' : (w.fracs ++ [({ cls := o.cls, num := .int p, den := .int q } : FObj)])[a]? = some o := by
      rw [List.getElem?_append_left hlt]; exact h
    have hk : (w.fracs ++ [({ cls := o.cls, num := .int p, den := .int q } : FObj)])[w.fracs.length]? =
        some { cls := o.cls, num := .int p, den := .int q } := by simp
    have hres := hq n d p q hd hq0
    rw [← hv]
    simp [hf, callRichcmp, hn, richcmp, isRational, floatOf, hni, h, fromFloat, isIntegral, ratioOf,
      pairOf, hr, callFCI_eq, unpackR, newObj, habs, opSelf, ha', hk, callRichcmpRat, hno,
      richcmpRat, hnum, hden, denominatorOf, numeratorOf, mulV, cmpV, hres]
  · rcases hv with rfl | rfl | ⟨s, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨k, rfl⟩ | ⟨dd, rfl⟩ <;>
      simp [hf, callRichcmp, hn, richcmp, isRational, floatOf]
  · simp [hf, callRichcmp, hn, richcmp, isRational, h1]
  · refine ⟨fun e w2 h2 => ?_, fun dd w2 o2 d2 h2 ho2 hd2 => ⟨fun e w3 h3 => ?_, fun nn w3 h3 => ?_⟩⟩
    · simp [hf, callRichcmp, hn, richcmp, isRational, h1, richcmpRat, ho1, denominatorOf, h2]
    · simp [hf, callRichcmp, hn, richcmp, isRational, h1, richcmpRat, ho1, hn1, denominatorOf, h2,
        mulV, ho2, hd2, numeratorOf, h3]
    · simp [hf, callRichcmp, hn, richcmp, isRational, h1, richcmpRat, ho1, hn1, denominatorOf, h2,
        mulV, ho2, hd2, numeratorOf, h3, cmpV]
  · refine ⟨fun e w2 h2 => ?_, fun w2 h2 => ?_, fun x w2 h2 hx => ?_⟩
    · simp [hf, callRichcmp, hn, richcmp, isRational, h1, floatOf, h2]
    · simp [hf, callRichcmp, hn, richcmp, isRational, h1, floatOf, h2]
    · simp [hf, callRichcmp, hn, richcmp, isRational, h1, floatOf, h2, hx, cmpV]

end

/-! ## The four methods -/

theorem rat_cross_lt (n d p q : Int) (hd : 0 < d) (hq : 0 < q) :
    (n * q < d * p) ↔ ((n : Rat) / d < (p : Rat) / q) := by
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  have hq' : (0 : Rat) < q := by exact_mod_cast hq
  have e : (n : Rat) / d * q = ((n : Rat) * q) / d := by
    simp only [Rat.div_def]; grind
  rw [Rat.lt_div_iff hq', e, Rat.div_lt_iff hd']
  have : ((n * q : Int) : Rat) < ((d * p : Int) : Rat) ↔ n * q < d * p := Rat.intCast_lt_intCast
  rw [← this]; push_cast
  constructor <;> intro h <;> grind

theorem rat_cross_le (n d p q : Int) (hd : 0 < d) (hq : 0 < q) :
    (n * q ≤ d * p) ↔ ((n : Rat) / d ≤ (p : Rat) / q) := by
  have := rat_cross_lt p q n d hq hd
  rw [← Rat.not_lt, ← this]
  constructor <;> intro h <;> grind

/-- `a < b`: `n * other.denominator < d * other.numerator`, `0.0 < x` for an infinite or NaN
float, and `a < x` exactly for a finite one. -/
def LtBody : Prop :=
  CmpBody .lt ltF (fun x y => decide (x < y)) F64.lt (fun x y => decide (x < y))

/-- `a > b`. -/
def GtBody : Prop :=
  CmpBody .gt gtF (fun x y => decide (x > y)) F64.gt (fun x y => decide (x > y))

/-- `a <= b`. -/
def LeBody : Prop :=
  CmpBody .le leF (fun x y => decide (x ≤ y)) F64.le (fun x y => decide (x ≤ y))

/-- `a >= b`. -/
def GeBody : Prop :=
  CmpBody .ge geF (fun x y => decide (x ≥ y)) F64.ge (fun x y => decide (x ≥ y))

theorem ltBody_proven : LtBody :=
  cmpBody_of .lt ltF _ _ _ (fun _ _ _ => rfl) rfl rfl (fun n d p q hd hq => by
    simp only [decide_eq_decide]; exact rat_cross_lt n d p q hd hq)

theorem gtBody_proven : GtBody :=
  cmpBody_of .gt gtF _ _ _ (fun _ _ _ => rfl) rfl rfl (fun n d p q hd hq => by
    simp only [decide_eq_decide, gt_iff_lt]
    rw [Int.mul_comm d p, Int.mul_comm n q]; exact rat_cross_lt p q n d hq hd)

theorem leBody_proven : LeBody :=
  cmpBody_of .le leF _ _ _ (fun _ _ _ => rfl) rfl rfl (fun n d p q hd hq => by
    simp only [decide_eq_decide]; exact rat_cross_le n d p q hd hq)

theorem geBody_proven : GeBody :=
  cmpBody_of .ge geF _ _ _ (fun _ _ _ => rfl) rfl rfl (fun n d p q hd hq => by
    simp only [decide_eq_decide, ge_iff_le]
    rw [Int.mul_comm d p, Int.mul_comm n q]; exact rat_cross_le p q n d hq hd)

end PyLean.Fractions.Obj
