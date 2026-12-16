import PyLean.CoreLibs.CalStat.DistExact

/-!
Full-domain statements for `_quartic_invcdf_estimate`, `_triweight_invcdf_estimate`,
`NormalDist.__init__`'s `float()` conversions, `NormalDist.samples` and the two
`_normal_dist_inv_cdf` twins (CPython 3.15.2).
-/

namespace PyLean.CoreLibs.CalStat

open PyLean

/-! ## `float ** y` with a complex result -/

/-- A Python `float` or `complex` value. -/
inductive FC where
  | f (x : Flt)
  | c (re im : Flt)
  deriving DecidableEq, Repr

/-- `float_pow` (Objects/floatobject.c:687-803) for a finite, positive, non-integer exponent `y` (the
only exponents the two estimates use), over every base `x`, in source order: `nan ** y` is the NaN
(:705-707); `(+-inf) ** y` is `fabs(iv)` since `y` is positive and not an odd integer (:726-737);
`0.0 ** y` is `0.0` (:738-749); a negative base with `y != floor(y)` goes to `complex_pow`
(:751-759, Objects/complexobject.c:740-773): `y` is not a small integer, so `_Py_c_pow`
(:310-339) computes `len = pow(hypot(x, 0.0), y)`, `at = atan2(0.0, x)`, `phase = at * y`, and
`len * cos(phase)`, `len * sin(phase)`; `_Py_ADJUST_ERANGE2` turns an infinite part into
`OverflowError('complex exponentiation')`. `hypot(x, +-0) = fabs(x)` and `atan2(+0, x) = pi` for
`x < 0` are C99 Annex F values; `pow`, `cos`, `sin` are libm (`L`), assumed to set `errno` only to
`ERANGE`. Then `1.0 ** y` is `1.0` (:769-782) and otherwise libm `pow`, `OverflowError` on an
infinite result (:788-802). -/
def floatPowFrac (L : Libm) (x y : Flt) : Py FC :=
  if x.isNan then .ok (.f x)
  else if x.isInf then .ok (.f (.inf false))
  else if Flt.eq x Flt.pz then .ok (.f Flt.pz)
  else if Flt.lt x Flt.pz then
    let len := L.pow (Flt.abs x) y
    let phase := Flt.mul piF y
    let re := Flt.mul len (L.cos phase)
    let im := Flt.mul len (L.sin phase)
    if re.isInf || im.isInf then .error (.overflowError "complex exponentiation")
    else .ok (.c re im)
  else if Flt.eq x Flt.one then .ok (.f Flt.one)
  else
    let r := L.pow x y
    if r.isInf then .error (.overflowError "~(34, 'Result too large')") else .ok (.f r)

/-- `z - b` for a float `b`: float subtraction, or `_Py_cr_diff` (complexobject.c:63-69, the
mixed-mode rule: only the real part changes). -/
def fcSubF : FC → Flt → FC
  | .f a, b => .f (Flt.sub a b)
  | .c re im, b => .c (Flt.sub re b) im

/-- `z + b` for a float `b`: `_Py_cr_sum` (complexobject.c:40-46). -/
def fcAddF : FC → Flt → FC
  | .f a, b => .f (Flt.add a b)
  | .c re im, b => .c (Flt.add re b) im

/-- `z * b` for a float `b`: `_Py_cr_prod` (complexobject.c:150-157), both parts scaled. -/
def fcMulF : FC → Flt → FC
  | .f a, b => .f (Flt.mul a b)
  | .c re im, b => .c (Flt.mul re b) (Flt.mul im b)

/-- `_quartic_invcdf_estimate(p)`, statistics.py:885-893, for every float `p`: outside `[0, 1]` the
base `2.0 * p` is negative and the result is complex. -/
def quarticEstimateFull (L : Libm) (p : Flt) : Py FC := do
  let (sign, p) := signSplit p
  if Flt.lt p (Flt.ofRat (dec10 106 4)) then
    let b ← floatPowFrac L (Flt.mul Flt.two p) (Flt.ofRat (dec10 3838 4))
    return fcMulF (fcSubF b Flt.one) sign
  let b ← floatPowFrac L (Flt.mul Flt.two p) (Flt.ofRat (dec10 4258865685331 13))
  let x := fcSubF b Flt.one
  let x ← if Flt.lt p (Flt.ofRat (dec10 499 3)) then do
      let s ← mathSin L (Flt.add (Flt.mul (Flt.ofRat (dec10 7101753784 9)) p)
        (Flt.ofRat (dec10 273230839482953 14)))
      pure (fcAddF x (Flt.mul (Flt.ofRat (dec10 26818732 9)) s))
    else pure x
  return fcMulF x sign

/-- `_triweight_invcdf_estimate(p)`, statistics.py:904-910, for every float `p`. -/
def triweightEstimateFull (L : Libm) (p : Flt) : Py FC := do
  let (sign, p) := signSplit p
  let b ← floatPowFrac L (Flt.mul Flt.two p) (Flt.ofRat (dec10 3400218741872791 16))
  let x := fcSubF b Flt.one
  let x ← if Flt.lt (Flt.ofRat (dec10 1 5)) p && Flt.lt p (Flt.ofRat (dec10 499 3)) then do
      let s ← mathSin L (Flt.mul (Flt.mul (Flt.ofRat (dec10 107 2)) tauF)
        (Flt.sub p (Flt.ofRat (dec10 35 3))))
      pure (fcSubF x (Flt.mul (Flt.ofRat (dec10 33 3)) s))
    else pure x
  return fcMulF x sign

/-- `float_pow` for the estimates' exponents, every base, in primitive terms (see `floatPowFrac`). -/
def FloatPowFracExact : Prop :=
  ∀ (L : Libm) (x y : Flt), floatPowFrac L x y =
    if x.isNan then .ok (.f x)
    else if x.isInf then .ok (.f (.inf false))
    else if Flt.eq x (.zero false) then .ok (.f (.zero false))
    else if Flt.lt x (.zero false) then
      if (Flt.mul (L.pow (Flt.abs x) y) (L.cos (Flt.mul piF y))).isInf ||
          (Flt.mul (L.pow (Flt.abs x) y) (L.sin (Flt.mul piF y))).isInf then
        .error (.overflowError "complex exponentiation")
      else .ok (.c (Flt.mul (L.pow (Flt.abs x) y) (L.cos (Flt.mul piF y)))
        (Flt.mul (L.pow (Flt.abs x) y) (L.sin (Flt.mul piF y))))
    else if Flt.eq x (.fin 1) then .ok (.f (.fin 1))
    else if (L.pow x y).isInf then .error (.overflowError "~(34, 'Result too large')")
    else .ok (.f (L.pow x y))

/-- `_quartic_invcdf_estimate(p)` for every float `p` and libm: `sign, p` from `p <= 1/2`, the
`p < 0.0106` branch, else the `0.4258865685331` power and the sine correction below `0.499`, each
literal its binary64 value, `**` the full `float_pow` (a complex value for a negative base, carried
through `- 1.0`, `+ ...` and `* sign` by the mixed-mode complex rules), and the exact
`floatPowFrac` equation. -/
def QuarticEstimateFull : Prop :=
  FloatPowFracExact ∧
  ∀ (L : Libm) (p : Flt), quarticEstimateFull L p =
    let sp : Flt × Flt := if Flt.le p (.fin (mkRat 1 2)) then (.fin 1, p) else (.fin (-1), Flt.sub (.fin 1) p)
    let sign := sp.1
    let p := sp.2
    if Flt.lt p (Flt.ofRat (dec10 106 4)) then do
      let b ← floatPowFrac L (Flt.mul (.fin 2) p) (Flt.ofRat (dec10 3838 4))
      return fcMulF (fcSubF b (.fin 1)) sign
    else do
      let b ← floatPowFrac L (Flt.mul (.fin 2) p) (Flt.ofRat (dec10 4258865685331 13))
      let x := fcSubF b (.fin 1)
      if Flt.lt p (Flt.ofRat (dec10 499 3)) then do
        let s ← mathSin L (Flt.add (Flt.mul (Flt.ofRat (dec10 7101753784 9)) p)
          (Flt.ofRat (dec10 273230839482953 14)))
        return fcMulF (fcAddF x (Flt.mul (Flt.ofRat (dec10 26818732 9)) s)) sign
      else return fcMulF x sign

theorem floatPowFracExact_proven : FloatPowFracExact := by
  intro L x y; rfl

theorem quarticEstimateFull_proven : QuarticEstimateFull := by
  refine ⟨floatPowFracExact_proven, ?_⟩
  intro L p
  by_cases h : Flt.le p (.fin (mkRat 1 2)) = true <;>
    simp only [quarticEstimateFull, signSplit, Flt.half, Flt.one, Flt.two, Flt.neg, h, ite_true,
      ite_false, Bool.false_eq_true] <;> rfl

/-- `_triweight_invcdf_estimate(p)` for every float `p`: the `0.3400218741872791` power by the full
`float_pow` (complex below `0`), `x -= 0.033 * sin(1.07 * tau * (p - 0.035))` only for
`0.00001 < p < 0.499`, then `x * sign`. -/
def TriweightEstimateFull : Prop :=
  FloatPowFracExact ∧
  ∀ (L : Libm) (p : Flt), triweightEstimateFull L p =
    let sp : Flt × Flt := if Flt.le p (.fin (mkRat 1 2)) then (.fin 1, p) else (.fin (-1), Flt.sub (.fin 1) p)
    let sign := sp.1
    let p := sp.2
    do
      let b ← floatPowFrac L (Flt.mul (.fin 2) p) (Flt.ofRat (dec10 3400218741872791 16))
      let x := fcSubF b (.fin 1)
      if Flt.lt (Flt.ofRat (dec10 1 5)) p && Flt.lt p (Flt.ofRat (dec10 499 3)) then do
        let s ← mathSin L (Flt.mul (Flt.mul (Flt.ofRat (dec10 107 2)) tauF)
          (Flt.sub p (Flt.ofRat (dec10 35 3))))
        return fcMulF (fcSubF x (Flt.mul (Flt.ofRat (dec10 33 3)) s)) sign
      else return fcMulF x sign

theorem triweightEstimateFull_proven : TriweightEstimateFull := by
  refine ⟨floatPowFracExact_proven, ?_⟩
  intro L p
  by_cases h : Flt.le p (.fin (mkRat 1 2)) = true <;>
    simp only [triweightEstimateFull, signSplit, Flt.half, Flt.one, Flt.two, Flt.neg, h, ite_true,
      ite_false, Bool.false_eq_true] <;> rfl

/-! ## `float()` in `NormalDist.__init__` -/

/-- `float(x)` (`float_new_impl`, Objects/floatobject.c:1566-1585) on every operand kind the model has:
an `int` through `PyLong_AsDouble` (correctly rounded, `OverflowError` past the range), a float
itself, a `Fraction` through `Fraction.__float__` (`n / d`, correctly rounded), a `Decimal` through
`Decimal.__float__` (a signalling NaN raises `ValueError`, "cannot convert signaling NaN to float" from
`_decimal` and "Cannot convert signaling NaN to float" from `_pydecimal`, both stated; a
quiet NaN or infinity converts, a finite one rounds), a `str` through `PyFloat_FromString`
(floatobject.c:179-227, the `Binary64` model: whitespace, underscores, Unicode digits, `inf`/`nan`),
and `TypeError` for anything else. Scope (stated): `Val` has no user class with `__float__` or
`__index__`; `.other` objects have neither. -/
def FloatConvExact : Prop :=
  (∀ i, toFloat (.int i) = intToFlt i) ∧
  (∀ x, toFloat (.flt x) = .ok x) ∧
  (∀ q, toFloat (.frac q) = ratToFlt q) ∧
  (∀ I : DecImpl, I.show (toFloat (.dec .snan)) = .error (.valueError (match I with
    | .c => "cannot convert signaling NaN to float"
    | .py => "Cannot convert signaling NaN to float"))) ∧
  toFloat (.dec .nan) = .ok .nan ∧
  (∀ n, toFloat (.dec (.inf n)) = .ok (.inf n)) ∧
  (∀ q, toFloat (.dec (.fin q)) = .ok (Flt.ofRat q)) ∧
  (∀ s, toFloat (.str s) =
    Flt.ofF64 <$> PyLean.Binary64.PyFloat_FromString (.str (s.toList.map Char.toNat))) ∧
  toFloat .none = .error (.typeError "~float() argument must be a string or a real number, not 'NoneType'") ∧
  (∀ t, toFloat (.other t) = .error (.typeError s!"~float() argument must be a string or a real number, not '{Binary64.tpCut 200 t}'")) ∧
  (∀ n d, toFloat (.abc n d) = .error (.typeError "~float() argument must be a string or a real number, not 'abc'"))

theorem floatConvExact_proven : FloatConvExact :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun I => by cases I <;> decide, rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- `NormalDist.__init__` for every `mu` and `sigma`: the `sigma < 0.0` check, `float(mu)`, then
`float(sigma)` (`NormalDistInitExact`), with `float()` itself pinned on every operand kind
(`FloatConvExact`). -/
def NormalDistInitFull : Prop := NormalDistInitExact ∧ FloatConvExact ∧ DecSignalsShown

theorem normalDistInitFull_proven : NormalDistInitFull :=
  ⟨normalDistInitExact_proven, floatConvExact_proven, decSignalsShown_proven⟩

/-- `NormalDist.inv_cdf` (`NDInvCdfExact`) with what each `decimal` prints for a Decimal NaN `p`. -/
def NDInvCdfRow : Prop := NDInvCdfExact ∧ DecSignalsShown

theorem ndInvCdfRow_proven : NDInvCdfRow := ⟨ndInvCdfExact_proven, decSignalsShown_proven⟩

/-! ## `NormalDist.samples` -/

/-- Whether `random.Random(seed)` accepts the seed (Lib/random.py:128-174). -/
def seedOk : Val → Bool
  | .none | .int _ | .flt _ | .str _ => true
  | .other t => t == "bytes" || t == "bytearray"
  | _ => false

/-- `repeat`'s `n` argument: `_PyNumber_Index`, then `PyLong_AsSsize_t`. -/
def ssizeCount : Val → Py Int
  | .int k => if k < -2 ^ 63 || 2 ^ 63 ≤ k then
      .error (.overflowError "Python int too large to convert to C ssize_t")
    else .ok k
  | v => .error (.typeError s!"'{v.tpName 200}' object cannot be interpreted as an integer")

/-- `NormalDist.samples(n, seed=seed)`, statistics.py:1251-1257. `rnd = random.random if seed is None
else random.Random(seed).random` comes first: `Random.seed` (Lib/random.py:128-174) refuses a seed
that is not `None`, `int`, `float`, `str`, `bytes` or `bytearray` (an `.other` object of type
`bytes`/`bytearray` passes). Then `repeat(None, n)` parses `n` with the `n` format
(Modules/itertoolsmodule.c:3744, clinic `_PyNumber_Index` then `PyLong_AsSsize_t`): a non-integer is
the `__index__` `TypeError`, an int outside `[-2**63, 2**63)` is `OverflowError`, a negative count
repeats nothing. Then `rnd k` is drawn before the `k`-th call of the C `_normal_dist_inv_cdf`; the
first call that raises ends it. -/
def ndSamplesFull (L : Libm) (X : ND) (n seed : Val) (rnd : Nat → Flt) : Py (List Flt) := do
  if !seedOk seed then
    throw (.typeError "The only supported seed types are:\nNone, int, float, str, bytes, and bytearray.")
  let k ← ssizeCount n
  (List.range k.toNat).mapM (fun i => normalDistInvCdf L (rnd i) X.mu X.sigma)

/-- `NormalDist.samples(n, seed=...)` for every `n` and `seed`: the seed refusal, then the count
conversion (`TypeError`, `OverflowError` for `n >= 2**63` or `n < -2**63`), then `max(n, 0)` calls of
the C `_normal_dist_inv_cdf(rnd(), mu, sigma)` in order, the first error ending it. -/
def NDSamplesFull : Prop :=
  (∀ v, seedOk v = match v with
    | .none | .int _ | .flt _ | .str _ => true
    | .other t => t == "bytes" || t == "bytearray"
    | _ => false) ∧
  (∀ k, ssizeCount (.int k) = if k < -2 ^ 63 || 2 ^ 63 ≤ k then
      .error (.overflowError "Python int too large to convert to C ssize_t") else .ok k) ∧
  (∀ v, (∀ k, v ≠ .int k) →
    ssizeCount v = .error (.typeError s!"'{v.tpName 200}' object cannot be interpreted as an integer")) ∧
  ∀ (L : Libm) (X : ND) (n seed : Val) (rnd : Nat → Flt),
    ndSamplesFull L X n seed rnd =
      if !seedOk seed then
        .error (.typeError "The only supported seed types are:\nNone, int, float, str, bytes, and bytearray.")
      else do
        let k ← ssizeCount n
        (List.range k.toNat).mapM (fun i => normalDistInvCdf L (rnd i) X.mu X.sigma)

theorem ndSamplesFull_proven : NDSamplesFull := by
  refine ⟨fun v => by cases v <;> rfl, fun k => rfl, ?_, ?_⟩
  · intro v hv
    cases v with
    | int k => exact absurd rfl (hv k)
    | _ => rfl
  · intro L X n seed rnd
    simp only [ndSamplesFull]
    split <;> rfl

/-! ## The two `_normal_dist_inv_cdf` twins, full outcomes -/

/-- Both twins' outcome for every `p`, `mu`, `sigma`, and their agreement.
1. The C function (Modules/_statisticsmodule.c:34-126, the one `statistics` uses, statistics.py:1876-1880):
   `ValueError('inv_cdf undefined for these parameters')` for `p <= 0` or `p >= 1` (a NaN passes), for a
   zero denominator, and for a tail `r` outside `(0, 1)`; otherwise the value.
2. The pure-Python body (statistics.py:1798-1873): no range checks; `num / den` raises
   `ZeroDivisionError` on a zero `den`, and `math.log(r)` / `math.sqrt` raise their `ValueError`s
   (`p = 0.0`, `1.0` and every `p` outside `(0, 1)` reach `log` of a non-positive `r`).
3. Wherever the C function returns a value, the Python body returns the same float (`InvCdfTwins`,
   assuming libm `log` maps `(0, 1)` to finite non-positive values and NaN to NaN). -/
def InvCdfTwinsFull : Prop :=
  (∀ (L : Libm) (p mu sigma : Flt), normalDistInvCdf L p mu sigma =
    let err : PyExc := .valueError "inv_cdf undefined for these parameters"
    if Flt.le p (.zero false) || Flt.le (.fin 1) p then .error err
    else
      let q := Flt.sub p (.fin (mkRat 1 2))
      if Flt.le (Flt.abs q) (Flt.ofRat (dec10 425 3)) then
        let r := Flt.sub (Flt.ofRat (dec10 180625 6)) (Flt.mul q q)
        let num := Flt.mul (horner r invNum1) q
        let den := horner r invDen1
        if Flt.eq den (.zero false) then .error err
        else .ok (Flt.add mu (Flt.mul (Flt.div num den) sigma))
      else
        let r := if Flt.le q (.zero false) then p else Flt.sub (.fin 1) p
        if Flt.le r (.zero false) || Flt.le (.fin 1) r then .error err
        else
          let r := Flt.sqrt (Flt.neg (L.log r))
          let (num, den) :=
            if Flt.le r (Flt.ofRat 5) then
              let r := Flt.sub r (Flt.ofRat (dec10 16 1))
              (horner r invNum2, horner r invDen2)
            else
              let r := Flt.sub r (Flt.ofRat 5)
              (horner r invNum3, horner r invDen3)
          if Flt.eq den (.zero false) then .error err
          else
            let x := Flt.div num den
            let x := if Flt.lt q (.zero false) then Flt.neg x else x
            .ok (Flt.add mu (Flt.mul x sigma))) ∧
  (∀ (L : Libm) (p mu sigma : Flt), pyNormalDistInvCdf L p mu sigma = do
    let q := Flt.sub p (.fin (mkRat 1 2))
    if Flt.le (Flt.abs q) (Flt.ofRat (dec10 425 3)) then
      let r := Flt.sub (Flt.ofRat (dec10 180625 6)) (Flt.mul q q)
      let num := Flt.mul (horner r invNum1) q
      let den := horner r invDen1
      let x ← fltDiv num den
      return Flt.add mu (Flt.mul x sigma)
    let r := if Flt.le q (.zero false) then p else Flt.sub (.fin 1) p
    let r ← mathSqrt (Flt.neg (← math1 (mLog L) false "~expected a positive input" r))
    let (num, den) :=
      if Flt.le r (Flt.ofRat 5) then
        let r := Flt.sub r (Flt.ofRat (dec10 16 1))
        (horner r invNum2, horner r invDen2)
      else
        let r := Flt.sub r (Flt.ofRat 5)
        (horner r invNum3, horner r invDen3)
    let x ← fltDiv num den
    let x := if Flt.lt q (.zero false) then Flt.neg x else x
    return Flt.add mu (Flt.mul x sigma)) ∧
  InvCdfTwins

theorem invCdfTwinsFull_proven : InvCdfTwinsFull :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, invCdfTwins_proven⟩

end PyLean.CoreLibs.CalStat
