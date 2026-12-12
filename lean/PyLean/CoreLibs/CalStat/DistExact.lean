import PyLean.CoreLibs.CalStat.NDExact

/-!
# Whole-body statements for the kernels, `register`, `_newton_raphson`, the inverse-CDF
estimates and the pure-Python `_normal_dist_inv_cdf`, Lib/statistics.py:812-929 and :1798-1873

Each kernel statement gives the exact `pdf`, `cdf`, `invcdf` closures and `support` that the builder
returns, with every constant pinned to its binary64 value and the libm functions as the abstract
`Libm` parameter (`math.exp` and friends through their `math_1` wrappers, which add the
`OverflowError`/`ValueError` checks).
-/

namespace PyLean.CoreLibs.CalStat

open PyLean

/-! ## The constants -/

theorem sqrt_two_pi_val : Flt.sqrt (Flt.mul Flt.two piF) = .fin (mkRat 5644425081792261 2251799813685248) := by
  decide +kernel
theorem neg_sqrt_two_val : Flt.neg (Flt.sqrt Flt.two) = .fin (mkRat (-6369051672525773) 4503599627370496) := by
  decide +kernel
theorem one_div_pi_val : Flt.div Flt.one piF = .fin (mkRat 5734161139222659 18014398509481984) := by
  decide +kernel
theorem two_div_pi_val : Flt.div Flt.two piF = .fin (mkRat 5734161139222659 9007199254740992) := by
  decide +kernel
theorem pi_div_two_val : Flt.div piF Flt.two = .fin (mkRat 884279719003555 562949953421312) := by
  decide +kernel
theorem pi_div_four_val : Flt.div piF (Flt.ofInt 4) = .fin (mkRat 884279719003555 1125899906842624) := by
  decide +kernel

/-! ## `register` -/

/-- `register(*kernels)(builder)`, statistics.py:812-819: the builder is called once, its four results
become one spec, and every name in `kernels` is set to it in order (a later registration of a name
replaces an earlier one); the decorator returns the builder itself. -/
def registerK (names : List String) (spec : Kernel) (tbl : String → Option Kernel) :
    String → Option Kernel :=
  fun k => if names.contains k then some spec else tbl k

/-- `_kernel_specs` after the nine decorated builders, in source order (statistics.py:821-929). -/
def kernelTable (L : Libm) : String → Option Kernel :=
  (fun _ => none)
  |> registerK ["normal", "gauss"] (normalKernel L)
  |> registerK ["logistic"] (logisticKernel L)
  |> registerK ["sigmoid"] (sigmoidKernel L)
  |> registerK ["rectangular", "uniform"] rectangularKernel
  |> registerK ["triangular"] triangularKernel
  |> registerK ["parabolic", "epanechnikov"] (parabolicKernel L)
  |> registerK ["quartic", "biweight"] (quarticKernel L)
  |> registerK ["triweight"] (triweightKernel L)
  |> registerK ["cosine"] (cosineKernel L)

/-- The table `kde` and `kde_random` look names up in is exactly the one the nine `register`
decorations build: the fifteen names, each bound to its builder's spec, and nothing else. -/
def RegisterTable : Prop := ∀ (L : Libm) (name : String), kernelSpec L name = kernelTable L name

theorem registerTable_proven : RegisterTable := by
  intro L name
  simp only [kernelSpec, kernelTable, registerK]
  split <;> simp_all <;> (repeat' split) <;> simp_all

/-! ## The kernels -/

theorem neg_half_val : Flt.neg (.fin (mkRat 1 2)) = .fin (mkRat (-1) 2) := by decide +kernel

theorem spec_normal (L : Libm) : kernelTable L "normal" = some (normalKernel L) ∧
    kernelTable L "gauss" = some (normalKernel L) := by
  rw [← registerTable_proven, ← registerTable_proven]; exact ⟨rfl, rfl⟩

/-- `normal_kernel`, statistics.py:822-829, registered as `normal` and `gauss`: `sqrt(2*pi)` and
`-sqrt(2)` are the binary64 values shown. -/
def NormalKernelExact : Prop := ∀ L : Libm,
  let K : Kernel :=
    { pdf := fun t => do
        let e ← mathExp L (Flt.mul (Flt.mul (.fin (mkRat (-1) 2)) t) t)
        fltDiv e (.fin (mkRat 5644425081792261 2251799813685248))
      cdf := fun t => do
        let a ← fltDiv t (.fin (mkRat (-6369051672525773) 4503599627370496))
        return Flt.mul (.fin (mkRat 1 2)) (L.erfc a)
      invcdf := fun t => normalDistInvCdf L t (.zero false) (.fin 1)
      support := none }
  kernelTable L "normal" = some K ∧ kernelTable L "gauss" = some K

theorem normalKernelExact_proven : NormalKernelExact := by
  intro L
  dsimp only
  rw [(spec_normal L).1, (spec_normal L).2]
  simp only [normalKernel, sqrt_two_pi_val, neg_sqrt_two_val, Flt.half, neg_half_val, mathErfc,
    Flt.pz, Flt.one, and_self]

/-- `logistic_kernel`, statistics.py:832-838. -/
def LogisticKernelExact : Prop := ∀ L : Libm,
  kernelTable L "logistic" = some
    { pdf := fun t => do fltDiv (.fin (mkRat 1 2)) (Flt.add (.fin 1) (← mathCosh L t))
      cdf := fun t => do
        let e ← mathExp L t
        return Flt.sub (.fin 1) (← fltDiv (.fin 1) (Flt.add e (.fin 1)))
      invcdf := fun p => do mathLogF L (← fltDiv p (Flt.sub (.fin 1) p))
      support := none }

theorem logisticKernelExact_proven : LogisticKernelExact := by
  intro L
  rw [← registerTable_proven]
  show some (logisticKernel L) = _
  simp only [logisticKernel, Flt.half, Flt.one]

/-- `sigmoid_kernel`, statistics.py:841-850: `1/pi`, `2/pi`, `pi/2` are the binary64 values shown. -/
def SigmoidKernelExact : Prop := ∀ L : Libm,
  kernelTable L "sigmoid" = some
    { pdf := fun t => do fltDiv (.fin (mkRat 5734161139222659 18014398509481984)) (← mathCosh L t)
      cdf := fun t => do
        let e ← mathExp L t
        return Flt.mul (.fin (mkRat 5734161139222659 9007199254740992)) (← mathAtan L e)
      invcdf := fun p => do
        mathLogF L (← mathTan L (Flt.mul p (.fin (mkRat 884279719003555 562949953421312))))
      support := none }

theorem sigmoidKernelExact_proven : SigmoidKernelExact := by
  intro L
  rw [← registerTable_proven]
  show some (sigmoidKernel L) = _
  simp only [sigmoidKernel, one_div_pi_val, two_div_pi_val, pi_div_two_val]

/-- `rectangular_kernel`, statistics.py:853-858, registered as `rectangular` and `uniform`. -/
def RectangularKernelExact : Prop :=
  ∀ L : Libm, ∀ name ∈ ["rectangular", "uniform"], kernelTable L name = some
    { pdf := fun _ => .ok (.fin (mkRat 1 2))
      cdf := fun t => .ok (Flt.add (Flt.mul (.fin (mkRat 1 2)) t) (.fin (mkRat 1 2)))
      invcdf := fun p => .ok (Flt.sub (Flt.mul (.fin 2) p) (.fin 1))
      support := some (.fin 1) }

theorem rectangularKernelExact_proven : RectangularKernelExact := by
  intro L name hn
  rw [← registerTable_proven]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;>
  · show some rectangularKernel = _
    simp only [rectangularKernel, Flt.half, Flt.one, Flt.two]

/-- `triangular_kernel`, statistics.py:861-866. -/
def TriangularKernelExact : Prop := ∀ L : Libm,
  kernelTable L "triangular" = some
    { pdf := fun t => .ok (Flt.sub (.fin 1) (Flt.abs t))
      cdf := fun t => .ok (Flt.add (Flt.add (Flt.mul (Flt.mul t t)
          (if Flt.lt t (.zero false) then .fin (mkRat 1 2) else .fin (mkRat (-1) 2))) t) (.fin (mkRat 1 2)))
      invcdf := fun p =>
        if Flt.lt p (.fin (mkRat 1 2)) then do
          return Flt.sub (← mathSqrt (Flt.mul (.fin 2) p)) (.fin 1)
        else do
          return Flt.sub (.fin 1) (← mathSqrt (Flt.sub (.fin 2) (Flt.mul (.fin 2) p)))
      support := some (.fin 1) }

theorem triangularKernelExact_proven : TriangularKernelExact := by
  intro L
  rw [← registerTable_proven]
  show some triangularKernel = _
  simp only [triangularKernel, Flt.half, Flt.one, Flt.two, Flt.pz, neg_half_val]
  congr

/-- `parabolic_kernel`, statistics.py:869-874, registered as `parabolic` and `epanechnikov`:
`t**3` is `float_pow`, the cdf is `math.sumprod`. -/
def ParabolicKernelExact : Prop :=
  ∀ L : Libm, ∀ name ∈ ["parabolic", "epanechnikov"], kernelTable L name = some
    { pdf := fun t => .ok (Flt.mul (fq 3 4) (Flt.sub (.fin 1) (Flt.mul t t)))
      cdf := fun t => do
        let t3 ← floatPow L t (.fin 3)
        sumprodF [fq (-1) 4, fq 3 4, .fin (mkRat 1 2)] [t3, t, .fin 1]
      invcdf := fun p => do
        let a ← mathAcos L (Flt.sub (Flt.mul (.fin 2) p) (.fin 1))
        let c ← mathCos L (Flt.div (Flt.add a piF) (.fin 3))
        return Flt.mul (.fin 2) c
      support := some (.fin 1) }

theorem ofInt3 : Flt.ofInt 3 = .fin 3 := by decide +kernel
theorem ofInt5 : Flt.ofInt 5 = .fin 5 := by decide +kernel
theorem ofInt7 : Flt.ofInt 7 = .fin 7 := by decide +kernel

theorem parabolicKernelExact_proven : ParabolicKernelExact := by
  intro L name hn
  rw [← registerTable_proven]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;>
  · show some (parabolicKernel L) = _
    simp only [parabolicKernel, Flt.half, Flt.one, Flt.two, ofInt3]

/-- `quartic_kernel`, statistics.py:896-902, registered as `quartic` and `biweight`: the invcdf is
`_newton_raphson(_quartic_invcdf_estimate, f=cdf, f_prime=pdf)` over these two closures. -/
def QuarticKernelExact : Prop :=
  ∀ L : Libm, ∀ name ∈ ["quartic", "biweight"],
    let pdf : Flt → Py Flt := fun t => do
      return Flt.mul (fq 15 16) (← floatPow L (Flt.sub (.fin 1) (Flt.mul t t)) (.fin 2))
    let cdf : Flt → Py Flt := fun t => do
      let t5 ← floatPow L t (.fin 5)
      let t3 ← floatPow L t (.fin 3)
      sumprodF [fq 3 16, fq (-5) 8, fq 15 16, .fin (mkRat 1 2)] [t5, t3, t, .fin 1]
    kernelTable L name = some
      { pdf := pdf, cdf := cdf, invcdf := newtonRaphson (quarticEstimate L) cdf pdf,
        support := some (.fin 1) }

theorem quarticKernelExact_proven : QuarticKernelExact := by
  intro L name hn
  dsimp only
  rw [← registerTable_proven]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;>
  · show some (quarticKernel L) = _
    simp only [quarticKernel]
    delta quarticPdf quarticCdf
    simp only [Flt.half, Flt.one, Flt.two, ofInt3, ofInt5]

/-- `triweight_kernel`, statistics.py:913-919. -/
def TriweightKernelExact : Prop :=
  ∀ L : Libm,
    let pdf : Flt → Py Flt := fun t => do
      return Flt.mul (fq 35 32) (← floatPow L (Flt.sub (.fin 1) (Flt.mul t t)) (.fin 3))
    let cdf : Flt → Py Flt := fun t => do
      let t7 ← floatPow L t (.fin 7)
      let t5 ← floatPow L t (.fin 5)
      let t3 ← floatPow L t (.fin 3)
      sumprodF [fq (-5) 32, fq 21 32, fq (-35) 32, fq 35 32, .fin (mkRat 1 2)] [t7, t5, t3, t, .fin 1]
    kernelTable L "triweight" = some
      { pdf := pdf, cdf := cdf, invcdf := newtonRaphson (triweightEstimate L) cdf pdf,
        support := some (.fin 1) }

theorem triweightKernelExact_proven : TriweightKernelExact := by
  intro L
  dsimp only
  rw [← registerTable_proven]
  show some (triweightKernel L) = _
  simp only [triweightKernel]
  delta triweightPdf triweightCdf
  simp only [Flt.half, Flt.one, ofInt3, ofInt5, ofInt7]

/-- `cosine_kernel`, statistics.py:922-929: `pi/4` and `pi/2` are the binary64 values shown. -/
def CosineKernelExact : Prop := ∀ L : Libm,
  kernelTable L "cosine" = some
    { pdf := fun t => do
        return Flt.mul (.fin (mkRat 884279719003555 1125899906842624))
          (← mathCos L (Flt.mul (.fin (mkRat 884279719003555 562949953421312)) t))
      cdf := fun t => do
        return Flt.add (Flt.mul (.fin (mkRat 1 2))
          (← mathSin L (Flt.mul (.fin (mkRat 884279719003555 562949953421312)) t))) (.fin (mkRat 1 2))
      invcdf := fun p => do
        let a ← mathAsin L (Flt.sub (Flt.mul (.fin 2) p) (.fin 1))
        fltDiv (Flt.mul (.fin 2) a) piF
      support := some (.fin 1) }

theorem cosineKernelExact_proven : CosineKernelExact := by
  intro L
  rw [← registerTable_proven]
  show some (cosineKernel L) = _
  simp only [cosineKernel, pi_div_four_val, pi_div_two_val, Flt.half, Flt.one]
  simp only [Flt.two]

/-! ## `_newton_raphson` and the two estimates -/

theorem tol_val : Flt.ofRat (dec10 1 12) = .fin (mkRat 4951760157141521 4951760157141521099596496896) := by
  decide +kernel

/-- `_newton_raphson(f_inv_estimate, f, f_prime, tolerance)`, statistics.py:876-883, for every float
`tolerance`: `f_inv(y)` starts at `f_inv_estimate(y)`; each pass computes `diff = f(x) - y` and, while
`abs(diff) > tolerance`, steps `x -= diff / f_prime(x)` (`f_prime` called after `f`,
`ZeroDivisionError` on a zero derivative); any error of the three callables ends it. The default
`tolerance=1e-12` is the binary64 value shown, and the two kernels use it. The loop runs on fuel;
running out is not a Python outcome. Scope: a float `tolerance` (the only kind the module passes). -/
def NewtonExact : Prop :=
  (∀ (est f fPrime : Flt → Py Flt) (y : Flt),
    newtonRaphson est f fPrime y =
      newtonRaphsonT est f fPrime (.fin (mkRat 4951760157141521 4951760157141521099596496896)) y) ∧
  ∀ (est f fPrime : Flt → Py Flt) (tol y : Flt),
    newtonRaphsonT est f fPrime tol y = (do newtonLoop f fPrime tol y 10000 (← est y)) ∧
    newtonLoop f fPrime tol y 0 = (fun _ => .error .modelFuel) ∧
    ∀ (n : Nat) (x : Flt), newtonLoop f fPrime tol y (n + 1) x =
      match f x with
      | .error e => .error e
      | .ok fx =>
        if Flt.lt tol (Flt.abs (Flt.sub fx y)) then
          match fPrime x with
          | .error e => .error e
          | .ok d => match fltDiv (Flt.sub fx y) d with
            | .error e => .error e
            | .ok st => newtonLoop f fPrime tol y n (Flt.sub x st)
        else .ok x

theorem newtonExact_proven : NewtonExact := by
  refine ⟨fun est f fPrime y => by simp only [newtonRaphson, tol_val], ?_⟩
  intro est f fPrime tol y
  refine ⟨rfl, rfl, ?_⟩
  intro n x
  simp only [newtonLoop, bind, Except.bind, pure, Except.pure]
  cases f x with
  | error e => rfl
  | ok fx =>
    simp only
    split
    · cases fPrime x with
      | error e => rfl
      | ok d => simp only; cases fltDiv (Flt.sub fx y) d <;> rfl
    · rfl

/-- `_quartic_invcdf_estimate(p)`, statistics.py:885-893, with every literal its binary64 value
(`Flt.ofRat` of the decimal literal) and `**` the C `float_pow`. -/
def QuarticEstimateExact : Prop :=
  ∀ (L : Libm) (p : Flt), quarticEstimate L p =
    let sp : Flt × Flt := if Flt.le p (.fin (mkRat 1 2)) then (.fin 1, p) else (.fin (-1), Flt.sub (.fin 1) p)
    let sign := sp.1
    let p := sp.2
    if Flt.lt p (Flt.ofRat (dec10 106 4)) then do
      let b ← floatPow L (Flt.mul (.fin 2) p) (Flt.ofRat (dec10 3838 4))
      return Flt.mul (Flt.sub b (.fin 1)) sign
    else do
      let b ← floatPow L (Flt.mul (.fin 2) p) (Flt.ofRat (dec10 4258865685331 13))
      let x := Flt.sub b (.fin 1)
      if Flt.lt p (Flt.ofRat (dec10 499 3)) then do
        let s ← mathSin L (Flt.add (Flt.mul (Flt.ofRat (dec10 7101753784 9)) p)
          (Flt.ofRat (dec10 273230839482953 14)))
        return Flt.mul (Flt.add x (Flt.mul (Flt.ofRat (dec10 26818732 9)) s)) sign
      else return Flt.mul x sign

theorem quarticEstimateExact_proven : QuarticEstimateExact := by
  intro L p
  by_cases h : Flt.le p (.fin (mkRat 1 2)) = true <;>
    simp only [quarticEstimate, signSplit, Flt.half, Flt.one, Flt.two, Flt.neg, h, ite_true,
      ite_false, Bool.false_eq_true] <;> rfl

/-- `_triweight_invcdf_estimate(p)`, statistics.py:904-910. -/
def TriweightEstimateExact : Prop :=
  ∀ (L : Libm) (p : Flt), triweightEstimate L p =
    let sp : Flt × Flt := if Flt.le p (.fin (mkRat 1 2)) then (.fin 1, p) else (.fin (-1), Flt.sub (.fin 1) p)
    let sign := sp.1
    let p := sp.2
    do
      let b ← floatPow L (Flt.mul (.fin 2) p) (Flt.ofRat (dec10 3400218741872791 16))
      let x := Flt.sub b (.fin 1)
      if Flt.lt (Flt.ofRat (dec10 1 5)) p && Flt.lt p (Flt.ofRat (dec10 499 3)) then do
        let s ← mathSin L (Flt.mul (Flt.mul (Flt.ofRat (dec10 107 2)) tauF)
          (Flt.sub p (Flt.ofRat (dec10 35 3))))
        return Flt.mul (Flt.sub x (Flt.mul (Flt.ofRat (dec10 33 3)) s)) sign
      else return Flt.mul x sign

theorem triweightEstimateExact_proven : TriweightEstimateExact := by
  intro L p
  by_cases h : Flt.le p (.fin (mkRat 1 2)) = true <;>
    simp only [triweightEstimate, signSplit, Flt.half, Flt.one, Flt.two, Flt.neg, h, ite_true,
      ite_false, Bool.false_eq_true] <;> rfl

/-! ## The pure-Python `_normal_dist_inv_cdf` -/

/-- The pure-Python `_normal_dist_inv_cdf`, statistics.py:1798-1873, for float arguments (what the C
twin's `double` converters hand it). `fabs`, `log` and `sqrt` are the `math` functions: `log` of a
non-positive `r` and `sqrt` of a negative value raise `ValueError`, and `num / den` raises
`ZeroDivisionError` for a zero `den`. It has none of the C twin's range checks
(Modules/_statisticsmodule.c:51-53, :86-88) or `den == 0.0` checks. -/
def pyNormalDistInvCdf (L : Libm) (p mu sigma : Flt) : Py Flt := do
  let q := Flt.sub p Flt.half
  if Flt.le (Flt.abs q) (Flt.ofRat (dec10 425 3)) then
    let r := Flt.sub (Flt.ofRat (dec10 180625 6)) (Flt.mul q q)
    let num := Flt.mul (horner r invNum1) q
    let den := horner r invDen1
    let x ← fltDiv num den
    return Flt.add mu (Flt.mul x sigma)
  let r := if Flt.le q Flt.pz then p else Flt.sub Flt.one p
  let r ← mathSqrt (Flt.neg (← mathLogF L r))
  let (num, den) :=
    if Flt.le r (Flt.ofRat 5) then
      let r := Flt.sub r (Flt.ofRat (dec10 16 1))
      (horner r invNum2, horner r invDen2)
    else
      let r := Flt.sub r (Flt.ofRat 5)
      (horner r invNum3, horner r invDen3)
  let x ← fltDiv num den
  let x := if Flt.lt q Flt.pz then Flt.neg x else x
  return Flt.add mu (Flt.mul x sigma)

/-- The two `_normal_dist_inv_cdf` twins agree: wherever the C function (the one `statistics` uses,
statistics.py:1876-1880) returns a value, the pure-Python body returns the same float, for every `p`,
`mu`, `sigma`. Assumption (C99 Annex F and any sane libm): `log` of a float in `(0, 1)` is finite and
not positive, and `log(nan)` is NaN; under it the Python `math.log`/`math.sqrt` calls never raise on
the C function's success paths. The converse fails outside `(0, 1)`: for `p = 1.0` the Python body
returns a number where the C one raises, which callers prevent by checking `p` first. -/
def InvCdfTwins : Prop :=
  ∀ (L : Libm) (p mu sigma : Flt),
    (∀ q : Rat, 0 < q → q < 1 →
      (L.log (.fin q)).isFinite = true ∧ Flt.lt Flt.pz (L.log (.fin q)) = false) →
    L.log .nan = .nan →
    ∀ v, normalDistInvCdf L p mu sigma = .ok v → pyNormalDistInvCdf L p mu sigma = .ok v

theorem fltDiv_eq_false (x d : Flt) (h : Flt.eq d Flt.pz = false) : fltDiv x d = .ok (Flt.div x d) := by
  cases d with
  | zero s => simp [Flt.eq, Flt.pz] at h
  | _ => rfl

theorem open_unit (r : Flt) (h0 : Flt.le r Flt.pz = false) (h1 : Flt.le Flt.one r = false) :
    r = .nan ∨ ∃ q : Rat, r = .fin q ∧ 0 < q ∧ q < 1 := by
  cases r with
  | nan => exact Or.inl rfl
  | inf s => cases s <;> simp [Flt.le, Flt.lt, Flt.eq, Flt.pz, Flt.one] at h0 h1
  | zero s => simp [Flt.le, Flt.lt, Flt.eq, Flt.pz, Flt.toRat] at h0
  | fin q =>
    right
    refine ⟨q, rfl, ?_, ?_⟩
    · simp [Flt.le, Flt.lt, Flt.eq, Flt.pz, Flt.toRat] at h0
      grind
    · simp [Flt.le, Flt.lt, Flt.eq, Flt.one, Flt.toRat] at h1
      grind

theorem log_sqrt_ok (L : Libm) (r : Flt)
    (hL : ∀ q : Rat, 0 < q → q < 1 →
      (L.log (.fin q)).isFinite = true ∧ Flt.lt Flt.pz (L.log (.fin q)) = false)
    (hN : L.log .nan = .nan) (hr : r = .nan ∨ ∃ q : Rat, r = .fin q ∧ 0 < q ∧ q < 1) :
    mathLogF L r = .ok (L.log r) ∧
      mathSqrt (Flt.neg (L.log r)) = .ok (Flt.sqrt (Flt.neg (L.log r))) := by
  rcases hr with rfl | ⟨q, rfl, hq0, hq1⟩
  · simp [mathLogF, math1, mLog, hN, mathSqrt, Flt.isNan, Flt.isInf, Flt.isFinite, Flt.neg, Flt.sqrt]
  · obtain ⟨hf, hp⟩ := hL q hq0 hq1
    have hlog : mathLogF L (.fin q) = .ok (L.log (.fin q)) := by
      simp only [mathLogF, math1, mLog, if_pos hq0]
      cases hl : L.log (.fin q) <;> simp_all [Flt.isFinite, Flt.isNan, Flt.isInf]
    refine ⟨hlog, ?_⟩
    simp only [mathSqrt]
    cases hl : L.log (.fin q) with
    | nan => rw [hl] at hf; simp [Flt.isFinite] at hf
    | inf s => rw [hl] at hf; simp [Flt.isFinite] at hf
    | zero s => simp [Flt.neg, Flt.sqrt, Flt.isNan]
    | fin a =>
      rw [hl] at hp
      simp only [Flt.lt, Flt.pz, Flt.toRat, decide_eq_false_iff_not] at hp
      have ha : ¬ (-a) < 0 := by grind
      simp only [Flt.neg, Flt.sqrt, ha, if_false]
      have := ofRat_not_nan
      cases hs : Flt.sqrtRat (-a) with
      | nan => exact absurd hs (by unfold Flt.sqrtRat; exact ofRat_not_nan _)
      | _ => rfl

theorem invCdfTwins_proven : InvCdfTwins := by
  intro L p mu sigma hL hN v hv
  unfold normalDistInvCdf at hv
  unfold pyNormalDistInvCdf
  dsimp only at hv ⊢
  split at hv
  · cases hv
  · rename_i hp
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp
    split at hv
    · rename_i hq
      simp only [hq, ite_true]
      split at hv
      · cases hv
      · rename_i hd
        simp only [Bool.not_eq_true] at hd
        rw [fltDiv_eq_false _ _ hd]
        exact hv
    · rename_i hq
      simp only [hq, Bool.false_eq_true, ite_false]
      generalize (if Flt.le (Flt.sub p Flt.half) Flt.pz = true then p else Flt.sub Flt.one p) = r0 at hv ⊢
      by_cases hr : (Flt.le r0 Flt.pz || Flt.le Flt.one r0) = true
      · simp only [hr, ite_true] at hv; cases hv
      · simp only [hr, Bool.false_eq_true, ite_false] at hv
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hr
        have hopen := open_unit _ hr.1 hr.2
        simp only [bind, Except.bind] at hv ⊢
        have hk := log_sqrt_ok L _ hL hN hopen
        rw [hk.1]
        simp only
        rw [hk.2]
        simp only
        generalize Flt.sqrt (Flt.neg (L.log r0)) = r1 at hv ⊢
        by_cases h5 : Flt.le r1 (Flt.ofRat 5) = true <;>
          simp only [h5, ite_true, ite_false, Bool.false_eq_true] at hv ⊢
        · generalize horner (Flt.sub r1 (Flt.ofRat (dec10 16 1))) invDen2 = den at hv ⊢
          cases hd : Flt.eq den Flt.pz
          · simp only [hd, Bool.false_eq_true, ite_false] at hv
            rw [fltDiv_eq_false _ _ hd]; exact hv
          · simp only [hd, ite_true] at hv; cases hv
        · generalize horner (Flt.sub r1 (Flt.ofRat 5)) invDen3 = den at hv ⊢
          cases hd : Flt.eq den Flt.pz
          · simp only [hd, Bool.false_eq_true, ite_false] at hv
            rw [fltDiv_eq_false _ _ hd]; exact hv
          · simp only [hd, ite_true] at hv; cases hv

end PyLean.CoreLibs.CalStat
