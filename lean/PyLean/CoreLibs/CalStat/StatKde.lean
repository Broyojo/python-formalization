import PyLean.CoreLibs.CalStat.StatLast

/-!
# `kde` and `kde_random`, Lib/statistics.py:936-1137 (CPython 3.15.2)

`kde(...)` is modelled as what it does when called (`kdeMake`): the checks, the kernel spec looked up
in the table the nine `register` decorations build (`kernelTableV`), and, for a kernel with bounded
support, `sample = sorted(data)` and `bandwidth = h * support` computed then; the closure's
`__doc__`. Each call of the returned function (`kdeCall`) sees the list `data` as it is at that
moment and the closure state (`n`, `sample`), which it may refresh (`nonlocal`, :1067-1070 and
:1077-1080). `kde_random(...)` (`kdeRandomMake`) does the same checks, takes `invcdf`, then
`_random.Random(seed)` (the abstract outcome `init`); each call (`kdeRandCall`) is `prng.choice(data)`
(`Random.choice`, Lib/random.py:347-354, through `_randbelow_with_getrandbits`, :245-252), then
`prng.random()`, then `invcdf`, then `h * ...` and `+`. The generator `R` is a parameter: any
`getrandbits`/`random` state machine.

The kernels receive `t = (x - x_i) / h` as computed, a float, a Fraction or a Decimal, and do their
own arithmetic on it (`KernelV`); built-in `sum` consumes the generator (`sumGenInt`). Scope limit: a
`Decimal` or `IntEnum` `h` has no rendered `repr` (`__doc__` is `none`, the bandwidth message keeps
its `~`).
-/

namespace PyLean.CoreLibs.CalStat

open PyLean
open PyLean.ListSort (PLt)

/-! ## Shared checks, statistics.py:1036-1048 and :1113-1125 -/

/-- `h <= 0.0`: Objects/object.c `do_richcompare`: a Decimal NaN signals `InvalidOperation`, a value
with no order against a float is the `TypeError` naming `'<='`. -/
def hLeZero (h : Val) : Py Bool :=
  match h with
  | .dec .nan => .error (cmpNanErr false)
  | .dec .snan => .error (cmpNanErr true)
  | h =>
    if h.ordered then .ok (vle h (.flt Flt.pz))
    else .error (.typeError s!"'<=' not supported between instances of '{h.tpName 100}' and 'float'")

/-- `repr(int)` with the 4300-digit limit (Objects/longobject.c `long_to_decimal_string_internal`). -/
def intReprPy (i : Int) : Py String :=
  let s := toString i.natAbs
  if s.length > 4300 then
    .error (.valueError "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit")
  else .ok (if i < 0 then "-" ++ s else s)

/-- `repr(h)` for an `int` (or plain subclass), `bool`, `float` (or subclass) or `Fraction` (or
subclass: `Fraction.__repr__` prints `type(self).__name__`); `none` where it is not modelled. -/
def reprN (h : PyN) : Option (Py String) :=
  match h.v with
  | .int i =>
    if h.cls.name = "bool" then some (.ok (if i = 0 then "False" else "True"))
    else if h.cls.members.isSome then none
    else some (intReprPy i)
  | .flt x => some (.ok (fltRepr x))
  | .frac q => some (.ok s!"{h.cls.name}({q.num}, {q.den})")
  | _ => none

/-- `StatisticsError(f'Bandwidth h must be positive, not {h=!r}')`: `repr(h)` can itself raise. -/
def hErr (h : PyN) : Py PyExc :=
  match reprN h with
  | some (.ok r) => .ok (statErr s!"Bandwidth h must be positive, not h={r}")
  | some (.error e) => .error e
  | none => .ok (statErr "~Bandwidth h must be positive, not h=")

/-- A `str` whose `repr` is `'...'` with no escapes. -/
def plainStr (k : String) : Bool :=
  k.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '\'' && c != '\\')

def kernelErr (k : String) : PyExc :=
  if plainStr k then statErr s!"Unknown kernel name: '{k}'" else statErr s!"~Unknown kernel name: '{k}'"

/-- The checks: empty data, `isinstance(data[0], (int, float))`, `h <= 0.0`, the kernel name. -/
def kdeChecks (L : Libm) (data : List PyN) (h : PyN) (kernel : String) : Py Kernel := do
  if data.length = 0 then throw (statErr "Empty data sequence")
  let d0 := pick data 0
  if !(isSubclass d0.cls clsInt || isSubclass d0.cls clsFloat) then
    throw (.typeError "Data sequence must contain ints or floats")
  if ← hLeZero h.v then throw (← hErr h)
  match kernelTable L kernel with
  | none => throw (kernelErr kernel)
  | some k => return k

/-- `Py_TYPE(p)->tp_name` of an operand known with its class: the class name, and
`decimal.Decimal` for `_decimal`'s own type (`DecImpl.exc .py` spells it `Decimal`). -/
def tyNameN (p : PyN) : String :=
  match p.v with
  | .dec _ => if p.cls.name = "Decimal" then "decimal.Decimal" else p.cls.name
  | _ => p.cls.name

/-- A binary operator on operands with their classes: the value is the operator's on the payloads (a
subclass of int, float, Fraction or Decimal that does not override it computes as its base: `bool`,
`IntEnum`), and the `TypeError` of `binary_op1` names the operands' own types. -/
def opN (f : Val → Val → Py Val) (sym : String) (a b : PyN) : Py Val :=
  match f a.v b.v with
  | .error (.typeError _) =>
    .error (.typeError s!"~unsupported operand type(s) for {sym}: '{Binary64.tpCut 100 (tyNameN a)}' and '{Binary64.tpCut 100 (tyNameN b)}'")
  | r => r

/-- `a < b` on operands with their classes; the `TypeError` names their own types. -/
def vltPyN (a b : PyN) : Py Bool :=
  match vltPy a.v b.v with
  | .error (.typeError _) =>
    .error (.typeError s!"~'<' not supported between instances of '{Binary64.tpCut 100 (tyNameN a)}' and '{Binary64.tpCut 100 (tyNameN b)}'")
  | r => r

/-- `sorted(xs)` of numbers with the fallible `<` (`vltPyN`). -/
def sortedV (xs : List PyN) : Py (List PyN) :=
  match ListSort.listSortCntF vltPyN xs false with
  | (r, _, none) => .ok r
  | (_, _, some e) => .error e

/-- `f.__doc__` for a closure of kind `what` (`PDF estimate`, `CDF estimate`, `Random KDE
selection`). -/
def kdeDoc (what : String) (h : PyN) (kernel : String) : Py (Option String) :=
  match reprN h with
  | some r => do
    let r ← r
    return some s!"{what} with h={r} and kernel='{kernel}'"
  | none => .ok none

/-! ## The kernels on `t` as `kde` passes it, statistics.py:821-929

`kde`'s generators call `K((x - x_i) / h)` with the quotient itself: a `float` for int/float
operands, a `Fraction` when no float is involved and one operand is a `Fraction`, a `Decimal` when
`x` or the data are Decimals over int or Decimal `h`. Each lambda is mirrored on that value with
Python's operators (`vadd`, `vmul`, ..., `abs`, `**`, `<`, `sumprod`) and the `math` functions'
`PyFloat_AsDouble` (`asDouble`, which calls `Decimal.__float__` and `Fraction.__float__`). So
`-1/2 * t` with a Decimal `t` is `float * Decimal`, a `TypeError`, while `cosh(t)` converts it.
`kde_random` only calls `invcdf` on a float `random()` draw; its table stays `kernelTable`. -/

/-- `abs(x)`: `Decimal.__abs__` (Lib/_pydecimal.py:1180-1200; `_decimal` alike) checks a signalling
NaN and rounds to the context. -/
def vabs (v : Val) : Py Val :=
  match v with
  | .int i => .ok (.int (if i < 0 then -i else i))
  | .flt x => .ok (.flt (Flt.abs x))
  | .frac q => .ok (.frac (if q < 0 then -q else q))
  | .dec .snan => .error invalidOp
  | .dec .nan => .ok (.dec .nan)
  | .dec (.inf _) => .ok (.dec (.inf false))
  | .dec (.fin q) => .ok (.dec (.fin (decRound (if q < 0 then -q else q))))
  | v => .error (.typeError s!"~bad operand type for abs(): '{v.tpName 200}'")

/-- `x ** n` for a float `x` and an int `n >= 1` (the kernels' 2, 3, 5, 7): `float_pow`,
Objects/floatobject.c:687-803, with `iw = n` an integer, so the `iw` NaN/infinity branches and the
complex branch cannot be taken: NaN base (:705-707); infinite base, `iv` if `n` is odd else
`fabs(iv)` (:726-737); zero base, `iv` if odd else `0.0` (:738-749); a negative base is replaced by
`-iv`, the result negated for odd `n` (:751-767); `1.0` gives `+-1.0` (:769-782); otherwise libm
`pow`, an infinite result being `ERANGE`, `OverflowError` (:788-802; libm is assumed to set `errno`
only then). -/
def floatPowI (L : Libm) (x : Flt) (n : Nat) : Py Flt :=
  let w := Flt.ofInt n
  let odd := n % 2 == 1
  if Flt.eq w Flt.pz then .ok Flt.one
  else if x.isNan then .ok x
  else if x.isInf then .ok (if odd then x else Flt.abs x)
  else if Flt.eq x Flt.pz then .ok (if odd then x else Flt.pz)
  else
    let neg := Flt.lt x Flt.pz && odd
    let iv := if Flt.lt x Flt.pz then Flt.neg x else x
    if Flt.eq iv Flt.one then .ok (if neg then Flt.neg Flt.one else Flt.one)
    else
      let ix := L.pow iv w
      if ix.isInf then .error (.overflowError "~(34, 'Numerical result out of range')")
      else .ok (if neg then Flt.neg ix else ix)

/-- `Decimal ** n`, `n >= 1`: a signalling NaN raises, a NaN stays, an infinity keeps its sign for
odd `n`; a finite value is the power rounded to 28 digits. In `kde` the result only ever meets a float
next (`sumprod` or `1.0 - ...`), a `TypeError`, so only whether it raises is observable. -/
def decPowN (d : Dec) (n : Nat) : Py Dec :=
  match d with
  | .snan => .error invalidOp
  | .nan => .ok .nan
  | .inf neg => .ok (.inf (neg && n % 2 == 1))
  | .fin q => .ok (.fin (decRound (q ^ n)))

/-- `x ** n` for an int literal `n >= 1`: int, `float_pow`, `Fraction.__pow__` (exact,
Lib/fractions.py `_pow`: `n ** k / d ** k`), `Decimal.__pow__`; anything else has no `__pow__`. -/
def vpowN (L : Libm) (v : Val) (n : Nat) : Py Val :=
  match v with
  | .int i => .ok (.int (i ^ n))
  | .flt x => .flt <$> floatPowI L x n
  | .frac q => .ok (.frac (q ^ n))
  | .dec d => .dec <$> decPowN d n
  | v => .error (.typeError s!"~unsupported operand type(s) for ** or pow(): '{v.tpName 100}' and 'int'")

/-- A float constant as a `sumprod` operand. -/
def fN (x : Flt) : PyN := (Val.flt x).toN

/-- `pdf`, `cdf` and `support` of a kernel, the closures taking any value. -/
structure KernelV where
  pdf : Val → Py Val
  cdf : Val → Py Val
  support : Option Flt

/-- `normal_kernel`, statistics.py:821-829: `exp(-1/2 * t * t) / sqrt2pi` and
`1/2 * erfc(t / neg_sqrt2)`. -/
def normalKernelV (L : Libm) : KernelV :=
  let sqrt2pi := Flt.sqrt (Flt.mul Flt.two piF)
  let negSqrt2 := Flt.neg (Flt.sqrt Flt.two)
  { pdf := fun t => do
      let a ← vmul (.flt (Flt.neg Flt.half)) t
      let b ← vmul a t
      let e ← mathExp L (← asDouble b)
      .flt <$> fltDiv e sqrt2pi
    cdf := fun t => do
      let a ← vdiv t (.flt negSqrt2)
      return .flt (Flt.mul Flt.half (mathErfc L (← asDouble a)))
    support := none }

/-- `logistic_kernel`, statistics.py:831-838: `1/2 / (1.0 + cosh(t))`, `1.0 - 1.0 / (exp(t) + 1.0)`. -/
def logisticKernelV (L : Libm) : KernelV :=
  { pdf := fun t => do
      let c ← mathCosh L (← asDouble t)
      .flt <$> fltDiv Flt.half (Flt.add Flt.one c)
    cdf := fun t => do
      let e ← mathExp L (← asDouble t)
      return .flt (Flt.sub Flt.one (← fltDiv Flt.one (Flt.add e Flt.one)))
    support := none }

/-- `sigmoid_kernel`, statistics.py:840-850: `c1 / cosh(t)`, `c2 * atan(exp(t))`. -/
def sigmoidKernelV (L : Libm) : KernelV :=
  let c1 := Flt.div Flt.one piF
  let c2 := Flt.div Flt.two piF
  { pdf := fun t => do .flt <$> fltDiv c1 (← mathCosh L (← asDouble t))
    cdf := fun t => do
      let e ← mathExp L (← asDouble t)
      return .flt (Flt.mul c2 (← mathAtan L e))
    support := none }

/-- `rectangular_kernel`, statistics.py:852-858: `1/2` (the argument unused), `1/2 * t + 1/2`. -/
def rectangularKernelV : KernelV :=
  { pdf := fun _ => .ok (.flt Flt.half)
    cdf := fun t => do vadd (← vmul (.flt Flt.half) t) (.flt Flt.half)
    support := some Flt.one }

/-- `triangular_kernel`, statistics.py:860-866: `1.0 - abs(t)`;
`t*t * (1/2 if t < 0.0 else -1/2) + t + 1/2`, `t*t` before the comparison. -/
def triangularKernelV : KernelV :=
  { pdf := fun t => do vsub (.flt Flt.one) (← vabs t)
    cdf := fun t => do
      let tt ← vmul t t
      let lt ← vltPy t (.flt Flt.pz)
      let a ← vmul tt (.flt (if lt then Flt.half else Flt.neg Flt.half))
      let b ← vadd a t
      vadd b (.flt Flt.half)
    support := some Flt.one }

/-- `parabolic_kernel`, statistics.py:868-874: `3/4 * (1.0 - t * t)`,
`sumprod((-1/4, 3/4, 1/2), (t**3, t, 1.0))`. -/
def parabolicKernelV (L : Libm) : KernelV :=
  { pdf := fun t => do
      let tt ← vmul t t
      vmul (.flt (fq 3 4)) (← vsub (.flt Flt.one) tt)
    cdf := fun t => do
      let t3 ← vpowN L t 3
      sumprod [fN (fq (-1) 4), fN (fq 3 4), fN Flt.half] [t3.toN, t.toN, fN Flt.one]
    support := some Flt.one }

/-- `quartic_kernel`, statistics.py:895-902: `15/16 * (1.0 - t * t) ** 2`,
`sumprod((3/16, -5/8, 15/16, 1/2), (t**5, t**3, t, 1.0))`. -/
def quarticKernelV (L : Libm) : KernelV :=
  { pdf := fun t => do
      let tt ← vmul t t
      let d ← vsub (.flt Flt.one) tt
      vmul (.flt (fq 15 16)) (← vpowN L d 2)
    cdf := fun t => do
      let t5 ← vpowN L t 5
      let t3 ← vpowN L t 3
      sumprod [fN (fq 3 16), fN (fq (-5) 8), fN (fq 15 16), fN Flt.half] [t5.toN, t3.toN, t.toN, fN Flt.one]
    support := some Flt.one }

/-- `triweight_kernel`, statistics.py:912-919: `35/32 * (1.0 - t * t) ** 3`,
`sumprod((-5/32, 21/32, -35/32, 35/32, 1/2), (t**7, t**5, t**3, t, 1.0))`. -/
def triweightKernelV (L : Libm) : KernelV :=
  { pdf := fun t => do
      let tt ← vmul t t
      let d ← vsub (.flt Flt.one) tt
      vmul (.flt (fq 35 32)) (← vpowN L d 3)
    cdf := fun t => do
      let t7 ← vpowN L t 7
      let t5 ← vpowN L t 5
      let t3 ← vpowN L t 3
      sumprod [fN (fq (-5) 32), fN (fq 21 32), fN (fq (-35) 32), fN (fq 35 32), fN Flt.half]
        [t7.toN, t5.toN, t3.toN, t.toN, fN Flt.one]
    support := some Flt.one }

/-- `cosine_kernel`, statistics.py:921-929: `c1 * cos(c2 * t)`, `1/2 * sin(c2 * t) + 1/2`. -/
def cosineKernelV (L : Libm) : KernelV :=
  let c1 := Flt.div piF (Flt.ofInt 4)
  let c2 := Flt.div piF Flt.two
  { pdf := fun t => do
      let a ← vmul (.flt c2) t
      return .flt (Flt.mul c1 (← mathCos L (← asDouble a)))
    cdf := fun t => do
      let a ← vmul (.flt c2) t
      return .flt (Flt.add (Flt.mul Flt.half (← mathSin L (← asDouble a))) Flt.half)
    support := some Flt.one }

/-- `register(*kernels)` for these closures, statistics.py:812-819. -/
def registerKV (names : List String) (spec : KernelV) (tbl : String → Option KernelV) :
    String → Option KernelV :=
  fun k => if names.contains k then some spec else tbl k

/-- `_kernel_specs` after the nine decorated builders, in source order. -/
def kernelTableV (L : Libm) : String → Option KernelV :=
  (fun _ => none)
  |> registerKV ["normal", "gauss"] (normalKernelV L)
  |> registerKV ["logistic"] (logisticKernelV L)
  |> registerKV ["sigmoid"] (sigmoidKernelV L)
  |> registerKV ["rectangular", "uniform"] rectangularKernelV
  |> registerKV ["triangular"] triangularKernelV
  |> registerKV ["parabolic", "epanechnikov"] (parabolicKernelV L)
  |> registerKV ["quartic", "biweight"] (quarticKernelV L)
  |> registerKV ["triweight"] (triweightKernelV L)
  |> registerKV ["cosine"] (cosineKernelV L)

/-! ## Built-in `sum` over a generator, Python/bltinmodule.c:2878-3111

`sum(K(...) for x_i in xs)` and `sum((...), i)`: the generator is resumed by `sum`, so each item is
computed right before it is added and the first exception, from an item or from an addition, ends
it. The start is `0` or the bisect index `i`, an exact small int, so the int loop runs first. `Val`
has no complex numbers, so the complex loop (:3020-3077) is not reached. A `.int` item stands for an
exact `int` (the kernels return floats). -/

section
variable {α : Type}

/-- The generic loop: `result = result + item` (`PyNumber_Add`). -/
def sumGenAny (f : α → Py Val) : Val → List α → Py Val
  | r, [] => .ok r
  | r, x :: xs => do
    let item ← f x
    sumGenAny f (← vadd r item) xs

/-- The float loop, :2974-3018: an exact float item is added by `cs_add` (Neumaier); an int item by
`PyLong_AsDouble` (its `OverflowError` ending the sum); anything else ends the loop with
`PyFloat_FromDouble(cs_to_double(re_sum)) + item` and the generic loop goes on. -/
def sumGenFlt (f : α → Py Val) : CS → List α → Py Val
  | cs, [] => .ok (.flt (csToDouble cs))
  | cs, x :: xs => do
    let item ← f x
    match item with
    | .flt d => sumGenFlt f (csAdd cs d) xs
    | .int i => sumGenFlt f (csAdd cs (← intToFlt i)) xs
    | item => sumGenAny f (← vadd (.flt (csToDouble cs)) item) xs

/-- The int loop, :2922-2972, on `i_result`: an int item that keeps it in `Py_ssize_t` is added in C;
otherwise `PyLong_FromSsize_t(i_result) + item`, and the float loop takes over if that is a float
(`cs_from_double`, :2831-2835), else the generic loop. -/
def sumGenInt (f : α → Py Val) : Int → List α → Py Val
  | acc, [] => .ok (.int acc)
  | acc, x :: xs => do
    let item ← f x
    let brk : Py Val := do
      let r ← vadd (.int acc) item
      match r with
      | .flt d => sumGenFlt f ⟨d, Flt.pz⟩ xs
      | r => sumGenAny f r xs
    match item with
    | .int b =>
      if -(2 ^ 63) ≤ b ∧ b ≤ 2 ^ 63 - 1 ∧
          (if acc ≥ 0 then b ≤ 2 ^ 63 - 1 - acc else b ≥ -(2 ^ 63) - acc) then
        sumGenInt f (acc + b) xs
      else brk
    | _ => brk

end

/-! ## `kde` -/

/-- The checks of `kde`, statistics.py:1036-1048, the spec from `kernelTableV`. -/
def kdeChecksV (L : Libm) (data : List PyN) (h : PyN) (kernel : String) : Py KernelV := do
  if data.length = 0 then throw (statErr "Empty data sequence")
  let d0 := pick data 0
  if !(isSubclass d0.cls clsInt || isSubclass d0.cls clsFloat) then
    throw (.typeError "Data sequence must contain ints or floats")
  if ← hLeZero h.v then throw (← hErr h)
  match kernelTableV L kernel with
  | none => throw (kernelErr kernel)
  | some k => return k

/-- The function `kde` returns, with its closure state. -/
structure KdeFn where
  kernel : KernelV
  h : PyN
  cumulative : Bool
  /-- `bandwidth = h * support`; `none` for an unbounded kernel. -/
  bw : Option Val
  n : Nat
  sample : List PyN
  doc : Option String

/-- `kde(data, h, kernel, cumulative=cumulative)`, statistics.py:936-1092. -/
def kdeMake (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (cumulative : Bool) : Py KdeFn := do
  let k ← kdeChecksV L data h kernel
  match k.support with
  | none =>
    let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
    return ⟨k, h, cumulative, none, data.length, [], doc⟩
  | some s =>
    let sample ← sortedV data
    let bw ← opN vmul "*" h (fN s)
    let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
    return ⟨k, h, cumulative, some bw, data.length, sample, doc⟩

/-- One item of the generators: `K((x - x_i) / h)`. -/
def kTerm (K : Val → Py Val) (h x : PyN) (p : PyN) : Py Val := do
  K (← opN vdiv "/" (← opN vsub "-" x p).toN h)

/-- One call `f(x)` with `data` as it is now: the result and the closure state afterwards. -/
def kdeCall (c : KdeFn) (data : List PyN) (x : PyN) : Py Val × KdeFn :=
  let K := if c.cumulative then c.kernel.cdf else c.kernel.pdf
  match c.bw with
  | none =>
    -- :1055-1059
    ((do
      let s ← sumGenInt (kTerm K c.h x) 0 data
      if c.cumulative then vdiv s (.int data.length)
      else vdiv s (← opN vmul "*" (Val.int data.length).toN c.h)), c)
  | some bw =>
    -- :1066-1084: the refresh, then the window
    match (if data.length != c.n then
        (fun s => { c with sample := s, n := data.length }) <$> sortedV data
      else .ok c) with
    | .error e => (.error e, c)
    | .ok c' =>
      ((do
        let i ← bisectLeftF vltPyN c'.sample (← opN vsub "-" x bw.toN).toN
        let j ← bisectRightF vltPyN c'.sample (← opN vadd "+" x bw.toN).toN
        let sup := (c'.sample.take j).drop i
        if c.cumulative then vdiv (← sumGenInt (kTerm K c.h x) i sup) (.int c'.n)
        else vdiv (← sumGenInt (kTerm K c.h x) 0 sup) (← opN vmul "*" (Val.int c'.n).toN c.h)), c')

/-- `kde(...)` followed by calls `f(x_k)` with `data` set to `d_k` before each. -/
def kdeCalls : KdeFn → List (List PyN × PyN) → List (Py Val)
  | _, [] => []
  | c, (d, x) :: rest => (kdeCall c d x).1 :: kdeCalls (kdeCall c d x).2 rest

/-- The nine builders' closures as `kde` calls them, constants as written (`-1/2`, `3/4`, ... are the
binary64 values of the source's int divisions; `sqrt(2*pi)`, `-sqrt(2)`, `1/pi`, `2/pi`, `pi/4`,
`pi/2` as computed). -/
def KernelTableVExact : Prop := ∀ L : Libm,
  (∀ name ∈ ["normal", "gauss"], kernelTableV L name = some
    { pdf := fun t => do
        let a ← vmul (.flt (Flt.neg Flt.half)) t
        let b ← vmul a t
        let e ← mathExp L (← asDouble b)
        .flt <$> fltDiv e (Flt.sqrt (Flt.mul Flt.two piF))
      cdf := fun t => do
        let a ← vdiv t (.flt (Flt.neg (Flt.sqrt Flt.two)))
        return .flt (Flt.mul Flt.half (mathErfc L (← asDouble a)))
      support := none }) ∧
  kernelTableV L "logistic" = some
    { pdf := fun t => do
        let c ← mathCosh L (← asDouble t)
        .flt <$> fltDiv Flt.half (Flt.add Flt.one c)
      cdf := fun t => do
        let e ← mathExp L (← asDouble t)
        return .flt (Flt.sub Flt.one (← fltDiv Flt.one (Flt.add e Flt.one)))
      support := none } ∧
  kernelTableV L "sigmoid" = some
    { pdf := fun t => do .flt <$> fltDiv (Flt.div Flt.one piF) (← mathCosh L (← asDouble t))
      cdf := fun t => do
        let e ← mathExp L (← asDouble t)
        return .flt (Flt.mul (Flt.div Flt.two piF) (← mathAtan L e))
      support := none } ∧
  (∀ name ∈ ["rectangular", "uniform"], kernelTableV L name = some
    { pdf := fun _ => .ok (.flt Flt.half)
      cdf := fun t => do vadd (← vmul (.flt Flt.half) t) (.flt Flt.half)
      support := some Flt.one }) ∧
  kernelTableV L "triangular" = some
    { pdf := fun t => do vsub (.flt Flt.one) (← vabs t)
      cdf := fun t => do
        let tt ← vmul t t
        let lt ← vltPy t (.flt Flt.pz)
        let a ← vmul tt (.flt (if lt then Flt.half else Flt.neg Flt.half))
        let b ← vadd a t
        vadd b (.flt Flt.half)
      support := some Flt.one } ∧
  (∀ name ∈ ["parabolic", "epanechnikov"], kernelTableV L name = some
    { pdf := fun t => do
        let tt ← vmul t t
        vmul (.flt (fq 3 4)) (← vsub (.flt Flt.one) tt)
      cdf := fun t => do
        let t3 ← vpowN L t 3
        sumprod [fN (fq (-1) 4), fN (fq 3 4), fN Flt.half] [t3.toN, t.toN, fN Flt.one]
      support := some Flt.one }) ∧
  (∀ name ∈ ["quartic", "biweight"], kernelTableV L name = some
    { pdf := fun t => do
        let tt ← vmul t t
        let d ← vsub (.flt Flt.one) tt
        vmul (.flt (fq 15 16)) (← vpowN L d 2)
      cdf := fun t => do
        let t5 ← vpowN L t 5
        let t3 ← vpowN L t 3
        sumprod [fN (fq 3 16), fN (fq (-5) 8), fN (fq 15 16), fN Flt.half] [t5.toN, t3.toN, t.toN, fN Flt.one]
      support := some Flt.one }) ∧
  kernelTableV L "triweight" = some
    { pdf := fun t => do
        let tt ← vmul t t
        let d ← vsub (.flt Flt.one) tt
        vmul (.flt (fq 35 32)) (← vpowN L d 3)
      cdf := fun t => do
        let t7 ← vpowN L t 7
        let t5 ← vpowN L t 5
        let t3 ← vpowN L t 3
        sumprod [fN (fq (-5) 32), fN (fq 21 32), fN (fq (-35) 32), fN (fq 35 32), fN Flt.half]
          [t7.toN, t5.toN, t3.toN, t.toN, fN Flt.one]
      support := some Flt.one } ∧
  kernelTableV L "cosine" = some
    { pdf := fun t => do
        let a ← vmul (.flt (Flt.div piF Flt.two)) t
        return .flt (Flt.mul (Flt.div piF (Flt.ofInt 4)) (← mathCos L (← asDouble a)))
      cdf := fun t => do
        let a ← vmul (.flt (Flt.div piF Flt.two)) t
        return .flt (Flt.add (Flt.mul Flt.half (← mathSin L (← asDouble a))) Flt.half)
      support := some Flt.one } ∧
  (∀ name, name ∉ ["normal", "gauss", "logistic", "sigmoid", "rectangular", "uniform", "triangular",
      "parabolic", "epanechnikov", "quartic", "biweight", "triweight", "cosine"] →
    kernelTableV L name = none)

theorem kernelTableVExact_proven : KernelTableVExact := by
  intro L
  refine ⟨?_, rfl, rfl, ?_, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · intro name hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> rfl
  · intro name hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> rfl
  · intro name hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> rfl
  · intro name hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> rfl
  · intro name hn
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    simp_all [kernelTableV, registerKV]

/-- The steps of built-in `sum` over a generator: the int loop, the float loop, the generic loop. -/
def SumGenSteps : Prop := ∀ (α : Type) (f : α → Py Val),
  (∀ acc, sumGenInt f acc [] = .ok (.int acc)) ∧
  (∀ acc x xs, sumGenInt f acc (x :: xs) = do
    let item ← f x
    let brk : Py Val := do
      let r ← vadd (.int acc) item
      match r with
      | .flt d => sumGenFlt f ⟨d, Flt.pz⟩ xs
      | r => sumGenAny f r xs
    match item with
    | .int b =>
      if -(2 ^ 63) ≤ b ∧ b ≤ 2 ^ 63 - 1 ∧
          (if acc ≥ 0 then b ≤ 2 ^ 63 - 1 - acc else b ≥ -(2 ^ 63) - acc) then
        sumGenInt f (acc + b) xs
      else brk
    | _ => brk) ∧
  (∀ cs, sumGenFlt f cs [] = .ok (.flt (csToDouble cs))) ∧
  (∀ cs x xs, sumGenFlt f cs (x :: xs) = do
    let item ← f x
    match item with
    | .flt d => sumGenFlt f (csAdd cs d) xs
    | .int i => sumGenFlt f (csAdd cs (← intToFlt i)) xs
    | item => sumGenAny f (← vadd (.flt (csToDouble cs)) item) xs) ∧
  (∀ r, sumGenAny f r [] = .ok r) ∧
  (∀ r x xs, sumGenAny f r (x :: xs) = do
    let item ← f x
    sumGenAny f (← vadd r item) xs)

theorem sumGenSteps_proven : SumGenSteps := by
  intro α f
  exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- `kde` whole: `kde(data, h, kernel, cumulative)` for every list, `h`, kernel name and flag: the four
checks in source order (with `repr(h)` in the bandwidth message, itself able to raise), the spec from
the registered table (`KernelTableVExact`: each closure on `t` as it comes); for an unbounded kernel
nothing more; for a bounded one `sorted(data)` then `h * support`, both at this point; then `__doc__`
(`repr(h)` again). Every call: each item of the generator is `K((x - x_i) / h)` with the quotient
passed unconverted (`kTerm`), consumed by built-in `sum` (`SumGenSteps`) item by item; an unbounded
kernel sums over the current `data` and divides by `len(data) * h` (pdf) or `len(data)` (cdf); a
bounded one re-sorts when `len(data)` changed (state updated before the window is computed, kept if
`sorted` raises), takes `i = bisect_left(sample, x - bandwidth)` and
`j = bisect_right(sample, x + bandwidth)`, sums over `sample[i:j]` (the cdf starting from `i`) and
divides by `n * h` or `n`. Finally a call with an unchanged length leaves the state as it was. -/
def KdeExact : Prop :=
  KernelTableVExact ∧ SumGenSteps ∧
  (∀ (f : Val → Val → Py Val) (sym : String) (a b : PyN), opN f sym a b =
    match f a.v b.v with
    | .error (.typeError _) =>
      .error (.typeError s!"~unsupported operand type(s) for {sym}: '{Binary64.tpCut 100 (tyNameN a)}' and '{Binary64.tpCut 100 (tyNameN b)}'")
    | r => r) ∧
  (∀ a b : PyN, vltPyN a b =
    match vltPy a.v b.v with
    | .error (.typeError _) =>
      .error (.typeError s!"~'<' not supported between instances of '{Binary64.tpCut 100 (tyNameN a)}' and '{Binary64.tpCut 100 (tyNameN b)}'")
    | r => r) ∧
  (∀ (K : Val → Py Val) (h x p : PyN), kTerm K h x p = do K (← opN vdiv "/" (← opN vsub "-" x p).toN h)) ∧
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String),
    kdeChecksV L data h kernel = do
      if data.length = 0 then throw (statErr "Empty data sequence")
      if !(isSubclass (pick data 0).cls clsInt || isSubclass (pick data 0).cls clsFloat) then
        throw (.typeError "Data sequence must contain ints or floats")
      if ← hLeZero h.v then throw (← hErr h)
      match kernelTableV L kernel with
      | none => throw (kernelErr kernel)
      | some k => return k) ∧
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (cumulative : Bool),
    kdeMake L data h kernel cumulative = do
      let k ← kdeChecksV L data h kernel
      match k.support with
      | none =>
        let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
        return ⟨k, h, cumulative, none, data.length, [], doc⟩
      | some s =>
        let sample ← sortedV data
        let bw ← opN vmul "*" h (fN s)
        let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
        return ⟨k, h, cumulative, some bw, data.length, sample, doc⟩) ∧
  (∀ (c : KdeFn) (data : List PyN) (x : PyN), c.bw = none →
    kdeCall c data x =
      ((do
        let s ← sumGenInt (kTerm (if c.cumulative then c.kernel.cdf else c.kernel.pdf) c.h x) 0 data
        if c.cumulative then vdiv s (.int data.length)
        else vdiv s (← opN vmul "*" (Val.int data.length).toN c.h)), c)) ∧
  (∀ (c : KdeFn) (data : List PyN) (x : PyN) (bw : Val), c.bw = some bw →
    kdeCall c data x =
      match (if data.length != c.n then
          (fun s => { c with sample := s, n := data.length }) <$> sortedV data
        else .ok c) with
      | .error e => (.error e, c)
      | .ok c' =>
        ((do
          let lo ← opN vsub "-" x bw.toN
          let i ← bisectLeftF vltPyN c'.sample lo.toN
          let hi ← opN vadd "+" x bw.toN
          let j ← bisectRightF vltPyN c'.sample hi.toN
          let K := if c.cumulative then c.kernel.cdf else c.kernel.pdf
          if c.cumulative then
            vdiv (← sumGenInt (kTerm K c.h x) i ((c'.sample.take j).drop i)) (.int c'.n)
          else
            vdiv (← sumGenInt (kTerm K c.h x) 0 ((c'.sample.take j).drop i))
              (← opN vmul "*" (Val.int c'.n).toN c.h)),
          c')) ∧
  (∀ (c : KdeFn) (data : List PyN) (x : PyN), data.length = c.n → (kdeCall c data x).2 = c)

theorem kdeExact_proven : KdeExact := by
  refine ⟨kernelTableVExact_proven, sumGenSteps_proven, fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro c data x hb
    simp only [kdeCall, hb] <;> rfl
  · intro c data x bw hb
    simp only [kdeCall, hb]
  · intro c data x hn
    unfold kdeCall
    cases hb : c.bw with
    | none => rfl
    | some bw =>
      simp only [hn, bne_self_eq_false, Bool.false_eq_true, ite_false]

/-! ### What the unconverted argument means -/

/-- **A Decimal argument reaches the kernel as a Decimal.** With the normal kernel's pdf, int data and
a non-zero int `h`, every Decimal `x` except a signalling NaN gives `t = (x - x_0) / h` a Decimal, and
`-1/2 * t` is `float * Decimal`: a `TypeError` whose text names `decimal.Decimal` under `_decimal` and
`Decimal` under `_pydecimal`; a signalling NaN raises `InvalidOperation` from `x - x_0`. (A model
applying `float()` to `t` first gives a number here; CPython 3.15.2 raises, under both.) -/
def KdeDecimalArg : Prop :=
  ∀ (L : Libm) (c : KdeFn) (a k : Int) (cls xc : Cls) (rest : List PyN) (d : Dec) (I : DecImpl),
    c.kernel = normalKernelV L → c.bw = none → c.cumulative = false → c.h.v = .int k → k ≠ 0 →
    I.show (kdeCall c (⟨cls, .int a⟩ :: rest) ⟨xc, .dec d⟩).1 =
      .error (if d = .snan then
          (match I with
            | .c => .named "InvalidOperation" "[<class 'decimal.InvalidOperation'>]"
            | .py => .named "InvalidOperation" "sNaN")
        else
          (match I with
            | .c => .typeError "~unsupported operand type(s) for *: 'float' and 'decimal.Decimal'"
            | .py => .typeError "~unsupported operand type(s) for *: 'float' and 'Decimal'"))

theorem kdeDecimalArg_proven : KdeDecimalArg := by
  intro L c a k cls xc rest d I hk hb hc hh hk0
  have hk' : ((k : Int) : Rat) ≠ 0 := by exact_mod_cast hk0
  have hmsg : ∀ r : Dec, vmul (.flt (Flt.neg Flt.half)) (.dec r) =
      .error (.typeError "~unsupported operand type(s) for *: 'float' and 'decimal.Decimal'") := by
    intro r; rfl
  have hE : ∀ I : DecImpl,
      I.show (.error (.typeError "~unsupported operand type(s) for *: 'float' and 'decimal.Decimal'") : Py Val) =
        .error (match I with
          | .c => .typeError "~unsupported operand type(s) for *: 'float' and 'decimal.Decimal'"
          | .py => .typeError "~unsupported operand type(s) for *: 'float' and 'Decimal'") := by
    intro I; cases I <;> simp [DecImpl.show, DecImpl.exc, pyTpNames]
  have hS : ∀ I : DecImpl, I.show (.error invalidOp : Py Val) =
      .error (match I with
        | .c => .named "InvalidOperation" "[<class 'decimal.InvalidOperation'>]"
        | .py => .named "InvalidOperation" "sNaN") := by
    intro I; cases I <;> simp [DecImpl.show, DecImpl.exc, dropTilde, invalidOp, decInvalid]
  have hdiv : ∀ r : Rat, vdiv (.dec (.fin r)) (.int k) = .ok (.dec (.fin (decRound (r / (k : Rat))))) := by
    intro r
    simp [vdiv, arith, divOp, Dec.div, hk', Functor.map, Except.map]
  simp only [kdeCall, hb, hc, hk, Bool.false_eq_true, ite_false, sumGenInt, kTerm, normalKernelV, opN, hh]
  cases d with
  | snan =>
    have h1 : vsub (.dec .snan) (.int a) = .error invalidOp := rfl
    simp only [h1, bind, Except.bind]
    simp only [ite_true]
    exact hS I
  | nan =>
    have h1 : vsub (.dec .nan) (.int a) = .ok (.dec .nan) := rfl
    have h2 : vdiv (.dec .nan) (.int k) = .ok (.dec .nan) := rfl
    simp only [h1, h2, hmsg, bind, Except.bind]
    simp only [reduceCtorEq, ite_false]
    exact hE I
  | inf n =>
    have h1 : vsub (.dec (.inf n)) (.int a) = .ok (.dec (.inf n)) := rfl
    have h2 : vdiv (.dec (.inf n)) (.int k) = .ok (.dec (.inf (n != decide ((k : Rat) < 0)))) := rfl
    simp only [h1, h2, hmsg, bind, Except.bind]
    simp only [reduceCtorEq, ite_false]
    exact hE I
  | fin q =>
    have h1 : vsub (.dec (.fin q)) (.int a) = .ok (.dec (.fin (decRound (q + -(a : Rat))))) := rfl
    simp only [h1, Val.toN, hdiv, hmsg, bind, Except.bind]
    simp only [reduceCtorEq, ite_false]
    exact hE I

/-- **The logistic and sigmoid kernels convert the argument.** `cosh(t)` and `exp(t)` take `t`
through `PyFloat_AsDouble`, so a Decimal or Fraction `t` gives the value of `float(t)` (a signalling
NaN Decimal raising `ValueError`); the kernels that use `t` in an operator with a float refuse a
Decimal instead (`KdeDecimalArg`). -/
def KdeConvertingKernels : Prop :=
  ∀ (L : Libm) (t : Val), t.isNum = true →
    (logisticKernelV L).pdf t = (do (logisticKernelV L).pdf (.flt (← toFloat t))) ∧
    (logisticKernelV L).cdf t = (do (logisticKernelV L).cdf (.flt (← toFloat t))) ∧
    (sigmoidKernelV L).pdf t = (do (sigmoidKernelV L).pdf (.flt (← toFloat t))) ∧
    (sigmoidKernelV L).cdf t = (do (sigmoidKernelV L).cdf (.flt (← toFloat t)))

theorem kdeConvertingKernels_proven : KdeConvertingKernels := by
  intro L t ht
  have key : asDouble t = toFloat t := by
    cases t <;> simp_all [Val.isNum, asDouble]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [logisticKernelV, sigmoidKernelV, key] <;>
    cases toFloat t <;> rfl

/-- **A Fraction argument stays exact until it meets a float.** With the triangular kernel, data `[1]`
and `h = Fraction(1)`, `f(Fraction(1, 2))` is the float `0.5` (`1.0 - abs(Fraction(-1, 2))` is float
arithmetic, `/ (1 * Fraction(1))` keeps it a float); a model evaluating the kernel exactly on a
Fraction would give `Fraction(1, 2)`. -/
def KdeFractionArg : Prop :=
  (kdeCall ⟨triangularKernelV, (Val.frac 1).toN, false, some (.flt Flt.one), 1, [(Val.int 1).toN], none⟩
    [(Val.int 1).toN] (Val.frac (mkRat 1 2)).toN).1 = .ok (.flt Flt.half)

theorem kdeFractionArg_proven : KdeFractionArg := by
  unfold KdeFractionArg
  decide +kernel

/-- The `kde` row: the whole body (`KdeExact`) and what passing `t` unconverted means for Decimal,
logistic/sigmoid and Fraction arguments. -/
def KdeRow : Prop := KdeExact ∧ KdeDecimalArg ∧ KdeConvertingKernels ∧ KdeFractionArg

theorem kdeRow_proven : KdeRow :=
  ⟨kdeExact_proven, kdeDecimalArg_proven, kdeConvertingKernels_proven, kdeFractionArg_proven⟩

/-! ## `kde_random` -/

/-- A pseudo-random generator: `getrandbits(k)` and `random()` as state transitions. -/
structure RandSrc (σ : Type) where
  getrandbits : σ → Nat → Nat × σ
  random : σ → Flt × σ

variable {σ : Type}

/-- `_randbelow_with_getrandbits(n)`, Lib/random.py:245-252: `r = getrandbits(k)` until `r < n`. The
fuel is never a Python outcome. -/
def randbelowLoop (R : RandSrc σ) (n k : Nat) : Nat → σ → Py (Nat × σ)
  | 0, _ => .error .modelFuel
  | f + 1, s =>
    let p := R.getrandbits s k
    if p.1 ≥ n then randbelowLoop R n k f p.2 else .ok p

/-- `Random.choice(seq)`, Lib/random.py:347-354. -/
def choiceR (R : RandSrc σ) (s : σ) (data : List PyN) : Py (PyN × σ) :=
  if data.length = 0 then .error (.indexError "Cannot choose from an empty sequence")
  else do
    let p ← randbelowLoop R data.length (bitLength data.length) 4096 s
    return (pick data p.1, p.2)

structure KdeRand (σ : Type) where
  invcdf : Flt → Py Flt
  h : Val
  state : σ
  doc : Option String

/-- `kde_random(data, h, kernel, seed=seed)`, `init` being the outcome of `_random.Random(seed)`. -/
def kdeRandomMake (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (init : Py σ) :
    Py (KdeRand σ) := do
  let k ← kdeChecks L data h kernel
  let invcdf := k.invcdf
  let s ← init
  let doc ← kdeDoc "Random KDE selection" h kernel
  return ⟨invcdf, h.v, s, doc⟩

/-- `rand()`: `choice(data) + h * invcdf(random())`, left operand first. -/
def kdeRandCall (R : RandSrc σ) (c : KdeRand σ) (data : List PyN) : Py Val × KdeRand σ :=
  match choiceR R c.state data with
  | .error e => (.error e, c)
  | .ok (x, s1) =>
    let u := R.random s1
    ((do
      let v ← c.invcdf u.1
      let hv ← vmul c.h (.flt v)
      vadd x.v hv), { c with state := u.2 })

def kdeRandCalls (R : RandSrc σ) : KdeRand σ → List (List PyN) → List (Py Val)
  | _, [] => []
  | c, d :: rest => (kdeRandCall R c d).1 :: kdeRandCalls R (kdeRandCall R c d).2 rest

/-- `kde_random` whole, for every generator: the same four checks, then `invcdf` from the registered
table, then `Random(seed)`, then `__doc__`; each call draws `getrandbits(len(data).bit_length())`
until below `len(data)` (an `IndexError` for an empty `data`, no draw), picks that item, draws
`random()`, and returns `item + h * invcdf(u)`. -/
def KdeRandomExact : Prop :=
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String),
    kdeChecks L data h kernel = do
      if data.length = 0 then throw (statErr "Empty data sequence")
      if !(isSubclass (pick data 0).cls clsInt || isSubclass (pick data 0).cls clsFloat) then
        throw (.typeError "Data sequence must contain ints or floats")
      if ← hLeZero h.v then throw (← hErr h)
      match kernelTable L kernel with
      | none => throw (kernelErr kernel)
      | some k => return k) ∧
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (init : Py σ),
    kdeRandomMake L data h kernel init = do
      let k ← kdeChecks L data h kernel
      let s ← init
      let doc ← kdeDoc "Random KDE selection" h kernel
      return ⟨k.invcdf, h.v, s, doc⟩) ∧
  (∀ (R : RandSrc σ) (c : KdeRand σ) (data : List PyN),
    kdeRandCall R c data =
      if data.length = 0 then (.error (.indexError "Cannot choose from an empty sequence"), c)
      else
        match randbelowLoop R data.length (bitLength data.length) 4096 c.state with
        | .error e => (.error e, c)
        | .ok (r, s1) =>
          ((do
            let v ← c.invcdf (R.random s1).1
            let hv ← vmul c.h (.flt v)
            vadd (pick data r).v hv), { c with state := (R.random s1).2 })) ∧
  (∀ (R : RandSrc σ) (n k f : Nat) (s : σ),
    randbelowLoop R n k (f + 1) s =
      if (R.getrandbits s k).1 ≥ n then randbelowLoop R n k f (R.getrandbits s k).2
      else .ok (R.getrandbits s k))

theorem kdeRandomExact_proven : KdeRandomExact (σ := σ) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro R c data
    unfold kdeRandCall choiceR
    by_cases h0 : data.length = 0
    · simp only [h0, ite_true]
    · simp only [h0, ite_false, bind, Except.bind]
      cases randbelowLoop R data.length (bitLength data.length) 4096 c.state with
      | error e => rfl
      | ok p => rfl
  · intro R n k f s
    rfl

/-! ## The row statements, closed over the element types -/

def MedianGroupedRow : Prop := ∀ α : Type, MedianGroupedExact (α := α) ∧ BisectSteps (α := α)
theorem medianGroupedRow_proven : MedianGroupedRow :=
  fun _ => ⟨medianGroupedExact_proven, bisectSteps_proven⟩

def CovarianceRow : Prop := ∀ α : Type, CovarianceExact (α := α) ∧ GenSubSteps (α := α)
theorem covarianceRow_proven : CovarianceRow := fun _ => ⟨covarianceExact_proven, genSubSteps_proven⟩

def RankRow : Prop := ∀ α β : Type, RankExact (α := α) (β := β)
theorem rankRow_proven : RankRow := fun _ _ => rankExact_proven

def KdeRandomRow : Prop := ∀ σ : Type, KdeRandomExact (σ := σ)
theorem kdeRandomRow_proven : KdeRandomRow := fun _ => kdeRandomExact_proven

end PyLean.CoreLibs.CalStat
