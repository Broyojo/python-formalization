import PyLean.MathInt.FltSum

/-!
# `math.sumprod`, Modules/mathmodule.c:2108-2347

CPython 3.15.2. `math_sumprod_impl` walks two iterators in step, keeping a C `long` running
total while both items are exact ints (`int_path`), then a triple-length `double` total while
the pairs are float/float, float/int or int/float (`flt_path`), and hands over to
`PyNumber_Multiply`/`PyNumber_Add` on objects for the rest. Each fast path is left for good
when it cannot take an item, and its running total is then added to `total`.

An iterable is `Py It`: the exception `PyObject_GetIter` raises, or the iterator's items and
how it ends. Floats use the exact `F64`; where a NaN comes out of C `+` or `*` the platform's
NaN rules apply (`x86Add`, `x86Mul`, see `FltFns`), since Python exposes NaN bits.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64

/-! ## Triple-length arithmetic, mathmodule.c:167-187 -/

structure TripleLength where
  hi : F64
  lo : F64
  tiny : F64

/-- `tl_zero`, mathmodule.c:169. -/
def tl_zero : TripleLength := ⟨c0, c0, c0⟩

/-- `tl_fma`, mathmodule.c:171-180 (Algorithm 5.10 with SumKVert for K=3). -/
def tl_fma (x y : F64) (total : TripleLength) : TripleLength :=
  let pr := dl_mul x y
  let sm := dl_sum total.hi pr.hi
  let r1 := dl_sum total.lo pr.lo
  let r2 := dl_sum r1.hi sm.lo
  ⟨sm.hi, r2.hi, F64.add (F64.add total.tiny r1.lo) r2.lo⟩

/-- `tl_to_d`, mathmodule.c:182-187. -/
def tl_to_d (total : TripleLength) : F64 :=
  let last := dl_sum total.lo total.hi
  F64.add (F64.add total.tiny last.lo) last.hi

/-! ## Object arithmetic -/

/-- `long_add_would_overflow`, mathmodule.c:2114-2118. -/
def long_add_would_overflow (a b : Int) : Bool :=
  if a > 0 then decide (b > LONG_MAX - a) else decide (b < LONG_MIN - a)

/-- The number an operand of `int` and `float` arithmetic stands for: `int` and `bool` an
integer, `float` and its subclasses a double. -/
def Ret.num : Ret → Option (Sum Int F64)
  | .int n => some (.inl n)
  | .intSub "bool" n => some (.inl n)
  | .float x => some (.inr x)
  | .floatSub _ x => some (.inr x)
  | _ => none

/-- `PyNumber_Add`/`PyNumber_Multiply` (symbol `op`) of the objects `sumprod` combines: two
integers give `long_add`/`long_mul`, otherwise `float_add`/`float_mul` with an integer converted
by `PyLong_AsDouble` (floatobject.c `CONVERT_TO_DOUBLE`, `OverflowError` past the float range);
anything else is the `TypeError` of `binary_op1`. Scope: types with their own `__add__`/`__mul__`
are not modelled. -/
def pyBinX (op : String) (fi : Int → Int → Int) (ff : F64 → F64 → F64) (a b : Ret) : Py Ret :=
  match a.num, b.num with
  | some (.inl m), some (.inl n) => .ok (.int (fi m n))
  | some (.inr x), some (.inr y) => .ok (.float (ff x y))
  | some (.inr x), some (.inl n) => do return .float (ff x (← PyLong_AsDouble n))
  | some (.inl m), some (.inr y) => do return .float (ff (← PyLong_AsDouble m) y)
  | _, _ => .error (.typeError s!"unsupported operand type(s) for {op}: '{a.fq}' and '{b.fq}'")

def pyMulX : Ret → Ret → Py Ret := pyBinX "*" (· * ·) x86Mul
def pyAddX : Ret → Ret → Py Ret := pyBinX "+" (· + ·) x86Add

/-! ## The loop, mathmodule.c:2137-2347 -/

/-- The locals of `math_sumprod_impl` that outlive an iteration. -/
structure SpState where
  total : Ret
  intOn : Bool
  intTotal : Int
  intUse : Bool
  fltOn : Bool
  fltTotal : TripleLength
  fltUse : Bool

/-- mathmodule.c:2144-2148 and `total = PyLong_FromLong(0)`, :2159. -/
def SpState.init : SpState := ⟨.int 0, true, 0, false, true, tl_zero, false⟩

/-- `finalize_int_path:`, mathmodule.c:2233-2250. -/
def finInt (st : SpState) : Py SpState := do
  if st.intUse then
    let t ← pyAddX st.total (.int st.intTotal)
    return { st with total := t, intOn := false, intTotal := 0, intUse := false }
  else return { st with intOn := false }

/-- `finalize_flt_path:`, mathmodule.c:2293-2310. -/
def finFlt (st : SpState) : Py SpState := do
  if st.fltUse then
    let t ← pyAddX st.total (.float (tl_to_d st.fltTotal))
    return { st with total := t, fltOn := false, fltTotal := tl_zero, fltUse := false }
  else return { st with fltOn := false }

/-- The int fast path for a pair, mathmodule.c:2207-2231: the new `int_total`, or `none` when
an item is not an exact int (`PyLong_CheckExact`, so not a `bool`), does not fit a `long`
(`PyLong_AsLongAndOverflow`), the product may overflow (`_check_long_mult_overflow`) or the
sum would (`long_add_would_overflow`). The product is the C `long` product. -/
def intStep (t : Int) (p q : Arg) : Option Int :=
  match p, q with
  | .int a, .int b =>
    if LONG_MIN ≤ a && a ≤ LONG_MAX && LONG_MIN ≤ b && b ≤ LONG_MAX then
      if _check_long_mult_overflow a b then none
      else
        let prod := wrapLong (a * b)
        if long_add_would_overflow t prod then none else some (t + prod)
    else none
  | _, _ => none

/-- The operands of the float fast path, mathmodule.c:2256-2282: two exact floats, or an exact
float and an exact int or `bool` converted by `PyLong_AsDouble` (an error is cleared and the
path finalized); `none` for any other pair. -/
def fltOperands (p q : Arg) : Option (F64 × F64) :=
  match p, q with
  | .float x, .float y => some (x, y)
  | .float x, q =>
    match q.intVal with
    | some n => match PyLong_AsDouble n with
      | .ok y => some (x, y)
      | .error _ => none
    | none => none
  | p, .float y =>
    match p.intVal with
    | some n => match PyLong_AsDouble n with
      | .ok x => some (x, y)
      | .error _ => none
    | none => none
  | _, _ => none

/-- The generic step, mathmodule.c:2318-2326: `total += p_i * q_i` on objects. -/
def spGeneric (st : SpState) (p q : Arg) : Py SpState := do
  let term ← pyMulX p.toRet q.toRet
  let t ← pyAddX st.total term
  return { st with total := t }

/-- The float block for an unfinished pair, mathmodule.c:2253-2311, then the generic step. -/
def spFlt (st : SpState) (p q : Arg) : Py SpState :=
  if st.fltOn then
    match fltOperands p q with
    | some (x, y) =>
      let n := tl_fma x y st.fltTotal
      if n.hi.isFinite then .ok { st with fltTotal := n, fltUse := true }
      else do spGeneric (← finFlt st) p q
    | none => do spGeneric (← finFlt st) p q
  else spGeneric st p q

/-- One unfinished iteration, mathmodule.c:2205-2326. -/
def spStep (st : SpState) (p q : Arg) : Py SpState :=
  if st.intOn then
    match intStep st.intTotal p q with
    | some t => .ok { st with intTotal := t, intUse := true }
    | none => do spFlt (← finInt st) p q
  else spFlt st p q

/-- The finished iteration: both finalize blocks (mathmodule.c:2205, :2233-2250, :2253,
:2293-2310), then `normal_exit`, :2315-2316, :2333-2336. -/
def spFinish (st : SpState) : Py Ret := do
  let st ← if st.intOn then finInt st else pure st
  let st ← if st.fltOn then finFlt st else pure st
  return st.total

/-- The `while (1)` loop of mathmodule.c:2167-2331 over the remaining items of `p` and `q`
(which end with `pe`/`qe`): `p_next` first, then `q_next` (:2179-2198), the length check
(:2199-2202). -/
def spLoop (pe qe : Option PyExc) : SpState → List Arg → List Arg → Py Ret
  | st, [], qs =>
    match pe with
    | some e => .error e
    | none =>
      match qs with
      | _ :: _ => .error (.valueError "Inputs are not the same length")
      | [] =>
        match qe with
        | some e => .error e
        | none => spFinish st
  | st, p :: ps, qs =>
    match qs with
    | [] =>
      match qe with
      | some e => .error e
      | none => .error (.valueError "Inputs are not the same length")
    | q :: qs => do spLoop pe qe (← spStep st p q) ps qs

/-- `math_sumprod_impl`, mathmodule.c:2137-2347: `PyObject_GetIter(p)`, then `q` (:2150-2158). -/
def math_sumprod (p q : Py It) : Py Ret := do
  let pit ← p
  let qit ← q
  spLoop pit.err qit.err SpState.init pit.items qit.items

/-! ## The generic loop -/

/-- `total = 0; for p_i, q_i in pairs: total = total + p_i * q_i`, with `math_sumprod_impl`'s
iteration order and length check. -/
def genLoop (pe qe : Option PyExc) : Ret → List Arg → List Arg → Py Ret
  | total, [], qs =>
    match pe with
    | some e => .error e
    | none =>
      match qs with
      | _ :: _ => .error (.valueError "Inputs are not the same length")
      | [] =>
        match qe with
        | some e => .error e
        | none => .ok total
  | total, p :: ps, qs =>
    match qs with
    | [] =>
      match qe with
      | some e => .error e
      | none => .error (.valueError "Inputs are not the same length")
    | q :: qs => do
      let term ← pyMulX p.toRet q.toRet
      genLoop pe qe (← pyAddX total term) ps qs

def sumprodGeneric (p q : Py It) : Py Ret := do
  let pit ← p
  let qit ← q
  genLoop pit.err qit.err (.int 0) pit.items qit.items

end PyLean.MathInt
