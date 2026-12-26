import PyLean.DiffCore
import PyLean.Decimal.Parse
import PyLean.Decimal.Arith
import PyLean.Decimal.Tuple
import PyLean.Decimal.Format
import PyLean.Decimal.RoundTrip
import PyLean.Decimal.MulProps
import PyLean.Decimal.Ops
import PyLean.Decimal.Quantize
import PyLean.Decimal.ContextDiff
import PyLean.Decimal.Convert
import PyLean.Decimal.PlumbDiff
import PyLean.Decimal.FormatOut
import PyLean.Decimal.IntHelpers
import PyLean.Decimal.FromExact
import PyLean.Decimal.CreateExact
import PyLean.Decimal.ExpLog
import PyLean.Decimal.Power
import PyLean.Decimal.CMethods
import PyLean.Decimal.CNew
import PyLean.Decimal.CRich
import PyLean.Decimal.CFmtHelpers
import PyLean.Decimal.CHeapDiff
import PyLean.Decimal.CLongConv
import PyLean.Decimal.CFmtText

/-! Differential-testing handler for `decimal` cases (`"mod": "decimal"`).

A function name ending in `_py` is checked against `_pydecimal`, one ending
in `_c` against `_decimal`; the context operations (`op`) use the
`_pydecimal` model for both (`"impl"` names the twin).

Encodings: a decimal is `["F", neg, "<coeff digits>", exp]`, `["I", neg]` or
`["N", neg, signaling, "<payload digits>"]` (digit strings, because Python's
`json` cannot print ints past 4300 digits); strings and format specs are
lists of code points; a context is
`{"prec", "rounding", "emin", "emax", "clamp", "traps": [names]}`; a tuple
item is `{"i": n}`, `{"b": bool}`, `{"s": str}` or `null` (other object). -/

namespace PyLean.Decimal

open Lean PyLean PyLean.Diff

def natOfStr (s : String) : Nat := s.toList.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

def natOfHex (s : String) : Nat := s.toList.foldl (fun a c =>
  a * 16 + (if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 48)) 0

/-- An int as `hex(i)` (Python's `json` cannot print ints past 4300 digits). -/
def hexInt (i : Int) : Json :=
  toJson (String.ofList ((if i < 0 then ['-'] else []) ++ ['0', 'x'] ++ Nat.toDigits 16 i.natAbs))

def encDec : Dec → Json
  | .fin n c e => Json.arr #[toJson "F", toJson n, toJson (String.ofList (Nat.toDigits 10 c)), toJson e]
  | .inf n => Json.arr #[toJson "I", toJson n]
  | .nan n s p => Json.arr #[toJson "N", toJson n, toJson s, toJson (String.ofList (Nat.toDigits 10 p))]

def decDec (j : Json) : Except String Dec := do
  let a ← j.getArr?
  let k ← (a.getD 0 Json.null).getStr?
  match k with
  | "F" => return .fin (← (a.getD 1 Json.null).getBool?) (natOfStr (← (a.getD 2 Json.null).getStr?)) (← (a.getD 3 Json.null).getInt?)
  | "Fh" =>
    let e := intOfHex (← (a.getD 3 Json.null).getStr?)
    return .fin (← (a.getD 1 Json.null).getBool?) (natOfStr (← (a.getD 2 Json.null).getStr?)) e
  | "I" => return .inf (← (a.getD 1 Json.null).getBool?)
  | "N" => return .nan (← (a.getD 1 Json.null).getBool?) (← (a.getD 2 Json.null).getBool?) (natOfStr (← (a.getD 3 Json.null).getStr?))
  | _ => throw s!"bad dec {k}"

def getDec (j : Json) (key : String) : Except String Dec := do decDec (← field j key)

def getCps (j : Json) (key : String) : Except String (List Nat) := do
  let a ← (← field j key).getArr?
  a.toList.mapM (·.getNat?)

def getChars (j : Json) (key : String) : Except String (List Char) := do
  return (← getCps j key).map Char.ofNat

def encStr (s : List Char) : Json := toJson (s.map Char.toNat)

def roundingOf : String → Except String Rounding
  | "ROUND_UP" => pure .up | "ROUND_DOWN" => pure .down
  | "ROUND_CEILING" => pure .ceiling | "ROUND_FLOOR" => pure .floor
  | "ROUND_HALF_UP" => pure .halfUp | "ROUND_HALF_DOWN" => pure .halfDown
  | "ROUND_HALF_EVEN" => pure .halfEven | "ROUND_05UP" => pure .r05up
  | s => throw s!"bad rounding {s}"

def signalOf : String → Except String Signal
  | "Clamped" => pure .clamped | "InvalidOperation" => pure .invalidOperation
  | "DivisionByZero" => pure .divisionByZero | "Inexact" => pure .inexact
  | "Rounded" => pure .rounded | "Subnormal" => pure .subnormal
  | "Overflow" => pure .overflow | "Underflow" => pure .underflow
  | "FloatOperation" => pure .floatOperation
  | s => throw s!"bad signal {s}"

def getCtx (j : Json) : Except String Ctx := do
  let c ← field j "ctx"
  let traps ← (← c.getObjVal? "traps").getArr?
  return {
    prec := ← (← c.getObjVal? "prec").getNat?
    rounding := ← roundingOf (← (← c.getObjVal? "rounding").getStr?)
    emin := ← (← c.getObjVal? "emin").getInt?
    emax := ← (← c.getObjVal? "emax").getInt?
    clamp := (← (← c.getObjVal? "clamp").getNat?) == 1
    capitals := (match c.getObjVal? "capitals" with
      | .ok v => (match v.getNat? with | .ok n => n == 1 | .error _ => true)
      | .error _ => true)
    traps := ← traps.toList.mapM (fun t => do signalOf (← t.getStr?)) }

def flagNames (fl : List Signal) : Json :=
  let names := fl.map Signal.name
  toJson (names.toArray.qsort (· < ·))

def encDM (r : Py (Dec × List Signal)) : Json :=
  encPy (fun (p : Dec × List Signal) => Json.arr #[encDec p.1, flagNames p.2]) r

def getPyVal (j : Json) : Except String PyVal :=
  match j with
  | .null => pure .other
  | _ => do
    match j.getObjVal? "i" with
    | .ok v => return .int (← v.getInt?)
    | .error _ =>
    match j.getObjVal? "b" with
    | .ok v => return .bool (← v.getBool?)
    | .error _ => return .str (← (← j.getObjVal? "s").getStr?)

def encPyVal : PyVal → Json
  | .int v => Json.mkObj [("i", toJson v)]
  | .bool b => Json.mkObj [("b", toJson b)]
  | .str s => Json.mkObj [("s", toJson s)]
  | .other => Json.null

def getTuple (j : Json) : Except String (PyVal × Option (List PyVal) × PyVal) := do
  let s ← getPyVal (← field j "sign")
  let ds ← match ← field j "digits" with
    | .null => pure none
    | d => do pure (some (← (← d.getArr?).toList.mapM getPyVal))
  let e ← getPyVal (← field j "exp")
  return (s, ds, e)

def encOutcome : FmtOutcome → Json
  | .accepted => toJson "ok"
  | .valueError => toJson "ValueError"
  | .unicodeEncodeError => toJson "UnicodeEncodeError"

def roundOf (m : String) : Except String Rounding :=
  match m with
  | "int" => pure .down | "floor" => pure .floor | "ceil" => pure .ceiling
  | "round" => pure .halfEven | _ => throw s!"bad int mode {m}"

def jDec {α : Type} (m : DM α) (enc : α → Json) : DM Json := enc <$> m
def jD (m : DM Dec) : DM Json := jDec m encDec
def jB (m : DM Bool) : DM Json := jDec m toJson
def pureJ (v : Json) : DM Json := pure v

/-- The methods checked generically: `Decimal` methods under a context. -/
def evalM (c : Ctx) (name : String) (a b t : Dec) (isC : Bool := false) : Option (DM Json) :=
  match name with
  | "neg" => some (jD (dunderNeg c a))
  | "pos" => some (jD (dunderPos c a))
  | "abs" => some (jD (dunderAbs c a))
  | "copy_abs" => some (pureJ (encDec (copyAbs a)))
  | "copy_negate" => some (pureJ (encDec (copyNegate a)))
  | "bool" => some (pureJ (toJson (decBool a)))
  | "adjusted" => some (pureJ (toJson a.adjusted))
  | "is_nan" => some (pureJ (toJson (isNanP a)))
  | "is_qnan" => some (pureJ (toJson (isQnan a)))
  | "is_snan" => some (pureJ (toJson (isSnan a)))
  | "is_infinite" => some (pureJ (toJson (isInfinite a)))
  | "is_finite" => some (pureJ (toJson (isFinite a)))
  | "is_signed" => some (pureJ (toJson (isSigned a)))
  | "is_zero" => some (pureJ (toJson (isZero a)))
  | "is_canonical" => some (pureJ (toJson (isCanonical a)))
  | "is_normal" => some (pureJ (toJson (isNormal c a)))
  | "is_subnormal" => some (pureJ (toJson (isSubnormal c a)))
  | "number_class" => some (pureJ (toJson (numberClass c a)))
  | "same_quantum" => some (pureJ (toJson (sameQuantum a b)))
  | "radix" => some (pureJ (encDec radixD))
  | "canonical" => some (pureJ (encDec (canonicalD a)))
  | "conjugate" => some (pureJ (encDec (conjugateD a)))
  | "real" => some (pureJ (encDec (realD a)))
  | "imag" => some (pureJ (encDec (imagD a)))
  | "eq" => some (jB (dunderEq c a b))
  | "lt" => some (jB (dunderLt c a b))
  | "le" => some (jB (dunderLe c a b))
  | "gt" => some (jB (dunderGt c a b))
  | "ge" => some (jB (dunderGe c a b))
  | "compare" => some (jD (compareD c a b))
  | "compare_signal" => some (jD (compareSignal c a b))
  | "compare_total_mag" => some (pureJ (toJson (compareTotalMag a b)))
  | "max" => some (jD (maxD c a b))
  | "min" => some (jD (minD c a b))
  | "max_mag" => some (jD (maxMag c a b))
  | "min_mag" => some (jD (minMag c a b))
  | "logb" => some (jD (logb c a))
  | "logical_and" => some (jD (logicalAnd c a b))
  | "logical_or" => some (jD (logicalOr c a b))
  | "logical_xor" => some (jD (logicalXor c a b))
  | "logical_invert" => some (jD (logicalInvert c a))
  | "rotate" => some (jD (rotate c a b))
  | "shift" => some (jD (shift c a b))
  | "scaleb" => some (jD (scaleb c a b))
  | "next_minus" => some (jD (nextMinus c a))
  | "next_plus" => some (jD (nextPlus c a))
  | "next_toward" => some (jD (nextToward c a b))
  | "fma" => some (jD (fma c a b t))
  | "truediv" => some (jD (truediv c a b))
  | "floordiv" => some (jD ((if isC then floordivC else floordivD) c a b))
  | "mod" => some (jD (modD c a b))
  | "divmod" => some (jDec ((if isC then divmodC else divmodD) c a b) (fun p => Json.arr #[encDec p.1, encDec p.2]))
  | "remainder_near" => some (jD (remainderNear c a b))
  | "to_eng_string" => some (if isC then pureJ (encStr (toEng a c.capitals)) else jDec (liftPy (pyEng a c.capitals)) encStr)
  | "repr" => some (if isC then pureJ (encStr (reprD a c.capitals)) else jDec (liftPy (pyRepr a c.capitals)) encStr)
  | _ => none

def argOf (j : Json) : Except String Arg := do
  let a ← j.getArr?
  match ← (a[0]!).getStr? with
  | "dec" => return .dec (← decDec a[1]!)
  | "int" => return .int ((← (a[1]!).getStr?).toInt?.getD 0)
  | "tuple" => return .tuple (← (← (a[1]!).getArr?).toList.mapM strKindOf)
  | _ => return .other (← strKindOf (a.getD 1 Json.null))

def jOptD (m : DM (Option Dec)) : DM Json :=
  jDec m (fun o => match o with
    | some d => encDec d
    | none => Json.null)

/-- `Context` methods, by name. `evalC c name a b t` runs `c.name(a, b, t)`. -/
def evalC (c : Ctx) (name : String) (a b t : Arg) (isC : Bool) : Option (DM Json) :=
  match name with
  | "add" => some (jD (contextAdd c a b))
  | "subtract" => some (jD (contextSubtract c a b))
  | "multiply" => some (jD (contextMultiply c a b))
  | "divide" => some (jD (contextDivide c a b))
  | "divide_int" => some (jD (if isC then ctxOp floordivC c a b else contextDivideInt c a b))
  | "divmod" => some (jDec (if isC then ctxOp divmodC c a b else contextDivmod c a b)
      (fun p => Json.arr #[encDec p.1, encDec p.2]))
  | "remainder" => some (jD (contextRemainder c a b))
  | "compare" => some (jD (contextCompare c a b))
  | "compare_signal" => some (jD (contextCompareSignal c a b))
  | "max" => some (jD (contextMax c a b))
  | "max_mag" => some (jD (contextMaxMag c a b))
  | "min" => some (jD (contextMin c a b))
  | "min_mag" => some (jD (contextMinMag c a b))
  | "logical_and" => some (jD (contextLogicalAnd c a b))
  | "logical_or" => some (jD (contextLogicalOr c a b))
  | "logical_xor" => some (jD (contextLogicalXor c a b))
  | "next_toward" => some (jD (contextNextToward c a b))
  | "quantize" => some (jD (contextQuantize c a b))
  | "remainder_near" => some (jD (contextRemainderNear c a b))
  | "rotate" => some (jD (contextRotate c a b))
  | "scaleb" => some (jD (contextScaleb c a b))
  | "shift" => some (jD (contextShift c a b))
  | "compare_total" => some (jD (contextCompareTotal c a b))
  | "compare_total_mag" => some (jD (contextCompareTotalMag c a b))
  | "copy_sign" => some (jD (contextCopySign c a b))
  | "same_quantum" => some (jB (contextSameQuantum c a b))
  | "fma" => some (jD (contextFma c a b t))
  | "abs" => some (jD (contextAbs c a))
  | "logb" => some (jD (contextLogb c a))
  | "logical_invert" => some (jD (contextLogicalInvert c a))
  | "minus" => some (jD (contextMinus c a))
  | "plus" => some (jD (contextPlus c a))
  | "next_minus" => some (jD (contextNextMinus c a))
  | "next_plus" => some (jD (contextNextPlus c a))
  | "normalize" => some (jD (contextNormalize c a))
  | "to_integral_exact" => some (jD (contextToIntegralExact c a))
  | "to_integral_value" => some (jD (contextToIntegralValue c a))
  | "number_class" => some (jDec (contextNumberClass c a) (fun (s : String) => toJson s))
  | "is_normal" => some (jB (contextIsNormal c a))
  | "is_subnormal" => some (jB (contextIsSubnormal c a))
  | "to_eng_string" => some (jDec (if isC then ctxUn (fun c a => (pure (toEng a c.capitals) : DM (List Char))) c a
      else contextToEngString c a) encStr)
  | "to_sci_string" => some (jDec (contextToSciString c a) encStr)
  | "copy_abs" => some (jD (contextCopyAbs c a))
  | "copy_negate" => some (jD (contextCopyNegate c a))
  | "copy_decimal" => some (jD (contextCopyDecimal c a))
  | "is_finite" => some (jB (contextIsFinite c a))
  | "is_infinite" => some (jB (contextIsInfinite c a))
  | "is_nan" => some (jB (contextIsNan c a))
  | "is_qnan" => some (jB (contextIsQnan c a))
  | "is_signed" => some (jB (contextIsSigned c a))
  | "is_snan" => some (jB (contextIsSnan c a))
  | "is_zero" => some (jB (contextIsZero c a))
  | "canonical" => some (jD (liftPy (if isC then ctxCanonicalC a else contextCanonical a)))
  | "is_canonical" => some (jB (liftPy (if isC then ctxIsCanonicalC a else contextIsCanonical a)))
  | "radix" => some (pureJ (encDec contextRadix))
  | _ => none

def evalR (c : Ctx) (name : String) (a : Dec) (b : Arg) (isC : Bool) : Option (DM Json) :=
  match name with
  | "__rsub__" => some (jOptD (rsub c a b))
  | "__rtruediv__" => some (jOptD (rtruediv c a b))
  | "__rmod__" => some (jOptD (rmod c a b))
  | "__rfloordiv__" => some (jOptD (if isC then ropArg floordivC c a b else rfloordiv c a b))
  | "__rdivmod__" => some (jDec (if isC then ropArg divmodC c a b else rdivmod c a b) (fun o => match o with
      | some p => Json.arr #[encDec p.1, encDec p.2]
      | none => Json.null))
  | _ => none

/-- A comparison operand: `["dec", d]`, `["rat", n, d]`, `["float", bits]`,
`["complex", rebits, imbits]` or `["other"]`. -/
def cmpArgOf (j : Json) : Except String CmpArg := do
  let a ← j.getArr?
  match ← (a[0]!).getStr? with
  | "dec" => return .dec (← decDec a[1]!)
  | "rat" => return .rat ((← (a[1]!).getStr?).toInt?.getD 0) (natOfStr (← (a[2]!).getStr?))
  | "float" => return .float (.ofBits (natOfStr (← (a[1]!).getStr?)))
  | "complex" => return .complex (.ofBits (natOfStr (← (a[1]!).getStr?))) (.ofBits (natOfStr (← (a[2]!).getStr?)))
  | _ => return .other

def encObjStr (o : PyObj) : Json :=
  match pyStrObj o with
  | .ok s => encStr s
  | .error _ => Json.null

/-- Raw attributes `[_sign, _int, _exp]`, the exponent as a decimal string or its code. -/
def encRaw (o : PyObj) : Json :=
  Json.arr #[toJson o.sign, toJson (String.ofList o.int), match o.exp with
    | .num e => toJson (toString e) | .inf => toJson "F" | .qnan => toJson "n" | .snan => toJson "N"]

/-- `"c315"` cases: the 3.15.2 `_decimal` wrapper models of CMethods.lean and CCtxObj.lean, run
directly over `CContext`s (`cur` the current context, `sel` the `context` argument). -/
def runC315 (j : Json) : Except String Json := do
  let (_, cur) ← templateOf (← field j "cur")
  let sel : CtxSel ← match ← field j "sel" with
    | .null => pure .none
    | .str _ => pure .other
    | s => do let (_, c) ← templateOf s; pure (.ctx c)
  let a ← argOf (← field j "a")
  let b ← argOf (← field j "b")
  let dA : Dec := match a with | .dec d => d | _ => .inf false
  let pv : PyVal → Json := encPyVal
  let ok (v : Json) : Json := Json.mkObj [("ok", v)]
  match ← getStr j "m" with
  | "as_tuple" =>
    let (sg, ds, e) := cAsTuple dA
    return ok (Json.arr #[pv sg, Json.arr (ds.map pv).toArray, pv e])
  | "adjusted" => return ok (toJson (cAdjusted dA))
  | "copy_abs" => return ok (encDec (cDecCopyAbs dA))
  | "copy_negate" => return ok (encDec (cDecCopyNegate dA))
  | "number_class" => return encPy toJson (cDecNumberClass cur dA sel)
  | "to_eng_string" => return encPy encStr (cDecToEngString cur dA sel)
  | "copy_sign" => return encPy encDec (cDecCopySign cur dA b sel)
  | "same_quantum" => return encPy toJson (cDecSameQuantum cur dA b sel)
  | "complex" =>
    return encPy (fun (p : PyLean.Binary64.F64 × PyLean.Binary64.F64) => Json.arr #[f64J p.1, f64J p.2])
      (cDecComplex (cur.capitals != 0) dA)
  | "dec_reduce" => return ok (encStr (cDecReduce 0 (cur.capitals != 0) dA).2)
  | "etiny" => return ok (toJson (cEtiny cur))
  | "etop" => return ok (toJson (cEtop cur))
  | "ctx_reduce" =>
    let h : CHeap := { ctxs := fun i => if i = 0 then some cur else none, cls := fun _ => 0,
                       mgrs := fun _ => none, next := 1, var := none, dc := 1, bc := 2, ec := 3 }
    let arg : CtxArg → Json := fun v => match v with
      | .int n => toJson n
      | .str s => toJson s
      | .list l => toJson (l.map (fun k => match k with | .sig s => s.name | _ => "?"))
      | _ => Json.null
    return encPy (fun (r : Nat × CtxInit) => Json.arr #[arg r.2.prec, arg r.2.rounding, arg r.2.emin,
      arg r.2.emax, arg r.2.capitals, arg r.2.clamp, arg r.2.flags, arg r.2.traps]) (cCtxReduce h 0)
  | "c_copy_abs" => return encPy encDec (cCtxCopyAbs a)
  | "c_copy_negate" => return encPy encDec (cCtxCopyNegate a)
  | "c_copy_decimal" => return encPy encDec (cCtxCopyDecimal a)
  | "c_copy_sign" => return encPy encDec (cCtxCopySign a b)
  | "c_number_class" => return encPy toJson (cCtxNumberClass cur a)
  | "c_to_sci_string" => return encPy encStr (cCtxToSciString cur a)
  | "c_to_eng_string" => return encPy encStr (cCtxToEngString cur a)
  | "c_same_quantum" => return encPy toJson (cCtxSameQuantum a b)
  | "c_is_canonical" => return encPy toJson (cCtxIsCanonical a)
  | "c_canonical" => return encPy encDec (cCtxCanonical a)
  | m => throw s!"unknown c315 method {m}"

/-- `_pydecimal`'s `_fix` (traps off) as the `mpd_qfinalize` parameter of CNew.lean: the signals it
flags become their condition bits. -/
def finFix : MpdOp1 := fun c d =>
  let pc : Ctx := { prec := c.prec.toNat, rounding := c.round, emin := c.emin, emax := c.emax,
                    capitals := c.capitals != 0, clamp := c.clamp != 0, traps := [] }
  match (fix pc d).run [] with
  | .ok (r, fl) => (r, fl.foldl (fun st s => orBits st s.flagBits) [])
  | .error _ => (d, [])

def titemOf (j : Json) : Except String TItem := do
  let a ← j.getArr?
  match ← (a[0]!).getStr? with
  | "s" => return .seq (← (← (a[1]!).getArr?).toList.mapM getPyVal)
  | _ => return .val (← getPyVal a[1]!)

def cvalOf (j : Json) : Except String CVal := do
  let a ← j.getArr?
  match ← (a[0]!).getStr? with
  | "absent" => return .absent
  | "dec" => return .dec (← decDec a[1]!) (← (a[2]!).getBool?)
  | "str" => return .str ((← (a[1]!).getArr?).toList.map (fun x => Char.ofNat (x.getNat?.toOption.getD 0)))
  | "int" => return .int (intOfHex (← (a[1]!).getStr?))
  | "seq" => return .seq (← (← (a[1]!).getArr?).toList.mapM titemOf)
  | "float" => return .float (.ofBits (natOfStr (← (a[1]!).getStr?)))
  | _ => return .other

/-- A result with its exception message, `null` for a formatted (`~`) one. -/
def encPyN {α : Type} (enc : α → Json) : Py α → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.className),
      ("msg", if e.message.startsWith "~" then Json.null else toJson e.message)]

def encNewDec : NewDec → Json
  | .same => Json.arr #[toJson "same"]
  | .new cls d => Json.arr #[toJson "new", toJson cls, encDec d]

def encClsOut : ClsOut NewDec → Json
  | .dec r => encNewDec r
  | .sub r => encNewDec r

def fmtWorldC (warnErr : Bool) : FmtWorld :=
  { warn := fun cat msg => if warnErr then .error (.named cat msg) else .ok ()
    locale := ⟨[46], [], []⟩
    dotsep := fun s => .ok s
    cached := true, imp := .ok (), charMax := 127, pyLocale := ⟨[], [], [46]⟩ }

/-- `"fmtc"` cases: `Decimal.__format__(spec[, override])` of CFmtText.lean with libmpdec's formatter, in the
C locale. An override is `null` (absent), `"other"`, or `{key: ["s", cps] | ["o"] | ["raise"]}`. -/
def runFmtC (j : Json) : Except String Json := do
  let (_, cur) ← templateOf (← field j "cur")
  let ov : FmtOverride ← match ← field j "ov" with
    | .null => pure .absent
    | .str _ => pure .notDict
    | o => do
      let kvs ← o.getObj?
      pure (.dict (fun k => match kvs.get? k with
        | some (.arr #[_, v]) => match (do (← v.getArr?).toList.mapM (·.getNat?) : Except String (List Nat)) with
          | .ok s => .ok (some (.str s))
          | .error _ => .ok none
        | some (.arr #[.str "o"]) => .ok (some .other)
        | some _ => .error (.named "RuntimeError" "boom")
        | none => .ok none))
  return encPy toJson (cDecFormat (fmtWorldC (← getBool j "werr")) mpdQformatSpec cur (← getDec j "a") (← getCps j "spec") ov)

/-- `"cnew"` cases: the constructors of CNew.lean over `CContext`s, `mpd_qfinalize` as `finFix`;
the result, then the flags of the context written. -/
def runCNew (j : Json) : Except String Json := do
  let (_, cur) ← templateOf (← field j "cur")
  let v ← cvalOf (← field j "v")
  let cls : ClsId := (← getNat j "cls")
  let flags (c : CContext) : Json := sortStrs ((signalsAsList c.status).map Signal.name)
  let out {α : Type} (enc : α → Json) (r : CR α) : Json :=
    Json.mkObj [("ok", Json.arr #[encPyN enc r.2, flags r.1])]
  -- `type(result)` for the subclass: `Decimal.__new__` of the subclass on an exact `Decimal`, a new
  -- subclass object with the same value (`PyDecType_FromDecimalExact`, no status).
  let call : NewDec → Py NewDec := fun r => match r, v with
    | .new _ d, _ => .ok (.new cls d)
    | .same, .dec d _ => .ok (.new cls d)
    | .same, _ => .ok .same
  match ← getStr j "m" with
  | "new" =>
    let sel : CtxSel ← match ← field j "sel" with
      | .null => pure .none
      | .str _ => pure .other
      | s => do let (_, c) ← templateOf s; pure (.ctx c)
    return out encNewDec (cDecNew cls cur v sel)
  | "create" => return out encDec (cCreateDecimal finFix cur v)
  | "cdf" => return out encDec (cCreateDecimalFromFloat finFix cur v)
  | "ff" => return out encClsOut (cDecFromFloat call cls cur v)
  | "fn" => return out encClsOut (cDecFromNumber call cls cur v)
  | "imag" => match v with
    | .dec d _ => return Json.mkObj [("ok", Json.arr #[encPyN encNewDec (.ok (cDecImag d)), flags cur])]
    | _ => throw "imag needs a dec"
  | "repr" => match v with
    | .dec d _ => return Json.mkObj [("ok", Json.arr #[encPyN encStr (.ok (cDecRepr (cur.capitals != 0) d)), flags cur])]
    | _ => throw "repr needs a dec"
  | "radix" => match v with
    | .dec _ _ => return Json.mkObj [("ok", Json.arr #[encPyN encDec (.ok cDecMpdRadix), flags cur])]
    | _ => throw "radix needs a dec"
  | "tmpl" =>
    let enc : String × String → Json := fun p => Json.arr #[encStr p.1.toList, encStr p.2.toList]
    return Json.mkObj [("ok", Json.arr #[encPyN enc (.ok (contextReprC basicContextC, contextReprC extendedContextC)),
      flags cur])]
  | m => throw s!"unknown cnew method {m}"

/-- `_pydecimal`'s `quantize` (traps off) as the `mpd_qquantize` parameter of CLongConv.lean, which
reports an invalid operation by `MPD_Invalid_operation` alone. -/
def quantPy : MpdOp2 := fun c a b =>
  let pc : Ctx := { prec := c.prec.toNat, rounding := c.round, emin := c.emin, emax := c.emax,
                    capitals := c.capitals != 0, clamp := c.clamp != 0, traps := [] }
  match (quantize pc a b).run [] with
  | .ok (r, fl) => (r, fl.foldl (fun st s =>
      orBits st (if s = .invalidOperation then [.invalidOperation] else s.flagBits)) [])
  | .error _ => (a, [])

/-- `"lconv"` cases: CLongConv.lean, the result and then the flags of the current context. -/
def runLconvC (j : Json) : Except String Json := do
  let (_, cur) ← templateOf (← field j "cur")
  let flags (c : CContext) : Json := sortStrs ((signalsAsList c.status).map Signal.name)
  let out {α : Type} (enc : α → Json) (r : CContext × Py α) : Json :=
    Json.mkObj [("ok", Json.arr #[encPyN enc r.2, flags r.1])]
  match ← getStr j "m" with
  | "trunc" => return out hexInt (cDecTrunc cur (← getDec j "a"))
  | "floor" => return out hexInt (cDecFloor cur (← getDec j "a"))
  | "ceil" => return out hexInt (cDecCeil cur (← getDec j "a"))
  | "ratio" => return out (fun (p : Int × Int) => Json.arr #[hexInt p.1, hexInt p.2]) (cDecRatio cur (← getDec j "a"))
  | "round" =>
    let nd ← match ← field j "nd" with
      | .null => pure none
      | v => some <$> ctxArgOf v
    return out (fun (r : Dec ⊕ Int) => match r with
      | .inl d => encDec d
      | .inr i => hexInt i) (cDecRound quantPy cur (← getDec j "a") nd)
  | "from" =>
    let (d, st) := decFromLong finMax cur (intOfHex (← getStr j "n"))
    return out encDec (addStatusR cur (andBits st mpdErrors) d)
  | "create" =>
    let (d, st) := decFromLong finFix cur (intOfHex (← getStr j "n"))
    return out encDec (addStatusR cur st d)
  | m => throw s!"unknown lconv method {m}"

/-! ## `"cr"` cases: CRich.lean and CFmtHelpers.lean -/

def boomExc : PyExc := .named "RuntimeError" "boom"

def crAttrOf (j : Json) : Except String (Py CVal) := do
  let b ← j.getArr?
  match ← (b[0]!).getStr? with
  | "int" => return .ok (.int (intOfHex (← (b[1]!).getStr?)))
  | "float" => return .ok (.float (.ofBits (natOfStr (← (b[1]!).getStr?))))
  | _ => return .error boomExc

/-- The view of an object that is not a Rational (`isinstance` answers False; the attributes are
never read). -/
def notRational : RatView := { isRational := .ok false, numerator := .error boomExc, denominator := .error boomExc }

def ccmpArgOf (j : Json) : Except String CCmpArg := do
  let a ← j.getArr?
  match ← (a[0]!).getStr? with
  | "dec" => return .dec (← decDec a[1]!)
  | "int" => return .int (intOfHex (← (a[1]!).getStr?))
  | "float" => return .float (.ofBits (natOfStr (← (a[1]!).getStr?)))
  | "complex" =>
    return .complex (.ofBits (natOfStr (← (a[1]!).getStr?))) (.ofBits (natOfStr (← (a[2]!).getStr?))) notRational
  | "frac" =>
    return .other { isRational := .ok true, numerator := .ok (.int (intOfHex (← (a[1]!).getStr?)))
                    denominator := .ok (.int (intOfHex (← (a[2]!).getStr?))) }
  | "rv" =>
    let isr : Py Bool := match ← (a[1]!).getStr? with
      | "t" => .ok true
      | "f" => .ok false
      | _ => .error boomExc
    return .other { isRational := isr, numerator := ← crAttrOf a[2]!, denominator := ← crAttrOf a[3]! }
  | _ => return .other notRational

def ctxOfC (c : CContext) : Ctx :=
  { prec := c.prec.toNat, rounding := c.round, emin := c.emin, emax := c.emax,
    capitals := c.capitals != 0, clamp := c.clamp != 0, traps := [] }

/-- The status word of a libmpdec operation that raised these conditions: `InvalidOperation` is the
single bit `MPD_Invalid_operation` (not the whole `MPD_IEEE_Invalid_operation` group, which holds
`MPD_Malloc_error`). -/
def flagBitsOf (fl : List Signal) : Status :=
  fl.foldl (fun st s => orBits st (if s = .invalidOperation then [.invalidOperation] else s.flagBits)) []

/-- `_pydecimal`'s `**` (`powD`, traps off) as the `mpd_qpow` parameter. -/
def pwPy : MpdOp2 := fun c a b =>
  match ((powD (ctxOfC c) a b).run []).run log10Init with
  | .ok (r, fl) _ => (r, flagBitsOf fl)
  | .error _ _ => (a, [])

/-- `_pydecimal`'s `_power_modulo` (traps off) as the `mpd_qpowmod` parameter. -/
def pmPy : MpdOp3 := fun c a b m =>
  match (powerModuloD (ctxOfC c) a b m).run [] with
  | .ok (r, fl) => (r, flagBitsOf fl)
  | .error _ => (a, [])

def dictValOf (j : Json) : Except String DictVal := do
  match j with
  | .str s => return .str (s.toList.map Char.toNat)
  | .arr #[.str "sur"] => return .str [0xD800]
  | _ => return .other

/-- The byte list of a C string as a code point list where every byte is ASCII or the output is
compared bytewise. -/
def runCR (j : Json) : Except String Json := do
  let (_, cur) ← templateOf (← field j "cur")
  let flags (c : CContext) : Json := sortStrs ((signalsAsList c.status).map Signal.name)
  let crOut {α : Type} (enc : α → Json) (r : CR α) : Json :=
    match r.2 with
    | .ok v => Json.mkObj [("ok", Json.arr #[enc v, flags r.1])]
    | .error e => encPy (fun (_ : Unit) => Json.null) (.error e)
  let sentinel : Int := 2 ^ 64 + 7
  let encH (r : Py Int) : Json := match r with
    | .ok h => if h = sentinel then toJson "id" else toJson h
    | .error e => Json.arr #[toJson e.className, toJson e.message]
  let caps := cur.capitals != 0
  let cLocale : Lconv := ⟨[], [], [46]⟩
  match ← getStr j "m" with
  | "rich" =>
    let a ← decDec (← field j "a")
    let b ← ccmpArgOf (← field j "b")
    let op : COp := match ← getStr j "op" with
      | "eq" => .eq | "ne" => .ne | "lt" => .lt | "le" => .le | "gt" => .gt | _ => .ge
    return crOut (fun (o : Option Bool) => match o with | some v => toJson v | none => Json.null)
      (cDecRichcompare cur a op b)
  | "hash" =>
    let a ← decDec (← field j "a")
    let (c1, r1) := cDecHash sentinel (-1) a
    let (_, r2) := cDecHash sentinel c1 a
    let fr : Json := match a with
      | .fin neg co e =>
        if e.natAbs < 10000 then toJson (PyLean.Fractions.hash (PyLean.Fractions.ofDecimal neg co e)) else Json.null
      | _ => Json.null
    return Json.mkObj [("ok", Json.arr #[encH r1, encH r2, fr])]
  | "hashf" =>
    let f : PyLean.Binary64.F64 := .ofBits (natOfStr (← getStr j "bits"))
    let hd : Json := match (cFromFloatExact dfltCtx (.float f)).2 with
      | .ok d => encH (cDecHashVal sentinel d)
      | .error _ => Json.null
    let hf : Json := match PyLean.Binary64.float_hash f with
      | some h => toJson h
      | none => toJson "id"
    return Json.mkObj [("ok", Json.arr #[hd, hf])]
  | "int" => return encPy hexInt (cNmDecAsLong cur (← decDec (← field j "a")))
  | "bool" => return Json.mkObj [("ok", toJson (cNmNonzero (← decDec (← field j "a"))))]
  | "pow" =>
    let a ← decDec (← field j "a")
    let b ← argOf (← field j "b")
    let md : Option Arg ← match ← field j "md" with
      | .null => pure none
      | .arr #[.str "float"] => pure (some (.other none))
      | x => do pure (some (← argOf x))
    return crOut (fun (o : Option Dec) => match o with | some d => encDec d | none => Json.null)
      (cNmPow pwPy pmPy cur (.dec a) b md)
  | "pyfmt" =>
    let a ← decDec (← field j "a")
    let spec ← getCps j "spec"
    if (mpdParseFmt .bundled251 (spec.takeWhile (· ≠ 0))).isSome then throw "pyfmt spec accepted by libmpdec"
    return encPy toJson (cPydecFormat true (.ok ()) 127 cLocale cur a spec).2
  | "nulfill" =>
    let a ← decDec (← field j "a")
    let spec ← getCps j "spec"
    let tail := spec.drop 1
    if (mpdParseFmt .bundled251 (cp '_' :: tail.takeWhile (· ≠ 0))).isNone then throw "nulfill spec refused"
    -- the override dict: dict_get_item_string for each key in the order of _decimal.c:3825-3827
    let ovj ← field j "ov"
    let lc : Py Lconv ← match ovj with
      | .null => pure (.ok cLocale)
      | o => do
        let kvs ← o.getObj?
        let lookup : String → Py (Option DictVal) := fun k => match kvs.get? k with
          | some v => match dictValOf v with
            | .ok dv => .ok (some dv)
            | .error _ => .ok none
          | none => .ok none
        pure (do
          let dot ← dictGetItemString lookup "decimal_point"
          let sep ← dictGetItemString lookup "thousands_sep"
          let grp ← dictGetItemString lookup "grouping"
          -- C locale defaults for absent keys; a grouping C string repeats its last group
          let g : List Int := match grp with
            | some l => if l = [] then [] else l.map (fun (x : Nat) => (x : Int)) ++ [0]
            | none => []
          let dotB := dot.getD [46]
          let sepB := sep.getD []
          -- the test override values are UTF-8 of code points below 0x10000: read them back
          let dec2 : List Nat → List Nat := fun bs =>
            let rec go : List Nat → List Nat
              | b1 :: b2 :: b3 :: r =>
                if b1 ≥ 0xE0 then ((b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) :: go r
                else if b1 ≥ 0xC0 then ((b1 - 0xC0) * 64 + (b2 - 0x80)) :: go (b3 :: r)
                else b1 :: go (b2 :: b3 :: r)
              | [b1, b2] => if b1 ≥ 0xC0 then [(b1 - 0xC0) * 64 + (b2 - 0x80)] else [b1, b2]
              | [b] => [b]
              | [] => []
            go bs
          if dotB.length = 0 ∨ dotB.length > 4 ∨ sepB.length > 4 then
            throw (.valueError "invalid override dict")
          return ⟨dec2 sepB, g, dec2 dotB⟩)
    let r : Py (List Nat) := do
      let lc ← lc
      -- libmpdec formats the spec with the 0xff placeholder fill; _pydecimal's formatter with fill
      -- U+0001 (which no number contains) stands in for it
      let out ← pyFormatOut 127 a (1 :: tail) caps cur.round lc
      let segs : List (Option Nat) := out.map (fun c => if c = 1 then none else some c)
      return (decReplaceFillchar (renderFill 0xff segs ++ [0])).dropLast
    return encPy toJson r
  | m => throw s!"unknown cr method {m}"

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "create" =>
    let c ← getCtx j
    let arg ← match ← getStr j "k" with
      | "str" => pure (NewArg.str (← getChars j "s"))
      | "int" => pure (NewArg.int ((← getStr j "n").toInt?.getD 0))
      | "float" => pure (NewArg.float (.ofBits (natOfStr (← getStr j "bits"))))
      | "tuple" => do
        let (sg, ds, e) ← getTuple j
        let n := (j.getObjValAs? Nat "len").toOption.getD 3
        let it : DigitsIt := match ds, (j.getObjValAs? Bool "raise").toOption.getD false with
          | some l, true => .iter l (some (.named "RuntimeError" "boom"))
          | ds, _ => .ofOption ds
        pure (NewArg.tuple n sg it e)
      | "dec" => pure (NewArg.dec (← getDec j "d"))
      | _ => pure (NewArg.other none)
    return encPy (fun (p : PyObj × List Signal) => Json.arr #[encRaw p.1, flagNames p.2])
      ((createDecimal c arg).run [])
  | "rich" =>
    let c ← getCtx j
    let a ← getDec j "a"
    let b ← cmpArgOf (← field j "b")
    let r := match ← getStr j "op" with
      | "eq" => richEq c a b | "lt" => richLt c a b | "le" => richLe c a b
      | "gt" => richGt c a b | _ => richGe c a b
    return encPy (fun (p : Option Bool × List Signal) =>
      Json.arr #[(match p.1 with | some v => toJson v | none => Json.null), flagNames p.2]) (r.run [])
  | "fromfloat" => return encPy encDec (fromFloat (.ofBits (natOfStr (← getStr j "bits"))))
  | "new_py" =>
    let c ← getCtx j
    let arg ← match ← getStr j "k" with
      | "str" => pure (NewArg.str (← getChars j "s"))
      | "int" => pure (NewArg.int ((← getStr j "n").toInt?.getD 0))
      | "float" => pure (NewArg.float (.ofBits (natOfStr (← getStr j "bits"))))
      | "badrepr" => pure (NewArg.other (some (.named "RuntimeError" "boom")))
      | "hugeset" => pure (NewArg.other (intStrErr (10 ^ 5000)))
      | _ => pure (NewArg.other none)
    return encPy (fun (p : PyObj × List Signal) => Json.arr #[encObjStr p.1, flagNames p.2]) ((pyNew c arg).run [])
  | "from2" =>
    let a ← field j "arg"
    let bigN : Int := match a.getObjValAs? Nat "p10" with
      | .ok k => (if (a.getObjValAs? Bool "neg").toOption.getD false then -1 else 1) *
          ((10 ^ k : Nat) - (if (a.getObjValAs? Bool "nines").toOption.getD false then 1 else 0) : Int)
      | .error _ => 0
    let arg ← match ← getStr a "k" with
      | "int" => pure (NewArg.int (match a.getObjValAs? String "n" with
          | .ok n => n.toInt?.getD 0
          | .error _ => bigN))
      | "float" => pure (NewArg.float (.ofBits (natOfStr (← getStr a "bits"))))
      | "str" => pure (NewArg.str (← getChars a "s"))
      | "dec" => pure (NewArg.dec (← getDec a "d"))
      | _ => pure (NewArg.other none)
    let encR := fun (p : Dec × List Signal) => Json.arr #[encDec p.1, flagNames p.2]
    let encO := fun (p : PyObj × List Signal) => Json.arr #[encObjStr p.1, flagNames p.2]
    let encS := fun (p : List Char × List Signal) => Json.arr #[toJson (String.ofList p.1), flagNames p.2]
    let gcaps := ((← field j "gcaps").getBool?).toOption.getD true
    let m ← getStr j "m"
    if m == "ff" then return encPy encDec (fromFloatArg arg)
    else if m == "fn" then return encPy encO ((fromNumber (← getCtx j) arg).run [])
    else if m == "cdf" then return encPy encR ((createDecimalFromFloat (← getCtx j) arg).run [])
    else return encPy encS ((ctxApply (← getCtx j) gcaps arg).run [])
  | "pow10" =>
    return encPy (fun (p : Bool × Bool) => Json.arr #[toJson p.1, toJson p.2])
      (isLessThanPow10aUseStr (natOfStr (← getStr j "q")) (natOfStr (← getStr j "a")))
  | "parse_py" => return encPy encDec (pyParse (← getChars j "s"))
  | "parse_c" => return encPy encDec (cParse (← getChars j "s"))
  | "str_py" => return encPy encStr (pyStr (← getDec j "a"))
  | "str_c" => return encPy encStr (.ok (toSci (← getDec j "a")) : Py (List Char))
  | "eng_py" => return encPy encStr (pyEng (← getDec j "a"))
  | "eng_c" => return encPy encStr (.ok (toEng (← getDec j "a")) : Py (List Char))
  | "strrt_c" => return encPy encDec (cParse (toSci (← getDec j "a")))
  | "strrt_py" => return encPy encDec (pyStr (← getDec j "a") >>= pyParse)
  | "tuple_py" =>
    let (s, ds, e) ← getTuple j
    return encPy encStr (pyFromTuple s ds e >>= (pyStrObj ·))
  | "tuple_c" =>
    let (s, ds, e) ← getTuple j
    return encPy encStr ((toSci ·) <$> cFromTuple s ds e)
  | "as_tuple" =>
    let (s, ds, e) := asTuple (← getDec j "a")
    return Json.mkObj [("ok", Json.arr #[encPyVal s, Json.arr (ds.map encPyVal).toArray, encPyVal e])]
  | "hash_py" => return encPy (fun o => match o with | some h => toJson h | none => Json.null) (pyHash (← getDec j "a"))
  | "hash_c" => return encPy (fun o => match o with | some h => toJson h | none => Json.null) (cHash (← getDec j "a"))
  | "int_py" =>
    let m ← getStr j "mode"
    let a ← getDec j "a"
    let r ← if m = "int" then pure (pyInt a) else do pure (pyToInt (← roundOf m) a)
    return encPy (fun i => hexInt i) r
  | "int_c" =>
    let m ← getStr j "mode"
    return encPy (fun i => hexInt i) (cToInt (← roundOf m) (← getDec j "a"))
  | "ratio_py" => return encPy (fun (p : Int × Int) => Json.arr #[hexInt p.1, hexInt p.2]) (pyRatio (← getDec j "a"))
  | "ratio_c" => return encPy (fun (p : Int × Int) => Json.arr #[hexInt p.1, hexInt p.2]) (cRatio (← getDec j "a"))
  | "fromint_py" => return encPy encDec (pyFromInt (Int.ofNat (natOfHex (← getStr j "n")) * (if ← getBool j "neg" then -1 else 1)))
  | "fromint_c" => return encPy encDec (cFromInt (Int.ofNat (natOfHex (← getStr j "n")) * (if ← getBool j "neg" then -1 else 1)))
  | "fmtarg_c" => return encPy toJson (.error (cFormatBadArg (← getStr j "arg")) : Py String)
  | "rsig" =>
    return encPy encDec (roundSig (← getDec j "a") (← getInt j "places") (← roundingOf (← getStr j "rounding")))
  | "fmtout" =>
    let lcj ← field j "lc"
    let lc : Lconv := ⟨← getCps lcj "thousands_sep", ← (do (← field lcj "grouping").getArr?) >>= (·.toList.mapM (·.getInt?)),
      ← getCps lcj "decimal_point"⟩
    let rnd ← roundingOf (← getStr j "rounding")
    return encPy toJson (pyFormatOut 127 (← getDec j "a") (← getCps j "spec") (← getBool j "caps") rnd lc)
  | "ih" =>
    let a := intOfHex (← getStr j "a")
    let b := intOfHex (← getStr j "b")
    let enc := fun (i : Int) => hexInt i
    match ← getStr j "op" with
    | "lshift" =>
      let encO : Option Int → Json := fun o => match o with
        | some i => hexInt i
        | none => Json.null
      return encPy encO (pyDecimalLshiftExact a b)
    | "sqrt" => return encPy enc (pySqrtNearest a b)
    | "rshift" => return encPy enc (pyRshiftNearest a b)
    | "div" => return encPy enc (pyDivNearest a b)
    | "log10lb" => return encPy enc (pyLog10Lb a)
    | o => throw s!"unknown ih op {o}"
  | "el" =>
    -- the exp/log helpers; a case carries the `_log10_digits` cache and gets it back
    let st := (← getStr j "st").toList
    let a := intOfHex (← getStr j "a")
    let b := intOfHex (← getStr j "b")
    let c := intOfHex (← getStr j "c")
    let d := intOfHex (← getStr j "d")
    let e := intOfHex (← getStr j "e")
    let enc := fun (i : Int) => hexInt i
    let enc2 := fun (q : Int × Int) => Json.arr #[hexInt q.1, hexInt q.2]
    let runMS := fun {α : Type} (f : α → Json) (m : MS α) =>
      match m.run st with
      | .ok v s' => Json.mkObj [("ok", Json.arr #[encPy f (.ok v), toJson (String.ofList s')])]
      | .error x s' => Json.mkObj [("ok", Json.arr #[encPy f (.error x : Py α), toJson (String.ofList s')])]
    match ← getStr j "op" with
    | "ilog" => return runMS enc (liftMS (pyIlog a b c))
    | "iexp" => return runMS enc (liftMS (pyIexp a b c))
    | "getdigits" => return runMS enc (getdigits a)
    | "dlog10" => return runMS enc (pyDlog10 a b c)
    | "dlog" => return runMS enc (pyDlog a b c)
    | "dexp" => return runMS enc2 (pyDexp a b c)
    | "dpower" => return runMS enc2 (pyDpower a b c d e)
    | o => throw s!"unknown el op {o}"
  | "pw" =>
    -- sqrt/exp/ln/log10/pow: Context methods, `__pow__`, `__rpow__`, the exponent bounds and
    -- `_power_exact`; every case starts from a new `_log10_digits` cache
    let c ← getCtx j
    let a ← argOf (← field j "a")
    let b ← argOf (← field j "b")
    let m ← match j.getObjVal? "m" with
      | .ok .null => pure none
      | .ok x => do pure (some (← argOf x))
      | .error _ => pure none
    let ad : Dec := match a with | .dec d => d | _ => .fin false 0 0
    let bd : Dec := match b with | .dec d => d | _ => .fin false 0 0
    let encO : Option Dec → Json := fun o => match o with
      | some d => encDec d
      | none => Json.null
    let r : DC Json ← match ← getStr j "op" with
      | "sqrt" => pure (liftDM (jD (contextSqrt c a)))
      | "exp" => pure (encDec <$> contextExp c a)
      | "ln" => pure (encDec <$> contextLn c a)
      | "log10" => pure (encDec <$> contextLog10 c a)
      | "power" => pure (encDec <$> contextPower c a b m)
      | "pow" => pure (encO <$> dunderPow c ad b m)
      | "rpow" => pure (encO <$> dunderRpow c ad b m)
      | "lnb" => pure (liftDM (liftPy (toJson <$> lnExpBound ad)))
      | "l10b" => pure (liftDM (liftPy (toJson <$> log10ExpBound ad)))
      | "pex" => pure (liftDM (liftPy (encO <$> powerExact ad bd (← getInt j "p"))))
      | o => throw s!"unknown pw op {o}"
    return match (r.run []).run log10Init with
      | .ok (v, fl) _ => Json.mkObj [("ok", Json.arr #[v, flagNames fl])]
      | .error e _ => encPy (fun (_ : Unit) => Json.null) (.error e)
  | "fmtnum" =>
    let lcj ← field j "lc"
    let lc : Lconv := ⟨← getCps lcj "thousands_sep", ← (do (← field lcj "grouping").getArr?) >>= (·.toList.mapM (·.getInt?)),
      ← getCps lcj "decimal_point"⟩
    let tnone ← getBool j "tnone"
    let neg ← getBool j "neg"
    let ip ← getCps j "ip"
    let fp ← getCps j "fp"
    let exp ← getInt j "exp"
    let specS ← getCps j "spec"
    let r : Py (List Nat) := do
      let spec ← parseSpec specS lc
      formatNumber 127 neg ip fp exp (if tnone then { spec with type := none } else spec)
    return encPy toJson r
  | "its" =>
    let g ← (do (← field j "grouping").getArr?) >>= (·.toList.mapM (·.getInt?))
    let sep ← getCps j "sep"
    let spec : FSpec := ⟨32, 62, 45, false, false, false, 0, sep, g, [46], none, [], none⟩
    return encPy toJson (insertThousandsSep 127 (← getCps j "digits") spec (← getInt j "mw"))
  | "fmt_py" => return Json.mkObj [("ok", encOutcome (pyFormat (← getCps j "spec")))]
  | "fmt_c" =>
    let lib : LibMpdec := if (← getStr j "libmpdec") == "2" then .bundled251 else .system401
    return Json.mkObj [("ok", encOutcome (cFormat lib (← getCps j "spec")))]
  | "op" =>
    let c ← getCtx j
    let a ← getDec j "a"
    let b ← getDec j "b"
    let op ← getStr j "op"
    let r2 ← match (j.getObjVal? "rounding2") with
      | .ok (.str s) => some <$> roundingOf s
      | _ => pure none
    let n ← getInt j "n"
    let m : DM Dec := match op with
      | "add" => add c a b
      | "sub" => sub c a b
      | "mul" => mul c a b
      | "quantize" => quantize c a b r2
      | "tiv" => toIntegralValue c a r2
      | "tie" => toIntegralExact c a r2
      | "roundn" => roundN c a n
      | "normalize" => normalize c a
      | "fix" => fix c a
      | _ => throw (.named "harness" op)
    return encDM (m.run [])
  | "quantspec" =>
    let m ← roundingOf (← getStr j "rounding")
    let neg ← getBool j "neg"
    let co := natOfStr (← getStr j "c")
    let e ← getInt j "e"
    let qe ← getInt j "qe"
    return Json.mkObj [("ok", toJson (String.ofList (Nat.toDigits 10 (quantSpec m neg co e qe))))]
  | "mulspec" =>
    let m ← roundingOf (← getStr j "rounding")
    let neg ← getBool j "neg"
    let co := natOfStr (← getStr j "c1") * natOfStr (← getStr j "c2")
    let r := roundPrec m neg co ((← getInt j "e1") + (← getInt j "e2")) (← getNat j "prec")
    return Json.mkObj [("ok", Json.arr #[toJson (String.ofList (Nat.toDigits 10 r.1)), toJson r.2])]
  | "m" =>
    let c ← getCtx j
    let a ← getDec j "a"
    let b ← getDec j "b"
    let t ← getDec j "t"
    let name ← getStr j "m"
    let isC := (j.getObjValAs? String "impl").toOption == some "c"
    let some r := evalM c name a b t isC | throw s!"unknown method {name}"
    return encPy (fun (p : Json × List Signal) => Json.arr #[p.1, flagNames p.2]) (r.run [])
  | "cm" =>
    let c ← getCtx j
    let a ← argOf (← field j "a")
    let b ← argOf (← field j "b")
    let t ← argOf (← field j "t")
    let name ← getStr j "m"
    let isC := (← getStr j "impl") == "c"
    let some r := evalC c name a b t isC | throw s!"unknown context method {name}"
    return encPy (fun (p : Json × List Signal) => Json.arr #[p.1, flagNames p.2]) (r.run [])
  | "rop" =>
    let c ← getCtx j
    let a ← getDec j "a"
    let b ← argOf (← field j "b")
    let name ← getStr j "m"
    let isC := (← getStr j "impl") == "c"
    let some r := evalR c name a b isC | throw s!"unknown reflected operator {name}"
    return encPy (fun (p : Json × List Signal) => Json.arr #[p.1, flagNames p.2]) (r.run [])
  | "ctxnew" =>
    let (py, cc) ← templateOf (← field j "tmpl")
    let init ← ctxInitOf (← field j "init")
    if (← getStr j "impl") == "py" then return encPy encPyContext (pyContextNew py init)
    else return encPy encCContext (cContextCall cc init)
  | "ctxset" =>
    let (py, cc) ← templateOf (← field j "tmpl")
    let name ← getStr j "name"
    let v ← ctxArgOf (← field j "val")
    if (← getStr j "impl") == "py" then return encPy encPyContext (pySetattr py name v)
    else return encPy encCContext (cSetattr cc name v)
  | "ctxdel" =>
    let name ← getStr j "name"
    if (← getStr j "impl") == "py" then return encPy (fun (_ : Unit) => Json.null) (pyDelattr name)
    else return encPy (fun (_ : Unit) => Json.null) (.error (.named "AttributeError" "context attributes cannot be deleted"))
  | "ctxrepr" =>
    let acts ← (← (← field j "acts").getArr?).toList.mapM (·.getStr?)
    if (← getStr j "impl") == "py" then return Json.mkObj [("ok", toJson (pyContextRepr (flagsAfterPy acts)))]
    else return Json.mkObj [("ok", toJson (contextReprC (noTrapsC (statusOfActs acts))))]
  | "sd" =>
    let acts ← (← (← field j "acts").getArr?).toList.mapM (·.getStr?)
    let bind_ ← (← field j "bound").getBool?
    let sd : SigObj := if bind_ then some (statusOfActs acts) else none
    let key ← sigKeyOf (← field j "key")
    let w : SdOperand ←
      match ← getStr j "w" with
      | "copy" | "copy_frozen" => pure (.dict (keyed (flagsAsDict (statusOfActs acts))))
      | "self" => pure (.sd sd)
      | "unbound" => pure (.sd none)
      | "other_ctx" =>
        let acts2 ← (← (← field j "acts2").getArr?).toList.mapM (·.getStr?)
        pure (.sd (some (statusOfActs acts2)))
      | "bad_dict" | "bad_frozen" => pure (.dict [(.other, { truth := true })])
      | _ => pure .other
    return runSd (← getStr j "op") sd key w
  | "ieee" =>
    let (py, cc) ← templateOf (← field j "tmpl")
    if (← getStr j "impl") == "py" then
      match ← ctxArgOf (← field j "bits") with
      | .int n => return encPy encPyContext (ieeeContext py n)
      | _ => throw "ieee py needs an int"
    else
      -- `werr`: the call runs under `simplefilter("error")`, so the DeprecationWarning raises.
      let warn : Py Unit :=
        if (j.getObjValAs? Bool "werr").toOption.getD false then .error (.named "DeprecationWarning" "~")
        else .ok ()
      return encPy encCContext (ieeeContextC warn cc (← indexArgOf (← field j "bits")))
  | "local" =>
    let (py, cc) ← templateOf (← field j "tmpl")
    let kw ← (← (← field j "kw").getArr?).toList.mapM (fun p => do
      let q ← p.getArr?
      return ((← (q[0]!).getStr?), (← ctxArgOf q[1]!)))
    if (← getStr j "impl") == "py" then
      return encPy (fun (r : PyContext × Bool) => Json.arr #[encPyContext r.1, toJson r.2]) (do
        let base ← pyContextNew py {}
        let t : ThreadCtx := { current := some base }
        let (m, t1) ← localContext py t none kw
        let (m', t2, nc) ← managerEnter py m t1
        let t3 ← managerExit py m'
        let _ := t2
        return (nc, t3 == t))
    else
      return encPy (fun (r : CContext × Bool) => Json.arr #[encCContext r.1, toJson r.2]) (do
        let base ← cContextCall cc {}
        let t : CThread := { current := some base }
        let init ← cInitOfKwargs kw
        let (localCopy, global, t1) ← ctxmanagerNew cc t .none init
        let (_, nc) := ctxmanagerSetLocal localCopy
        let t3 := ctxmanagerRestoreGlobal global
        let _ := t1
        return (nc, t3 == t))
  | "plumb" => runPlumb j
  | "c315" => runC315 j
  | "cnew" => runCNew j
  | "cr" => runCR j
  | "sdh" => runSdh j
  | "lconv" => runLconvC j
  | "fmtc" => runFmtC j
  | "misc" => runMisc (← getStr j "m") j ((getDec j "a").toOption.getD (.inf false))
  | "compare_total" => return Json.mkObj [("ok", toJson (compareTotal (← getDec j "a") (← getDec j "b")))]
  | "copy_sign" => return Json.mkObj [("ok", encDec (copySign (← getDec j "a") (← getDec j "b")))]
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j => some (run fn j)

end PyLean.Decimal
