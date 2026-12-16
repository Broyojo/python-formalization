import PyLean.UnicodeObj.FormatNumber

/-!
`get_locale_info`, Objects/unicode_formatter.c:1021-1081, with what `localeconv()` returns as an
input, and `format_long_internal`, `format_float_internal` and `format_complex_internal` with it.

`FormatNumber.lean` and `FormatSpec.lean` model those three functions in the C locale
(`localeInfoFull`, `localeInfo`): that is the process at start-up, which their entries pin. Here
the `LT_CURRENT_LOCALE` branch reads a `LocaleEnv`: the bytes of `decimal_point`, `thousands_sep`
and `grouping` (any bytes; what `setlocale(LC_NUMERIC, ...)` selected), and how
`_Py_GetLocaleconvNumeric` (Python/fileutils.c:2949-3024) decodes them. The functions below are the
same bodies with `get_locale_info` taking that input; `FormatLocaleDoc.lean` shows they are the
C-locale models when the type is not `n`.

Not modelled: `_PyMem_Strdup` and `PyUnicode_FromOrdinal` failing (out of memory).
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-- What `localeconv()` gives `get_locale_info` for `LT_CURRENT_LOCALE`, and the decoders
`_Py_GetLocaleconvNumeric` uses. -/
structure LocaleEnv where
  /-- `lc->decimal_point`, `lc->thousands_sep`, `lc->grouping`: the bytes of each C string up to its
  NUL (so no 0 byte in the first two; `grouping` may hold any byte, and the model reads it to the
  first 0 as the C code does). -/
  decimalPoint : List Nat
  thousandsSep : List Nat
  grouping : List Nat
  /-- `setlocale(LC_CTYPE, NULL)` is not NULL. -/
  ctypeKnown : Bool := true
  /-- `setlocale(LC_NUMERIC, NULL)` is not NULL and names another locale than `LC_CTYPE`'s. -/
  numericDiffers : Bool := false
  /-- `PyUnicode_DecodeLocale(s, NULL)` (strict, the current `LC_CTYPE`), which can raise. -/
  decCtype : List Nat → Py Str
  /-- The same after `setlocale(LC_CTYPE, <the LC_NUMERIC locale>)`. -/
  decNumeric : List Nat → Py Str

/-- The C locale: `.`, no separator, empty grouping, ASCII. -/
def cLocaleEnv : LocaleEnv :=
  { decimalPoint := [46], thousandsSep := [], grouping := [], decCtype := .ok, decNumeric := .ok }

/-- `_Py_GetLocaleconvNumeric`, Python/fileutils.c:2949-3024 (non-Windows): the decimal point and
the thousands separator, decoded in that order, with `LC_CTYPE` switched to the `LC_NUMERIC` locale
while decoding when either is longer than a byte or a byte above 127 and the two locales differ. -/
def getLocaleconvNumeric (env : LocaleEnv) : Py (Str × Str) := do
  -- :2956-2962
  let changeLocale := decide (env.decimalPoint.length > 1) || decide (env.decimalPoint.headD 0 > 127) ||
    decide (env.thousandsSep.length > 1) || decide (env.thousandsSep.headD 0 > 127)
  if changeLocale && !env.ctypeKnown then
    -- :2966-2972 (the `_PyMem_Strdup` of :2974-2978 is not modelled)
    .error (.named "RuntimeWarning" "failed to get LC_CTYPE locale")
  else
    -- :2980-2991: the LC_CTYPE switch, when LC_NUMERIC differs
    let dec := if changeLocale && env.numericDiffers then env.decNumeric else env.decCtype
    -- :3002-3010
    let dp ← dec env.decimalPoint
    let ts ← dec env.thousandsSep
    .ok (dp, ts)

/-- `get_locale_info`, unicode_formatter.c:1021-1081. `type` and `fracType` are `enum LocaleType`
values (`FormatSpec.thousands` and `fracThousands`, or `LT_CURRENT_LOCALE` for `n`); the last
`else` is `LT_NO_LOCALE`. The fourth component is `locale_info->grouping == no_grouping`, a pointer
comparison (:1073): only the `LT_NO_LOCALE` branch sets `no_grouping`, so a current locale whose
grouping string is `"\x7f"` is not the same pointer. -/
def getLocaleInfo (env : LocaleEnv) (type fracType : Nat) : Py LocaleFull := do
  let (dp, ts, gr, noGrouping) ← (
    if type == LT_CURRENT_LOCALE then do
      -- :1025-1043
      let (dp, ts) ← getLocaleconvNumeric env
      pure (dp, ts, env.grouping, false)
    else if type == LT_DEFAULT_LOCALE || type == LT_UNDERSCORE_LOCALE || type == LT_UNDER_FOUR_LOCALE then
      -- :1044-1058
      pure ([46], [if type == LT_DEFAULT_LOCALE then 44 else 95],
        if type != LT_UNDER_FOUR_LOCALE then [3] else [4], false)
    else
      -- LT_NO_LOCALE, :1059-1065
      pure ([46], [], [127], true) : Py (Str × Str × List Nat × Bool))
  if fracType != LT_NO_LOCALE then
    -- :1067-1076
    .ok { decimal := dp, sep := ts, fracSep := [if fracType == LT_DEFAULT_LOCALE then 44 else 95]
          grouping := if noGrouping then [3] else gr }
  else
    -- :1077-1079
    .ok { decimal := dp, sep := ts, fracSep := [], grouping := gr }

/-! ## `format_long_internal` -/

/-- The part of `format_long_internal` after the `_PyLong_FormatWriter` test,
unicode_formatter.c:1312-1368 (`_PyLong_Format` :1318, `get_locale_info` :1341-1345,
`calc_number_widths` :1347-1349, `fill_number` :1359-1362), for the digit types. -/
def formatLongSlowL (env : LocaleEnv) (v : Int) (f : FormatSpec) (base : Nat) (skip : Nat) : Py Str := do
  let nPrefix := if f.alternate then skip else 0
  let tmp ← longFormat v base
  let sc := if tmp.head? == some 45 then (45, tmp.tail) else (0, tmp)
  let pfx := sc.2.take nPrefix
  let digits := sc.2.drop skip
  let loc ← getLocaleInfo env (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) LT_NO_LOCALE
  let w ← calcNumberWidths nPrefix sc.1 digits 0 loc.sep loc.grouping f
  .ok (fillNumber w.1 w.2.1 pfx w.2.2.1 w.2.2.2.2 [] w.2.2.2.1 f.fillChar (f.type == 88))

/-- `format_long_internal`, unicode_formatter.c:1195-1368, under the locale `env`. `exact` is
`PyLong_CheckExact(value)`. -/
def formatLongInternalL (env : LocaleEnv) (v : Int) (f : FormatSpec) (exact : Bool) : Py Str := do
  if f.precision != -1 then
    .error (.valueError "Precision not allowed in integer format specifier")
  else if f.noNeg0 then
    .error (.valueError "Negative zero coercion (z) not allowed in integer format specifier")
  else if f.type == 99 then
    if f.sign != 0 then .error (.valueError "Sign not allowed with integer format specifier 'c'")
    else if f.alternate then
      .error (.valueError "Alternate form (#) not allowed with integer format specifier 'c'")
    else if v > 2 ^ 63 - 1 ∨ v < -(2 ^ 63) then
      .error (.overflowError "Python int too large to convert to C long")
    else if v < 0 ∨ v > 0x10ffff then
      .error (.overflowError "%c arg not in range(0x110000)")
    else
      let loc ← getLocaleInfo env (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) LT_NO_LOCALE
      let w ← calcNumberWidths 0 0 [] 1 loc.sep loc.grouping f
      .ok (fillNumber w.1 w.2.1 [] w.2.2.1 w.2.2.2.2 [v.toNat] w.2.2.2.1 f.fillChar false)
  else
    let (base, skip) : Nat × Nat :=
      if f.type == 98 then (2, 2) else if f.type == 111 then (8, 2)
      else if f.type == 120 || f.type == 88 then (16, 2) else (10, 0)
    if f.sign != 43 && f.sign != 32 && f.width == -1 && f.type != 88 && f.type != 110 &&
        f.thousands == 0 && exact then
      longFormatWriter v base f.alternate
    else formatLongSlowL env v f base skip

/-! ## `format_float_internal` -/

/-- Where `fill_number` reads the fraction and the remainder, unicode_formatter.c:976-1002: from
the buffer right after the integer digits, stepping over the buffer's `.` only when the locale's
decimal point is not empty (`d_pos += 1` under `if (spec->n_decimal)`, :976-982). With an empty
decimal point the copy starts at the `.` itself: the `.` stays and the last character is lost.
The widths only use the lengths, which do not change. -/
def fracSource (hasDecimal : Bool) (dec frac rem : Str) : Str × Str :=
  if hasDecimal && dec.isEmpty then
    ((46 :: (frac ++ rem)).take frac.length, ((46 :: (frac ++ rem)).drop frac.length).take rem.length)
  else (frac, rem)

/-- `calc_number_widths` with the text `fill_number` will copy (`fracSource`). -/
def calcFrom (sc : Nat) (digits : Str) (hd : Bool) (frac rem : Str) (loc : LocaleFull) (f : FormatSpec) :
    Py NumFields :=
  calcNumberWidthsFull sc digits hd (fracSource hd loc.decimal frac rem).1
    (fracSource hd loc.decimal frac rem).2 loc f

/-- `calc_number_widths` and `fill_number` on a `PyOS_double_to_string` buffer, after its sign is
taken off and `parse_number` has cut it (unicode_formatter.c:1480-1491, 1500-1516). -/
def numberWith (loc : LocaleFull) (buf : Str) (f : FormatSpec) : Py Str :=
  calcFrom (splitSign buf).1 (splitNumber (splitSign buf).2).1
      (splitNumber (splitSign buf).2).2.1 (splitNumber (splitSign buf).2).2.2.1
      (splitNumber (splitSign buf).2).2.2.2 loc f >>= fun n => .ok (fillNumberFull n f.fillChar)

/-- `format_float_internal`, unicode_formatter.c:1376-1522, under the locale `env`. -/
def formatFloatInternalL (env : LocaleEnv) (val0 : F64) (f : FormatSpec) : Py Str := do
  if f.precision > 2 ^ 31 - 1 then .error (.valueError "precision too big")
  else
    let buf ← floatBuf val0 f
    if floatFastPath f then .ok buf
    else
      let ss := splitSign buf
      let sn := splitNumber ss.2
      let loc ← getLocaleInfo env (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands) f.fracThousands
      let n ← calcFrom ss.1 sn.1 sn.2.1 sn.2.2.1 sn.2.2.2 loc f
      .ok (fillNumberFull n f.fillChar)

/-! ## `format_complex_internal` -/

/-- The type and precision `format_complex_internal` hands to `PyOS_double_to_string`,
unicode_formatter.c:1609-1628: no type is `r` with default precision 0; `n` is `g`; with a
precision, `r` becomes `g`. -/
def complexTypePrec (f : FormatSpec) : Nat × Int :=
  let omitted := f.type == 0
  let type0 : Nat := if omitted then 114 else f.type
  let defaultPrecision : Int := if omitted then 0 else 6
  -- :1620-1623
  let type1 := if type0 == 110 then 103 else type0
  -- :1625-1628
  let precision : Int := if f.precision < 0 then defaultPrecision else f.precision
  let type2 := if f.precision < 0 then type1 else if type1 == 114 then 103 else type1
  (type2, precision)

/-- The part of `format_complex_internal` after `get_locale_info`, unicode_formatter.c:1684-1763,
with the parts' sign split and `parse_number` cuts of :1659-1675 (pure, so where they happen does
not matter). -/
def complexLayoutL (loc : LocaleFull) (reBuf imBuf : Str) (f : FormatSpec) (skipRe addParens : Bool) :
    Py Str := do
  -- :1659-1668
  let reS := splitSign reBuf
  let imS := splitSign imBuf
  -- :1672-1675
  let reN := splitNumber reS.2
  let imN := splitNumber imS.2
  -- :1686-1688
  let tmp : FormatSpec := { f with fillChar := 0, align := 60, width := -1 }
  -- :1691-1697
  let reW ← calcFrom reS.1 reN.1 reN.2.1 reN.2.2.1 reN.2.2.2 loc tmp
  -- :1702-1709
  let tmpIm : FormatSpec := if skipRe then tmp else { tmp with sign := 43 }
  let imW ← calcFrom imS.1 imN.1 imN.2.1 imN.2.2.1 imN.2.2.2 loc tmpIm
  -- :1712-1713, then the writes of :1734-1761 (fill_number with fill char 0)
  let reText := if skipRe then [] else fillNumberFull reW 0
  let content := (if addParens then [40] else []) ++ reText ++ fillNumberFull imW 0 ++ [106] ++
    (if addParens then [41] else [])
  -- :1716-1732 and :1763: calc_padding and fill_padding around the whole
  let pad := calcPadding content.length f.width f.align
  .ok (fillPadding content f.fillChar pad.1 pad.2.1)

/-- `format_complex_internal`, unicode_formatter.c:1529-1772, under the locale `env`. -/
def formatComplexInternalL (env : LocaleEnv) (re im : F64) (f : FormatSpec) : Py Str := do
  -- :1576-1580
  if f.precision > 2 ^ 31 - 1 then .error (.valueError "precision too big")
  -- :1582-1588
  else if f.fillChar == 48 then
    .error (.valueError "Zero padding is not allowed in complex format specifier")
  -- :1590-1596
  else if f.align == 61 then
    .error (.valueError "'=' alignment flag is not allowed in complex format specifier")
  else
    -- PyComplex_RealAsDouble and PyComplex_ImagAsDouble (:1598-1603) of a complex cannot fail.
    -- :1605-1608
    let flags : DtsFlags := { alt := f.alternate, no_neg_0 := f.noNeg0 }
    -- :1610-1618: `re == 0.0 && copysign(1.0, re) == 1.0`
    let posZero := F64.eq re d0 && !re.sign
    let skipRe := f.type == 0 && posZero
    let addParens := f.type == 0 && !posZero
    let tp := complexTypePrec f
    -- :1633-1640
    let reBuf ← doubleToString re tp.1 tp.2 flags
    let imBuf ← doubleToString im tp.1 tp.2 flags
    -- :1678-1682
    let loc ← getLocaleInfo env (if f.type == 110 then LT_CURRENT_LOCALE else f.thousands)
      f.fracThousands
    complexLayoutL loc reBuf imBuf f skipRe addParens

/-! ## The dispatchers under a locale -/

/-- `_PyLong_FormatAdvancedWriter`, unicode_formatter.c:1828-1887, under the locale `env`. -/
def formatLongAdvancedObjL (env : LocaleEnv) (tpName : String) (exact : Bool) (strObj : Py Str)
    (toFloat : Py F64) (v : Int) (spec : Str) : Py Str := do
  if spec.isEmpty then
    if exact then longFormat v 10 false else formatObj strObj
  else
    let f ← parseFormatSpec tpName spec 100 62
    let t := f.type
    if t == 98 || t == 99 || t == 100 || t == 111 || t == 120 || t == 88 || t == 110 then
      formatLongInternalL env v f exact
    else if t == 101 || t == 69 || t == 102 || t == 70 || t == 103 || t == 71 || t == 37 then do
      let x ← toFloat
      formatFloatInternalL env x f
    else .error (unknownPresentationType t tpName)

/-- `_PyFloat_FormatAdvancedWriter`, unicode_formatter.c:1890-1926, under the locale `env`. -/
def formatFloatAdvancedObjL (env : LocaleEnv) (tpName : String) (strObj : Py Str) (val : F64)
    (spec : Str) : Py Str := do
  match ← formatFloatDispatch spec tpName with
  | none => formatObj strObj
  | some f => formatFloatInternalL env val f

/-- `_PyComplex_FormatAdvancedWriter`, unicode_formatter.c:1929-1964, under the locale `env`. -/
def formatComplexAdvancedObjL (env : LocaleEnv) (tpName : String) (strObj : Py Str) (re im : F64)
    (spec : Str) : Py Str := do
  match ← formatComplexDispatch spec tpName with
  | none => formatObj strObj
  | some f => formatComplexInternalL env re im f

end PyLean.UnicodeObj
