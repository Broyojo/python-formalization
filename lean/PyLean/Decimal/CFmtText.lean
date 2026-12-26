import PyLean.Decimal.CFmtSpec
import PyLean.Decimal.CNewProps
import PyLean.Decimal.FormatOutProps
import PyLean.UnicodeObj.CodecProps

/-!
The text of the C `Decimal.__format__`: `mpd_qformat_spec` (libmpdec/io.c:1255-1406, with `_mpd_to_string`,
:469-653, `_mpd_round`, :1229-1248, `_mpd_apply_lconv`, :1100-1155, `_mpd_add_sep_dot`, :994-1079, and
`_mpd_add_pad`, :1158-1223), mirrored, and `_decimal_Decimal___format___impl` (_decimal.c:3761-3889) around
it. Text is a list of bytes until the last step decodes it.

Not modelled: memory (`MPD_Malloc_error`; a value such as `Decimal('1e999999999')` in fixed notation).
-/

namespace PyLean.Decimal

open PyLean

/-! ## libmpdec's formatter -/

/-- `MPD_FMT_TOSCI`, `MPD_FMT_EXP`, `MPD_FMT_FIXED`. -/
inductive FmtMode where
  | sci | exp | fixed
  deriving DecidableEq

/-- A minus sign, or what `MPD_FMT_SIGN_SPACE`, `MPD_FMT_SIGN_PLUS` ask for. -/
def mpdSignBytes (neg : Bool) (sign : Nat) : List Nat :=
  if neg then [cp '-'] else if sign = cp ' ' then [cp ' '] else if sign = cp '+' then [cp '+'] else []

/-- `_mpd_to_string`, io.c:469-653. -/
def mpdToString (mode : FmtMode) (upper percent : Bool) (sign : Nat) (d : Dec) (dplace0 : Int) : List Nat :=
  let body : List Nat := match d with
    | .nan neg sig p => mpdSignBytes neg sign ++ (if sig then "sNaN" else "NaN").toList.map cp ++
        (if p = 0 then [] else intDigits p)
    | .inf neg => mpdSignBytes neg sign ++ "Infinity".toList.map cp
    | .fin neg co e =>
      let ds := intDigits co
      let ldigits : Int := ds.length + e
      let dplace : Int := match mode with
        | .exp => dplace0
        | .fixed => ldigits
        | .sci => if e ≤ 0 ∧ ldigits > -6 then ldigits else dplace0
      let num :=
        if dplace ≤ 0 then [cp '0', cp '.'] ++ List.replicate (-dplace).toNat (cp '0') ++ ds
        else if dplace ≥ ds.length then ds ++ List.replicate (dplace - ds.length).toNat (cp '0')
        else ds.take dplace.toNat ++ cp '.' :: ds.drop dplace.toNat
      let ex :=
        if ldigits ≠ dplace ∨ mode = .exp then
          (if upper then cp 'E' else cp 'e') :: (fmtSigned (ldigits - dplace)).map Char.toNat
        else []
      mpdSignBytes neg sign ++ num ++ ex
  body ++ (if percent then [cp '%'] else [])

/-- `_mpd_qrescale` of a finite value, mpdecimal.c, with the range test of its two callers (`lo` is
`MPD_MIN_ETINY` for `mpd_qrescale`, `MPD_MIN_ETINY-MPD_MAX_PREC` for `mpd_qrescale_fmt`); `none` is
`Invalid_operation`, the only condition the formatter looks at. -/
def mpdRescale (lo : Int) (m : Rounding) (neg : Bool) (co : Nat) (e exp : Int) : Option (Nat × Int) :=
  if exp > mpdMaxEmax + 1 ∨ exp < lo then none
  else if co = 0 then some (0, exp)
  else if e ≥ exp then
    if (numDigits co : Int) + (e - exp) > mpdMaxPrec + 1 then none
    else some (co * 10 ^ (e - exp).toNat, exp)
  else
    let k := 10 ^ (exp - e).toNat
    some (roundSpec m neg (co / k) (co % k) k, exp)

/-- `_mpd_round`, io.c:1229-1248, of a nonzero finite value to `prec > 0` digits: a second rescale when
rounding up gave a digit more. -/
def mpdRoundDigits (m : Rounding) (neg : Bool) (co : Nat) (e : Int) (prec : Nat) : Option (Nat × Int) :=
  let exp := e + numDigits co - prec
  match mpdRescale (mpdMinEtiny - mpdMaxPrec) m neg co e exp with
  | none => none
  | some (r, e') =>
    if numDigits r > prec then mpdRescale (mpdMinEtiny - mpdMaxPrec) m neg r e' (exp + 1) else some (r, e')

/-- The loop of `_mpd_add_sep_dot`, io.c:1021-1070, writing from the right: `g` is the rest of the
grouping string, `src` the integer digits, `nSrc` how many are left (or how many padding zeros, once
`pad`), `out` and `nchars` what is written. A group length 0 or `CHAR_MAX` (127) takes all that is left. The
fuel is never used up: see `mpdAddSepDot`. -/
def addSepLoop (sep : List Nat) (z : Bool) (minWidth nSign : Int) (src : List Nat) :
    Nat → List Nat → Int → Int → Bool → List Nat → Int → List Nat × Int
  | 0, _, _, _, _, out, nchars => (out, nchars)
  | fuel + 1, g, consume, nSrc, pad, out, nchars =>
    let g0 := g.headD 0
    let consume := if g0 = 0 ∨ g0 = 127 ∨ consume > nSrc then nSrc else consume
    let nSrc := nSrc - consume
    let out := (if pad then List.replicate consume.toNat (cp '0') else (src.drop nSrc.toNat).take consume.toNat) ++ out
    let nchars := nchars + consume
    if nSrc = 0 then
      if z ∧ nchars + nSign < minWidth then
        addSepLoop sep z minWidth nSign src fuel g (g0 - consume) (minWidth - (nchars + nSign)) true out nchars
      else (out, nchars)
    else
      let (nSrc, out, nchars) : Int × List Nat × Int :=
        if sep ≠ [] then (if pad ∧ nSrc > 1 then nSrc - 1 else nSrc, sep ++ out, nchars + 1) else (nSrc, out, nchars)
      let g := if g0 ≠ 0 ∧ g.tail.headD 0 ≠ 0 then g.tail else g
      addSepLoop sep z minWidth nSign src fuel g (g.headD 0) nSrc pad out nchars

/-- `_mpd_add_sep_dot`, io.c:994-1079. Each turn of the loop writes a character, except at most one per
group length and the one that switches to padding. -/
def mpdAddSepDot (sp : MpdSpec) (sign intpart : List Nat) (dot : Option (List Nat)) (rest : List Nat) :
    List Nat × Int :=
  let nSign : Int := sign.length
  let tail := (dot.getD []) ++ rest
  let nTail : Int := rest.length + (match dot with | some (_ :: _) => 1 | _ => 0)
  let (body, nchars) := addSepLoop sp.sep (sp.align = cp 'z') sp.minWidth nSign intpart
    (2 * (intpart.length + sp.minWidth + sp.grouping.length) + 4) sp.grouping (sp.grouping.headD 0) intpart.length
    false [] nTail
  (sign ++ body ++ tail, nSign + nchars)

/-- `_mpd_apply_lconv`, io.c:1100-1155: the numeric string cut into sign, digits, point and rest; its text
and its length in characters. -/
def mpdApplyLconv (sp : MpdSpec) (s : List Nat) : List Nat × Int :=
  let (sign, r) := match s with
    | c :: r => if isSignCp c then ([c], r) else ([], s)
    | [] => ([], [])
  let intpart := r.takeWhile isAsciiDigitCp
  let r := r.dropWhile isAsciiDigitCp
  let (dot, rest) := match r with
    | c :: r' => if c = cp '.' then (some sp.dot, r') else (none, r)
    | [] => (none, [])
  if dot.isNone ∧ (sp.sep = [] ∨ sp.grouping = []) then (s, s.length)
  else mpdAddSepDot sp sign intpart dot rest

/-- `_mpd_add_pad`, io.c:1158-1223, of a text of `nchars` characters. -/
def mpdAddPad (sp : MpdSpec) (s : List Nat) (nchars : Int) : List Nat :=
  if nchars < sp.minWidth then
    let add := (sp.minWidth - nchars).toNat
    let align := if sp.align = cp 'z' then cp '=' else sp.align
    let (lpad, rpad) : Nat × Nat :=
      if align = cp '<' then (0, add)
      else if align = cp '>' ∨ align = cp '=' then (add, 0)
      else (add / 2, add - add / 2)
    let fill (n : Nat) : List Nat := (List.replicate n sp.fill).flatten
    match s with
    | c :: r =>
      if align = cp '=' ∧ isSignCp c then c :: (fill lpad ++ r ++ fill rpad)
      else fill lpad ++ s ++ fill rpad
    | [] => fill lpad ++ s ++ fill rpad
  else s

/-- `isupper`, `tolower` of the type characters. -/
def fmtIsUpper (t : Nat) : Bool := 65 ≤ t && t ≤ 90
def fmtLower (t : Nat) : Nat := if fmtIsUpper t then t + 32 else t

/-- The value to print and the place of the point, io.c:1301-1361. -/
def mpdFmtValue (m : Rounding) (type : Nat) (prec : Option Nat) (neg : Bool) (co : Nat) (e : Int) :
    Option (Nat × Int × Int) :=
  let r : Option (Nat × Int × Int) :=
    match prec with
    | none => some (co, e, 1)
    | some p =>
      if (p : Int) > mpdMaxPrec then none
      else if type = cp 'g' then
        let q := if p = 0 then 1 else p
        if numDigits co > q then (mpdRoundDigits m neg co e q).map (fun x => (x.1, x.2, 1)) else some (co, e, 1)
      else if type = cp 'e' then
        if co = 0 then some (co, e, 1 - (p : Int))
        else (mpdRoundDigits m neg co e (p + 1)).map (fun x => (x.1, x.2, 1))
      else (mpdRescale mpdMinEtiny m neg co e (-(p : Int))).map (fun x => (x.1, x.2, 1))
  match r with
  | none => none
  | some (co, e, dp) =>
    if type = cp 'f' ∧ co = 0 ∧ e > 0 then (mpdRescale mpdMinEtiny m neg co e 0).map (fun x => (x.1, x.2, dp))
    else some (co, e, dp)

/-- `mpd_qformat_spec`, io.c:1255-1406; `none` with `Invalid_operation` is `NULL`. -/
def mpdQformatSpec (d : Dec) (sp : MpdSpec) (c : CContext) : Option (List Nat) × Status :=
  if (sp.minWidth : Int) > mpdMaxPrec then (none, [.invalidOperation])
  else
    let upper := fmtIsUpper sp.type
    let type := fmtLower sp.type
    let percent : Bool := type = cp '%'
    let pad (sp : MpdSpec) (s : List Nat) (n : Int) := if sp.minWidth ≠ 0 then mpdAddPad sp s n else s
    match d with
    | .fin neg co e =>
      let e := if percent then e + 2 else e
      let type := if percent then cp 'f' else type
      let mode : FmtMode := if type = cp 'g' then .sci else if type = cp 'e' then .exp else .fixed
      match mpdFmtValue c.round type sp.prec neg co e with
      | none => (none, [.invalidOperation])
      | some (co, e, dp) =>
        let s := mpdToString mode upper percent sp.sign (.fin neg co e) dp
        if sp.dot ≠ [] then
          if (s.length : Int) > mpdMaxPrec + 36 then (none, [.invalidOperation])
          else
            let (s, n) := mpdApplyLconv sp s
            (some (pad sp s n), [])
        else (some (pad sp s s.length), [])
    | d =>
      let sp := if sp.align = cp 'z' then { sp with fill := [32], align := cp '>' } else sp
      let s := mpdToString .sci upper percent sp.sign d 1
      (some (pad sp s s.length), [])

/-! ## `_decimal_Decimal___format___impl` -/

/-- The `override` argument: absent, an object that is not a dict (a frozendict included: `PyDict_Check`),
or a dict with its lookup. -/
inductive FmtOverride where
  | absent
  | notDict
  | dict (lookup : String → Py (Option DictVal))

/-- What `__format__` reads from outside: `PyErr_WarnEx(category, text)`, `localeconv()`, `dotsep_as_utf8`
(its own inventory row, a parameter here), and for the fallback the import state of `_pydecimal`, `CHAR_MAX`
and `locale.localeconv()`. -/
structure FmtWorld where
  warn : String → String → Py Unit
  locale : CLconv
  dotsep : List Nat → Py (List Nat)
  cached : Bool
  imp : Py Unit
  charMax : Int
  pyLocale : Lconv

/-- The warning for the type `N`, _decimal.c:3783-3789. -/
def fmtWarnN (W : FmtWorld) (fmt : List Nat) : Py Unit :=
  if fmt.getLast? = some (cp 'N') then
    W.warn "DeprecationWarning" "Format specifier 'N' is deprecated and slated for removal in Python 3.18"
  else .ok ()

/-- `n = strlen(s); n > 1 || (n == 1 && !isascii(s[0]))`, _decimal.c:3842-3843. -/
def needsDotsep (s : List Nat) : Bool :=
  s.length > 1 || (s.length == 1 && s.headD 0 ≥ 128)

/-- The separators of the spec, _decimal.c:3818-3860: from the `override` dict (three lookups in order, an
absent key keeping the field, then `mpd_validate_lconv`), or the locale's strings as UTF-8. -/
def fmtSeparators (W : FmtWorld) (ov : FmtOverride) (sp : MpdSpec) : Py MpdSpec := do
  match ov with
  | .notDict => .error (.typeError "optional argument must be a dict")
  | .dict lookup =>
    let dot ← dictGetItemString lookup "decimal_point"
    let sp := { sp with dot := dot.getD sp.dot }
    let sep ← dictGetItemString lookup "thousands_sep"
    let sp := { sp with sep := sep.getD sp.sep }
    let grouping ← dictGetItemString lookup "grouping"
    let sp := { sp with grouping := grouping.getD sp.grouping }
    if mpdValidateLconv sp.dot sp.sep sp.grouping then .ok sp
    else .error (.valueError "invalid override dict")
  | .absent =>
    let sp ← if needsDotsep sp.dot then (do let b ← W.dotsep sp.dot; .ok { sp with dot := cStr b }) else .ok sp
    if needsDotsep sp.sep then (do let b ← W.dotsep sp.sep; .ok { sp with sep := cStr b }) else .ok sp

/-- `mpd_qformat_spec(dec, spec, ctx, &status)`. -/
abbrev MpdFormat := Dec → MpdSpec → CContext → Option (List Nat) × Status

/-- `_decimal_Decimal___format___impl`, _decimal.c:3761-3889; `cur` is the current context and `fmtarg` the
spec's code points (the clinic converter has refused anything but a str). -/
def cDecFormat (W : FmtWorld) (qformat : MpdFormat) (cur : CContext) (self : Dec) (fmtarg : List Nat)
    (override : FmtOverride) : Py (List Nat) := do
  let fmt ← utf8Str fmtarg
  fmtWarnN W fmt
  let replaceFill : Bool := fmt.head? = some 0
  let fmt := if replaceFill then (decStrdup fmt).set 0 (cp '_') else fmt ++ [0]
  match mpdParseFmtStr (cur.capitals != 0) W.locale (cStr fmt) with
  | none => (cPydecFormat W.cached W.imp W.charMax W.pyLocale cur self fmtarg).2
  | some sp =>
    let sp := if replaceFill then { sp with fill := [0xff] } else sp
    let sp ← fmtSeparators W override sp
    match qformat self sp cur with
    | (none, status) =>
      if status.contains .mallocError then .error (.named "MemoryError" "")
      else .error (.valueError "format specification exceeds internal limits of _decimal")
    | (some decstring, _) =>
      let decstring := if replaceFill then decReplaceFillchar decstring else decstring
      UnicodeObj.utf8Decode decstring .strict

/-! ## Properties of the method -/

/-- The C string `mpd_parse_fmt_str` reads: the spec's UTF-8 up to its first NUL, a NUL fill character
written as `_`. -/
def fmtCString (spec : List Nat) : List Nat :=
  match spec with
  | 0 :: r => cp '_' :: cStr (r.flatMap utf8Cp)
  | _ => cStr (spec.flatMap utf8Cp)

/-- The spec handed to `mpd_qformat_spec`: the parsed one, with the invalid byte `0xff` for a NUL fill. -/
def fmtFillSpec (spec : List Nat) (sp : MpdSpec) : MpdSpec :=
  if spec.head? = some 0 then { sp with fill := [0xff] } else sp

/-- `Decimal.__format__(spec[, override])` of the C module, for every outside world, value, context, spec,
`override` and `mpd_qformat_spec`. In order:

1. a spec with a lone surrogate is `UnicodeEncodeError`;
2. a spec ending in `N` warns (`DeprecationWarning`), and when the warning is an error it is raised, before
   the spec is parsed, so for an invalid spec too;
3. the C string of the spec (cut at an embedded NUL; a leading NUL is the fill character, read as `_`) goes to
   `mpd_parse_fmt_str` (`ParseFmtExact`). When that refuses it the answer is `pydec_format`'s for the original
   spec (`CPydecFormatExact`), and `override` is not looked at;
4. otherwise `override` that is not a dict is `TypeError('optional argument must be a dict')`; from a dict
   `decimal_point`, `thousands_sep` and `grouping` are read in that order, the first error raised
   (`DictGetItemStringExact`), absent keys keeping the spec's own, and the three together must be valid, else
   `ValueError('invalid override dict')`; without `override`, the spec's own separators are used when they are at
   most one ASCII byte, else `dotsep_as_utf8`'s answer or error, the decimal point first (`LocaleSeparators`);
5. `mpd_qformat_spec` failing is `ValueError('format specification exceeds internal limits of _decimal')`; its
   text, characters `segs` with the fill character of the spec, is the result, and for a NUL fill each fill
   position, and nothing else, is NUL.

Limit: the warning hook and the `override` dict's lookups return values only. In C they can run Python code
that changes the current context, whose `capitals` (:3802), rounding and precision (:3863) are read afterwards.

Wrong functions that fail: warning after parsing, passing the `_` spec to the fallback, validating the
override before reading it all, ignoring `override`, a locale string passed on undecoded, an `_` left in the text
of a NUL fill, NUL written over a character of a separator, dropping the text. -/
def CFormatExact : Prop :=
  ∀ (W : FmtWorld) (qf : MpdFormat) (cur : CContext) (d : Dec) (spec : List Nat) (ov : FmtOverride),
    (spec.any isSurrogate = true → cDecFormat W qf cur d spec ov = .error (.named "UnicodeEncodeError" "~")) ∧
    (spec.any isSurrogate = false → (∀ c ∈ spec, c < 0x110000) →
      (∀ e, spec.getLast? = some (cp 'N') →
        W.warn "DeprecationWarning" "Format specifier 'N' is deprecated and slated for removal in Python 3.18" = .error e →
        cDecFormat W qf cur d spec ov = .error e) ∧
      ((spec.getLast? = some (cp 'N') →
        W.warn "DeprecationWarning" "Format specifier 'N' is deprecated and slated for removal in Python 3.18" = .ok ()) →
        (mpdParseFmtStr (cur.capitals != 0) W.locale (fmtCString spec) = none →
          cDecFormat W qf cur d spec ov = (cPydecFormat W.cached W.imp W.charMax W.pyLocale cur d spec).2) ∧
        (∀ sp, mpdParseFmtStr (cur.capitals != 0) W.locale (fmtCString spec) = some sp →
          (ov = .notDict → cDecFormat W qf cur d spec ov = .error (.typeError "optional argument must be a dict")) ∧
          (∀ e, fmtSeparators W ov (fmtFillSpec spec sp) = .error e → cDecFormat W qf cur d spec ov = .error e) ∧
          (∀ sp', fmtSeparators W ov (fmtFillSpec spec sp) = .ok sp' →
            (∀ st, qf d sp' cur = (none, st) → .mallocError ∉ st → cDecFormat W qf cur d spec ov =
              .error (.valueError "format specification exceeds internal limits of _decimal")) ∧
            (∀ segs st, (∀ c ∈ segs, c ≠ 0 ∧ c < 0x110000 ∧ isSurrogate c = false) → spec.head? ≠ some 0 →
              qf d sp' cur = (some (segs.flatMap utf8Cp), st) → cDecFormat W qf cur d spec ov = .ok segs) ∧
            (∀ segs st, (∀ c, some c ∈ segs → c ≠ 0 ∧ c < 0x110000 ∧ isSurrogate c = false) → spec.head? = some 0 →
              qf d sp' cur = (some (renderFill 0xff segs), st) →
              cDecFormat W qf cur d spec ov = .ok (segs.map (·.getD 0)))))))

/-- `t` is what the formatter gets for the locale's string `s`: `s` itself when it is at most one ASCII byte,
else the C string of the bytes `dotsep_as_utf8(s)` returned. -/
def LocaleString (W : FmtWorld) (s t : List Nat) : Prop :=
  (needsDotsep s = false ∧ t = s) ∨ (needsDotsep s = true ∧ ∃ b, W.dotsep s = .ok b ∧ t = cStr b)

/-- Without an `override` (_decimal.c:3840-3860), for every `localeconv()` and `dotsep_as_utf8`: the decimal
point is decoded first and its error is raised, whatever the separator is; once the point is through, the
separator is decoded and its error is raised; when both are through, the spec is the parsed one with exactly
these two strings in their fields. The three cases cover every input. Wrong functions that fail
(`CWrong.lean`): a string passed on undecoded, `thousands_sep` never decoded, the two answers exchanged, the
separator decoded first, an error swallowed. -/
def LocaleSeparators (f : FmtWorld → MpdSpec → Py MpdSpec) : Prop :=
  ∀ (W : FmtWorld) (sp : MpdSpec),
    (∀ e, needsDotsep sp.dot = true → W.dotsep sp.dot = .error e → f W sp = .error e) ∧
    (∀ d e, LocaleString W sp.dot d → needsDotsep sp.sep = true → W.dotsep sp.sep = .error e →
      f W sp = .error e) ∧
    (∀ d t, LocaleString W sp.dot d → LocaleString W sp.sep t → f W sp = .ok { sp with dot := d, sep := t })

/-- The separators step (`fmtSeparators`, _decimal.c:3818-3860), clause by clause. -/
def FormatSeparatorsExact : Prop :=
  ∀ (W : FmtWorld) (sp : MpdSpec),
    fmtSeparators W .notDict sp = .error (.typeError "optional argument must be a dict") ∧
    (∀ lookup e, dictGetItemString lookup "decimal_point" = .error e → fmtSeparators W (.dict lookup) sp = .error e) ∧
    (∀ lookup o e, dictGetItemString lookup "decimal_point" = .ok o → dictGetItemString lookup "thousands_sep" = .error e →
      fmtSeparators W (.dict lookup) sp = .error e) ∧
    (∀ lookup o o' e, dictGetItemString lookup "decimal_point" = .ok o → dictGetItemString lookup "thousands_sep" = .ok o' →
      dictGetItemString lookup "grouping" = .error e → fmtSeparators W (.dict lookup) sp = .error e) ∧
    (∀ lookup o o' o'', dictGetItemString lookup "decimal_point" = .ok o → dictGetItemString lookup "thousands_sep" = .ok o' →
      dictGetItemString lookup "grouping" = .ok o'' →
      let dot := o.getD sp.dot
      let sep := o'.getD sp.sep
      let grouping := o''.getD sp.grouping
      ((dot ≠ [] ∧ dot.length ≤ 4 ∧ sep.length ≤ 4 ∧ ∀ b ∈ grouping, b < 128) →
        fmtSeparators W (.dict lookup) sp = .ok { sp with dot := dot, sep := sep, grouping := grouping }) ∧
      (¬(dot ≠ [] ∧ dot.length ≤ 4 ∧ sep.length ≤ 4 ∧ ∀ b ∈ grouping, b < 128) →
        fmtSeparators W (.dict lookup) sp = .error (.valueError "invalid override dict"))) ∧
    LocaleSeparators (fun W => fmtSeparators W .absent) ∧
    (∀ s : List Nat, needsDotsep s = true ↔ 1 < s.length ∨ ∃ b, s = [b] ∧ 128 ≤ b)

theorem utf8Cp_eq : utf8Cp = UnicodeObj.utf8EncodeChar := rfl

theorem utf8Decode_flatMap (s : List Nat) (h : ∀ c ∈ s, c < 0x110000 ∧ isSurrogate c = false) :
    UnicodeObj.utf8Decode (s.flatMap utf8Cp) .strict = .ok s := by
  rw [utf8Cp_eq]
  refine (UnicodeObj.utf8RoundTrip_proven s (fun c hc => ⟨?_, ?_⟩)).2
  · have := (h c hc).1; simp only [UnicodeObj.maxUnicode]; omega
  · have := (h c hc).2
    simpa [isSurrogate, UnicodeObj.isSurrogate] using this

theorem utf8Cp_last_N (c : Nat) (hc : c < 0x110000) : (utf8Cp c).getLast? = some (cp 'N') ↔ c = cp 'N' := by
  unfold utf8Cp
  simp only [cp]
  split
  · simp
  · split
    · simp; omega
    · split <;> simp <;> omega

theorem flatMap_last (s : List Nat) (h : ∀ c ∈ s, c < 0x110000) :
    (s.flatMap utf8Cp).getLast? = some (cp 'N') ↔ s.getLast? = some (cp 'N') := by
  rcases List.eq_nil_or_concat s with rfl | ⟨t, c, rfl⟩
  · simp
  · have hc := h c (by simp)
    have hne := utf8Cp_ne_nil c
    simp only [List.concat_eq_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.getLast?_append, List.getLast?_append]
    cases hu : (utf8Cp c).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hu) hne
    | some b =>
      have := utf8Cp_last_N c hc
      rw [hu] at this
      simpa using this

theorem flatMap_head (s : List Nat) (h : ∀ c ∈ s, c < 0x110000) :
    ((s.flatMap utf8Cp).head? = some 0) ↔ s.head? = some 0 := by
  cases s with
  | nil => simp
  | cons c r =>
    by_cases hc : c = 0
    · subst hc; simp [utf8Cp_zero]
    · have hb := utf8Cp_bytes c hc (h c (by simp))
      have hne := utf8Cp_ne_nil c
      cases hu : utf8Cp c with
      | nil => exact absurd hu hne
      | cons b t =>
        have := (hb b (by rw [hu]; simp)).1
        simp [hu, hc, this]

theorem fmt_cstring (s : List Nat) (h : ∀ c ∈ s, c < 0x110000) :
    cStr (if (s.flatMap utf8Cp).head? = some 0 then (decStrdup (s.flatMap utf8Cp)).set 0 (cp '_') else s.flatMap utf8Cp ++ [0]) =
      fmtCString s := by
  by_cases h0 : s.head? = some 0
  · rw [if_pos ((flatMap_head s h).mpr h0)]
    cases s with
    | nil => simp at h0
    | cons c r =>
      simp only [List.head?_cons, Option.some.injEq] at h0
      subst h0
      have := ((decStrdupExact_proven (0 :: r.flatMap utf8Cp)).2.2.2.2 (r.flatMap utf8Cp) rfl).1
      simpa [fmtCString, utf8Cp_zero] using this
  · rw [if_neg (fun e => h0 ((flatMap_head s h).mp e)), cStr_append_zero]
    unfold fmtCString
    split
    · simp at h0
    · rfl

theorem renderFill_cstr (segs : List (Option Nat)) (h : ∀ c, some c ∈ segs → c ≠ 0 ∧ c < 0x110000 ∧ isSurrogate c = false) :
    decReplaceFillchar (renderFill 0xff segs) = (segs.map (·.getD 0)).flatMap utf8Cp := by
  have h1 := decReplaceFillcharExact_proven segs (fun c hc => ⟨(h c hc).1, (h c hc).2.1⟩)
  have h2 : ∀ xs : List Nat, (∀ b ∈ xs, b ≠ 0) → decReplaceFillchar (xs ++ [0]) = decReplaceFillchar xs ++ [0] := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x r ih =>
      intro hx
      have := hx x (by simp)
      simp only [List.cons_append, decReplaceFillchar, this, ↓reduceIte, List.cons.injEq, true_and]
      exact ih (fun b hb => hx b (by simp [hb]))
  have h3 : ∀ b ∈ renderFill 0xff segs, b ≠ 0 := by
    intro b hb
    simp only [renderFill, List.mem_flatMap] at hb
    obtain ⟨o, ho, hb⟩ := hb
    cases o with
    | none => simp only [List.mem_singleton] at hb; omega
    | some c => exact (utf8Cp_bytes c (h c ho).1 (h c ho).2.1 b hb).1
  rw [h2 _ h3] at h1
  rw [List.append_cancel_right h1]
  simp only [renderFill, List.flatMap_map]
  congr 1
  funext o
  cases o <;> rfl

theorem cFormatExact_proven : CFormatExact := by
  intro W qf cur d spec ov
  refine ⟨fun h => by simp [cDecFormat, utf8Str, h, bind, Except.bind], fun hs hb => ?_⟩
  have hu : utf8Str spec = .ok (spec.flatMap utf8Cp) := by simp [utf8Str, hs]
  have hlast := flatMap_last spec hb
  refine ⟨fun e hN he => ?_, fun hw => ?_⟩
  · simp only [cDecFormat, hu, bind, Except.bind, fmtWarnN, hlast.mpr hN, ↓reduceIte, he]
  have hwarn : fmtWarnN W (spec.flatMap utf8Cp) = .ok () := by
    unfold fmtWarnN
    split
    · rename_i h; exact hw (hlast.mp h)
    · rfl
  have hc := fmt_cstring spec hb
  have hhead : (decide ((spec.flatMap utf8Cp).head? = some 0) : Bool) = decide (spec.head? = some 0) := by
    simp only [flatMap_head spec hb]
  have body : cDecFormat W qf cur d spec ov =
      (match mpdParseFmtStr (cur.capitals != 0) W.locale (fmtCString spec) with
      | none => (cPydecFormat W.cached W.imp W.charMax W.pyLocale cur d spec).2
      | some sp => (fmtSeparators W ov (fmtFillSpec spec sp)).bind (fun sp =>
        match qf d sp cur with
        | (none, status) =>
          if status.contains .mallocError then .error (.named "MemoryError" "")
          else .error (.valueError "format specification exceeds internal limits of _decimal")
        | (some decstring, _) =>
          UnicodeObj.utf8Decode (if spec.head? = some 0 then decReplaceFillchar decstring else decstring) .strict)) := by
    simp only [cDecFormat, hu, bind, Except.bind, hwarn, hhead, decide_eq_true_eq]
    have hc' := hc
    simp only [flatMap_head spec hb] at hc'
    rw [hc']
    cases mpdParseFmtStr (cur.capitals != 0) W.locale (fmtCString spec) <;> rfl
  refine ⟨fun hp => by rw [body, hp], fun sp hp => ⟨fun h => ?_, fun e he => ?_, fun sp' hsp => ⟨fun st hq hm => ?_,
    fun segs st hg h0 hq => ?_, fun segs st hg h0 hq => ?_⟩⟩⟩
  · subst h; rw [body, hp]; rfl
  · rw [body, hp]; simp only [he, Except.bind]
  · rw [body, hp]; simp only [hsp, Except.bind, hq]
    rw [if_neg (by simpa using hm)]
  · rw [body, hp]; simp only [hsp, Except.bind, hq, h0, ↓reduceIte]
    exact utf8Decode_flatMap segs (fun c hc => (hg c hc).2)
  · rw [body, hp]; simp only [hsp, Except.bind, hq, h0, ↓reduceIte]
    rw [renderFill_cstr segs hg]
    refine utf8Decode_flatMap _ (fun c hc => ?_)
    simp only [List.mem_map] at hc
    obtain ⟨o, ho, rfl⟩ := hc
    cases o with
    | none => exact ⟨by decide, by decide⟩
    | some c => exact (hg c ho).2

theorem validLconv_iff (dot sep grouping : List Nat) : mpdValidateLconv dot sep grouping = true ↔
    dot ≠ [] ∧ dot.length ≤ 4 ∧ sep.length ≤ 4 ∧ ∀ b ∈ grouping, b < 128 := by
  unfold mpdValidateLconv
  by_cases h1 : grouping.any (· ≥ 128) = true
  · simp only [h1, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨-, -, -, h⟩
    simp only [List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨b, hb, hb2⟩ := h1
    have := h b hb
    omega
  · have h1' : ∀ b ∈ grouping, b < 128 := by
      intro b hb
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at h1
      have := h1 b hb
      omega
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hd : dot ≠ [] ↔ dot.length ≠ 0 := by cases dot <;> simp
    rw [hd]
    split
    · simp only [Bool.false_eq_true, false_iff]; omega
    · split
      · simp only [Bool.false_eq_true, false_iff]; omega
      · simp only [true_iff]
        exact ⟨by omega, by omega, by omega, h1'⟩

theorem localeSeparators_right : LocaleSeparators (fun W => fmtSeparators W .absent) := by
  intro W sp
  refine ⟨fun e h1 h2 => ?_, fun d e h h1 h2 => ?_, fun d t h h' => ?_⟩
  · simp [fmtSeparators, h1, h2, bind, Except.bind]
  · rcases h with ⟨h3, rfl⟩ | ⟨h3, b, h4, rfl⟩
    · simp [fmtSeparators, h1, h2, h3, bind, Except.bind]
    · simp [fmtSeparators, h1, h2, h3, h4, bind, Except.bind]
  · rcases h with ⟨h3, rfl⟩ | ⟨h3, b, h4, rfl⟩ <;> rcases h' with ⟨h5, rfl⟩ | ⟨h5, b', h6, rfl⟩ <;>
      simp [fmtSeparators, *, bind, Except.bind]

theorem formatSeparatorsExact_proven : FormatSeparatorsExact := by
  intro W sp
  refine ⟨rfl, fun lookup e h => ?_, fun lookup o e h1 h2 => ?_, fun lookup o o' e h1 h2 h3 => ?_,
    fun lookup o o' o'' h1 h2 h3 => ⟨fun h => ?_, fun h => ?_⟩, localeSeparators_right, fun s => ?_⟩
  · simp [fmtSeparators, h, bind, Except.bind]
  · simp [fmtSeparators, h1, h2, bind, Except.bind]
  · simp [fmtSeparators, h1, h2, h3, bind, Except.bind]
  · simp only [fmtSeparators, h1, h2, h3, bind, Except.bind]
    rw [if_pos ((validLconv_iff _ _ _).mpr h)]
  · simp only [fmtSeparators, h1, h2, h3, bind, Except.bind]
    rw [if_neg (fun e => h ((validLconv_iff _ _ _).mp e))]
  · cases s with
    | nil => simp [needsDotsep]
    | cons a t => cases t <;> simp [needsDotsep]

/-! ## Properties of the text -/

/-- A signed text laid out in `width` characters (the text and the sign are ASCII, `fill` is one character):
`<` pads on the right, `>` on the left, `=` and `z` between sign and digits, `^` on both sides with the
odd one on the right. -/
def docLayout (align : Nat) (fill : List Nat) (width : Nat) (sign rest : List Nat) : List Nat :=
  let k := width - (sign ++ rest).length
  let f (n : Nat) : List Nat := (List.replicate n fill).flatten
  if align = cp '<' then sign ++ rest ++ f k
  else if align = cp '>' then f k ++ (sign ++ rest)
  else if align = cp '=' ∨ align = cp 'z' then sign ++ f k ++ rest
  else f (k / 2) ++ (sign ++ rest) ++ f (k - k / 2)

/-- `±co·10^e` with `p` fraction digits: the coefficient at exponent `-p`. -/
def fixedCoeff (m : Rounding) (neg : Bool) (co : Nat) (e : Int) (p : Nat) : Nat :=
  if e ≥ -(p : Int) then co * 10 ^ (e + p).toNat
  else
    let k := 10 ^ (-(p : Int) - e).toNat
    roundSpec m neg (co / k) (co % k) k

/-- The text of the C `format(d, spec)` where it has a short description, for every context and every spec
without separators and of a width up to `MAX_PREC`:

* a NaN or an infinity, for every type and precision: the sign (a minus, else what `+` or space ask for),
  `NaN`, `sNaN` or `Infinity`, a nonzero payload, `%` for the type `%`, laid out in the width; `0` padding becomes
  spaces on the left. Separators do not matter;
* no type, or `g`, `G`, and no precision: the text of `str(d)`, its `E` or `e` by the type, laid out;
* `f`, `F` with `p` fraction digits: `d` rounded by the context's rounding mode to a multiple of `10**-p`, in full,
  laid out; when that needs more than `MAX_PREC + 1` digits nothing is returned;
* `Decimal.__format__('')` is `str(d)`, whatever the locale.

Wrong functions that fail: `0` padding a NaN with zeros, dropping its payload or sign, ROUND_HALF_EVEN whatever
the context, an odd centring space on the left, `=` padding before the sign, the sign of `-0.0` lost. -/
def FormatTextExact : Prop :=
  (∀ (sp : MpdSpec) (c : CContext) (d : Dec) (neg : Bool) (name : String) (payload : List Nat),
    (sp.minWidth : Int) ≤ 999999999999999999 →
    ((d = .inf neg ∧ name = "Infinity" ∧ payload = []) ∨
      ∃ sig p, d = .nan neg sig p ∧ name = (if sig then "sNaN" else "NaN") ∧ payload = if p = 0 then [] else intDigits p) →
    mpdQformatSpec d sp c = (some (docLayout (if sp.align = cp 'z' then cp '>' else sp.align)
      (if sp.align = cp 'z' then [32] else sp.fill) sp.minWidth (mpdSignBytes neg sp.sign)
      (name.toList.map cp ++ payload ++ if sp.type = cp '%' then [cp '%'] else [])), [])) ∧
  (∀ (sp : MpdSpec) (c : CContext) (neg : Bool) (co : Nat) (e : Int),
    (sp.minWidth : Int) ≤ 999999999999999999 → sp.dot = [] → sp.prec = none → sp.type = cp 'g' ∨ sp.type = cp 'G' →
    mpdQformatSpec (.fin neg co e) sp c = (some (docLayout sp.align sp.fill sp.minWidth (mpdSignBytes neg sp.sign)
      ((toSci (.fin false co e) (sp.type = cp 'G')).map cp)), [])) ∧
  (∀ (sp : MpdSpec) (c : CContext) (neg : Bool) (co : Nat) (e : Int) (p : Nat),
    (sp.minWidth : Int) ≤ 999999999999999999 → sp.dot = [] → sp.prec = some p → sp.type = cp 'f' ∨ sp.type = cp 'F' →
    (p : Int) ≤ 999999999999999999 →
    ((co = 0 ∨ e < -(p : Int) ∨ (numDigits co : Int) + (e + p) ≤ 999999999999999999 + 1) →
      mpdQformatSpec (.fin neg co e) sp c = (some (docLayout sp.align sp.fill sp.minWidth (mpdSignBytes neg sp.sign)
        (fixedSpell (.fin false (fixedCoeff c.round neg co e p) (-(p : Int))) p)), [])) ∧
    (co ≠ 0 → -(p : Int) ≤ e → 999999999999999999 + 1 < (numDigits co : Int) + (e + p) →
      mpdQformatSpec (.fin neg co e) sp c = (none, [.invalidOperation]))) ∧
  (∀ (W : FmtWorld) (cur : CContext) (d : Dec),
    cDecFormat W mpdQformatSpec cur d [] .absent = .ok ((toSci d (cur.capitals != 0)).map cp))

theorem addPad_layout (sp : MpdSpec) (sign rest : List Nat)
    (hs : (sign = [] ∧ ∀ x t, rest = x :: t → isSignCp x = false) ∨ ∃ c, sign = [c] ∧ isSignCp c = true) :
    (if sp.minWidth ≠ 0 then mpdAddPad sp (sign ++ rest) (sign ++ rest).length else sign ++ rest) =
      docLayout sp.align sp.fill sp.minWidth sign rest := by
  by_cases hw : ((sign ++ rest).length : Int) < sp.minWidth
  · have h0 : sp.minWidth ≠ 0 := by omega
    have hk : ((sp.minWidth : Int) - (sign ++ rest).length).toNat = sp.minWidth - (sign ++ rest).length := by omega
    simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, mpdAddPad, hw, hk, docLayout]
    generalize sp.minWidth - (sign ++ rest).length = k
    by_cases a1 : sp.align = cp '<'
    · rw [a1]
      rcases hs with ⟨rfl, h⟩ | ⟨c, rfl, h⟩
      · cases rest <;> simp [cp]
      · simp [cp]
    by_cases a2 : sp.align = cp '>'
    · rw [a2]
      rcases hs with ⟨rfl, h⟩ | ⟨c, rfl, h⟩
      · cases rest <;> simp [cp]
      · simp [cp]
    by_cases a3 : sp.align = cp 'z' ∨ sp.align = cp '='
    · have e1 : (if sp.align = cp 'z' then cp '=' else sp.align) = cp '=' := by
        rcases a3 with h | h
        · rw [if_pos h]
        · rw [h]; decide
      have e2 : sp.align = cp '=' ∨ sp.align = cp 'z' := a3.symm
      simp only [e1, a1, a2, e2, ↓reduceIte, true_or, or_true, true_and, show ¬ cp '=' = cp '<' by decide,
        show ¬ cp '=' = cp '>' by decide]
      rcases hs with ⟨rfl, h⟩ | ⟨c, rfl, h⟩
      · cases rest with
        | nil => simp
        | cons x t => simp [h x t rfl]
      · simp [h]
    · have a4 : ¬ sp.align = cp 'z' := fun h => a3 (.inl h)
      have a5 : ¬ sp.align = cp '=' := fun h => a3 (.inr h)
      simp only [a4, a5, a1, a2, ↓reduceIte, or_self, false_and]
      cases h : sign ++ rest <;> simp
  · have hk : sp.minWidth - (sign ++ rest).length = 0 := by omega
    simp only [mpdAddPad, hw, ↓reduceIte, ite_self, docLayout, hk]
    repeat' split
    all_goals simp

theorem signBytes_ok (neg : Bool) (s : Nat) (rest : List Nat) (hr : ∀ x t, rest = x :: t → isSignCp x = false) :
    (mpdSignBytes neg s = [] ∧ ∀ x t, rest = x :: t → isSignCp x = false) ∨
      ∃ c, mpdSignBytes neg s = [c] ∧ isSignCp c = true := by
  unfold mpdSignBytes
  split
  · exact .inr ⟨_, rfl, by decide⟩
  · split
    · exact .inr ⟨_, rfl, by decide⟩
    · split
      · exact .inr ⟨_, rfl, by decide⟩
      · exact .inl ⟨rfl, hr⟩

theorem intDigits_head (co : Nat) : ∃ d t, intDigits co = d :: t ∧ 48 ≤ d ∧ d ≤ 57 := by
  cases h : intDigits co with
  | nil =>
    have : (intDigits co).length = numDigits co := by simp [intDigits, numDigits]
    have h1 := numDigits_pos co
    rw [h] at this; simp at this; omega
  | cons d t =>
    refine ⟨d, t, rfl, ?_⟩
    have hd : d ∈ intDigits co := by rw [h]; simp
    simp only [intDigits, List.mem_map] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    have := mem_toDigits_isDigit hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨UInt32.le_iff_toNat_le.mp this.1, UInt32.le_iff_toNat_le.mp this.2⟩

theorem sci_text (upper : Bool) (sign : Nat) (neg : Bool) (co : Nat) (e : Int) :
    mpdToString .sci upper false sign (.fin neg co e) 1 = mpdSignBytes neg sign ++ (toSci (.fin false co e) upper).map cp := by
  have hl : ((Nat.toDigits 10 co).length : Int) + e = e + (Nat.toDigits 10 co).length := by omega
  simp only [mpdToString, toSci, sciFinite, intDigits, List.length_map, hl, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.nil_append, reduceCtorEq, or_false, List.append_assoc]
  congr 1
  generalize (if e ≤ 0 ∧ e + ((Nat.toDigits 10 co).length : Int) > -6 then e + ((Nat.toDigits 10 co).length : Int) else 1) = dp
  have hx : (if e + ((Nat.toDigits 10 co).length : Int) ≠ dp then
        (if upper = true then cp 'E' else cp 'e') :: (fmtSigned (e + ((Nat.toDigits 10 co).length : Int) - dp)).map Char.toNat else []) =
      (if e + ((Nat.toDigits 10 co).length : Int) = dp then [] else
        (if upper = true then 'E' else 'e') :: fmtSigned (e + ((Nat.toDigits 10 co).length : Int) - dp)).map cp := by
    by_cases h : e + ((Nat.toDigits 10 co).length : Int) = dp
    · simp [h]
    · cases upper <;> simp [h, cp, Function.comp_def]
  rw [hx]
  split
  · simp [cp, List.map_append, Function.comp_def]
  · split
    · simp [cp, List.map_append, Function.comp_def]
    · have hf : cp = Char.toNat := rfl
      simp only [hf, List.map_append, List.map_take, List.map_drop, List.map_cons, List.append_assoc, List.cons_append]

theorem sciText_head (upper : Bool) (co : Nat) (e : Int) :
    ∀ x t, (toSci (.fin false co e) upper).map cp = x :: t → isSignCp x = false := by
  intro x t h
  have key : ∀ y : Nat, 48 ≤ y → y ≤ 57 → isSignCp y = false := by
    intro y h1 h2
    rw [Bool.eq_false_iff]; intro hc; rw [isSignCp_iff] at hc; omega
  obtain ⟨d, r, hd, h1, h2⟩ := intDigits_head co
  have hs := sci_text upper 0 false co e
  simp only [mpdSignBytes, Bool.false_eq_true, ↓reduceIte, show ¬ (0 : Nat) = cp ' ' by decide, show ¬ (0 : Nat) = cp '+' by decide,
    List.nil_append] at hs
  rw [← hs] at h
  simp only [mpdToString, mpdSignBytes, Bool.false_eq_true, ↓reduceIte, show ¬ (0 : Nat) = cp ' ' by decide,
    show ¬ (0 : Nat) = cp '+' by decide, List.nil_append, hd, List.append_nil] at h
  generalize hdp : (if e ≤ 0 ∧ ((d :: r).length : Int) + e > -6 then ((d :: r).length : Int) + e else 1) = dp at h
  split at h
  · simp only [List.cons_append, List.cons.injEq] at h; rw [← h.1]; decide
  · rename_i hp
    split at h
    · simp only [List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact key _ h1 h2
    · obtain ⟨n, hn⟩ : ∃ n, dp.toNat = n + 1 := ⟨dp.toNat - 1, by omega⟩
      rw [hn] at h
      simp only [List.take_succ_cons, List.cons_append, List.cons.injEq] at h; rw [← h.1]; exact key _ h1 h2

theorem fixed_text (upper : Bool) (sign : Nat) (neg : Bool) (co p : Nat) :
    mpdToString .fixed upper false sign (.fin neg co (-(p : Int))) 1 =
      mpdSignBytes neg sign ++ fixedSpell (.fin false co (-(p : Int))) p := by
  have hl : 1 ≤ (intDigits co).length := by
    obtain ⟨d, t, h, -⟩ := intDigits_head co; rw [h]; simp
  simp only [mpdToString, fixedSpell, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.nil_append, ne_eq,
    not_true_eq_false, reduceCtorEq, or_self]
  congr 1
  generalize intDigits co = ds at *
  by_cases h1 : ((ds.length : Int) + -(p : Int)) ≤ 0
  · have hp : p ≠ 0 := by omega
    have e1 : (-((ds.length : Int) + -(p : Int))).toNat = p - ds.length := by omega
    have e2 : p + 1 - ds.length = (p - ds.length) + 1 := by omega
    have e3 : ((p - ds.length) + 1 + ds.length) - p = 1 := by omega
    simp only [h1, ↓reduceIte, e1, e2, hp, List.length_append, List.length_replicate, e3]
    simp only [List.replicate_succ, List.cons_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.nil_append]
    rfl
  · simp only [h1, ↓reduceIte]
    have e2 : p + 1 - ds.length = 0 := by omega
    simp only [e2, List.replicate_zero, List.nil_append]
    by_cases hp : p = 0
    · subst hp; simp
    · have e4 : ((ds.length : Int) + -(p : Int)).toNat = ds.length - p := by omega
      rw [if_neg (by omega), e4]
      simp [hp]

theorem fixedSpell_head (co p : Nat) : ∀ x t, fixedSpell (.fin false co (-(p : Int))) p = x :: t → isSignCp x = false := by
  intro x t h
  obtain ⟨d, r, hd, h1, h2⟩ := intDigits_head co
  simp only [fixedSpell, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
  have key : ∀ y : Nat, 48 ≤ y → y ≤ 57 → isSignCp y = false := by
    intro y h1 h2
    rw [Bool.eq_false_iff]; intro hc; rw [isSignCp_iff] at hc; omega
  have hlen : 1 ≤ (List.replicate (p + 1 - (intDigits co).length) zeroCp ++ intDigits co).length - p := by
    simp only [List.length_append, List.length_replicate]; omega
  have hhd : ∃ y s, List.replicate (p + 1 - (intDigits co).length) zeroCp ++ intDigits co = y :: s ∧ isSignCp y = false := by
    cases hn : p + 1 - (intDigits co).length with
    | zero => exact ⟨d, r, by simpa using hd, key d h1 h2⟩
    | succ n => exact ⟨zeroCp, _, rfl, by decide⟩
  obtain ⟨y, s, hy, hys⟩ := hhd
  rw [hy] at h hlen
  obtain ⟨n, hn⟩ : ∃ n, (y :: s).length - p = n + 1 := ⟨(y :: s).length - p - 1, by omega⟩
  rw [hn] at h
  simp only [List.take_succ_cons, List.cons_append, List.cons.injEq] at h
  rw [← h.1]; exact hys

theorem format_special (sp : MpdSpec) (c : CContext) (d : Dec) (neg : Bool) (name : String) (payload : List Nat)
    (hw : (sp.minWidth : Int) ≤ 999999999999999999)
    (h : (d = .inf neg ∧ name = "Infinity" ∧ payload = []) ∨
      ∃ sig p, d = .nan neg sig p ∧ name = (if sig then "sNaN" else "NaN") ∧ payload = if p = 0 then [] else intDigits p) :
    mpdQformatSpec d sp c = (some (docLayout (if sp.align = cp 'z' then cp '>' else sp.align)
      (if sp.align = cp 'z' then [32] else sp.fill) sp.minWidth (mpdSignBytes neg sp.sign)
      (name.toList.map cp ++ payload ++ if sp.type = cp '%' then [cp '%'] else [])), []) := by
  have hw' : ¬ (sp.minWidth : Int) > mpdMaxPrec := by simp only [mpdMaxPrec]; omega
  have hpct : (decide (fmtLower sp.type = cp '%') : Bool) = decide (sp.type = cp '%') := by
    have hc : cp '%' = 37 := rfl
    rw [hc]
    by_cases hu : fmtIsUpper sp.type = true
    · have hl : fmtLower sp.type = sp.type + 32 := by simp [fmtLower, hu]
      simp only [fmtIsUpper, Bool.and_eq_true, decide_eq_true_eq] at hu
      rw [hl, decide_eq_decide]; omega
    · simp [fmtLower, hu]
  have hname : ∀ x t, (name.toList.map cp ++ payload ++ if sp.type = cp '%' then [cp '%'] else []) = x :: t → isSignCp x = false := by
    intro x t he
    rcases h with ⟨-, rfl, -⟩ | ⟨sig, p, -, rfl, -⟩
    · simp only [show ("Infinity".toList.map cp) = 73 :: [110, 102, 105, 110, 105, 116, 121] by decide, List.cons_append,
        List.cons.injEq] at he
      rw [← he.1]; decide
    · cases sig
      · simp only [Bool.false_eq_true, ↓reduceIte, show ("NaN".toList.map cp) = 78 :: [97, 78] by decide, List.cons_append,
          List.cons.injEq] at he
        rw [← he.1]; decide
      · simp only [↓reduceIte, show ("sNaN".toList.map cp) = 115 :: [78, 97, 78] by decide, List.cons_append,
          List.cons.injEq] at he
        rw [← he.1]; decide
  have htext : ∀ s, mpdToString .sci (fmtIsUpper sp.type) (decide (fmtLower sp.type = cp '%')) s d 1 =
      mpdSignBytes neg s ++ (name.toList.map cp ++ payload ++ if sp.type = cp '%' then [cp '%'] else []) := by
    intro s
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨sig, p, rfl, rfl, rfl⟩
    · simp only [mpdToString, hpct, decide_eq_true_eq]; simp
    · simp only [mpdToString, hpct, decide_eq_true_eq]; simp
  have fin : ∀ sp' : MpdSpec, sp'.sign = sp.sign →
      (if sp'.minWidth ≠ 0 then mpdAddPad sp' (mpdToString .sci (fmtIsUpper sp.type) (decide (fmtLower sp.type = cp '%')) sp'.sign d 1)
        (mpdToString .sci (fmtIsUpper sp.type) (decide (fmtLower sp.type = cp '%')) sp'.sign d 1).length
       else mpdToString .sci (fmtIsUpper sp.type) (decide (fmtLower sp.type = cp '%')) sp'.sign d 1) =
      docLayout sp'.align sp'.fill sp'.minWidth (mpdSignBytes neg sp.sign)
        (name.toList.map cp ++ payload ++ if sp.type = cp '%' then [cp '%'] else []) := by
    intro sp' hs
    rw [hs, htext]
    exact addPad_layout sp' _ _ (signBytes_ok neg _ _ hname)
  have hd : mpdQformatSpec d sp c = (some (
      let sp' := if sp.align = cp 'z' then { sp with fill := [32], align := cp '>' } else sp
      if sp'.minWidth ≠ 0 then mpdAddPad sp' (mpdToString .sci (fmtIsUpper sp.type) (decide (fmtLower sp.type = cp '%')) sp'.sign d 1)
        (mpdToString .sci (fmtIsUpper sp.type) (decide (fmtLower sp.type = cp '%')) sp'.sign d 1).length
       else mpdToString .sci (fmtIsUpper sp.type) (decide (fmtLower sp.type = cp '%')) sp'.sign d 1), []) := by
    rcases h with ⟨rfl, -, -⟩ | ⟨sig, p, rfl, -, -⟩ <;> simp only [mpdQformatSpec, hw', ↓reduceIte]
  rw [hd]
  by_cases hz : sp.align = cp 'z'
  · simp only [hz, ↓reduceIte]
    rw [fin { sp with fill := [32], align := cp '>' } rfl]
  · simp only [hz, ↓reduceIte]
    rw [fin sp rfl]

theorem format_general (sp : MpdSpec) (c : CContext) (neg : Bool) (co : Nat) (e : Int)
    (hw : (sp.minWidth : Int) ≤ 999999999999999999) (hdot : sp.dot = []) (hp : sp.prec = none)
    (ht : sp.type = cp 'g' ∨ sp.type = cp 'G') :
    mpdQformatSpec (.fin neg co e) sp c = (some (docLayout sp.align sp.fill sp.minWidth (mpdSignBytes neg sp.sign)
      ((toSci (.fin false co e) (sp.type = cp 'G')).map cp)), []) := by
  have hw' : ¬ (sp.minWidth : Int) > mpdMaxPrec := by simp only [mpdMaxPrec]; omega
  have h1 : fmtLower sp.type = cp 'g' := by rcases ht with h | h <;> rw [h] <;> decide
  have h2 : fmtIsUpper sp.type = decide (sp.type = cp 'G') := by rcases ht with h | h <;> rw [h] <;> decide
  have h3 : ¬ cp 'g' = cp '%' := by decide
  have h4 : ¬ cp 'g' = cp 'f' := by decide
  simp only [mpdQformatSpec, hw', ↓reduceIte, h1, h2, h3, decide_false, Bool.false_eq_true, hp, mpdFmtValue, h4, false_and,
    hdot, ne_eq, not_true_eq_false, sci_text]
  have := addPad_layout sp (mpdSignBytes neg sp.sign) ((toSci (.fin false co e) (decide (sp.type = cp 'G'))).map cp)
    (signBytes_ok neg _ _ (sciText_head _ co e))
  simp only [ne_eq] at this
  rw [this]

theorem format_fixed (sp : MpdSpec) (c : CContext) (neg : Bool) (co : Nat) (e : Int) (p : Nat)
    (hw : (sp.minWidth : Int) ≤ 999999999999999999) (hdot : sp.dot = []) (hp : sp.prec = some p)
    (ht : sp.type = cp 'f' ∨ sp.type = cp 'F') (hpm : (p : Int) ≤ 999999999999999999) :
    ((co = 0 ∨ e < -(p : Int) ∨ (numDigits co : Int) + (e + p) ≤ 999999999999999999 + 1) →
      mpdQformatSpec (.fin neg co e) sp c = (some (docLayout sp.align sp.fill sp.minWidth (mpdSignBytes neg sp.sign)
        (fixedSpell (.fin false (fixedCoeff c.round neg co e p) (-(p : Int))) p)), [])) ∧
    (co ≠ 0 → -(p : Int) ≤ e → 999999999999999999 + 1 < (numDigits co : Int) + (e + p) →
      mpdQformatSpec (.fin neg co e) sp c = (none, [.invalidOperation])) := by
  have hw' : ¬ (sp.minWidth : Int) > mpdMaxPrec := by simp only [mpdMaxPrec]; omega
  have hpm' : ¬ (p : Int) > mpdMaxPrec := by simp only [mpdMaxPrec]; omega
  have h1 : fmtLower sp.type = cp 'f' := by rcases ht with h | h <;> rw [h] <;> decide
  have h3 : ¬ cp 'f' = cp '%' := by decide
  have h4 : ¬ cp 'f' = cp 'g' := by decide
  have h5 : ¬ cp 'f' = cp 'e' := by decide
  have hr : ¬ (-(p : Int) > mpdMaxEmax + 1 ∨ -(p : Int) < mpdMinEtiny) := by
    have a : mpdMaxEmax = 999999999999999999 := rfl
    have b : mpdMinEtiny = -1999999999999999997 := rfl
    omega
  have hm : mpdMaxPrec = 999999999999999999 := rfl
  have es : e - -(p : Int) = e + p := by omega
  constructor
  · intro hd
    have hres : mpdRescale mpdMinEtiny c.round neg co e (-(p : Int)) = some (fixedCoeff c.round neg co e p, -(p : Int)) := by
      simp only [mpdRescale, hr, ↓reduceIte]
      by_cases h0 : co = 0
      · subst h0
        have hz : ∀ k : Nat, roundSpec c.round neg (0 / 10 ^ k) (0 % 10 ^ k) (10 ^ k) = 0 := by
          intro k; cases c.round <;> simp [roundSpec]
        simp only [↓reduceIte, fixedCoeff, Nat.zero_mul, hz, ite_self]
      · simp only [h0, ↓reduceIte, fixedCoeff, es]
        by_cases he : e ≥ -(p : Int)
        · have : ¬ (numDigits co : Int) + (e + p) > mpdMaxPrec + 1 := by
            rcases hd with h | h | h
            · exact absurd h h0
            · omega
            · rw [hm]; omega
          simp only [he, ↓reduceIte, this]
        · simp only [he, ↓reduceIte]
    have hpos : ¬ (-(p : Int) > 0) := by omega
    simp only [mpdQformatSpec, hw', ↓reduceIte, h1, h3, decide_false, Bool.false_eq_true, hp, mpdFmtValue, hpm', h4, h5,
      hres, Option.map_some, hpos, and_false, hdot, ne_eq, not_true_eq_false, fixed_text]
    have := addPad_layout sp (mpdSignBytes neg sp.sign) (fixedSpell (.fin false (fixedCoeff c.round neg co e p) (-(p : Int))) p)
      (signBytes_ok neg _ _ (fixedSpell_head _ p))
    simp only [ne_eq] at this
    rw [this]
  · intro h0 he hb
    have hres : mpdRescale mpdMinEtiny c.round neg co e (-(p : Int)) = none := by
      have hb' : (numDigits co : Int) + (e + p) > mpdMaxPrec + 1 := by rw [hm]; omega
      simp only [mpdRescale, hr, ↓reduceIte, h0, ge_iff_le, he, es, hb']
    simp only [mpdQformatSpec, hw', ↓reduceIte, h1, h3, decide_false, Bool.false_eq_true, hp, mpdFmtValue, hpm', h4, h5,
      hres, Option.map_none]

theorem layout_zero (align : Nat) (fill sign rest : List Nat) : docLayout align fill 0 sign rest = sign ++ rest := by
  simp only [docLayout, Nat.zero_sub, Nat.zero_div, List.replicate_zero, List.flatten_nil, List.append_nil, List.nil_append]
  repeat' split
  all_goals rfl

/-- `str()` writes ASCII, no NUL. -/
theorem toSci_ascii (d : Dec) (caps : Bool) : ∀ x ∈ toSci d caps, 0 < cp x ∧ cp x < 128 := by
  have hdig : ∀ n, ∀ x ∈ Nat.toDigits 10 n, 0 < cp x ∧ cp x < 128 := by
    intro n x hx
    have := mem_toDigits_isDigit hx
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    have h1 := UInt32.le_iff_toNat_le.mp this.1
    have h2 := UInt32.le_iff_toNat_le.mp this.2
    have e1 : '0'.val.toNat = 48 := rfl
    have e2 : '9'.val.toNat = 57 := rfl
    have e3 : cp x = x.val.toNat := rfl
    rw [e1] at h1; rw [e2] at h2
    omega
  have hsign : ∀ neg : Bool, ∀ x ∈ (if neg then ['-'] else []), 0 < cp x ∧ cp x < 128 := by
    intro neg x hx
    cases neg
    · simp at hx
    · simp only [↓reduceIte, List.mem_singleton] at hx; subst hx; decide
  have hz : ∀ n, ∀ x ∈ List.replicate n '0', 0 < cp x ∧ cp x < 128 := by
    intro n x hx
    rw [(List.mem_replicate.mp hx).2]; decide
  intro x hx
  cases d with
  | inf neg =>
    simp only [toSci, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hsign _ x hx
    · revert x; decide
  | nan neg sig p =>
    simp only [toSci, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hsign _ x hx
    · cases sig <;> (revert x; decide)
    · split at hx
      · simp at hx
      · exact hdig _ x hx
  | fin neg co e =>
    simp only [toSci, sciFinite, List.mem_append] at hx
    generalize (if e ≤ 0 ∧ e + ((Nat.toDigits 10 co).length : Int) > -6 then e + ((Nat.toDigits 10 co).length : Int) else 1) = dp at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hsign _ x hx
    · split at hx
      · simp only [List.mem_singleton] at hx; subst hx; decide
      · split at hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hdig _ x hx
          · exact hz _ x hx
        · exact hdig _ x (List.mem_of_mem_take hx)
    · split at hx
      · simp only [List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · decide
        · exact hz _ x hx
        · exact hdig _ x hx
      · split at hx
        · simp at hx
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · decide
          · exact hdig _ x (List.mem_of_mem_drop hx)
    · split at hx
      · simp at hx
      · simp only [fmtSigned, List.mem_cons] at hx
        rcases hx with hx | hx | hx
        · subst hx; cases caps <;> decide
        · subst hx; split <;> decide
        · exact hdig _ x hx

theorem flatMap_ascii (l : List Nat) (h : ∀ c ∈ l, c < 128) : l.flatMap utf8Cp = l := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    have hc := h c (by simp)
    have : utf8Cp c = [c] := by unfold utf8Cp; rw [if_pos (by omega)]
    rw [List.flatMap_cons, this, ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- The specifier an empty string parses to. -/
def emptySpec (caps : Bool) : MpdSpec :=
  { minWidth := 0, prec := none, type := if caps then cp 'G' else cp 'g', align := cp '>', sign := cp '-', dot := [],
    sep := [], grouping := [], fill := [32] }

theorem format_empty (c : CContext) (d : Dec) (caps : Bool) :
    mpdQformatSpec d (emptySpec caps) c = (some ((toSci d caps).map cp), []) := by
  have hf : cp = Char.toNat := rfl
  have hs : ∀ neg : Bool, mpdSignBytes neg (cp '-') = (if neg then ['-'] else []).map cp := by
    intro neg; cases neg <;> decide
  have hty : ¬ (emptySpec caps).type = cp '%' := by cases caps <;> decide
  have hsp : ∀ (neg : Bool) (name : String) (payload : List Nat), ((d = .inf neg ∧ name = "Infinity" ∧ payload = []) ∨
      ∃ sig p, d = .nan neg sig p ∧ name = (if sig then "sNaN" else "NaN") ∧ payload = if p = 0 then [] else intDigits p) →
      mpdQformatSpec d (emptySpec caps) c = (some ((if neg then ['-'] else []).map cp ++ (name.toList.map cp ++ payload)), []) := by
    intro neg name payload h
    rw [format_special (emptySpec caps) c d neg name payload (by simp [emptySpec]) h]
    simp only [hty, ↓reduceIte, List.append_nil]
    rw [show (emptySpec caps).minWidth = 0 from rfl, layout_zero, show (emptySpec caps).sign = cp '-' from rfl, hs]
  cases d with
  | inf neg =>
    rw [hsp neg "Infinity" [] (.inl ⟨rfl, rfl, rfl⟩)]
    simp [toSci]
  | nan neg sig p =>
    rw [hsp neg _ _ (.inr ⟨sig, p, rfl, rfl, rfl⟩)]
    by_cases hp : p = 0 <;> simp [toSci, hp, intDigits, hf]
  | fin neg co e =>
    rw [format_general (emptySpec caps) c neg co e (by simp [emptySpec]) rfl rfl (by cases caps <;> simp [emptySpec])]
    rw [show (emptySpec caps).minWidth = 0 from rfl, layout_zero, show (emptySpec caps).sign = cp '-' from rfl, hs]
    have ht : (decide ((emptySpec caps).type = cp 'G') : Bool) = caps := by cases caps <;> decide
    rw [ht, ← List.map_append]
    have : (if neg then ['-'] else []) ++ toSci (.fin false co e) caps = toSci (.fin neg co e) caps := by
      simp only [toSci, sciFinite, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
    rw [this]

theorem formatTextExact_proven : FormatTextExact := by
  refine ⟨format_special, format_general, format_fixed, fun W cur d => ?_⟩
  have h := ((cFormatExact_proven W mpdQformatSpec cur d [] .absent).2 rfl (by simp)).2 (by simp)
  have hp : mpdParseFmtStr (cur.capitals != 0) W.locale (fmtCString []) = some (emptySpec (cur.capitals != 0)) := by
    cases (cur.capitals != 0) <;> rfl
  have ha : ∀ c ∈ (toSci d (cur.capitals != 0)).map cp, 0 < c ∧ c < 128 := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact toSci_ascii d _ x hx
  refine ((h.2 _ hp).2.2 (emptySpec (cur.capitals != 0)) rfl).2.1 _ [] (fun c hc => ?_) (by simp) ?_
  · have := ha c hc
    refine ⟨by omega, by omega, ?_⟩
    simp [isSurrogate]; omega
  · rw [flatMap_ascii _ (fun c hc => (ha c hc).2)]
    exact format_empty cur d _

end PyLean.Decimal
