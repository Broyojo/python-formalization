import PyLean.UnicodeObj.FormatLocale

/-!
Witnesses for `get_locale_info` (unicode_formatter.c:1021-1081): `format` under locales built with
`localedef` (and hand-written `LC_NUMERIC` files) on CPython 3.15.2, x86-64 glibc, each result as
3.15.2 printed it after `locale.setlocale(locale.LC_NUMERIC, name)` (and `LC_CTYPE` where named).
Each one rejects a wrong `get_locale_info`:
* the C-locale constants for `n` (`format(1234567, 'n')` would be `'1234567'`);
* a uniform grouping by the first size, or by 3 (`'1,234,567'`);
* a grouping byte read as unsigned (`\x02\xc8\x01` would group by 200 and give `'12345,67'` only by
  accident; the 203-digit case of `FormatGroupLocale.lean` separates them);
* the decimal point and separator taken as one byte (`'ab'`, `'..'`);
* decoding in the current `LC_CTYPE` only (`x_bad` under an `LC_CTYPE` of Latin-1 still fails, since
  `_Py_GetLocaleconvNumeric` switches to the `LC_NUMERIC` locale's UTF-8);
* decoding errors swallowed or reaching `d` (`format(1234567, 'd')` is `'1234567'` under `x_bad`).
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

/-- Decoding that accepts ASCII only (strict UTF-8 on these fields, which are ASCII or `\xa0`). -/
def decAscii (s : List Nat) : Py Str :=
  match s.find? (· ≥ 128) with
  | none => .ok s
  | some b => .error (.named "UnicodeDecodeError"
      ("'locale' codec can't decode byte 0x" ++ String.ofList (hexDigits2 b) ++
        " in position 0: decoding error"))
where hexDigits2 (b : Nat) : List Char :=
  [Char.ofNat (if b / 16 < 10 then 48 + b / 16 else 87 + b / 16),
   Char.ofNat (if b % 16 < 10 then 48 + b % 16 else 87 + b % 16)]

/-- `g32`: `grouping = "\x03\x02"`, `,` and `.` (as `en_IN.UTF-8`). -/
def envG32 : LocaleEnv :=
  { decimalPoint := [46], thousandsSep := [44], grouping := [3, 2], decCtype := decAscii,
    decNumeric := decAscii }

/-- `x_200`: `grouping = "\x02\xc8\x01"`. -/
def envX200 : LocaleEnv := { envG32 with grouping := [2, 200, 1] }

/-- `x_multi`: decimal point `ab`, separator `..`, `grouping = "\x01\x02\x7f"`. -/
def envMulti : LocaleEnv :=
  { envG32 with decimalPoint := [97, 98], thousandsSep := [46, 46], grouping := [1, 2, 127] }

/-- `x_bad` with `LC_CTYPE` `en_US.UTF-8`: separator `\xa0`, which UTF-8 cannot decode. -/
def envBad : LocaleEnv := { envG32 with thousandsSep := [160], grouping := [3, 3] }

/-- `x_bad` with `LC_CTYPE` `x_badlat` (Latin-1, where `\xa0` decodes): the numeric locale differs,
so `_Py_GetLocaleconvNumeric` decodes in `x_bad`'s UTF-8 anyway. -/
def envBadLat : LocaleEnv :=
  { envBad with numericDiffers := true, decCtype := fun s => .ok s }

/-- `x_badlat` for both categories: Latin-1, `\xa0` decodes to U+00A0. -/
def envLat : LocaleEnv := { envBad with decCtype := fun s => .ok s, decNumeric := fun s => .ok s }

def fmtIntL (env : LocaleEnv) (v : Int) (spec : String) : Py Str :=
  formatLongAdvancedObjL env "int" true (.ok []) (.error .modelFuel) v (lit spec)

def fmtFloatL (env : LocaleEnv) (bits : Nat) (spec : String) : Py Str :=
  formatFloatAdvancedObjL env "float" (.error .modelFuel) (F64.ofBits bits) (lit spec)

theorem witness_n_g32 : fmtIntL envG32 1234567 "n" = .ok (lit "12,34,567") := by decide +kernel

theorem witness_n_g32_pad : fmtIntL envG32 12 "015n" = .ok (lit "00,00,00,00,012") := by
  decide +kernel

theorem witness_n_x200 : fmtIntL envX200 1234567 "n" = .ok (lit "12345,67") := by decide +kernel

theorem witness_n_x200_pad : fmtIntL envX200 12 "012n" = .ok (lit "000000000,12") := by
  decide +kernel

theorem witness_n_multi : fmtIntL envMulti 1234567 "n" = .ok (lit "1234..56..7") := by
  decide +kernel

theorem witness_n_bad : fmtIntL envBad 1234567 "n" = .error (.named "UnicodeDecodeError"
    "'locale' codec can't decode byte 0xa0 in position 0: decoding error") := by decide +kernel

theorem witness_n_bad_lat : fmtIntL envBadLat 1234567 "n" = .error (.named "UnicodeDecodeError"
    "'locale' codec can't decode byte 0xa0 in position 0: decoding error") := by decide +kernel

theorem witness_n_lat : fmtIntL envLat 1234567 "n" = .ok [49, 160, 50, 51, 52, 160, 53, 54, 55] := by
  decide +kernel

theorem witness_d_bad : fmtIntL envBad 1234567 "d" = .ok (lit "1234567") := by decide +kernel

theorem witness_n_float_g32 : fmtFloatL envG32 0x4132d68740000000 ".10n" = .ok (lit "12,34,567.25") := by
  decide +kernel

theorem witness_n_float_multi : fmtFloatL envMulti 0x4132d68740000000 ".9n" =
    .ok (lit "1234..56..7ab25") := by
  decide +kernel

/-- An empty decimal point (C11 rules it out; a hand-written `LC_NUMERIC` file gives it): `fill_number`
does not step over the buffer's `.` (unicode_formatter.c:976-982), so the `.` stays and the last
character is lost: `format(1.25e-85, 'n')` is `'1.25e-8'` on 3.15.2. -/
def envNoDp : LocaleEnv := { envG32 with decimalPoint := [], grouping := [3] }

theorem witness_n_nodp : fmtFloatL envNoDp 0x40934a0000000000 "n" = .ok (lit "1,234.") := by
  decide +kernel

theorem witness_n_nodp_exp : fmtFloatL envNoDp 0x2e4f152bf9f10e90 "n" = .ok (lit "1.25e-8") := by
  decide +kernel

/-! ## `format_complex_internal`

Each rejects a wrong body: a sign forced to `+` when the real part is left out (`' 2j'`); a float's
`.0` added with no type (`'(1+2j)'`, not `'(1.0+2.0j)'`); the real part left out for `-0.0` too
(`'(-0+2j)'`); the padding inside the parentheses (`'***(1+2j)***'`); `=` checked before the `0` fill
(`'0=10'` names zero padding); parentheses with a type (`'+'`, `'.3f'`); a uniform grouping for `n`. -/

def fmtCxL (env : LocaleEnv) (re im : Nat) (spec : String) : Py Str :=
  formatComplexAdvancedObjL env "complex" (.error .modelFuel) (F64.ofBits re) (F64.ofBits im) (lit spec)

def cEnv : LocaleEnv := { envG32 with thousandsSep := [], grouping := [] }

theorem witness_cx_space : fmtCxL cEnv 0 0x4000000000000000 " " = .ok (lit " 2j") := by decide +kernel

theorem witness_cx_prec : fmtCxL cEnv 0x3ff0000000000000 0x4000000000000000 ".3" = .ok (lit "(1+2j)") := by
  decide +kernel

theorem witness_cx_negzero : fmtCxL cEnv 0x8000000000000000 0x4000000000000000 "<" =
    .ok (lit "(-0+2j)") := by decide +kernel

theorem witness_cx_poszero : fmtCxL cEnv 0 0xc000000000000000 "<" = .ok (lit "-2j") := by decide +kernel

theorem witness_cx_center : fmtCxL cEnv 0x3ff0000000000000 0x4000000000000000 "*^12" =
    .ok (lit "***(1+2j)***") := by decide +kernel

theorem witness_cx_right : fmtCxL cEnv 0x3ff0000000000000 0x8000000000000000 ">20.3" =
    .ok (lit "              (1-0j)") := by decide +kernel

theorem witness_cx_plus : fmtCxL cEnv 0x3ff0000000000000 0x4000000000000000 "+" = .ok (lit "(+1+2j)") := by
  decide +kernel

theorem witness_cx_alt : fmtCxL cEnv 0x3ff0000000000000 0x4000000000000000 "#" = .ok (lit "(1.+2.j)") := by
  decide +kernel

theorem witness_cx_f : fmtCxL cEnv 0x3ff8000000000000 0x4000000000000000 ",.2f" = .ok (lit "1.50+2.00j") := by
  decide +kernel

theorem witness_cx_z : fmtCxL cEnv 0x8000000000000000 0x8000000000000000 "z" = .ok (lit "(0+0j)") := by
  decide +kernel

theorem witness_cx_zero_eq : fmtCxL cEnv 0x3ff0000000000000 0x4000000000000000 "0=10" =
    .error (.valueError "Zero padding is not allowed in complex format specifier") := by decide +kernel

theorem witness_cx_eq : fmtCxL cEnv 0x3ff0000000000000 0x4000000000000000 "=10" =
    .error (.valueError "'=' alignment flag is not allowed in complex format specifier") := by
  decide +kernel

theorem witness_cx_n_g32 : fmtCxL envG32 0x4132d68700000000 0xbfe0000000000000 ".10n" =
    .ok (lit "12,34,567-0.5j") := by decide +kernel

theorem witness_cx_n_multi : fmtCxL envMulti 0x40934a0000000000 0x416312cfe0000000 "n" =
    .ok (lit "1..23..4ab5+1e+07j") := by decide +kernel

theorem witness_cx_n_bad : fmtCxL envBad 0x3ff0000000000000 0x4000000000000000 "n" =
    .error (.named "UnicodeDecodeError"
      "'locale' codec can't decode byte 0xa0 in position 0: decoding error") := by decide +kernel

end PyLean.UnicodeObj
