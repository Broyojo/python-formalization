# Review: three proven `_Py_dg_dtoa` entries (2026-12-24)

Scope: statement strength and faithfulness of `dtoa-fixed-keeps-integer-part`,
`pystrtod-e-format-digit-count` and `dtoa-fixed-correct` (lean/PyLean/Binary64.lean),
against CPython 3.15.2 (`vendor/cpython-3.15/Python/dtoa.c`, `Python/pystrtod.c`,
`Objects/floatobject.c`). I only read the code. Nothing was built or run, except
`scripts/check_coverage.py`. Base: main at 4bf60aab.

## Verdicts

| entry | verdict |
|---|---|
| dtoa-fixed-keeps-integer-part | WEAK: it pins termination and `decpt >= 1`, not the digits |
| pystrtod-e-format-digit-count | WEAK: it pins the digit count and padding of `'e'` only |
| dtoa-fixed-correct | SOUND, with one minor gap (it covers only `x.sign = false`) |

The `_Py_dg_dtoa` tsv row is left alone, as instructed. No pystrtod row changes:
see "Rows" below.

## 1. dtoa-fixed-keeps-integer-part: WEAK

Statement (Props4.lean:16): for every finite `x` with `|x| >= 1` and every `0 <= ndigits <= 2147483647`,
there is an `out` with `_Py_dg_dtoa x 3 ndigits = some out` and `1 <= out.decpt`.

- Lean vs English: they match. The hypotheses are the documented `|x| >= 1` and the C `int`
  range. `ndigits` runs over the whole non-negative `int` range, not only up to the clamp,
  so the clamp at dtoa.c:2385-2388 is exercised, not assumed. Negative `x` is included.
- Wrong functions:
  - Fails: a dtoa that runs out of fuel (`none` fails the `some` conjunct).
  - Fails: `decpt = k` (k one too small): at `x = 1.0, ndigits = 0` it gives 0.
  - Fails: the 3.14.7 wrap of `ndigits + k + 1`: `ilim <= 0` takes `no_digits` with
    `k = -1 - ndigits`, so `decpt < 1`.
  - Passes: round half up.
  - Passes: an uncorrected k that is one too large (`decpt` one too high).
  - Passes: the constant `some {digits := "1", decpt := 1}`.

  By the AGENTS.md test, the statement on its own pins termination and the absence of a
  wrap, nothing about the digits. It is a useful regression guard for the
  `ndigits > 323` range, which `dtoa-fixed-correct` does not reach, but it should not be
  counted as coverage of `_Py_dg_dtoa` by itself.
- Mirror: see section 4. The proof (DtoaTerm.lean:784, `dtoa_mode3_some`, `fixedKeeps_core`)
  goes through the real model. It does not abstract the function away.

## 2. pystrtod-e-format-digit-count: WEAK

Statement (Props4.lean:70): for every finite `x` and every natural number `p <= precisionMax`,
`(PyOS_double_to_string x 'e' p {}).map mantissaDigits = some (p + 1)`.

- Lean vs English: they match. `p : Nat` with `p <= INT_MAX - 1024` is exactly what 3.15.2
  accepts (pystrtod.c:1246-1251). `'%' % x` passes flags 0 (unicode_format.c:134-152).
  The Lean `PyOS_double_to_string` is the body after the guard. With `p` in range, the
  guard is the identity: `pystrtod-precision-guard` proves this.
- Wrong functions:
  - Fails: no zero padding (`'%.3e' % 1.0` gives `'1e+00'`, 1 digit).
  - Fails: padding to `p` instead of `p + 1`.
  - Fails: dropping the `precision++` of pystrtod.c:1263 (`p` digits).
  - Fails: a k one too small in the quick path (`L = 10` is written as `':'`, which is not
    counted, so only `p` digits).
  - Fails: a dtoa that runs out of fuel (`none`).
  - Passes: round half up (`'%.0e' % 2.5` would be `'3e+00'`, still 1 digit).
  - Passes: a k one too large (leading `0`, still `p + 1` digits).
  - Passes: a dtoa that always returns `"0"`.

  So the theorem pins the shape of the `'e'` output and nothing about its value.
- Other limits: only the code `'e'` and flags `{}`. The proof of `eformat_of_dtoa`
  actually holds for any flags and for `upper`, but the statement does not use this.
  The `'E'`, `'f'`, `'g'` and `'r'` arms of both functions, and the inf/nan branch, are
  not touched.
- Item (4), does it unfold the bodies faithfully? Yes, on the `'e'` path. `eFormatDigitCount_proven`
  unfolds the Lean `PyOS_double_to_string`: the `'e'` arm with `wrap32 (p + 1)` (pystrtod.c:1261-1264).
  `eformat_of_dtoa` unfolds `format_float_short`. Each step mirrors the C:
  - `use_exp` and `vdigits_end = precision` (:1095-1098)
  - `exp = decpt - 1; decpt = 1` (:1125-1128)
  - `vdigits_start` and the clamp of `vdigits_end` (:1131-1135)
  - the sign (:1167-1170)
  - the left, middle and right pieces (:1174-1211)
  - the trailing-dot removal (:1214-1215)
  - `float_strings[OFS_E][0]` and `%+.02d` (:1218-1222)

  The model also has the `no_negative_zero` test (:1015-1018) and the inf/nan branch
  (:1020-1064).
- Mirror gaps (not reachable from Python): the Lean `PyOS_double_to_string` returns `none`
  for `'r'` with a nonzero precision and for an unknown code. In C, both are
  `PyErr_BadInternalCall` (:1291-1299). In Lean, the same `none` also means that the
  model's fuel ran out. A NULL from `PyMem_Malloc` (MemoryError) is not modelled.

## 3. dtoa-fixed-correct: SOUND

Statement (OpenProps.lean:54): for every finite `x` with `x.sign = false` and
`-308 <= ndigits <= 323`:
- the call returns;
- every character is an ASCII digit;
- `digitsValue out = M * 10^-ndigits`, where `IsRoundHalfEven (x * 10^ndigits) M`.

- The range `-308..323` is exactly what `float___round___impl` passes on to `double_round`.
  At floatobject.c:1053-1063, NDIGITS_MAX is `(int)(1074 * 0.30103) = 323` and NDIGITS_MIN
  is `-(int)(1025 * 0.30103) = -308`.
- `IsRoundHalfEven` (|q - M| <= 1/2, and M is even at a tie) determines `M` uniquely.
  `digitsValue` reads `0.d1d2... * 10^decpt`.
- Minor gap: the hypothesis `x.sign = false` is not in the English statement, and
  `double_round` also passes negative `x`. The model strips the sign at dtoa.c:2251-2258
  before anything else, so the negative case is not the interesting one. Still, the
  theorem says nothing for it. Suggested fix: restate over `x.abs`, or `|x|`.
- `decpt` is not pinned when the digit string is empty (`no_digits`, `k = -1 - ndigits`),
  because the value is 0 whatever `decpt` is. `double_round` does not depend on it.
- Wrong functions, all of which fail:
  - round half up (2.5, ndigits 0 gives 3, which is odd at a tie)
  - truncation (0.96, ndigits 1 gives 0.9)
  - a missing carry in `roundoff`/`bump_up` (`':'`, or the wrong value)
  - `decpt = k` instead of `k + 1` (1.0, ndigits 0 reads 0.1)
  - a k one too large without the `k_check` fix-up (a value 10 times too large)
  - exact digits without rounding (not a multiple of `10^-ndigits`)
  - a dtoa that runs out of fuel (`none`)
  - a constant output
- Proof structure: `dtoaFixedCorrect_of_quick` (DtoaFixed.lean:957) plus `DtoaQuickRounds`
  (DtoaQuickRound.lean:1444). `DtoaQuickRounds` is conditional only on the quick path
  returning; when it does not, the model falls through to `bigPath`, which DtoaFixed.lean
  proves. So every path of mode 3 is covered.

## 4. The `_Py_dg_dtoa` model (Dtoa.lean:246) against dtoa.c:2197-2814, modes 2 and 3

I checked these parts line by line:
- the sign strip and the inf/nan/zero returns (:2251-2272)
- `d2b`, `d2` for normal and subnormal doubles (Frac_mask1 = Frac_mask and Exp_11 = Exp_1, :247-251), and `i`
- `ds` (left-associated as in C, with correctly rounded constants)
- `k = floor(ds)` and the `tens[k]` check
- `b2, s2, b5, s5`
- `ilim` and `ilim1` in mode 2 (:2368-2375) and in mode 3 with the clamp (:2376-2393)
- the quick path:
  - the condition (:2401)
  - the `k > 0` scaling with Bletch and `bigtens[n_bigtens-1]` (:2410-2425), and `k < 0` (:2426-2433). Up to 5 bigtens bits suffice because `j < 16` after the Bletch mask and `j <= 20` for `k < 0`.
  - the `k_check` step and its `fast_failed` (:2434-2441)
  - `eps` and its `word0` shift (:2442-2443)
  - `ilim == 0` (:2444-2452)
  - the "generate ilim digits" loop, with `ilim = i` when `u - L == 0` (:2472-2490)
  - the `fast_failed` restore of `u`, `k` and `ilim` (:2492-2497)
- the small-integer branch (:2501-2541)
- `bump_up`: when every digit is a nine, `*s = '0'` then `++` gives `'1'` and `k++` (:2520-2527)
- the bignum path (:2543-2787):
  - `pow5mult` of `b` and `S` in the non-leftright case
  - `spec_case`, which is only in mode 0
  - `dshift` and the two `lshift`s
  - the `k_check` fix-up (:2631-2642)
  - the fcvt `no_digits` and `one_digit` cases (:2645-2663)
  - the fixed digit loop (:2756-2766)
  - `roundoff` and the zero strip (:2768-2787)
- `finish` sets `decpt = k + 1`, as at `ret1`

I found no divergence on any path these three entries use. Two small, harmless
differences:
- The model writes `48 + L.toNat`, where C writes `'0' + (int)L`. They differ only for
  `L < 0`, which no proven path reaches (each proof shows `0 <= L <= 9`).
- The leftright quick path (modes 1, 4, 5) is not modelled. That is stated, and CPython
  never calls it.

### Citations

- Correct: Dtoa.lean `_Py_dg_dtoa` dtoa.c:2197-2814 (2197 `char *`, 2814 `}`; the tsv
  says 2198, the name line). Also correct:
  - the quick path :2401-2497, `quickScale` :2410-2433, `quickDigits` :2474-2490
  - `smallIntDigits` :2510-2539, the small-int branch :2501-2541
  - `dtoaBig` :2543-2787, `fixedDigits` :2756-2787
  - `mode3Limits` :2385-2393, the clamp :2385-2388
  - the k estimate :2274-2330, `ds` :2320-2321
  - `bump_up` :2520-2528, `roundoff` :2775-2782
  - the `PyOS_double_to_string` body :1253-1308, `precision++` :1263, the guard :1246-1251
  - `format_float_short` :984-1234, `DOUBLE_TO_STRING_PRECISION_MAX` :404-411
  - the registry note citations of keeps-integer-part (:2434-2441, :2444-2452, :2504-2509,
    :2645-2663, :2756-2766)

Wrong (first or last line, all in 3.15.2):

| file:line | cites | actual |
|---|---|---|
| EFormat.lean:8 | `vend = precision` for 'e' at pystrtod.c:1110-1112; zero runs :1174-1192 | :1095-1098 (1110-1112 is the 'r' comment); the padding is :1174-1211 (the right zeros are :1200-1211) |
| EFormat.lean:151 (doc of `eformat_of_dtoa`) | pystrtod.c:1101-1104 `use_exp`/`vdigits_end`; pad :1155-1195 | :1095-1098; :1174-1211 |
| EFormatProof.lean:10 | `precision + 1` in mode 2 at pystrtod.c:1266-1271 | :1261-1264 (1266-1271 is the 'F'/'f' arm); the call is :1302-1307 |
| DtoaFixed.lean:17, :616; registry note of dtoa-fixed-correct | `k_check` fix-up :2625-2633; no-digit/one-digit :2635-2645 | :2631-2642; :2645-2663 |
| DtoaTerm.lean:483 | `S = pow5mult(S, s5)` :2557-2558; `dshift`... :2616-2624 | :2585-2592; :2617-2630 |
| DtoaMode2.lean:4 | mode 2 `ilim` :2364-2370 | :2368-2375 |
| DtoaMode2.lean:10 | `b *= 5**-k` :2543-2556 | :2561-2584 (non-leftright :2578-2582) |
| DtoaMode2.lean:250 | `b2,s2,b5,s5` :2332-2353 | :2331-2349 |
| DtoaQuick.lean:141 | bigtens multiplications :2415-2418 | :2419-2423 (2415-2418 is the Bletch division) |
| DtoaQuick.lean:657-658 | `10 * w` at :2479 and `u *= 10.` at :2399 | :2475 (loop header; 2479 is `*s++`) and :2439 (2399 is blank) |
| DtoaQuickRound.lean:17, :758 | `eps` :2441-2442 and :2473 | :2442-2443 and :2474 |
| DtoaQuickRound.lean:996, :1018 | `u -= 5; if (u > eps)` :2445-2447; `u < -eps` :2448 | :2446-2448; :2449 |
| DtoaK.lean:279, :474, :514, :572, :625 | the subnormal part :2311-2314, :2313-2314, :2311-2312, :2311 | :2312-2316, :2315-2316, :2312-2314, :2312 |

No `@3.14.7` citations remain in these files.

## Rows

- `format_float_short` (pystrtod.c:985-1234, tsv `todo`): this entry is its only cover.
  - MIRROR: yes.
  - PROPERTY: no. Only the digit count of `'e'` with flags `{}` is pinned. A
    `format_float_short` that gets `'f'`, `'g'`, `'r'`, the signs, `add_dot_0` or `alt`
    wrong passes, and so does one that prints `0.000e+00` for every `x`.
  - Verdict HOLLOW. Left at `todo`.
- `PyOS_double_to_string` (pystrtod.c:1237-1308, tsv `modelled` via `pystrtod-precision-guard`).
  - With this entry, the guard and the `'e'` arm are pinned.
  - A version that sends `'f'` to mode 2, drops the `'g'` precision 0 -> 1, or ignores the
    uppercase `float_strings` passes both theorems.
  - Verdict HOLLOW (PROPERTY no). I left the status alone and did not write a review tsv,
    since only FAITHFUL rows were in scope for this change. It should be rechecked in a
    full review of Python/pystrtod.c.
- What would make them FAITHFUL:
  - an `'f'` theorem: `'%.{p}f' % x` is the half-even rounding, from `dtoa-fixed-correct`
    plus the `'f'` padding;
  - `'g'` with precision 0 equals `'g'` with precision 1;
  - `'E'` is `'e'` with `E`/`INF`/`NAN`;
  - the `'e'` value, not only the count: the mode-2 digits are the half-even rounding to
    `p + 1` significant digits.
