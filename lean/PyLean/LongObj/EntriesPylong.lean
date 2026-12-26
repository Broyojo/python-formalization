import PyLean.Registry
import PyLean.LongObj.PylongWrong

/-! Registry entries of `Lib/_pylong.py` for the bodies of `PylongBodies.lean`. -/

namespace PyLean.LongObj

open PyLean PyLean.Registry PyLean.MathInt

def entriesPylong : List Entry := [
  { id := "longobj-pylong-powers-any", pyFile := "Lib/_pylong.py", pyFns := ["compute_powers"]
    statement := "compute_powers(w, base, more_than, need_hi=, show=), for a base of any type whose * and ** can raise: when they give the powers of base, the result is the dict {k: base**k}, in increasing order, for exactly the exponents k that the callers' recursion asks for, and no other key: k is x >> 1, or x - (x >> 1) with need_hi, for every width x > more_than that halving into x >> 1 and x - (x >> 1) reaches from w. An exception is one of a * or a **; no assertion of the function fails. Without show nothing is printed; with it there is one line 'how at k needed' or 'how at k extra' for each power computed, in increasing order, where how is '* base' when k-1 is there, else 'square' or 'square * base' when k >> 1 is, else 'pow'."
    source := "Lib/_pylong.py:22-56 (comment above the function), :57-131", status := .proven
    prop := ``ComputePowersAny, thm := some ``computePowersAny_proven
    notes := "PylongBodies.lean. Scope: w and more_than are non-negative ints, as in every call; the order in which ws.pop() takes elements does not matter for the result (cpWork takes the head). What was printed before an exception is mirrored and in the difftest, not in the statement. Wrong functions refuted (PylongWrong.lean): prints without show, need_hi ignored, the smallest exponent missing. Difftest fn cps: int, Decimal and an object whose operators raise." },
  { id := "longobj-pylong-powers-kinds", pyFile := "Lib/_pylong.py", pyFns := ["compute_powers"]
    statement := "The powers of an int and of a finite Decimal (2, 256 and 1/256 in the callers) in the unbounded context satisfy what longobj-pylong-powers-any asks of * and **: base**n * base == base**(n+1) and base**n * base**n == base**(n+n), sign and exponent of the Decimal included."
    source := "the callers at Lib/_pylong.py:167, :208, :246, :366-367", status := .proven
    prop := ``ComputePowersKinds, thm := some ``computePowersKinds_proven
    notes := "Decimal arithmetic as in Pylong.lean: exact at MAX_PREC." },
  { id := "longobj-pylong-decimal-any", pyFile := "Lib/_pylong.py", pyFns := ["int_to_decimal_string"]
    statement := "int_to_decimal_string(n) for every int n, with and without the C _decimal, and for a str that gives the decimal digits of a non-negative int or raises E, whichever at any int. With _decimal and more than 450000 bits the result is the decimal text of n and str is not called on an int. In all other cases str is called on pieces of |n|, cut at 10**(w >> 1) from the estimated width w down to 1000 digits: the result is the decimal text of n, without leading zeros and with the sign, when str answers on all of them, and E when it raises on one."
    source := "int_to_decimal_string docstring, Lib/_pylong.py:178-221", status := .proven
    prop := ``IntToDecimalStringAny, thm := some ``intToDecimalStringAny_proven
    notes := "PylongBodies.lean. The estimate int(w * 0.3010299956639812 + 1) is computed in binary64 (digitGuess), with no bound on w: a guess that is too small only makes the top piece longer. pieces is the list of the cuts. Wrong functions refuted (PylongWrong.lean): the Decimal path without the C _decimal, an exception of str dropped, no sign. Difftest fn itdsb and guess, with and without the C _decimal." },
  { id := "longobj-pylong-decimal-limit", pyFile := "Lib/_pylong.py", pyFns := ["int_to_decimal_string"]
    statement := "int_to_decimal_string(n) with the real str at every digit limit that sys.set_int_max_str_digits takes: the result is the decimal text of n or the ValueError of the limit. It is the text when there is no limit, when n has no more digits than the limit, or on the Decimal path; and elsewhere it is the error exactly when str raises it on one of the pieces, which needs a limit below about 1000 digits, or a piece past it."
    source := "Lib/_pylong.py:178-221; sys.set_int_max_str_digits docs", status := .proven
    prop := ``IntToDecimalStringLimit, thm := some ``intToDecimalStringLimit_proven
    notes := "str is longToDecimalString, whose result at every limit is longToDecimalString_eq. str(int) checks the limit itself before it calls this function, so a direct call at a low limit gives digits that str(int) would refuse. Type invariant: the limit is 0 or at least 640." },
  { id := "longobj-pylong-int2digits", pyFile := "Lib/_pylong.py", pyFns := ["_int2digits"]
    statement := "_int2digits(a, n) for a >= 0 and n >= 1: digit i of the list is a // 2**(i*n) % 2**n, all digits are below 2**n, their value in base 2**n is a, the last one is not zero, and the list is empty exactly for a == 0."
    source := "_int2digits docstring, Lib/_pylong.py:465-475", status := .proven
    prop := ``Int2DigitsExact, thm := some ``int2DigitsExact_proven
    notes := "a >= 0 is documented; n >= 1 is the bit length of a divisor above 0 (:515), and there is no base 2**0. Wrong functions refuted (PylongWrong.lean): one zero digit more at the top, [0] for 0, the highest digit first, a as the only digit. Difftest fn i2d." },
  { id := "longobj-pylong-int-divmod", pyFile := "Lib/_pylong.py", pyFns := ["int_divmod", "_divmod_pos"]
    statement := "int_divmod(a, b) for all ints a and b: ZeroDivisionError('division by zero') for b == 0, and else the pair (a // b, a % b): q*b + r == a, with 0 <= r < b for b > 0 and b < r <= 0 for b < 0."
    source := "int_divmod docstring (replacement for divmod), Lib/_pylong.py:528-541; stdtypes: divmod", status := .proven
    prop := ``IntDivmodExact, thm := some ``intDivmodExact_proven
    notes := "PylongBodies.lean intDivmod: the four branches, the calls of itself with (-a, -b) and (~a, b), and _divmod_pos as divmodPos, the mirror of longobj-pylong-divmod. Wrong functions refuted (PylongWrong.lean): no check of b == 0, truncation, the sign of r kept for b < 0. Difftest fn idm." }
]

end PyLean.LongObj
