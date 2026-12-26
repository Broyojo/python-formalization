import PyLean.Registry
import PyLean.CoreLibs.Misc.Numbers.EffWrong

/-! Registry entries of `Eff.lean`: the mixins of Lib/numbers.py over operators that may return any object and raise. -/

namespace PyLean.CoreLibs.Misc

open PyLean.Registry

def numbersEffEntries : List Entry := [
  { id := "misc-numbers-bool-any", pyFile := "Lib/numbers.py", pyFns := ["Complex.__bool__"]
    statement := "Complex.__bool__ returns self != 0 for operators that do anything. A class with its own __ne__: its result, whatever object it is. Otherwise __eq__(0) is called and its result tested for truth and negated. NotImplemented is answered by int.__ne__(0, self), then by identity. An exception of __ne__, of __eq__ or of the truth test is the outcome. bool(self) is that result when it is a bool and a TypeError naming both types otherwise."
    source := "docstring \"True if self != 0. Called for bool(self).\", Lib/numbers.py:74-76; Objects/object.c:1048-1094, Objects/typeobject.c:7590-7610, 10903-10944"
    status := .proven, prop := ``Numbers.Eff.ComplexBoolBody, thm := some ``Numbers.Eff.complexBoolBody_proven },
  { id := "misc-numbers-sub-any", pyFile := "Lib/numbers.py", pyFns := ["Complex.__sub__"]
    statement := "Complex.__sub__(self, other) calls unary - on other, then + with self on the left and that result on the right. An exception of -, a missing __neg__ (TypeError) included, is the outcome with no + called; otherwise the outcome is that of +, object or exception."
    source := "docstring \"self - other\", Lib/numbers.py:116-118"
    status := .proven, prop := ``Numbers.Eff.ComplexSubBody, thm := some ``Numbers.Eff.complexSubBody_proven },
  { id := "misc-numbers-rsub-any", pyFile := "Lib/numbers.py", pyFns := ["Complex.__rsub__"]
    statement := "Complex.__rsub__(self, other) calls unary - on self, then + with that result on the left and other on the right, so __add__ of -self is asked first. The outcome is that of the first operator that raises, or the object that + gives."
    source := "docstring \"other - self\", Lib/numbers.py:120-122"
    status := .proven, prop := ``Numbers.Eff.ComplexRsubBody, thm := some ``Numbers.Eff.complexRsubBody_proven },
  { id := "misc-numbers-complex-any", pyFile := "Lib/numbers.py", pyFns := ["Real.__complex__"]
    statement := "Real.__complex__ returns (x, 0.0) for x = float(self), x a nan, an infinity or -0.0 included. Every exception of float(self) is the outcome: one of __float__, the TypeError for a result that is no float, the DeprecationWarning for a float subclass under an error filter."
    source := "docstring \"complex(self) == complex(float(self), 0)\", Lib/numbers.py:271-273; Objects/abstract.c:1601-1658"
    status := .proven, prop := ``Numbers.Eff.RealComplexBody, thm := some ``Numbers.Eff.realComplexBody_proven },
  { id := "misc-numbers-real-any", pyFile := "Lib/numbers.py", pyFns := ["Real.real"]
    statement := "Real.real is +self: type(self).__pos__ is called once and its result, that very object, or its exception is the outcome; without a __pos__ it is a TypeError. So it is self only when __pos__ returns self."
    source := "docstring \"Real numbers are their real component.\", Lib/numbers.py:275-278; Objects/abstract.c:1374-1392"
    status := .proven, prop := ``Numbers.Eff.RealRealBody, thm := some ``Numbers.Eff.realRealBody_proven },
  { id := "misc-numbers-conjugate-any", pyFile := "Lib/numbers.py", pyFns := ["Real.conjugate"]
    statement := "Real.conjugate() is +self: type(self).__pos__ is called once and its result, that very object, or its exception is the outcome; without a __pos__ it is a TypeError."
    source := "docstring \"Conjugate is a no-op for Reals.\", Lib/numbers.py:285-287; Objects/abstract.c:1374-1392"
    status := .proven, prop := ``Numbers.Eff.RealConjugateBody, thm := some ``Numbers.Eff.realConjugateBody_proven },
  { id := "misc-numbers-numerator-any", pyFile := "Lib/numbers.py", pyFns := ["Integral.numerator"]
    statement := "Integral.numerator is +self: type(self).__pos__ is called once and its result, that very object, or its exception is the outcome; without a __pos__ it is a TypeError."
    source := "docstring \"Integers are their own numerators.\", Lib/numbers.py:417-420; Objects/abstract.c:1374-1392"
    status := .proven, prop := ``Numbers.Eff.IntegralNumeratorBody, thm := some ``Numbers.Eff.integralNumeratorBody_proven },
  { id := "misc-numbers-rational-float-any", pyFile := "Lib/numbers.py", pyFns := ["Rational.__float__"]
    statement := "Rational.__float__ reads numerator, takes int() of it, reads denominator, takes int() of it, in that order, the first exception being the outcome, and returns the quotient of the two exact ints: correctly rounded, also when neither int fits in a float; ZeroDivisionError for a denominator 0; OverflowError when the quotient rounds past the largest double."
    source := "docstring \"float(self) = self.numerator / self.denominator\", Lib/numbers.py:317-325; Objects/abstract.c:1518-1599"
    status := .proven, prop := ``Numbers.Eff.RationalFloatBody, thm := some ``Numbers.Eff.rationalFloatBody_proven
    notes := "The quotient of two ints is taken from the specification of long_true_divide, which longobj-true-divide-rounds proves of the C code." },
  { id := "misc-numbers-index-any", pyFile := "Lib/numbers.py", pyFns := ["Integral.__index__"]
    statement := "Integral.__index__ is int(self): the exact int that __int__ returns; for an instance of a strict int subclass, a bool too, its value with a DeprecationWarning, which an error filter turns into the outcome; a TypeError naming both types for any other result; and any exception of __int__."
    source := "docstring \"Called whenever an index is needed, such as in slicing\", Lib/numbers.py:342-344; Objects/abstract.c:1518-1599"
    status := .proven, prop := ``Numbers.Eff.IntegralIndexBody, thm := some ``Numbers.Eff.integralIndexBody_proven },
  { id := "misc-numbers-integral-float-any", pyFile := "Lib/numbers.py", pyFns := ["Integral.__float__"]
    statement := "Integral.__float__ is float(int(self)): each exception of int(self) is the outcome; otherwise the double nearest to that int, ties to even, or OverflowError(\"int too large to convert to float\") when it rounds past the largest double."
    source := "docstring \"float(self) == float(int(self))\", Lib/numbers.py:413-415; Objects/longobject.c:3567-3596"
    status := .proven, prop := ``Numbers.Eff.IntegralFloatBody, thm := some ``Numbers.Eff.integralFloatBody_proven }
]

end PyLean.CoreLibs.Misc
