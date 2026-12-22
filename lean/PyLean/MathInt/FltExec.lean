import PyLean.MathInt.CmathModel
import PyLean.MathInt.FltLemmas

/-!
# `math_exec`, Modules/mathmodule.c:2998-3045 (CPython 3.15.2)

New in 3.15 (against 3.14.7, mathmodule.c:4099-4119): after the five float constants the module
imports `_math_integer`, copies `comb`, `factorial`, `gcd`, `isqrt`, `lcm`, `perm` from it,
registers it as `math.integer` in `sys.modules` and adds it as the attribute `integer`.

Inputs that can fail: `PyImport_ImportModule("_math_integer")` (:3019-3022; it returns whatever
`sys.modules['_math_integer']` already holds, so a planted module is possible),
`PyObject_GetAttrString(intmath, name)` for each copied name (:3023-3036; `PyModule_Add` with the
NULL it returns gives -1 and keeps the `AttributeError`), and
`_PyImport_SetModuleString("math.integer", intmath)` (:3037-3040, `PyMapping_SetItemString` on the
interpreter's modules dict, Python/import.c:248-254; it overwrites an existing entry).

Scope: `PyModule_Add` and `PyFloat_FromDouble` failing (allocation) are not modelled. `INFINITY`
and `fabs(Py_NAN)` are `+inf` and a NaN with the sign bit clear. The module object is modelled by
identity: `.intmathModule` is the one object `PyImport_ImportModule` returned.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64 PyLean.Binary64.F64

/-- An attribute `math_exec` adds: a float, the attribute of `_math_integer` with that name, or
the `_math_integer` module itself. -/
inductive MathAttr where
  | float (f : F64)
  | fromIntmath (name : String)
  | intmathModule
  deriving DecidableEq

/-- The names `IMPORT_FROM_INTMATH` copies, mathmodule.c:3031-3036. -/
def intmathNames : List String := ["comb", "factorial", "gcd", "isqrt", "lcm", "perm"]

/-- What a successful `math_exec` did: the attributes it added to the module, in order, and the
entries it stored in `sys.modules`. -/
structure MathExecOut where
  attrs : List (String × MathAttr)
  sysModules : List (String × MathAttr)
  deriving DecidableEq

/-- `math_exec`, mathmodule.c:2998-3045. `imp` is the outcome of
`PyImport_ImportModule("_math_integer")` (:3019-3022), `getAttr n` that of
`PyObject_GetAttrString(intmath, n)` (:3023-3029), `setMod` that of
`_PyImport_SetModuleString("math.integer", intmath)` (:3037-3040). -/
def math_exec (imp : Py Unit) (getAttr : String → Py Unit) (setMod : Py Unit) : Py MathExecOut := do
  let consts : List (String × MathAttr) :=
    [("pi", .float cPi), ("e", .float cE), ("tau", .float cTau), ("inf", .float cInf),
     ("nan", .float (F64.abs F64.qnan))]
  imp
  for n in intmathNames do
    getAttr n
  setMod
  pure ⟨consts ++ intmathNames.map (fun n => (n, .fromIntmath n)) ++ [("integer", .intmathModule)],
    [("math.integer", .intmathModule)]⟩

/-- `import math` (`math_exec`):

* if importing `_math_integer` raises, so does `import math`; otherwise, if getting one of
  `comb`, `factorial`, `gcd`, `isqrt`, `lcm`, `perm` from it raises, the first such error in that
  order (`List.mapM`); otherwise, if storing `sys.modules['math.integer']` raises, that error;
* otherwise the module gets `pi`, `e`, `tau`, `inf`, `nan`, `comb`, `factorial`, `gcd`, `isqrt`,
  `lcm`, `perm`, `integer` in that order, `integer` being the `_math_integer` module, and
  `sys.modules['math.integer']` is set to that same module (so `import math.integer` works);
* `pi`, `e` and `tau` are the doubles any rational within `10**-17` of the C literals
  `Py_MATH_PI`, `Py_MATH_E` and `Py_MATH_TAU` (Include/pymath.h:15, :24, :29) rounds to (so the
  `long double` `Py_MATH_TAU` rounds to the same double), `884279719003555 / 2**48`,
  `6121026514868073 / 2**51` and `884279719003555 / 2**47`; `tau` is exactly `2 * pi`; `inf` is
  `+inf`; and `nan` is a NaN with the sign bit clear. -/
def MathExecWhole : Prop :=
  (∀ e g s, math_exec (.error e) g s = .error e) ∧
  (∀ g s e, intmathNames.mapM g = .error e → math_exec (.ok ()) g s = .error e) ∧
  (∀ g e, (∀ n ∈ intmathNames, g n = .ok ()) → math_exec (.ok ()) g (.error e) = .error e) ∧
  ∃ pi e tau inf nan, ∀ g, (∀ n ∈ intmathNames, g n = .ok ()) →
    math_exec (.ok ()) g (.ok ()) = .ok
      ⟨[("pi", .float pi), ("e", .float e), ("tau", .float tau), ("inf", .float inf),
        ("nan", .float nan), ("comb", .fromIntmath "comb"), ("factorial", .fromIntmath "factorial"),
        ("gcd", .fromIntmath "gcd"), ("isqrt", .fromIntmath "isqrt"), ("lcm", .fromIntmath "lcm"),
        ("perm", .fromIntmath "perm"), ("integer", .intmathModule)],
       [("math.integer", .intmathModule)]⟩ ∧
    (∀ q : Rat, Rat.abs (q - 314159265358979323846 / 10 ^ 20) ≤ 1 / 10 ^ 17 →
      (F64.ofRat q).isFinite = true ∧ (F64.ofRat q).toRat = pi.toRat) ∧
    (∀ q : Rat, Rat.abs (q - 27182818284590452354 / 10 ^ 19) ≤ 1 / 10 ^ 17 →
      (F64.ofRat q).isFinite = true ∧ (F64.ofRat q).toRat = e.toRat) ∧
    (∀ q : Rat, Rat.abs (q - 62831853071795864769252867665590057683943 / 10 ^ 40) ≤ 1 / 10 ^ 17 →
      (F64.ofRat q).isFinite = true ∧ (F64.ofRat q).toRat = tau.toRat) ∧
    pi.isFinite = true ∧ e.isFinite = true ∧ tau.isFinite = true ∧
    pi.toRat = 884279719003555 / 2 ^ 48 ∧ e.toRat = 6121026514868073 / 2 ^ 51 ∧
    tau.toRat = 2 * pi.toRat ∧
    inf.isInf = true ∧ inf.sign = false ∧ nan.isNaN = true ∧ nan.sign = false

/-- Every rational in `[lo, hi]` rounds to `c` when both ends do. -/
theorem ofRat_squeeze {lo hi q : Rat} {c : F64} (h1 : lo ≤ q) (h2 : q ≤ hi)
    (fl : (F64.ofRat lo).isFinite = true) (fh : (F64.ofRat hi).isFinite = true)
    (el : (F64.ofRat lo).toRat = c.toRat) (eh : (F64.ofRat hi).toRat = c.toRat) :
    (F64.ofRat q).isFinite = true ∧ (F64.ofRat q).toRat = c.toRat := by
  have fq : (F64.ofRat q).isFinite = true := by
    rw [ofRat_isFinite] at fl fh ⊢
    simp only [Rat.abs] at fl fh ⊢
    split at fl <;> split at fh <;> split <;> grind
  have a := ofRat_mono h1 fl fq
  have b := ofRat_mono h2 fq fh
  exact ⟨fq, by grind⟩

theorem mathExecWhole_proven : MathExecWhole := by
  refine ⟨fun e g s => rfl, fun g s e h => ?_, fun g e h => ?_, cPi, cE, cTau, cInf,
    F64.abs F64.qnan, fun g h => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [intmathNames, List.mapM_cons, List.mapM_nil, bind, Except.bind, pure,
      Except.pure] at h
    simp only [math_exec, intmathNames, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure,
      Except.pure]
    revert h
    cases g "comb" <;> cases g "factorial" <;> cases g "gcd" <;> cases g "isqrt" <;>
      cases g "lcm" <;> cases g "perm" <;> intro h <;> cases h <;> rfl
  · simp only [intmathNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [math_exec, intmathNames, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure,
      Except.pure, h1, h2, h3, h4, h5, h6]
  · simp only [intmathNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [math_exec, intmathNames, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure,
      Except.pure, h1, h2, h3, h4, h5, h6]
    rfl
  · intro q hq
    simp only [Rat.abs] at hq
    apply ofRat_squeeze (lo := 314159265358979323846 / 10 ^ 20 - 1 / 10 ^ 17)
      (hi := 314159265358979323846 / 10 ^ 20 + 1 / 10 ^ 17) (by split at hq <;> grind)
      (by split at hq <;> grind) <;> decide +kernel
  · intro q hq
    simp only [Rat.abs] at hq
    apply ofRat_squeeze (lo := 27182818284590452354 / 10 ^ 19 - 1 / 10 ^ 17)
      (hi := 27182818284590452354 / 10 ^ 19 + 1 / 10 ^ 17) (by split at hq <;> grind)
      (by split at hq <;> grind) <;> decide +kernel
  · intro q hq
    simp only [Rat.abs] at hq
    apply ofRat_squeeze (lo := 62831853071795864769252867665590057683943 / 10 ^ 40 - 1 / 10 ^ 17)
      (hi := 62831853071795864769252867665590057683943 / 10 ^ 40 + 1 / 10 ^ 17)
      (by split at hq <;> grind) (by split at hq <;> grind) <;> decide +kernel
  · decide +kernel

end PyLean.MathInt
