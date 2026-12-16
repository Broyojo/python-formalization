import PyLean.LongObj.ComplexFindings

/-!
The whole of `_Py_c_pow` (`Objects/complexobject.c:310-339`, CPython 3.15.2), for every C
`double` instance, every C library and every incoming `errno`.

The libm calls (`hypot`, `pow`, `atan2`, `exp`, `log`, `cos`, `sin`) are environment
functions (`Libm`): each returns a value and the `errno` it writes, if any. Which values and
which writes a platform gives is not something CPython defines (glibc rounds differently
from macOS and sets `EDOM` for `cos(inf)`, macOS does not), so nothing is assumed about
them. The statement says which calls are made, on which arguments, in which order, how their
results combine, and what `errno` is left: the last write among the calls made, or the
incoming value if none wrote, passed through `_Py_ADJUST_ERANGE2`
(`Include/internal/pycore_pymath.h:45-57`).
-/

namespace PyLean.LongObj.Cplx

open CDouble

/-- The `errno` left by a sequence of libm calls that each write it or not: the last write,
or `e` when none of them wrote. -/
def lastWrite (e : Errno) (ws : List (Option Errno)) : Errno := (ws.filterMap id).getLast?.getD e

theorem foldl_after (ws : List (Option Errno)) (e : Errno) :
    ws.foldl Errno.after e = lastWrite e ws := by
  induction ws generalizing e with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    cases w with
    | none => simp [lastWrite, Errno.after]
    | some x =>
      simp only [lastWrite, Errno.after, List.filterMap_cons, id, List.getLast?_cons]
      cases h : (List.filterMap id ws).getLast? <;> simp

section

variable {R : Type} [CDouble R]

/-- `z ** w` by the polar form, as the comment-free body of `_Py_c_pow` computes it:

* `w == 0` (both parts compare equal to zero, so `-0.0` too): `1+0j`, `errno` untouched,
  whatever the base, NaN included;
* else a zero base: `0j`, and `EDOM` exactly when `w.imag != 0` or `w.real < 0` (a NaN
  `w.imag` is `!= 0`), `errno` untouched otherwise;
* else, with `r = hypot(a)`, `θ = atan2(a.imag, a.real)`:
  `|z ** w| = pow(r, w.real)`, times `exp(-θ * w.imag)` when `w.imag != 0`, and
  `arg(z ** w) = θ * w.real`, plus `w.imag * log(r)` when `w.imag != 0`; the result is
  `|.| * cos(arg) + |.| * sin(arg) j`. `errno` is the last write of the calls made, or the
  incoming one, then: an infinite part makes `0` into `ERANGE` and keeps anything else; with
  no infinite part `ERANGE` becomes `0` and anything else is kept. -/
def cpowSpec (L : Libm R) (a b : Cx R) (e : Errno) : Cx R × Errno :=
  if b.real ==. zero && b.imag ==. zero then (⟨one, zero⟩, e)
  else if a.real ==. zero && a.imag ==. zero then
    (⟨zero, zero⟩, if ne b.imag zero || b.real <. zero then Errno.edom else e)
  else
    let r := L.hypot a.real a.imag
    let p := L.pow r.1 b.real
    let θ := L.atan2 a.imag a.real
    let ex := L.exp ((⊖θ.1) *. b.imag)
    let lg := L.log r.1
    let cplx := ne b.imag zero
    let len := if cplx then p.1 *. ex.1 else p.1
    let arg := if cplx then θ.1 *. b.real +. b.imag *. lg.1 else θ.1 *. b.real
    let co := L.cos arg
    let si := L.sin arg
    let z : Cx R := ⟨len *. co.1, len *. si.1⟩
    let last := lastWrite e ([r.2, p.2, θ.2] ++ (if cplx then [ex.2, lg.2] else []) ++ [co.2, si.2])
    let infPart := z.real ==. inf || z.real ==. ⊖inf || z.imag ==. inf || z.imag ==. ⊖inf
    (z, if infPart then (if last = Errno.ok then Errno.erange else last)
        else if last = Errno.erange then Errno.ok else last)

end

/-- `_Py_c_pow`, complexobject.c:310-339: for every `CDouble` instance (exact binary64 `Dbl`
among them), every C library, every base and exponent and every incoming `errno`, the value
and the `errno` are `cpowSpec`'s. -/
def CPowWhole : Prop :=
  ∀ (R : Type) [CDouble R] (L : Libm R) (a b : Cx R) (e : Errno), c_pow L a b e = cpowSpec L a b e

theorem cPowWhole_proven : CPowWhole := by
  intro R _ L a b e
  unfold c_pow cpowSpec
  split
  · rfl
  · split
    · rfl
    · simp only [← foldl_after]
      cases hc : ne b.imag zero
      · simp [adjustERange2, List.foldl]
      · simp [adjustERange2, List.foldl]

/-! ### Witnesses against wrong powers, at exact binary64 -/

namespace Dbl
def d2 : Dbl := ⟨0x4000000000000000⟩
def dHalf : Dbl := ⟨0x3fe0000000000000⟩
def dm1 : Dbl := ⟨0xbff0000000000000⟩
def dmHalf : Dbl := ⟨0xbfe0000000000000⟩
end Dbl

open Dbl

/-- `0j ** 1j` sets `EDOM` (ZeroDivisionError "zero to a negative or complex power" in
`complex_pow`): a power that sets it only for `w.real < 0` leaves `errno` alone. And
`complex(nan, nan) ** complex(0.0, -0.0)` is `1+0j` before any libm call. -/
theorem cpow_zero_witness :
    cpowSpec noLibm (⟨⟨0⟩, ⟨0⟩⟩ : Cx Dbl) ⟨⟨0⟩, d1⟩ Errno.ok = (⟨⟨0⟩, ⟨0⟩⟩, Errno.edom) ∧
    cpowSpec noLibm (⟨qnan, qnan⟩ : Cx Dbl) ⟨⟨0⟩, ⟨signBit⟩⟩ Errno.ok =
      (⟨CDouble.one, CDouble.zero⟩, Errno.ok) := by decide +kernel

/-- A libm with `pow` 1, `exp` 2, `cos` 1 and `sin` 0: `(1+1j) ** 1j` has modulus
`pow * exp = 2`, so a power that drops the `w.imag != 0` branch of :330-333 (giving `1`)
fails; on 3.15.2 `(1+1j) ** 1j` is `0.4288290062943678+0.15487175246424678j`, not `1+0j`. -/
def toyExp : Libm Dbl where
  hypot _ _ := (d1, none)
  pow _ _ := (d1, none)
  atan2 _ _ := (⟨0⟩, none)
  exp _ := (d2, none)
  log _ := (⟨0⟩, none)
  cos _ := (d1, none)
  sin _ := (⟨0⟩, none)

theorem cpow_imag_witness :
    (cpowSpec toyExp (⟨d1, d1⟩ : Cx Dbl) ⟨⟨0⟩, d1⟩ Errno.ok).1.real = d2 := by decide +kernel

/-- A libm whose `atan2` returns its first argument and whose `cos` returns its argument: the
real part of `(-1+0j) ** 0.5` is then `atan2(a.imag, a.real) * 0.5 = 0`, where
`atan2(a.real, a.imag)` would give `-0.5`. On 3.15.2 `(-1+0j) ** 0.5` is
`6.123233995736766e-17+1j`; swapping the arguments gives `0.7071...-0.7071...j`. -/
def toyArg : Libm Dbl where
  hypot _ _ := (d1, none)
  pow _ _ := (d1, none)
  atan2 y _ := (y, none)
  exp _ := (d1, none)
  log _ := (⟨0⟩, none)
  cos x := (x, none)
  sin _ := (⟨0⟩, none)

theorem cpow_arg_witness :
    (cpowSpec toyArg (⟨dm1, ⟨0⟩⟩ : Cx Dbl) ⟨dHalf, ⟨0⟩⟩ Errno.ok).1.real = ⟨0⟩ := by
  decide +kernel

/-- `pow` that underflows to `0` and writes `ERANGE` (glibc does for `pow(1e-200, 2.5)`): the
result is finite, so `_Py_ADJUST_ERANGE2` clears `errno` and `(1e-200+0j) ** 2.5` is `0j` on
3.15.2; a power without the macro raises OverflowError. An infinite `pow` that writes nothing
gets `ERANGE` from the macro. -/
def toyRange (big : Bool) : Libm Dbl where
  hypot _ _ := (d1, none)
  pow _ _ := if big then (pinf, none) else (⟨0⟩, some Errno.erange)
  atan2 _ _ := (⟨0⟩, none)
  exp _ := (d1, none)
  log _ := (⟨0⟩, none)
  cos _ := (d1, none)
  sin _ := (⟨0⟩, none)

theorem cpow_adjust_witness :
    (cpowSpec (toyRange false) (⟨d1, ⟨0⟩⟩ : Cx Dbl) ⟨dHalf, ⟨0⟩⟩ Errno.ok).2 = Errno.ok ∧
    (cpowSpec (toyRange true) (⟨d1, ⟨0⟩⟩ : Cx Dbl) ⟨dHalf, ⟨0⟩⟩ Errno.ok).2 = Errno.erange := by
  decide +kernel

end PyLean.LongObj.Cplx
