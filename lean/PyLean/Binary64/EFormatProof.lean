import PyLean.Binary64.DtoaQuick
import PyLean.Binary64.EFormat
import PyLean.Binary64.Props4

/-!
`'%.{p}e' % x` has `p + 1` mantissa digits for every finite `x` and every `p` that
`PyOS_double_to_string` accepts (pystrtod.c:1237-1308).

`PyOS_double_to_string` passes `precision + 1` to `format_float_short` in mode 2
(pystrtod.c:1261-1264, the call at :1302-1307); the `+ 1` is exact below `INT_MAX - 1024`. `_Py_dg_dtoa` in mode 2
returns for every finite `x` (`dtoa2_top`), and each of its three paths writes digits only, at
most `ilim = precision + 1` of them: the quick path (`quick_ok`), the small-integer loop
(`small_ok`) and the bignum loop (`dtoaBig2_ok`). `format_float_short` then pads with zeros back
to `precision + 1` (`eformat_of_dtoa`).
-/

namespace PyLean.Binary64
open F64

theorem eFormatDigitCount_proven : EFormatDigitCount := by
  intro x p hx hp
  have hw : wrap32 ((p : Int) + 1) = (p : Int) + 1 := by
    simp only [precisionMax] at hp
    simp only [wrap32]
    omega
  simp only [PyOS_double_to_string, hw]
  simp only [show (101 == 69) = false by decide, show (101 == 101) = true by decide,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨out, r, h, hd, -, hP⟩ := D2.dtoa2_top x ((p : Int) + 1) hx (fun n r => D2.DigOK n r.1)
    (fun m hm => ⟨by simp [isDigit], by simp; omega⟩) (DQ.quick_ok x hx) (D2.small_ok x hx)
    (fun _ _ _ h => h)
  simp only [show ¬ ((p : Int) + 1 ≤ 0) by omega, ↓reduceIte] at hP
  obtain ⟨hd1, hl1⟩ := hP
  apply eformat_of_dtoa x p {} false out h
  · intro c hc
    rw [hd, List.mem_reverse] at hc
    exact hd1 c hc
  · rw [hd, List.length_reverse]; omega

end PyLean.Binary64
