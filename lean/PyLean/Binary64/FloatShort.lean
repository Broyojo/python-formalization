import PyLean.Binary64.DtoaUnique
import PyLean.Binary64.EFormatString

/-!
`format_float_short` (pystrtod.c:984-1234) and `PyOS_double_to_string` (:1237-1308), CPython 3.15.2,
as a whole: every double, every format code, every C `int` precision and every combination of flags.

`Dtoa.lean` has the body, `format_float_short`. It is written for the four codes the function is
called with and returns `none` when the model's fuel runs out. Here it gets the outcomes C has:
`format_float_short_py` adds the `default:` of the `switch` (:1118-1120), and
`PyOS_double_to_string_py` is the public function with its C arguments, `flags` an `int`.
`PyMem_Malloc` and `_Py_dg_dtoa` running out of memory (`MemoryError`) are out of scope.

The text is stated as the comment at :1071-1092 describes it: a slice of the infinite string that has
the digits of `_Py_dg_dtoa` in the middle and zeros on both sides (`vslice`), with a point.
-/

namespace PyLean.Binary64
open F64

/-! ## The two functions with their outcomes -/

/-- `PyErr_BadInternalCall()` at a line of pystrtod.c (pyerrors.h:229, errors.c:1195-1202). -/
def badInternalCall {α : Type} (line : Nat) : Py α :=
  .error (.named "SystemError" s!"~Python/pystrtod.c:{line}: bad argument to internal function")

/-- `format_float_short`, pystrtod.c:984-1234, with the string built, `*type`, and the `default:` of
the `switch` (:1118-1120). An infinity or a NaN has returned before the `switch` (:1020-1064), so an
unknown code is an error for a finite double only. -/
def format_float_short_py (d : F64) (code mode : Nat) (precision : Int) (fl : DtsFlags) (upper : Bool) :
    Py (List Nat × DtsType) :=
  match format_float_short d code mode precision fl upper with
  | none => .error .modelFuel
  | some (ps, t) =>
    if t = .finite ∧ ¬ (code = 101 ∨ code = 102 ∨ code = 103 ∨ code = 114) then badInternalCall 1119
    else .ok (render ps, t)

/-- The tests `flags & Py_DTSF_*` of pystrtod.c:1303-1306 on a C `int` (pystrtod.h:22-26). -/
def dtsFlags (flags : Int) : DtsFlags :=
  { sign := flags % 2 != 0, add_dot_0 := flags / 2 % 2 != 0
    alt := flags / 4 % 2 != 0, no_neg_0 := flags / 8 % 2 != 0 }

/-- `PyOS_double_to_string`, pystrtod.c:1237-1308: the guard (:1246-1251), the `switch`
(:1255-1300), the call (:1302-1307). -/
def PyOS_double_to_string_py (val : F64) (format_code : Nat) (precision flags : Int) :
    Py (List Nat × DtsType) :=
  if precision > precisionMax ∨ precision < -precisionMax then .error (.valueError "precision too big")
  else
    let call (code mode : Nat) (prec : Int) (upper : Bool) :=
      format_float_short_py val code mode prec (dtsFlags flags) upper
    if format_code = 69 then call 101 2 (wrap32 (precision + 1)) true
    else if format_code = 101 then call 101 2 (wrap32 (precision + 1)) false
    else if format_code = 70 then call 102 3 precision true
    else if format_code = 102 then call 102 3 precision false
    else if format_code = 71 then call 103 2 (if precision = 0 then 1 else precision) true
    else if format_code = 103 then call 103 2 (if precision = 0 then 1 else precision) false
    else if format_code = 114 then
      if precision ≠ 0 then badInternalCall 1292 else call 114 0 precision false
    else badInternalCall 1298

/-- `PyOS_double_to_string_checked` (Dtoa.lean), which `repr`, `format()` and `%` are modelled with,
gives the same strings: it is this function with both internal errors and lack of fuel as `none`. -/
theorem dts_py_checked (x : F64) (code : Nat) (p flags : Int) (r : List Piece × DtsType)
    (h : PyOS_double_to_string_checked x code p (dtsFlags flags) = .ok (some r)) :
    PyOS_double_to_string_py x code p flags = .ok (render r.1, r.2) := by
  unfold PyOS_double_to_string_checked at h
  unfold PyOS_double_to_string_py
  split at h
  · cases h
  · rename_i hp
    rw [ite_eq_right hp]
    injection h with h
    have key : ∀ c m q u, (c = 101 ∨ c = 102 ∨ c = 103 ∨ c = 114) →
        format_float_short x c m q (dtsFlags flags) u = some r →
        format_float_short_py x c m q (dtsFlags flags) u = .ok (render r.1, r.2) := by
      intro c m q u hc hr
      unfold format_float_short_py
      rw [hr]
      simp [hc]
    unfold PyOS_double_to_string at h
    simp only [beq_iff_eq, Bool.and_eq_true] at h
    by_cases a1 : code = 69
    · simp only [a1, ↓reduceIte] at h ⊢; exact key _ _ _ _ (by decide) h
    by_cases a2 : code = 101
    · subst a2; exact key _ _ _ _ (by decide) h
    by_cases a3 : code = 70
    · subst a3; exact key _ _ _ _ (by decide) h
    by_cases a4 : code = 102
    · subst a4; exact key _ _ _ _ (by decide) h
    by_cases a5 : code = 71
    · subst a5; exact key _ _ _ _ (by decide) h
    by_cases a6 : code = 103
    · subst a6; exact key _ _ _ _ (by decide) h
    by_cases a7 : code = 114
    · subst a7
      by_cases hp0 : p = 0
      · subst hp0; exact key _ _ _ _ (by decide) h
      · simp [hp0] at h
    · simp [a1, a2, a3, a4, a5, a6, a7] at h

/-! ## The text, from the digits -/

/-- Character `i` of the digits with zeros without end on both sides (pystrtod.c:1081-1089). -/
def vdigit (D : List Nat) (i : Int) : Nat := if i < 0 then 48 else D.getD i.toNat 48

/-- Characters `a` to `b - 1` of it. -/
def vslice (D : List Nat) (a b : Int) : List Nat :=
  (List.range (b - a).toNat).map fun i : Nat => vdigit D (a + (i : Int))

/-- Whether the text has an exponent, for digits with the point after the first `k` (so a value in
`[10 ** (k - 1), 10 ** k)`): `'e'` always, `'f'` never, `'g'` below `1e-4` and from
`10 ** precision` on (one power earlier with `Py_DTSF_ADD_DOT_0`), `'r'` below `1e-4` and from `1e16`. -/
def dtsUseExp (code : Nat) (precision : Int) (fl : DtsFlags) (k : Int) : Prop :=
  code = 101 ∨ (code = 103 ∧ (k ≤ -4 ∨ (if fl.add_dot_0 then precision - 1 else precision) < k)) ∨
    (code = 114 ∧ (k ≤ -4 ∨ 16 < k))

instance (code : Nat) (precision : Int) (fl : DtsFlags) (k : Int) : Decidable (dtsUseExp code precision fl k) := by
  unfold dtsUseExp; infer_instance

/-- Where the point goes: after the first digit in an exponent form, else after `k` of them. -/
def dtsPoint (code : Nat) (precision : Int) (fl : DtsFlags) (k : Int) : Int :=
  if dtsUseExp code precision fl k then 1 else k

/-- How many digits are asked for: `precision` significant ones for `'e'` and for `'g'` with
`Py_DTSF_ALT`, `precision` after the point for `'f'`, and the `len` that there are otherwise. -/
def dtsLast (code : Nat) (precision : Int) (fl : DtsFlags) (k len : Int) : Int :=
  if code = 101 ∨ (code = 103 ∧ fl.alt = true) then precision else if code = 102 then k + precision else len

/-- The end of the text in the padded digits: not before the point, and one past it with
`Py_DTSF_ADD_DOT_0` when there is no exponent. -/
def dtsEnd (code : Nat) (precision : Int) (fl : DtsFlags) (k len : Int) : Int :=
  max (dtsLast code precision fl k len)
    (dtsPoint code precision fl k + if fl.add_dot_0 = true ∧ ¬ dtsUseExp code precision fl k then 1 else 0)

/-- The whole text of a finite double from the result of `_Py_dg_dtoa`: `'-'` if the sign bit is set,
unless `Py_DTSF_NO_NEG_0` is and every digit is `0`, otherwise `'+'` with `Py_DTSF_SIGN`; the padded
digits before the point, at least one; the point and the digits after it, or nothing if there are
none and `Py_DTSF_ALT` is not set; and the exponent. -/
def dtsText (code : Nat) (precision : Int) (fl : DtsFlags) (upper : Bool) (o : DtoaOut) : List Nat :=
  let P := dtsPoint code precision fl o.decpt
  let frac := vslice o.digits P (dtsEnd code precision fl o.decpt o.digits.length)
  (if o.sign = true ∧ ¬ (fl.no_neg_0 = true ∧ ∀ c ∈ o.digits, c = 48) then [45]
    else if fl.sign = true then [43] else []) ++
  vslice o.digits (min 0 (P - 1)) P ++
  (if frac = [] ∧ fl.alt = false then [] else 46 :: frac) ++
  (if dtsUseExp code precision fl o.decpt then (if upper then 69 else 101) :: fmtExp (o.decpt - 1) else [])

/-- The digits: `'0'` with `decpt = 1` for a zero, otherwise those of the shortest string that reads
back as `x` (mode 0), or `x` correctly rounded to `max(nd, 1)` significant digits (mode 2) or to `nd`
digits after the point (mode 3). Each fixes digits, `decpt` and sign (`dtsDigits_unique`). -/
def DtsDigits (x : F64) (mode : Nat) (nd : Int) (o : DtoaOut) : Prop :=
  if x.isZero = true then o = { digits := [48], decpt := 1, sign := x.sign }
  else if mode = 0 then ShortestResult x o else if mode = 2 then Mode2Result x nd o else Mode3Result x nd o

theorem dtsDigits_unique {x : F64} (hx : x.isFinite = true) {mode : Nat} {nd : Int} {o p : DtoaOut}
    (h1 : DtsDigits x mode nd o) (h2 : DtsDigits x mode nd p) : o = p := by
  unfold DtsDigits at h1 h2
  split at h1
  · rename_i hz; rw [ite_eq_left hz] at h2; rw [h1, h2]
  · rename_i hz
    rw [ite_eq_right hz] at h2
    split at h1
    · rename_i h; rw [ite_eq_left h] at h2; exact DU.shortest_unique hx (by simpa using hz) h1 h2
    · rename_i h
      rw [ite_eq_right h] at h2
      split at h1
      · rename_i h; rw [ite_eq_left h] at h2; exact DU.mode2_unique h1 h2
      · rename_i h; rw [ite_eq_right h] at h2; exact DU.mode3_unique h1 h2

/-- `t` is `sprintf("%+.02d", X)` (pystrtod.c:1220): the sign, always, then the decimal digits of `|X|`,
two at least, with a leading `0` only to reach two. -/
def IsExpText (X : Int) (t : List Nat) : Prop :=
  ∃ ds : List Nat, t = (if X < 0 then 45 else 43) :: ds ∧ (∀ c ∈ ds, isDigit c = true) ∧ 2 ≤ ds.length ∧
    (2 < ds.length → ds.head? ≠ some 48) ∧ ds.foldl (fun a c => 10 * a + (c - 48)) 0 = X.natAbs

/-- `(use_exp, exp, decpt, vdigits_start, vdigits_end)` after pystrtod.c:1093-1135. -/
def vdigitsRange (code : Nat) (precision : Int) (fl : DtsFlags) (decpt0 digits_len : Int) :
    Bool × Int × Int × Int × Int :=
  let s : Bool × Int :=
    if code == 101 then (true, precision)
    else if code == 102 then (false, decpt0 + precision)
    else if code == 103 then
      (decide (decpt0 ≤ -4) ||
        decide ((if fl.add_dot_0 then precision - 1 else precision) < decpt0),
        if fl.alt then precision else digits_len)
    else (decide (decpt0 ≤ -4) || decide (16 < decpt0), digits_len)
  let q : Int × Int := if s.1 then (decpt0 - 1, 1) else (0, decpt0)
  (s.1, q.1, q.2, if q.2 ≤ 0 then q.2 - 1 else 0,
    if !s.1 && fl.add_dot_0 then (if q.2 < s.2 then s.2 else q.2 + 1) else (if q.2 < s.2 then s.2 else q.2))

/-- The two `assert`s of pystrtod.c:1138-1142. -/
def VdigitsAssert (r : Bool × Int × Int × Int × Int) (digits_len : Int) : Prop :=
  r.2.2.2.1 ≤ 0 ∧ 0 ≤ digits_len ∧ digits_len ≤ r.2.2.2.2 ∧ r.2.2.2.1 < r.2.2.1 ∧ r.2.2.1 ≤ r.2.2.2.2

/-- The one case where the first `assert` is false: `'g'` with `Py_DTSF_ALT`, a precision that is not
positive (`PyOS_double_to_string` passes 0 on as 1, so a negative one), and no exponent. -/
def DtsPast (code : Nat) (precision : Int) (fl : DtsFlags) (k : Int) : Prop :=
  code = 103 ∧ fl.alt = true ∧ precision ≤ 0 ∧ ¬ dtsUseExp code precision fl k

instance (code : Nat) (precision : Int) (fl : DtsFlags) (k : Int) : Decidable (DtsPast code precision fl k) := by
  unfold DtsPast; infer_instance

/-- What a call must do, for one of the four codes. A NaN is `nan` whatever its sign, an infinity has
its sign, both with a `'+'` on request; a finite double gives `dtsText` of its digits, or fails the
source's own `assert` (`DtsPast`), after which C is not defined and nothing is said about the text. -/
def DtsOutcome (x : F64) (code mode : Nat) (nd : Int) (fl : DtsFlags) (upper : Bool)
    (r : Py (List Nat × DtsType)) : Prop :=
  (x.isNaN = true → r = .ok ((if fl.sign then [43] else []) ++
    (if upper then [78, 65, 78] else [110, 97, 110]), .nan)) ∧
  (x.isInf = true → r = .ok ((if x.sign then [45] else if fl.sign then [43] else []) ++
    (if upper then [73, 78, 70] else [105, 110, 102]), .infinite)) ∧
  (x.isFinite = true → ∃ o, DtsDigits x mode nd o ∧
    if DtsPast code nd fl o.decpt then ¬ VdigitsAssert (vdigitsRange code nd fl o.decpt o.digits.length) o.digits.length
    else VdigitsAssert (vdigitsRange code nd fl o.decpt o.digits.length) o.digits.length ∧
      r = .ok (dtsText code nd fl upper o, .finite))

/-- `format_float_short` on every double, every C `int` precision and every combination of flags.
The mode is the one that goes with the code, which the function requires (pystrtod.c:963-964). An
unknown code is `SystemError` for a finite double, and is not looked at for the others. The last part
says what `fmtExp`, the exponent in `dtsText`, is. -/
def FormatFloatShortText : Prop :=
  (∀ X : Int, IsExpText X (fmtExp X)) ∧
  ∀ (d : F64) (code mode : Nat) (precision : Int) (fl : DtsFlags) (upper : Bool),
    -(2 : Int) ^ 31 ≤ precision → precision < 2 ^ 31 →
    (((code = 101 ∨ code = 103) ∧ mode = 2) ∨ (code = 102 ∧ mode = 3) ∨ (code = 114 ∧ mode = 0) →
      DtsOutcome d code mode precision fl upper (format_float_short_py d code mode precision fl upper)) ∧
    (¬ (code = 101 ∨ code = 102 ∨ code = 103 ∨ code = 114) → mode = 0 ∨ mode = 2 ∨ mode = 3 →
      (d.isFinite = true → format_float_short_py d code mode precision fl upper = badInternalCall 1119) ∧
      (d.isFinite = false → format_float_short_py d code mode precision fl upper =
        format_float_short_py d 101 2 precision fl upper))

/-- `PyOS_double_to_string` on every double, `format_code`, C `int` precision and C `int` flags: first
the precision guard, then the code, then for `'r'` the precision that must be 0, then the text.
`'e'` and `'E'` take `precision + 1` significant digits, `'f'` and `'F'` `precision` digits after the
point, `'g'` and `'G'` `precision` significant digits, 0 counting as 1, and `'r'` the shortest string
that reads back. The capital codes write `E`, `INF` and `NAN`. -/
def DoubleToStringText : Prop :=
  ∀ (x : F64) (format_code : Nat) (precision flags : Int),
    let r := PyOS_double_to_string_py x format_code precision flags
    let fl := dtsFlags flags
    (precision.natAbs > 2147483647 - 1024 → r = .error (.valueError "precision too big")) ∧
    (precision.natAbs ≤ 2147483647 - 1024 →
      (format_code ∉ [101, 69, 102, 70, 103, 71, 114] → r = badInternalCall 1298) ∧
      (format_code = 114 → precision ≠ 0 → r = badInternalCall 1292) ∧
      (format_code = 114 → precision = 0 → DtsOutcome x 114 0 0 fl false r) ∧
      (format_code = 101 ∨ format_code = 69 →
        DtsOutcome x 101 2 (precision + 1) fl (decide (format_code = 69)) r) ∧
      (format_code = 102 ∨ format_code = 70 →
        DtsOutcome x 102 3 precision fl (decide (format_code = 70)) r) ∧
      (format_code = 103 ∨ format_code = 71 →
        DtsOutcome x 103 2 (if precision = 0 then 1 else precision) fl (decide (format_code = 71)) r))

/-- The `assert`s of pystrtod.c:1138-1142 for every call `PyOS_double_to_string` lets through: a
finite double, one of its codes and any precision that passes its guard. -/
def VdigitsAssertHolds : Prop :=
  ∀ (x : F64) (precision flags : Int) (o : DtoaOut), x.isFinite = true → precision.natAbs ≤ 2147483647 - 1024 →
    let fl := dtsFlags flags
    let g := if precision = 0 then 1 else precision
    (_Py_dg_dtoa x 0 0 = some o → VdigitsAssert (vdigitsRange 114 0 fl o.decpt o.digits.length) o.digits.length) ∧
    (_Py_dg_dtoa x 2 (precision + 1) = some o →
      VdigitsAssert (vdigitsRange 101 (precision + 1) fl o.decpt o.digits.length) o.digits.length) ∧
    (_Py_dg_dtoa x 3 precision = some o →
      VdigitsAssert (vdigitsRange 102 precision fl o.decpt o.digits.length) o.digits.length) ∧
    (_Py_dg_dtoa x 2 g = some o →
      VdigitsAssert (vdigitsRange 103 g fl o.decpt o.digits.length) o.digits.length)

/-! ## Slices of the padded digits -/

namespace Ffs
open DF DSig

theorem vslice_const {D : List Nat} {a b : Int} (h : ∀ i, a ≤ i → i < b → vdigit D i = 48) :
    vslice D a b = List.replicate (b - a).toNat 48 := by
  unfold vslice
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  exact h _ (by omega) (by omega)

theorem vslice_app (D : List Nat) {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) :
    vslice D a c = vslice D a b ++ vslice D b c := by
  unfold vslice
  rw [show (c - a).toNat = (b - a).toNat + (c - b).toNat by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp]
  congr 1; omega

theorem vslice_mid {D : List Nat} {a b : Int} (h0 : 0 ≤ a) (h2 : b ≤ D.length) :
    vslice D a b = (D.drop a.toNat).take (b - a).toNat := by
  unfold vslice
  refine List.ext_getElem (by simp; omega) fun i h1 h3 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  unfold vdigit
  rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, show (a + (i : Int)).toNat = a.toNat + i by omega,
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem vslice_left (D : List Nat) {a b : Int} (h : b ≤ 0) : vslice D a b = List.replicate (b - a).toNat 48 :=
  vslice_const fun i _ h2 => by unfold vdigit; rw [ite_eq_left (by omega)]

theorem vslice_right {D : List Nat} {a b : Int} (h : (D.length : Int) ≤ a) :
    vslice D a b = List.replicate (b - a).toNat 48 :=
  vslice_const fun i h1 _ => by
    unfold vdigit
    rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem vslice_all (D : List Nat) : vslice D 0 D.length = D := by
  rw [vslice_mid (Int.le_refl _) (Int.le_refl _)]
  simp

theorem vslice_dig {D : List Nat} (h : AllDig D) (a b : Int) : AllDig (vslice D a b) := by
  intro c hc
  unfold vslice at hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  unfold vdigit
  split
  · decide
  · rw [List.getD_eq_getElem?_getD]
    cases hg : D[(a + (i : Int)).toNat]? with
    | none => decide
    | some d => exact h d (List.mem_of_getElem? hg)

/-! ## The pieces -/

def leftP (P vs : Int) : List Piece :=
  if P ≤ 0 then [.zeros (P - vs).toNat, .chars [46], .zeros (0 - P).toNat] else [.zeros (0 - vs).toNat]

def midP (D : List Nat) (P : Int) : List Piece :=
  if 0 < P && P ≤ (D.length : Int) then [.chars (D.take P.toNat), .chars [46], .chars (D.drop P.toNat)]
  else [.chars D]

def rightP (D : List Nat) (P ve : Int) : List Piece :=
  if (D.length : Int) < P then [.zeros (P - D.length).toNat, .chars [46], .zeros (ve - P).toNat]
  else [.zeros (ve - D.length).toNat]

/-- The three runs of pystrtod.c:1175-1211 are the slice, with the point in its place. -/
theorem layout (D : List Nat) {P ve : Int} (h1 : P ≤ ve) (h2 : (D.length : Int) ≤ ve) :
    render (leftP P (if P ≤ 0 then P - 1 else 0) ++ midP D P ++ rightP D P ve) =
      vslice D (min 0 (P - 1)) P ++ 46 :: vslice D P ve := by
  simp only [Efs.render_append]
  unfold leftP midP rightP
  by_cases hP : P ≤ 0
  · have a1 : (decide (0 < P) && decide (P ≤ (D.length : Int))) = false := by simp; omega
    have a2 : ¬ (D.length : Int) < P := by omega
    rw [show min 0 (P - 1) = P - 1 by omega, vslice_left D hP, vslice_app D (b := 0) hP (by omega),
      vslice_left D (Int.le_refl 0), vslice_app D (b := D.length) (by omega) h2, vslice_all, vslice_right (Int.le_refl _)]
    simp [hP, a1, a2, render, Piece.render]
  · rw [show min 0 (P - 1) = 0 by omega]
    by_cases hL : P ≤ (D.length : Int)
    · have a1 : (decide (0 < P) && decide (P ≤ (D.length : Int))) = true := by simp; omega
      have a2 : ¬ (D.length : Int) < P := by omega
      rw [vslice_mid (a := 0) (by omega) hL, vslice_app D (b := D.length) hL h2, vslice_mid (a := P) (by omega) (Int.le_refl _),
        vslice_right (Int.le_refl _), List.take_of_length_le (l := D.drop P.toNat) (by simp; omega)]
      simp [hP, a1, a2, render, Piece.render]
    · have a1 : (decide (0 < P) && decide (P ≤ (D.length : Int))) = false := by simp; omega
      have a2 : (D.length : Int) < P := by omega
      rw [vslice_app D (a := 0) (b := D.length) (by omega) (by omega), vslice_all, vslice_right (Int.le_refl _),
        vslice_right (a := P) (by omega)]
      simp [hP, a1, a2, render, Piece.render]

/-! ## The deleted point -/

/-- `if (p[-1] == '.') p--` on the text (pystrtod.c:1214-1215). -/
def cutDot (R : List Nat) : List Nat := if R.getLast? = some 46 then R.dropLast else R

theorem cutDot_append {X c : List Nat} (hc : c ≠ []) : cutDot (X ++ c) = X ++ cutDot c := by
  unfold cutDot
  have : (X ++ c).getLast? = c.getLast? := by
    rw [List.getLast?_append, List.getLast?_eq_some_getLast hc]; rfl
  rw [this]
  split
  · rw [List.dropLast_append_of_ne_nil hc]
  · rfl

theorem render_rev_cons (p : Piece) (l : List Piece) :
    render (p :: l).reverse = render l.reverse ++ p.render := by simp [render]

theorem go_render (l : List Piece) :
    render (format_float_short.dropDot.go l).reverse = cutDot (render l.reverse) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | zeros n =>
      cases n with
      | zero => simp only [format_float_short.dropDot.go]; rw [ih, render_rev_cons]; simp [Piece.render]
      | succ n =>
        simp only [format_float_short.dropDot.go]
        rw [render_rev_cons]
        simp only [Piece.render]
        rw [cutDot_append (by simp)]
        congr 1
        simp [cutDot, List.getLast?_replicate]
    | chars c =>
      cases c with
      | nil => simp only [format_float_short.dropDot.go]; rw [ih, render_rev_cons]; simp [Piece.render]
      | cons a t =>
        simp only [format_float_short.dropDot.go]
        rw [render_rev_cons]
        simp only [Piece.render]
        rw [cutDot_append (by simp)]
        unfold cutDot
        by_cases h : (a :: t).getLast? = some 46
        · rw [ite_eq_left h, ite_eq_left (by simpa using h), render_rev_cons]; rfl
        · rw [ite_eq_right h, ite_eq_right (by simpa using h), render_rev_cons]; rfl

theorem render_dropDot (B : List Piece) : render (format_float_short.dropDot B) = cutDot (render B) := by
  simp only [format_float_short.dropDot]
  rw [go_render, List.reverse_reverse]

theorem cutDot_frac (X : List Nat) {F : List Nat} (hF : AllDig F) :
    cutDot (X ++ 46 :: F) = X ++ if F = [] then [] else 46 :: F := by
  rw [cutDot_append (by simp)]
  congr 1
  unfold cutDot
  by_cases h : F = []
  · subst h; rfl
  · have : (46 :: F).getLast? ≠ some 46 := by
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons h]
      intro h1
      have := hF _ (List.getLast_mem h)
      rw [Option.some.inj h1] at this; exact absurd this (by decide)
    rw [ite_eq_right this, ite_eq_right h]

/-! ## The body for a finite double -/

/-- `sign` after pystrtod.c:1015-1018. -/
def sign1 (fl : DtsFlags) (o : DtoaOut) : Bool :=
  if fl.no_neg_0 && o.sign && ((o.digits.length : Int) == 0 || ((o.digits.length : Int) == 1 && o.digits.head? == some 48))
  then false else o.sign

def signP (fl : DtsFlags) (s : Bool) : List Piece :=
  if s then [.chars [45]] else if fl.sign then [.chars [43]] else []

theorem ffs_finite {d : F64} {code mode : Nat} {prec : Int} {fl : DtsFlags} {upper : Bool} {o : DtoaOut}
    (h : _Py_dg_dtoa d mode prec = some o)
    (hg : ((o.digits.length : Int) != 0 && !isDigit (o.digits.headD 0)) = false) :
    format_float_short d code mode prec fl upper =
      some ((if fl.alt then
          signP fl (sign1 fl o) ++ leftP (vdigitsRange code prec fl o.decpt o.digits.length).2.2.1
              (vdigitsRange code prec fl o.decpt o.digits.length).2.2.2.1 ++
            midP o.digits (vdigitsRange code prec fl o.decpt o.digits.length).2.2.1 ++
            rightP o.digits (vdigitsRange code prec fl o.decpt o.digits.length).2.2.1
              (vdigitsRange code prec fl o.decpt o.digits.length).2.2.2.2
        else format_float_short.dropDot (signP fl (sign1 fl o) ++
            leftP (vdigitsRange code prec fl o.decpt o.digits.length).2.2.1
              (vdigitsRange code prec fl o.decpt o.digits.length).2.2.2.1 ++
            midP o.digits (vdigitsRange code prec fl o.decpt o.digits.length).2.2.1 ++
            rightP o.digits (vdigitsRange code prec fl o.decpt o.digits.length).2.2.1
              (vdigitsRange code prec fl o.decpt o.digits.length).2.2.2.2)) ++
        (if (vdigitsRange code prec fl o.decpt o.digits.length).1 then
          [.chars ((if upper then 69 else 101) :: fmtExp (vdigitsRange code prec fl o.decpt o.digits.length).2.1)]
         else []), .finite) := by
  unfold format_float_short
  rw [h]
  simp only [hg, Bool.false_eq_true, if_false]
  rfl

/-- The positions of pystrtod.c:1093-1135, for the four codes. -/
theorem range_eq {code : Nat} (hc : code = 101 ∨ code = 102 ∨ code = 103 ∨ code = 114) (prec : Int)
    (fl : DtsFlags) (k L : Int) :
    vdigitsRange code prec fl k L =
      (decide (dtsUseExp code prec fl k), if dtsUseExp code prec fl k then k - 1 else 0, dtsPoint code prec fl k,
        if dtsPoint code prec fl k ≤ 0 then dtsPoint code prec fl k - 1 else 0, dtsEnd code prec fl k L) := by
  have hu : (if code == 101 then (true, prec)
      else if code == 102 then (false, k + prec)
      else if code == 103 then
        (decide (k ≤ -4) || decide ((if fl.add_dot_0 then prec - 1 else prec) < k), if fl.alt then prec else L)
      else (decide (k ≤ -4) || decide (16 < k), L)) =
      (decide (dtsUseExp code prec fl k), dtsLast code prec fl k L) := by
    unfold dtsUseExp dtsLast
    rcases hc with rfl | rfl | rfl | rfl <;> simp
  unfold vdigitsRange
  rw [hu]
  unfold dtsEnd dtsPoint
  generalize dtsLast code prec fl k L = E
  by_cases hx : dtsUseExp code prec fl k <;> cases fl.add_dot_0 <;> simp [hx] <;> split <;> omega

/-- What the digits have to satisfy for the text. -/
structure Good (o : DtoaOut) : Prop where
  dig : AllDig o.digits
  lead : o.digits = [] ∨ o.digits = [48] ∨ o.digits.head? ≠ some 48

theorem sign_text (fl : DtsFlags) {o : DtoaOut} (h : Good o) : render (signP fl (sign1 fl o)) =
    (if o.sign = true ∧ ¬ (fl.no_neg_0 = true ∧ ∀ c ∈ o.digits, c = 48) then [45]
      else if fl.sign = true then [43] else []) := by
  have h0 : ((o.digits.length : Int) == 0 || ((o.digits.length : Int) == 1 && o.digits.head? == some 48)) =
      decide (∀ c ∈ o.digits, c = 48) := by
    rcases h.lead with hl | hl | hl
    · simp [hl]
    · simp [hl]
    · cases hD : o.digits with
      | nil => simp
      | cons a r =>
        rw [hD] at hl
        have : a ≠ 48 := by simpa using hl
        simp [this]; omega
  unfold sign1 signP
  rw [h0]
  have hz : (∀ c ∈ o.digits, c = 48) = True ∨ (∀ c ∈ o.digits, c = 48) = False := Classical.propComplete _
  rcases hz with hz | hz <;> cases fl.no_neg_0 <;> cases o.sign <;> cases fl.sign <;>
    simp only [hz, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, true_and, false_and, and_true, and_false, not_true_eq_false, not_false_eq_true] <;> rfl

/-- The string of `format_float_short` for a finite double, once the digits are known and the text
reaches at least to their end. -/
theorem finite_text {d : F64} {code mode : Nat} {prec : Int} (fl : DtsFlags) (upper : Bool) {o : DtoaOut}
    (hc : code = 101 ∨ code = 102 ∨ code = 103 ∨ code = 114)
    (h : _Py_dg_dtoa d mode prec = some o) (hG : Good o)
    (hE : (o.digits.length : Int) ≤ dtsEnd code prec fl o.decpt o.digits.length) :
    format_float_short_py d code mode prec fl upper = .ok (dtsText code prec fl upper o, .finite) := by
  have hg : ((o.digits.length : Int) != 0 && !isDigit (o.digits.headD 0)) = false := by
    cases hD : o.digits with
    | nil => rfl
    | cons a r => simp [hG.dig a (by rw [hD]; simp)]
  have hP : dtsPoint code prec fl o.decpt ≤ dtsEnd code prec fl o.decpt o.digits.length := by
    unfold dtsEnd; split <;> omega
  unfold format_float_short_py
  rw [ffs_finite h hg, range_eq hc]
  have hn : ¬ (DtsType.finite = DtsType.finite ∧ ¬ (code = 101 ∨ code = 102 ∨ code = 103 ∨ code = 114)) :=
    fun hh => hh.2 hc
  refine Eq.trans (ite_eq_right hn) ?_
  congr 2
  unfold dtsText
  simp only [Efs.render_append]
  have hl := layout o.digits hP hE
  have hs := sign_text fl hG
  have hF := vslice_dig hG.dig (dtsPoint code prec fl o.decpt) (dtsEnd code prec fl o.decpt o.digits.length)
  generalize vslice o.digits (dtsPoint code prec fl o.decpt) (dtsEnd code prec fl o.decpt o.digits.length) = F at hl hF ⊢
  have hb : ∀ S : List Piece, render (S ++ leftP (dtsPoint code prec fl o.decpt)
        (if dtsPoint code prec fl o.decpt ≤ 0 then dtsPoint code prec fl o.decpt - 1 else 0) ++
        midP o.digits (dtsPoint code prec fl o.decpt) ++
        rightP o.digits (dtsPoint code prec fl o.decpt) (dtsEnd code prec fl o.decpt o.digits.length)) =
      render S ++ vslice o.digits (min 0 (dtsPoint code prec fl o.decpt - 1)) (dtsPoint code prec fl o.decpt) ++ 46 :: F := by
    intro S
    rw [List.append_assoc, List.append_assoc, Efs.render_append, ← List.append_assoc (leftP _ _), hl, List.append_assoc]
  congr 1
  · cases ha : fl.alt
    · simp only [Bool.false_eq_true, ↓reduceIte, and_true]
      rw [render_dropDot, hb, cutDot_frac _ hF, hs]
    · simp only [↓reduceIte, Bool.true_eq_false, and_false]
      rw [hb, hs]
  · by_cases hx : dtsUseExp code prec fl o.decpt <;> simp [hx, render, Piece.render]

/-! ## The digits -/

theorem m3_len {x : F64} {nd : Int} {o : DtoaOut} (h : Mode3Result x nd o) (hne : o.digits ≠ []) :
    (o.digits.length : Int) ≤ o.decpt + nd := by
  obtain ⟨-, d1, ⟨M, a, -⟩, t1, -⟩ := h
  have m1 := DU.last_ne d1 hne t1
  rw [DU.dv_eq] at a
  apply Int.not_lt.1; intro hlt
  have hM : 0 ≤ M := by
    apply Int.not_lt.1; intro hM
    have h1 : 0 ≤ ((revVal o.digits.reverse : Nat) : Rat) * (10 : Rat) ^ (o.decpt - (o.digits.length : Int)) :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (t10_pos _))
    have h2 : (M : Rat) < ((0 : Int) : Rat) := Rat.intCast_lt_intCast.2 hM
    have h3 := Rat.mul_lt_mul_of_pos_right h2 (t10_pos (-nd))
    rw [show ((0 : Int) : Rat) = 0 from rfl, Rat.zero_mul] at h3
    rw [a] at h1
    exact absurd h3 (Rat.not_lt.2 h1)
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hM
  have := (DU.sci_le m1 (show o.decpt - (o.digits.length : Int) ≤ -nd by omega) (by rw [a]; rfl)).1
  omega

/-- The digits of a finite double in modes 0, 2 and 3, and what the text needs of them. -/
theorem digits_ok {x : F64} (hx : x.isFinite = true) {mode : Nat} (hm : mode = 0 ∨ mode = 2 ∨ mode = 3)
    {nd : Int} (h0 : -(2 : Int) ^ 31 ≤ nd) (h1 : nd < 2 ^ 31) :
    ∃ o, _Py_dg_dtoa x mode nd = some o ∧ DtsDigits x mode nd o ∧ Good o ∧
      (mode = 2 → 1 ≤ o.digits.length ∧ (o.digits.length : Int) ≤ max nd 1) ∧
      (mode = 3 → (o.digits.length : Int) ≤ max o.decpt (o.decpt + nd)) := by
  unfold DtsDigits
  by_cases hz : x.isZero = true
  · refine ⟨_, (dtoaSpecial_proven x mode nd).2.2 hz, by rw [ite_eq_left hz], ⟨?_, Or.inr (Or.inl rfl)⟩, fun _ => ?_, fun _ => ?_⟩
    · intro c hc; rw [List.mem_singleton.1 hc]; decide
    · simp only [List.length_singleton]; omega
    · simp only [List.length_singleton]; omega
  · have hz' : x.isZero = false := by simpa using hz
    rcases hm with rfl | rfl | rfl
    · obtain ⟨o, h, hs⟩ := DS.dtoaShortestRoundTrip_proven x 0 nd hx hz' (Or.inl (by decide))
      refine ⟨o, h, by rw [ite_eq_right hz]; exact hs, ⟨hs.2.1, Or.inr (Or.inr ?_)⟩, fun h => by omega, fun h => by omega⟩
      exact DLead.lead_of_short hs.2.1 (fun v => ofRat v = x.abs) hs.2.2.1 hs.2.2.2.1
    · obtain ⟨o, h⟩ : ∃ o, _Py_dg_dtoa x 2 nd = some o ∧ Mode2Result x nd o := by
        obtain ⟨p, E, M, h, a, b, c, d, e, f, g, i, j, k, l⟩ := dtoaMode2Correct_proven x nd hx hz'
        exact ⟨p, h, a, b, c, d, j, k, ⟨E, M, e, f, g, i⟩, l⟩
      obtain ⟨h, hs⟩ := h
      exact ⟨o, h, by rw [ite_eq_right hz]; exact hs, ⟨hs.2.1, Or.inr (Or.inr (DU.lead_ne hs.2.1 hs.2.2.2.2.1))⟩,
        fun _ => ⟨hs.2.2.1, hs.2.2.2.1⟩, fun h => by omega⟩
    · obtain ⟨o, h, hs⟩ : ∃ o, _Py_dg_dtoa x 3 nd = some o ∧ Mode3Result x nd o := by
        obtain ⟨p, M, h, a, b, c, d, e⟩ := dtoaMode3AllNdigits_proven x nd hx h0 h1
        exact ⟨p, h, a, b, ⟨M, c, d⟩, (e hz').1, (e hz').2⟩
      have hld := hs.2.2.2.2
      refine ⟨o, h, by rw [ite_eq_right hz]; exact hs, ⟨hs.2.1, ?_⟩, fun h => by omega, fun _ => ?_⟩
      · by_cases hne : o.digits = []
        · exact Or.inl hne
        · exact Or.inr (Or.inr (hld.2 hne).1)
      · by_cases hne : o.digits = []
        · have := hld.1 hne
          rw [hne]; simp only [List.length_nil]; omega
        · have := m3_len hs hne; omega

/-- For a finite double and the mode of the code. -/
theorem outcome_finite {d : F64} (hd : d.isFinite = true) {code mode : Nat} {prec : Int} (fl : DtsFlags) (upper : Bool)
    (h0 : -(2 : Int) ^ 31 ≤ prec) (h1 : prec < 2 ^ 31)
    (hm : ((code = 101 ∨ code = 103) ∧ mode = 2) ∨ (code = 102 ∧ mode = 3) ∨ (code = 114 ∧ mode = 0)) :
    ∃ o, DtsDigits d mode prec o ∧
      if DtsPast code prec fl o.decpt then ¬ VdigitsAssert (vdigitsRange code prec fl o.decpt o.digits.length) o.digits.length
      else VdigitsAssert (vdigitsRange code prec fl o.decpt o.digits.length) o.digits.length ∧
        format_float_short_py d code mode prec fl upper = .ok (dtsText code prec fl upper o, .finite) := by
  have hc : code = 101 ∨ code = 102 ∨ code = 103 ∨ code = 114 := by omega
  obtain ⟨o, h, hD, hG, h2, h3⟩ := digits_ok hd (mode := mode) (by omega) h0 h1
  refine ⟨o, hD, ?_⟩
  have key : ¬ DtsPast code prec fl o.decpt → (o.digits.length : Int) ≤ dtsEnd code prec fl o.decpt o.digits.length := by
    intro hp
    unfold DtsPast at hp
    unfold dtsEnd dtsLast dtsPoint
    rcases hm with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := h2 rfl
      rw [ite_eq_left (Or.inl rfl), ite_eq_left (show dtsUseExp 101 prec fl o.decpt from Or.inl rfl)]
      split <;> omega
    · have := h2 rfl
      by_cases ha : fl.alt = true
      · rw [ite_eq_left (Or.inr ⟨rfl, ha⟩)]
        by_cases hx : dtsUseExp 103 prec fl o.decpt
        · rw [ite_eq_left hx]; split <;> omega
        · have : ¬ prec ≤ 0 := fun hh => hp ⟨rfl, ha, hh, hx⟩
          split <;> split <;> omega
      · rw [ite_eq_right (by simp [ha]), ite_eq_right (by decide)]; omega
    · have := h3 rfl
      rw [ite_eq_right (by simp), ite_eq_left rfl, ite_eq_right (show ¬ dtsUseExp 102 prec fl o.decpt by unfold dtsUseExp; simp)]
      split <;> omega
    · rw [ite_eq_right (by simp), ite_eq_right (by decide)]; omega
  have hP : dtsPoint code prec fl o.decpt ≤ dtsEnd code prec fl o.decpt o.digits.length := by
    unfold dtsEnd; split <;> omega
  split
  · rename_i hp
    rw [range_eq hc]
    obtain ⟨rfl, ha, hn, hx⟩ := hp
    have h21 := (h2 (by omega)).1
    have hk : (if fl.add_dot_0 then prec - 1 else prec) ≥ o.decpt := by
      unfold dtsUseExp at hx
      apply Int.not_lt.1; intro hh; exact hx (Or.inr (Or.inl ⟨rfl, Or.inr hh⟩))
    intro hv
    have hv := hv.2.2.1
    simp only at hv
    unfold dtsEnd dtsLast dtsPoint at hv
    rw [ite_eq_left (Or.inr ⟨rfl, ha⟩), ite_eq_right hx] at hv
    cases hd0 : fl.add_dot_0 <;> simp [hd0, hx] at hv hk <;> omega
  · rename_i hp
    refine ⟨?_, finite_text fl upper hc h hG (key hp)⟩
    rw [range_eq hc]
    refine ⟨?_, by omega, key hp, ?_, hP⟩ <;> simp only <;> split <;> omega

theorem toDigits_head : ∀ n : Nat, 0 < n → ((Nat.toDigits 10 n).map Char.toNat).head? ≠ some 48 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [Nat.toDigits_eq_if (by decide)]
    split
    · rename_i h
      simp only [List.map_cons, List.map_nil, Efs.digitChar_toNat n h, List.head?_cons, ne_eq, Option.some.injEq]
      omega
    · have := ih (n / 10) (by omega) (by omega)
      have hne : (Nat.toDigits 10 (n / 10)).map Char.toNat ≠ [] := by simpa using Nat.toDigits_ne_nil
      rw [List.map_append]
      generalize (Nat.toDigits 10 (n / 10)).map Char.toNat = D at this hne
      cases D with
      | nil => exact absurd rfl hne
      | cons a r => simpa using this

theorem fmtExp_ok (X : Int) : IsExpText X (fmtExp X) := by
  have hv : ∀ ds : List Nat, ds.foldl (fun a c => 10 * a + (c - 48)) 0 = revVal ds.reverse := by
    intro ds
    have := foldr_revVal ds.reverse
    rwa [List.foldr_reverse] at this
  obtain ⟨ds, h1, h2, h3, h4⟩ := Efs.fmtExp_spec X
  refine ⟨ds, h1, h3, h2, fun hl => ?_, by rw [hv, h4]⟩
  unfold fmtExp at h1
  have e : (toString X.natAbs).toList = Nat.toDigits 10 X.natAbs := by
    rw [Nat.toString_eq_repr, Nat.toList_repr]
  simp only [e, List.cons.injEq] at h1
  obtain ⟨-, h1⟩ := h1
  split at h1
  · rename_i hlt
    rw [← h1] at hl; simp only [List.length_cons] at hl
    omega
  · rw [← h1]
    refine toDigits_head _ (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [h0] at h1
    have : ds.length = 1 := by rw [← h1]; rfl
    omega

theorem special_inf {d : F64} (h : d.isInf = true) (code mode : Nat) (prec : Int) (fl : DtsFlags) (upper : Bool) :
    format_float_short_py d code mode prec fl upper =
      .ok ((if d.sign then [45] else if fl.sign then [43] else []) ++
        (if upper then [73, 78, 70] else [105, 110, 102]), .infinite) := by
  unfold format_float_short_py format_float_short
  rw [(dtoaSpecial_proven d mode prec).1 h]
  cases d.sign <;> cases fl.sign <;> cases fl.no_neg_0 <;> cases upper <;> rfl

theorem special_nan {d : F64} (h : d.isNaN = true) (code mode : Nat) (prec : Int) (fl : DtsFlags) (upper : Bool) :
    format_float_short_py d code mode prec fl upper =
      .ok ((if fl.sign then [43] else []) ++ (if upper then [78, 65, 78] else [110, 97, 110]), .nan) := by
  unfold format_float_short_py format_float_short
  rw [(dtoaSpecial_proven d mode prec).2.1 h]
  cases d.sign <;> cases fl.sign <;> cases fl.no_neg_0 <;> cases upper <;> rfl

theorem not_finite {d : F64} (h : d.isFinite = false) : d.isNaN = true ∨ d.isInf = true := by
  by_cases hf : d.frac = 0
  · right; rw [isInf_eq]
    refine ⟨?_, hf⟩
    apply Classical.byContradiction; intro hb
    have := (isFinite_eq d).2 (by have := bexp_lt d; omega)
    rw [h] at this; cases this
  · left; rw [isNaN_eq]
    refine ⟨?_, hf⟩
    apply Classical.byContradiction; intro hb
    have := (isFinite_eq d).2 (by have := bexp_lt d; omega)
    rw [h] at this; cases this

end Ffs

open Ffs

theorem formatFloatShortText_proven : FormatFloatShortText := by
  refine ⟨fmtExp_ok, fun d code mode prec fl upper h0 h1 => ?_⟩
  refine ⟨fun hm => ⟨fun h => special_nan h .., fun h => special_inf h .., fun h => outcome_finite h fl upper h0 h1 hm⟩,
    fun hc hm => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨o, hd, -, hG, -⟩ := digits_ok h hm h0 h1
    have hg : ((o.digits.length : Int) != 0 && !isDigit (o.digits.headD 0)) = false := by
      cases hD : o.digits with
      | nil => rfl
      | cons a r => simp [hG.dig a (by rw [hD]; simp)]
    unfold format_float_short_py
    rw [ffs_finite hd hg]
    exact ite_eq_left ⟨rfl, hc⟩
  · rcases not_finite h with h | h
    · rw [special_nan h, special_nan h]
    · rw [special_inf h, special_inf h]

theorem doubleToStringText_proven : DoubleToStringText := by
  intro x code p flags
  have hM : precisionMax = 2147483647 - 1024 := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show PyOS_double_to_string_py x code p flags = _
    unfold PyOS_double_to_string_py
    rw [ite_eq_left (by omega)]
  · have hn : ¬ (p > precisionMax ∨ p < -precisionMax) := by omega
    have hw : wrap32 (p + 1) = p + 1 := by simp only [wrap32]; omega
    have out : ∀ (c m : Nat) (q : Int) (u : Bool), -(2 : Int) ^ 31 ≤ q → q < 2 ^ 31 →
        ((c = 101 ∨ c = 103) ∧ m = 2) ∨ (c = 102 ∧ m = 3) ∨ (c = 114 ∧ m = 0) →
        DtsOutcome x c m q (dtsFlags flags) u (format_float_short_py x c m q (dtsFlags flags) u) :=
      fun c m q u a b hm => (formatFloatShortText_proven.2 x c m q (dtsFlags flags) u a b).1 hm
    unfold PyOS_double_to_string_py
    simp only [ite_eq_right hn, hw]
    refine ⟨fun hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
      obtain ⟨a, b, c, d, e, f, g⟩ := hc
      simp only [a, b, c, d, e, f, g, ↓reduceIte]
    · rintro rfl hp; exact ite_eq_left hp
    · rintro rfl rfl; exact out 114 0 0 false (by decide) (by decide) (by decide)
    · rintro (rfl | rfl)
      · exact out 101 2 (p + 1) false (by omega) (by omega) (by decide)
      · exact out 101 2 (p + 1) true (by omega) (by omega) (by decide)
    · rintro (rfl | rfl)
      · exact out 102 3 p false (by omega) (by omega) (by decide)
      · exact out 102 3 p true (by omega) (by omega) (by decide)
    · rintro (rfl | rfl)
      · exact out 103 2 _ false (by split <;> omega) (by split <;> omega) (by decide)
      · exact out 103 2 _ true (by split <;> omega) (by split <;> omega) (by decide)

/-- `PyOS_double_to_string(0.01, 'g', -1, Py_DTSF_ALT, NULL)`: one digit, `decpt = -1`, no exponent
because `-4 < -1 <= precision`, and `vdigits_end = -1`. -/
theorem vdigitsAssertHolds_refuted : ¬ VdigitsAssertHolds := by
  intro h
  have hd : _Py_dg_dtoa (F64.ofBits 0x3f847ae147ae147b) 2 (if (-1 : Int) = 0 then 1 else -1) = some { digits := [49], decpt := -1, sign := false } := by
    decide +kernel
  have := (h (F64.ofBits 0x3f847ae147ae147b) (-1) 4 { digits := [49], decpt := -1, sign := false }
    (by decide +kernel) (by decide)).2.2.2 hd
  exact absurd this.2.2.1 (by decide)

end PyLean.Binary64
