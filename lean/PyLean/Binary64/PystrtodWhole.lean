import PyLean.Binary64.FloatStr

/-!
The string-to-number functions of `Python/pystrtod.c`, CPython 3.15.2, on every string and with
every outcome: `_Py_parse_inf_or_nan` (:27-58), `_PyOS_ascii_strtod` (:92-113, the version compiled
when `_PY_SHORT_FLOAT_REPR == 1`), `PyOS_string_to_double` (:298-331) and
`_Py_string_to_number_with_underscores` (:344-402).

`Dtoa.lean` has the short models `float()` and `complex()` run on, which leave out the text of the
errors. Here are the C functions with their arguments and outcomes; `s2d_short` and
`numberWithUnderscores_short` relate the two. Running out of memory (`MemoryError`, `errno == ENOMEM`
at :309-312) is out of scope.
-/

namespace PyLean.Binary64
open F64 DStr

/-! ## `%.200s` -/

/-- `IS_CONTINUATION_BYTE`. -/
def isCont (c : Nat) : Bool := 0x80 ≤ c && c < 0xC0

/-- UTF-8 decoding with the error handler `replace`, `unicode_decode_utf8_impl`,
unicodeobject.c:5186-5306, with `utf8_decode`, stringlib/codecs.h:22-252: each maximal start of a
sequence that breaks off, or a byte that starts none, is one U+FFFD. `cut` is `consumed != NULL`: a
sequence that runs into the end is dropped instead (:5215-5217, :5227-5233). The first argument is
fuel, the length. -/
def utf8Replace (cut : Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | f + 1, c :: s =>
    let eof : List Nat := if cut then [] else [0xFFFD]
    if c < 0x80 then c :: utf8Replace cut f s
    else if c < 0xC2 then 0xFFFD :: utf8Replace cut f s
    else if c < 0xE0 then
      match s with
      | [] => eof
      | c2 :: s2 =>
        if !isCont c2 then 0xFFFD :: utf8Replace cut f s
        else ((c - 0xC0) * 64 + (c2 - 0x80)) :: utf8Replace cut f s2
    else if c < 0xF0 then
      match s with
      | [] => eof
      | c2 :: s2 =>
        if !isCont c2 || (if c2 < 0xA0 then c == 0xE0 else c == 0xED) then
          if cut && c == 0xED && s2.isEmpty && isCont c2 then []
          else 0xFFFD :: utf8Replace cut f s
        else
          match s2 with
          | [] => eof
          | c3 :: s3 =>
            if !isCont c3 then 0xFFFD :: utf8Replace cut f s2
            else ((c - 0xE0) * 4096 + (c2 - 0x80) * 64 + (c3 - 0x80)) :: utf8Replace cut f s3
    else if c < 0xF5 then
      match s with
      | [] => eof
      | c2 :: s2 =>
        if !isCont c2 || (if c2 < 0x90 then c == 0xF0 else c == 0xF4) then
          0xFFFD :: utf8Replace cut f s
        else
          match s2 with
          | [] => eof
          | c3 :: s3 =>
            if !isCont c3 then 0xFFFD :: utf8Replace cut f s2
            else
              match s3 with
              | [] => eof
              | c4 :: s4 =>
                if !isCont c4 then 0xFFFD :: utf8Replace cut f s3
                else ((c - 0xF0) * 262144 + (c2 - 0x80) * 4096 + (c3 - 0x80) * 64 + (c4 - 0x80)) ::
                  utf8Replace cut f s4
    else 0xFFFD :: utf8Replace cut f s

/-- `%.<p>s` of `PyUnicode_FromFormat`, `unicode_fromformat_write_utf8`, unicodeobject.c:2622-2661,
for the C string that starts `t`: at most `p` bytes and none from the first NUL on (:2633-2636). Only
if all `p` are there is a character cut in half at the end left out (:2637-2644). -/
def formatS (p : Nat) (t : List Nat) : List Nat :=
  let raw := (t.takeWhile (· != 0)).take p
  utf8Replace (raw.length == p) raw.length raw

def cText (l : List Nat) : String := String.ofList (l.map Char.ofNat)

/-- `"could not convert string to float: '%.200s'"`, pystrtod.c:314-316 and :318-320. -/
def couldNotConvert (t : List Nat) : PyExc :=
  .valueError ("could not convert string to float: '" ++ cText (formatS 200 t) ++ "'")

/-- `"value too large to convert to float: '%.200s'"`, pystrtod.c:322-324. -/
def tooLargeText (t : List Nat) : String :=
  "value too large to convert to float: '" ++ cText (formatS 200 t) ++ "'"

/-! ## `PyOS_string_to_double` -/

/-- What a call of `PyOS_string_to_double` leaves: the `double` returned, the exception set, and what
was stored through `endptr`, `none` if that is `NULL`. -/
structure S2dOut where
  ret : F64
  exc : Option PyExc
  endp : Option Nat
  deriving DecidableEq

/-- `PyOS_string_to_double(s + start, endptr, overflow_exception)`, pystrtod.c:298-331. `wantEnd` is
`endptr != NULL`; `overflow` is `none` for `NULL` and otherwise builds the exception of that class
from its message. The outer `none` is the model's fuel. -/
def PyOS_string_to_double_py (s : List Nat) (start : Nat) (wantEnd : Bool)
    (overflow : Option (String → PyExc)) : Option S2dOut :=
  match _PyOS_ascii_strtod s start with
  | none => none
  | some (x, fail_pos, erange) =>
    let endp := if wantEnd then some fail_pos else none
    if !wantEnd && (fail_pos == start || at_ s fail_pos != 0) then
      some { ret := dm1, exc := some (couldNotConvert (s.drop start)), endp }
    else if fail_pos == start then
      some { ret := dm1, exc := some (couldNotConvert (s.drop start)), endp }
    else
      match (if erange && F64.ge x.abs d1 then overflow else none) with
      | some cls => some { ret := dm1, exc := some (cls (tooLargeText (s.drop start))), endp }
      | none => some { ret := x, exc := none, endp }

/-- `PyOS_string_to_double` of `Dtoa.lean`, which `float()` and `complex()` are modelled with, is this
function without the text of the messages: the same value or the same class of error, and the same
end. -/
theorem s2d_short (s : List Nat) (start : Nat) (wantEnd : Bool) (overflow : Option String) :
    match PyOS_string_to_double_py s start wantEnd (overflow.map PyExc.named),
        PyOS_string_to_double s start wantEnd overflow with
    | none, none => True
    | some o, some (r, e) => (wantEnd = true → o.endp = some e) ∧
      match o.exc, r with
      | none, .ok x => o.ret = x
      | some a, .error b => a.className = b.className
      | _, _ => False
    | _, _ => False := by
  unfold PyOS_string_to_double_py PyOS_string_to_double
  cases _PyOS_ascii_strtod s start with
  | none => trivial
  | some r =>
    obtain ⟨x, e, er⟩ := r
    simp only
    by_cases h1 : (!wantEnd && (e == start || at_ s e != 0)) = true
    · simp only [h1, ↓reduceIte]
      exact ⟨fun h => by simp [h], rfl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (e == start) = true
      · simp only [h2, ↓reduceIte]
        exact ⟨fun h => by simp [h], rfl⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases overflow with
        | none => simp
        | some c =>
          by_cases h3 : (er && F64.ge x.abs d1) = true
          · simp only [h3, ↓reduceIte, Option.map_some, Option.isSome_some, Bool.and_self]
            exact ⟨fun h => by simp [h], by first | rfl | trivial⟩
          · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
            exact ⟨fun h => by simp [h], by first | rfl | trivial⟩

/-! ## `_Py_string_to_number_with_underscores` -/

/-- `_Py_string_to_number_with_underscores(s, orig_len, what, obj, arg, innerfunc)`,
pystrtod.c:344-402. `s` is the buffer of `orig_len` bytes without the NUL after it (the `assert` at
:354), `inner` is `innerfunc` with its `arg`, given a buffer and a length, and `repr` is what `%R`
gets from `repr(obj)`; if that raises, `PyErr_Format` leaves its exception (errors.c:1228-1233). -/
def numberWithUnderscores {α : Type} (s : List Nat) (what : String) (repr : Py String)
    (inner : List Nat → Nat → Py α) : Py α :=
  let error : Py α :=
    match repr with
    | .ok r => .error (.valueError ("could not convert string to " ++ what ++ ": " ++ r))
    | .error e => .error e
  if !(s.takeWhile (· != 0)).contains 95 then inner s s.length
  else
    match underscoreScan s 0 0 [] with
    | none => error
    | some (dup, p, prev) =>
      if prev == 95 then error
      else if p != s.length then error
      else inner dup dup.length

/-- The model in `Dtoa.lean`, which has no `obj`, is this function with an empty `repr`, up to the `~`
that marks the message as cut. -/
theorem numberWithUnderscores_short {α : Type} (s : List Nat) (what : String) (inner : List Nat → Nat → Py α) :
    (∀ x, _Py_string_to_number_with_underscores s what inner = .ok x ↔
      numberWithUnderscores s what (.ok "") inner = .ok x) := by
  intro x
  unfold _Py_string_to_number_with_underscores numberWithUnderscores
  simp only
  split
  · exact Iff.rfl
  · cases underscoreScan s 0 0 [] with
    | none => simp
    | some r =>
      obtain ⟨dup, p, prev⟩ := r
      simp only
      split
      · simp
      · split <;> simp

/-! ## What starts a string -/

/-- `t` starts with something `_PyOS_ascii_strtod` converts, taken as long as possible: its value, its
length, and whether `errno` is `ERANGE`.

* A decimal numeral (`Numeral`) with at most `MAX_DIGITS` digits after its leading zeros and after its
  point: `readMag` with the sign, and `ERANGE` exactly when `errnoVal` is past the overflow threshold.
* `inf` and `infinity`, in any mix of cases, after an optional sign: an infinity with that sign. `inf`
  is taken alone only when `inity` does not follow.
* `nan` in the same way: the quiet NaN, with its sign bit set for `-`. -/
inductive Converts : List Nat → F64 → Nat → Bool → Prop where
  | numeral (n : Numeral) (rest : List Nat) : n.Valid → n.Stops rest →
      n.digits.length - lz n.digits ≤ MAX_DIGITS → (n.frac.getD []).length ≤ MAX_DIGITS →
      Converts (n.text ++ rest) (if n.sign = some true then n.readMag.neg else n.readMag) n.text.length
        (decide (overflowLimit < n.errnoVal))
  | infinity (sg : Option Bool) (w rest : List Nat) : w.map toLower = lowerInfinity →
      Converts (Numeral.signText sg ++ (w ++ rest)) (F64.inf (sg = some true))
        ((Numeral.signText sg).length + 8) false
  | inf (sg : Option Bool) (w rest : List Nat) : w.map toLower = lowerInf →
      (rest.take 5).map toLower ≠ [105, 110, 105, 116, 121] →
      Converts (Numeral.signText sg ++ (w ++ rest)) (F64.inf (sg = some true))
        ((Numeral.signText sg).length + 3) false
  | nan (sg : Option Bool) (w rest : List Nat) : w.map toLower = lowerNan →
      Converts (Numeral.signText sg ++ (w ++ rest)) (if sg = some true then qnan.neg else qnan)
        ((Numeral.signText sg).length + 3) false

/-! ## `_Py_parse_inf_or_nan` -/

/-- `_Py_parse_inf_or_nan(p, &end)`, pystrtod.c:27-58, on every string `t`, at any place in a buffer:

* after an optional sign, `infinity` in any mix of cases gives an infinity and the end 8 characters
  on; `inf` that `inity` does not follow gives one 3 characters on, whatever follows it
  (`infinit`, `infx`); `nan` gives a NaN 3 characters on. The sign goes to the result, to the sign
  bit of the NaN too.
* Every other string gives `-1.0` and the start, before the sign. The hypothesis is that neither
  `inf` nor `nan` stands after an optional sign, so the four cases are all strings. -/
def ParseInfOrNanWhole : Prop :=
  (∀ (pre : List Nat) (sg : Option Bool) (w rest : List Nat), w.map toLower = lowerInfinity →
    _Py_parse_inf_or_nan (pre ++ (Numeral.signText sg ++ (w ++ rest))) pre.length =
      (F64.inf (sg = some true), pre.length + (Numeral.signText sg).length + 8)) ∧
  (∀ (pre : List Nat) (sg : Option Bool) (w rest : List Nat), w.map toLower = lowerInf →
    (rest.take 5).map toLower ≠ [105, 110, 105, 116, 121] →
    _Py_parse_inf_or_nan (pre ++ (Numeral.signText sg ++ (w ++ rest))) pre.length =
      (F64.inf (sg = some true), pre.length + (Numeral.signText sg).length + 3)) ∧
  (∀ (pre : List Nat) (sg : Option Bool) (w rest : List Nat), w.map toLower = lowerNan →
    _Py_parse_inf_or_nan (pre ++ (Numeral.signText sg ++ (w ++ rest))) pre.length =
      (if sg = some true then qnan.neg else qnan, pre.length + (Numeral.signText sg).length + 3)) ∧
  (∀ pre t : List Nat,
    (∀ (sg : Option Bool) (w rest : List Nat), t = Numeral.signText sg ++ (w ++ rest) →
      w.map toLower ≠ lowerInf ∧ w.map toLower ≠ lowerNan) →
    _Py_parse_inf_or_nan (pre ++ t) pre.length = (dm1, pre.length))

namespace DStr

theorem toLower_zero : toLower 0 = 0 := by decide

/-- `case_insensitive_match` against the front of what stands at `i`. -/
theorem cim_take {s u : List Nat} {i : Nat} (hs : ∀ k, at_ s (i + k) = at_ u k) (t : List Nat)
    (h0 : 0 ∉ t) : case_insensitive_match s i t = decide ((u.take t.length).map toLower = t) := by
  rw [Bool.eq_iff_iff, caseInsensitiveMatch_proven, decide_eq_true_eq]
  have hg : ∀ j, j < t.length → t.getD j 0 ≠ 0 := fun j hj h => h0 (by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
    rw [← h]; exact List.getElem_mem hj)
  constructor
  · intro h
    have hl : t.length ≤ u.length := by
      apply Nat.not_lt.1; intro hc
      have h1 := h u.length hc
      rw [hs, at_big (Nat.le_refl _), toLower_zero] at h1
      exact hg _ hc h1.symm
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    have h3 := h j h2
    rw [hs] at h3
    simp only [at_, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      List.getElem?_eq_getElem (show j < u.length by omega), Option.getD_some] at h3
    simpa using h3
  · intro h j hj
    have hl : t.length ≤ u.length := by
      have := congrArg List.length h; simp at this; omega
    rw [hs, ← h]
    simp only [at_, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hj, ↓reduceIte]
    rw [List.getElem?_eq_getElem (show j < u.length by omega)]; rfl

/-- The body after the sign. -/
theorem parse_body {pre u : List Nat} {sg : Option Bool} (h : sg = none → at_ u 0 ≠ 43 ∧ at_ u 0 ≠ 45) :
    _Py_parse_inf_or_nan (pre ++ (Numeral.signText sg ++ u)) pre.length =
      if (u.take 3).map toLower = lowerInf then
        (F64.inf (sg = some true), if ((u.drop 3).take 5).map toLower = [105, 110, 105, 116, 121]
          then pre.length + (Numeral.signText sg).length + 3 + 5 else pre.length + (Numeral.signText sg).length + 3)
      else if (u.take 3).map toLower = lowerNan then
        (if sg = some true then qnan.neg else qnan, pre.length + (Numeral.signText sg).length + 3)
      else (dm1, pre.length) := by
  have hs := signPart_split (pre := pre) h
  unfold signPart at hs
  have a0 : ∀ k, at_ (pre ++ (Numeral.signText sg ++ u)) (pre.length + (Numeral.signText sg).length + k) = at_ u k :=
    fun k => by rw [Nat.add_assoc, at_pre, at_app]
  have a3 : ∀ k, at_ (pre ++ (Numeral.signText sg ++ u)) (pre.length + (Numeral.signText sg).length + 3 + k) =
      at_ (u.drop 3) k := fun k => by rw [Nat.add_assoc _ 3 k, a0, at_drop]
  unfold _Py_parse_inf_or_nan
  simp only [hs]
  rw [cim_take a0 [105, 110, 102] (by decide), cim_take a3 [105, 110, 105, 116, 121] (by decide),
    cim_take a0 [110, 97, 110] (by decide)]
  simp only [decide_eq_true_eq]
  rfl

/-- The character that starts a word is no sign. -/
theorem word_nosign {w rest : List Nat} (h : (w.map toLower).headD 0 = 105 ∨ (w.map toLower).headD 0 = 110) :
    at_ (w ++ rest) 0 ≠ 43 ∧ at_ (w ++ rest) 0 ≠ 45 := by
  cases w with
  | nil => exact absurd h (by decide)
  | cons c cs =>
    have h : toLower c = 105 ∨ toLower c = 110 := h
    show c ≠ 43 ∧ c ≠ 45
    constructor <;> rintro rfl <;> exact absurd h (by decide)

theorem word_take {w rest t : List Nat} (h : w.map toLower = t) (k : Nat) (hk : k ≤ t.length) :
    ((w ++ rest).take k).map toLower = t.take k := by
  have hl : w.length = t.length := by rw [← h, List.length_map]
  rw [List.take_append_of_le_length (by omega), List.map_take, h]

theorem word_drop {w rest t : List Nat} (h : w.map toLower = t) (k n : Nat) (hk : k + n ≤ t.length) :
    (((w ++ rest).drop k).take n).map toLower = (t.drop k).take n := by
  have hl : w.length = t.length := by rw [← h, List.length_map]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.map_take, List.map_drop, h]

theorem parseInfOrNanWhole_proven : ParseInfOrNanWhole := by
  refine ⟨fun pre sg w rest h => ?_, fun pre sg w rest h h2 => ?_, fun pre sg w rest h => ?_, fun pre t h => ?_⟩
  · rw [parse_body (fun _ => word_nosign (by rw [h]; decide)), word_take h 3 (by decide), word_drop h 3 5 (by decide),
      ite_eq_left (by decide), ite_eq_left (by decide)]
  · have hl : w.length = 3 := by have := congrArg List.length h; simpa [lowerInf] using this
    rw [parse_body (fun _ => word_nosign (by rw [h]; decide)), word_take h 3 (by decide), ite_eq_left (by decide),
      ite_eq_right (by rw [← hl, List.drop_left]; exact h2)]
  · rw [parse_body (fun _ => word_nosign (by rw [h]; decide)), word_take h 3 (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
  · obtain ⟨sg, u, rfl, h2⟩ := sign_split t
    have h3 := h sg (u.take 3) (u.drop 3) (by rw [List.take_append_drop])
    rw [parse_body h2, ite_eq_right h3.1, ite_eq_right h3.2]

end DStr

/-! ## `_PyOS_ascii_strtod` -/

/-- `_PyOS_ascii_strtod(nptr, &end)`, pystrtod.c:92-113, on every string `t`, at any place in a
buffer: if `t` starts with something it converts, the value, the end and `errno` that `Converts`
gives; otherwise `-1.0`, the start and `errno` 0, which it has set (:101). `Converts` gives at most one answer. -/
def AsciiStrtodWhole : Prop :=
  (∀ (pre t : List Nat) (v : F64) (len : Nat) (er : Bool), Converts t v len er →
    0 < len ∧ _PyOS_ascii_strtod (pre ++ t) pre.length = some (v, pre.length + len, er)) ∧
  (∀ pre t : List Nat, (∀ v len er, ¬ Converts t v len er) →
    _PyOS_ascii_strtod (pre ++ t) pre.length = some (dm1, pre.length, false))

namespace DStr

theorem text_pos {n : Numeral} (hv : n.Valid) : 0 < n.text.length := by
  have h := List.length_pos_iff.2 hv.2.1
  unfold Numeral.digits at h
  unfold Numeral.text
  cases hf : n.frac <;> rw [hf] at h <;> simp [Numeral.fracText] at h ⊢ <;> omega

/-- Nothing for `_Py_dg_strtod` in front of a word. -/
theorem dg_word (pre : List Nat) (sg : Option Bool) {w : List Nat} (rest : List Nat)
    (h : (w.map toLower).headD 0 = 105 ∨ (w.map toLower).headD 0 = 110) :
    _Py_dg_strtod (pre ++ (Numeral.signText sg ++ (w ++ rest))) pre.length = some (d0, pre.length, false) := by
  have hd : isDigit (at_ (w ++ rest) 0) = false ∧ at_ (w ++ rest) 0 ≠ 46 := by
    cases w with
    | nil => exact absurd h (by decide)
    | cons c cs =>
      have h : toLower c = 105 ∨ toLower c = 110 := h
      show isDigit c = false ∧ c ≠ 46
      unfold toLower at h
      unfold isDigit
      split at h
      · rename_i hc; simp at hc; refine ⟨?_, by omega⟩; simp; omega
      · refine ⟨?_, by omega⟩; simp; omega
  have hno := no_numeral (sg := sg) (fun _ => word_nosign (rest := rest) h) hd.1 (fun h => absurd h hd.2)
  rcases strtodEveryInput_proven pre (Numeral.signText sg ++ (w ++ rest)) with ⟨n, r, hv, -, he, -⟩ | ⟨-, h2⟩
  · exact absurd he (hno n r hv)
  · exact h2

theorem ascii_of_start {s : List Nat} {i : Nat} (h : _Py_dg_strtod s i = some (d0, i, false)) {v : F64} {e : Nat}
    (h2 : _Py_parse_inf_or_nan s i = (v, e)) : _PyOS_ascii_strtod s i = some (v, e, false) := by
  unfold _PyOS_ascii_strtod; rw [h]; simp [h2]

theorem asciiStrtodWhole_proven : AsciiStrtodWhole := by
  obtain ⟨w1, w2, w3, w4⟩ := parseInfOrNanWhole_proven
  constructor
  · intro pre t v len er h
    cases h with
    | numeral n rest hv hs hl hf =>
      have hp := text_pos hv
      refine ⟨hp, ?_⟩
      have hne : (pre.length + n.text.length == pre.length) = false := beq_false_of_ne (by omega)
      unfold _PyOS_ascii_strtod
      rw [strtod_errno hv hs hl hf]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
    | infinity sg w rest h =>
      refine ⟨by omega, ?_⟩
      rw [ascii_of_start (dg_word pre sg rest (by rw [h]; decide)) (w1 pre sg w rest h), Nat.add_assoc]
    | inf sg w rest h h2 =>
      refine ⟨by omega, ?_⟩
      rw [ascii_of_start (dg_word pre sg rest (by rw [h]; decide)) (w2 pre sg w rest h h2), Nat.add_assoc]
    | nan sg w rest h =>
      refine ⟨by omega, ?_⟩
      rw [ascii_of_start (dg_word pre sg rest (by rw [h]; decide)) (w3 pre sg w rest h), Nat.add_assoc]
  · intro pre t h
    have hd : _Py_dg_strtod (pre ++ t) pre.length = some (d0, pre.length, false) := by
      rcases strtodEveryInput_proven pre t with ⟨n, rest, hv, hs, rfl, h2⟩ | ⟨-, h2⟩
      · split at h2
        · rename_i hb; exact absurd (Converts.numeral n rest hv hs hb.1 hb.2) (h _ _ _)
        · exact h2
      · exact h2
    refine ascii_of_start hd (w4 pre t fun sg w rest ht => ⟨fun hw => ?_, fun hw => ?_⟩)
    · subst ht
      by_cases h5 : (rest.take 5).map toLower = [105, 110, 105, 116, 121]
      · have := Converts.infinity sg (w ++ rest.take 5) (rest.drop 5) (by rw [List.map_append, hw, h5]; rfl)
        rw [List.append_assoc, List.take_append_drop] at this
        exact h _ _ _ this
      · exact h _ _ _ (Converts.inf sg w rest hw h5)
    · subst ht; exact h _ _ _ (Converts.nan sg w rest hw)

end DStr

/-! ## `PyOS_string_to_double`, every outcome -/

/-- `PyOS_string_to_double(s, endptr, overflow_exception)`, pystrtod.c:298-331, on every string `t`,
at any place in a buffer, with `endptr` `NULL` or not and `overflow_exception` `NULL` or any class.
What is converted, and to what, is `Converts`.

* `t` starts with something that converts, to `v`, `len` characters long.
  * `endptr` is `NULL` and the string goes on after it: `ValueError`, and `-1.0` is returned.
  * Otherwise, `errno` is `ERANGE` and there is an `overflow_exception`: that exception, and `-1.0`.
  * Otherwise `v`, without an exception: an infinity on overflow if `overflow_exception` is `NULL`.
  In each case `*endptr`, if there is one, is just past what was converted, whatever follows.
* It does not: `ValueError`, `-1.0`, and `*endptr`, if there is one, is the start.

The texts are `could not convert string to float: '...'` and `value too large to convert to float:
'...'` with at most 200 bytes of the string, up to its NUL, decoded as UTF-8 with `replace`. For a
string of ASCII characters those are its first 200 characters. -/
def StringToDoubleWhole : Prop :=
  (∀ (pre t : List Nat) (wantEnd : Bool) (overflow : Option (String → PyExc)) (v : F64) (len : Nat) (er : Bool),
    Converts t v len er →
    let endp := if wantEnd then some (pre.length + len) else none
    PyOS_string_to_double_py (pre ++ t) pre.length wantEnd overflow = some (
      if wantEnd = false ∧ at_ t len ≠ 0 then { ret := dm1, exc := some (couldNotConvert t), endp }
      else match er, overflow with
        | true, some cls => { ret := dm1, exc := some (cls (tooLargeText t)), endp }
        | _, _ => { ret := v, exc := none, endp })) ∧
  (∀ (pre t : List Nat) (wantEnd : Bool) (overflow : Option (String → PyExc)),
    (∀ v len er, ¬ Converts t v len er) →
    PyOS_string_to_double_py (pre ++ t) pre.length wantEnd overflow =
      some { ret := dm1, exc := some (couldNotConvert t), endp := if wantEnd then some pre.length else none }) ∧
  (∀ t rest : List Nat, (∀ c ∈ t, 0 < c ∧ c < 128) → at_ rest 0 = 0 →
    couldNotConvert (t ++ rest) =
      .valueError ("could not convert string to float: '" ++ cText (t.take 200) ++ "'") ∧
    tooLargeText (t ++ rest) = "value too large to convert to float: '" ++ cText (t.take 200) ++ "'")

namespace DStr

/-- `ERANGE` comes with an infinity. -/
theorem converts_erange {t : List Nat} {v : F64} {len : Nat} {er : Bool} (h : Converts t v len er) (he : er = true) :
    F64.ge v.abs d1 = true := by
  cases h with
  | infinity => cases he
  | inf => cases he
  | nan => cases he
  | numeral n rest hv hs hl hf =>
    have hlim : overflowLimit < n.errnoVal := by simpa using he
    obtain ⟨er, a1, a2, -⟩ := (strtodNumeral_proven n [] rest hv hs hl hf).1
    rw [strtod_errno hv hs hl hf] at a1
    simp only [Option.some.injEq, Prod.mk.injEq] at a1
    have ho := a2 (by rw [← a1.2.2]; simpa using hlim)
    have hm : n.readMag = F64.inf false := by
      unfold Numeral.readMag
      rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ofRat_inf (Rat.le_of_lt h2)
    rw [hm]
    split <;> decide +kernel

theorem utf8_ascii (cut : Bool) : ∀ (f : Nat) (l : List Nat), l.length ≤ f → (∀ c ∈ l, c < 128) →
    utf8Replace cut f l = l := by
  intro f
  induction f with
  | zero => intro l h _; cases l with
    | nil => rfl
    | cons c cs => simp at h
  | succ f ih =>
    intro l h1 h2
    cases l with
    | nil => rfl
    | cons c cs =>
      unfold utf8Replace
      simp only [ite_eq_left (show c < 0x80 from h2 c (by simp))]
      rw [ih cs (by simpa using h1) (fun d hd => h2 d (by simp [hd]))]

theorem formatS_ascii {t rest : List Nat} (h : ∀ c ∈ t, 0 < c ∧ c < 128) (h0 : at_ rest 0 = 0) (p : Nat) :
    formatS p (t ++ rest) = t.take p := by
  have hw : (t ++ rest).takeWhile (· != 0) = t := by
    induction t with
    | nil =>
      cases rest with
      | nil => rfl
      | cons c cs => have : c = 0 := h0; subst this; rfl
    | cons c cs ih =>
      have hc : (c != 0) = true := by have := (h c (by simp)).1; simp; omega
      rw [List.cons_append, List.takeWhile_cons, hc]
      simp only [↓reduceIte]
      rw [ih (fun d hd => h d (by simp [hd]))]
  unfold formatS
  simp only [hw]
  exact utf8_ascii _ _ _ (Nat.le_refl _) (fun c hc => (h c (List.mem_of_mem_take hc)).2)

theorem stringToDoubleWhole_proven : StringToDoubleWhole := by
  have hdrop : ∀ pre t : List Nat, (pre ++ t).drop pre.length = t := fun pre t => List.drop_left
  refine ⟨fun pre t wantEnd overflow v len er h => ?_, fun pre t wantEnd overflow h => ?_, fun t rest h h0 => ?_⟩
  · intro endp
    obtain ⟨hp, ha⟩ := asciiStrtodWhole_proven.1 pre t v len er h
    have hne : (pre.length + len == pre.length) = false := beq_false_of_ne (by omega)
    unfold PyOS_string_to_double_py
    rw [ha]
    simp only [hne, Bool.false_or, at_pre, hdrop, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : wantEnd = false ∧ at_ t len ≠ 0
    · have : (!wantEnd && at_ t len != 0) = true := by simp [hc.1, hc.2]
      rw [ite_eq_left this, ite_eq_left hc]
      try simp [endp, hc.1]
    · have : (!wantEnd && at_ t len != 0) = false := by
        cases wantEnd with
        | true => rfl
        | false =>
          have : at_ t len = 0 := Classical.not_not.1 fun h => hc ⟨rfl, h⟩
          simp [this]
      simp only [this, Bool.false_eq_true, ↓reduceIte, hc]
      cases er with
      | false => simp [endp]
      | true =>
        rw [converts_erange h rfl]
        cases overflow <;> simp [endp]
  · have ha := asciiStrtodWhole_proven.2 pre t h
    unfold PyOS_string_to_double_py
    rw [ha]
    cases wantEnd <;> simp [hdrop]
  · unfold couldNotConvert tooLargeText
    rw [formatS_ascii h h0]; exact ⟨rfl, rfl⟩

end DStr

/-! ## `_Py_string_to_number_with_underscores`, every outcome -/

/-- `_Py_string_to_number_with_underscores`, pystrtod.c:344-402, for every buffer, every `innerfunc`
(any result, any exception) and every `obj`.

* No underscore before the first NUL (`strchr`, :356): the result is that of `innerfunc` on the
  buffer itself, with its whole length. A NUL in it, and an underscore after the NUL, are left to
  `innerfunc`.
* An underscore, no NUL, and a digit right before and right after every underscore: the result is
  that of `innerfunc` on the text without the underscores, with its length, an exception too.
* An underscore before the first NUL, and either a NUL or an underscore that is not between two
  digits (`1__0`, `_1`, `1_`, `1_.5`, `1._5`, `1_e5`): `ValueError` with
  `could not convert string to <what>: ` and `repr(obj)`, or what `repr(obj)` raised, whatever
  `innerfunc` would do. -/
def UnderscoresWhole : Prop :=
  ∀ {α : Type} (s : List Nat) (what : String) (repr : Py String) (inner : List Nat → Nat → Py α),
    (95 ∉ s.takeWhile (· != 0) → numberWithUnderscores s what repr inner = inner s s.length) ∧
    (95 ∈ s.takeWhile (· != 0) → 0 ∉ s → UnderscoresOK s →
      numberWithUnderscores s what repr inner =
        inner (s.filter (· != 95)) (s.filter (· != 95)).length) ∧
    (95 ∈ s.takeWhile (· != 0) → 0 ∈ s ∨ ¬ UnderscoresOK s →
      (∀ r, repr = .ok r → numberWithUnderscores s what repr inner =
        .error (.valueError ("could not convert string to " ++ what ++ ": " ++ r))) ∧
      (∀ e, repr = .error e → numberWithUnderscores s what repr inner = .error e))

namespace DStr

theorem scan_stops : ∀ (s : List Nat) (prev i : Nat) (acc dup : List Nat) (st p : Nat), 0 ∈ s →
    underscoreScan s prev i acc = some (dup, st, p) → st < i + s.length := by
  intro s
  induction s with
  | nil => intro prev i acc dup st p h0 _; cases h0
  | cons c cs ih =>
    intro prev i acc dup st p h0 hs
    unfold underscoreScan at hs
    by_cases hc : c = 0
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
      rw [List.length_cons]; omega
    · have hc' : (c == 0) = false := by simpa using hc
      have h0' : 0 ∈ cs := by
        rcases List.mem_cons.1 h0 with h | h
        · exact absurd h.symm hc
        · exact h
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at hs
      rw [List.length_cons]
      split at hs
      · split at hs
        · cases hs
        · have := ih _ _ _ _ _ _ h0' hs; omega
      · split at hs
        · cases hs
        · have := ih _ _ _ _ _ _ h0' hs; omega

theorem underscoresWhole_proven : UnderscoresWhole := by
  intro α s what repr inner
  refine ⟨fun h => ?_, fun h h0 hu => ?_, fun h hb => ?_⟩
  · have : (s.takeWhile (· != 0)).contains 95 = false := by simpa using h
    unfold numberWithUnderscores; simp only [this, Bool.not_false, ↓reduceIte]
  · have hcon : (s.takeWhile (· != 0)).contains 95 = true := by simpa using h
    obtain ⟨g1, g2⟩ := (ok_iff s).1 hu
    have g2' : (at_ (0 :: s) s.length == 95) = false := by simpa using g2
    unfold numberWithUnderscores
    rw [(scan_us s 0 0 [] h0).1 g1]
    simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte, g2', Nat.zero_add, bne_self_eq_false,
      List.reverse_nil, List.nil_append]
  · have hcon : (s.takeWhile (· != 0)).contains 95 = true := by simpa using h
    have key : numberWithUnderscores s what repr inner = (match repr with
        | .ok r => .error (.valueError ("could not convert string to " ++ what ++ ": " ++ r))
        | .error e => .error e) := by
      unfold numberWithUnderscores
      simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : 0 ∈ s
      · cases hsc : underscoreScan s 0 0 [] with
        | none => rfl
        | some r =>
          obtain ⟨dup, st, p⟩ := r
          have := scan_stops s 0 0 [] dup st p h0 hsc
          have h1 : (st != s.length) = true := by simp; omega
          simp only [h1, ↓reduceIte, ite_self]
      · have hu : ¬ UnderscoresOK s := by
          rcases hb with hb | hb
          · exact absurd hb h0
          · exact hb
        obtain ⟨u1, u2⟩ := scan_us s 0 0 [] h0
        by_cases g1 : Placed 0 s
        · rw [u1 g1]
          have g2 : at_ (0 :: s) s.length = 95 := Classical.not_not.1 fun hc => hu ((ok_iff s).2 ⟨g1, hc⟩)
          simp only [g2, beq_self_eq_true, ↓reduceIte]
        · rw [u2 g1]
    rw [key]
    exact ⟨fun r hr => by rw [hr], fun e he => by rw [he]⟩

end DStr

end PyLean.Binary64
