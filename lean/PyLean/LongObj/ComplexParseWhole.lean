import PyLean.LongObj.ComplexParseProps
import PyLean.LongObj.ComplexDbl

/-!
The whole of `complex_from_string_inner` (`Objects/complexobject.c:951-1071`, CPython 3.15.2)
for every float conversion that consumes only what is there, every string and every length.

`parseSpec` reads the text by its grammar, on what is left of it rather than on an offset:
blanks, an optional `(` and blanks, one of the six forms the comment of :970-988 lists, blanks,
the matching `)` and blanks when there was a `(`, and then the text must have been read up to
`len` exactly. Each form fixes the value: `<float>` is `(z, 0)`, `<float>j` is `(0, z)`,
`<float><signed-float>j` is `(z, y)`, `<float><sign>j` is `(z, ±1)`, `<sign>j` is `(0, ±1)` and
`j` is `(0, 1)`, where `z` and `y` are exactly what the conversion returns (a `-nan` keeps its
sign). Every failure is `ValueError("complex() arg is a malformed string")` (:1067-1069):
`PyOS_string_to_double` reports a failed conversion as `end == s` with a `ValueError` that is
cleared (:992-998, :1005-1011). Its other error, `MemoryError` from `_Py_dg_strtod`'s
allocator, is not modelled, like the allocator's `MemoryError` elsewhere in this file.
-/

namespace PyLean.LongObj.Cplx

open CDouble

section

variable {R : Type} [CDouble R]

/-- One of the six forms at the start of `t`: the real and imaginary parts and what is left,
or `none` when no form matches. -/
def bodySpec (sd : Strtod R) (t : List Nat) : Option (R × R × List Nat) :=
  let (z, n) := sd t
  if n ≠ 0 then
    match t.drop n with
    | c :: u =>
      if isSign c then
        -- <float><signed-float>j | <float><sign>j
        let (y, m) := sd (c :: u)
        if m ≠ 0 then
          match (c :: u).drop m with
          | j :: rest => if isJ j then some (z, y, rest) else none
          | [] => none
        else
          match u with
          | j :: rest => if isJ j then some (z, signOne c, rest) else none
          | [] => none
      else if isJ c then some (zero, z, u)   -- <float>j
      else some (z, zero, c :: u)            -- <float>
    | [] => some (z, zero, [])               -- <float>
  else
    match t with
    | c :: u =>
      if isSign c then
        match u with
        | j :: rest => if isJ j then some (zero, signOne c, rest) else none   -- <sign>j
        | [] => none
      else if isJ c then some (zero, one, u)   -- j
      else none
    | [] => none

/-- `complex(s)` by its grammar: see the module comment. -/
def parseSpec (sd : Strtod R) (s : List Nat) (len : Nat) : Py (Cx R) :=
  let t := s.dropWhile isSpaceC
  let (br, t) : Bool × List Nat :=
    match t with
    | 40 :: u => (true, u.dropWhile isSpaceC)
    | _ => (false, t)
  match bodySpec sd t with
  | none => .error malformed
  | some (x, y, rest) =>
    let rest := rest.dropWhile isSpaceC
    let fin : Option (List Nat) :=
      if br then
        match rest with
        | 41 :: u => some (u.dropWhile isSpaceC)
        | _ => none
      else some rest
    match fin with
    | some u => if s.length - u.length = len then .ok ⟨x, y⟩ else .error malformed
    | none => .error malformed

theorem dropWhile_length_le (f : Nat → Bool) (p : List Nat) : (p.dropWhile f).length ≤ p.length := by
  induction p with
  | nil => simp
  | cons c t ih =>
    simp only [List.dropWhile_cons]
    split
    · simp; omega
    · exact Nat.le_refl _

theorem skipSpace_eq (p : List Nat) (i : Nat) :
    skipSpace p i = (p.dropWhile isSpaceC, i + (p.length - (p.dropWhile isSpaceC).length)) := by
  induction p generalizing i with
  | nil => simp [skipSpace]
  | cons c t ih =>
    simp only [skipSpace, List.dropWhile_cons]
    split
    · rename_i h
      simp only [ih, List.length_cons]
      have := dropWhile_length_le isSpaceC t
      ext <;> simp <;> omega
    · simp

theorem bodySpec_length (sd : Strtod R) (t : List Nat)
    {x y : R} {r : List Nat} (h : bodySpec sd t = some (x, y, r)) : r.length ≤ t.length := by
  unfold bodySpec at h
  rcases hz : sd t with ⟨z, n⟩
  simp only [hz] at h
  by_cases h0 : n ≠ 0
  · simp only [h0, ne_eq, not_false_eq_true, ite_true] at h
    have hdl : (t.drop n).length = t.length - n := List.length_drop
    cases hd : t.drop n with
    | nil => rw [hd] at h; simp at h; obtain ⟨-, -, rfl⟩ := h; simp
    | cons c u =>
      rw [hd] at h hdl
      by_cases hs : isSign c = true
      · simp only [hs, ite_true] at h
        rcases hy : sd (c :: u) with ⟨y₀, m⟩
        simp only [hy] at h
        by_cases hm0 : m ≠ 0
        · simp only [hm0, ne_eq, not_false_eq_true, ite_true] at h
          have hdl2 : ((c :: u).drop m).length = (c :: u).length - m := List.length_drop
          cases hd2 : (c :: u).drop m with
          | nil => rw [hd2] at h; simp at h
          | cons j rest =>
            rw [hd2] at h hdl2
            cases hj : isJ j
            · simp [hj] at h
            · simp [hj] at h; obtain ⟨-, -, rfl⟩ := h; simp at hdl hdl2 ⊢; omega
        · simp only [hm0, ite_false] at h
          cases u with
          | nil => simp at h
          | cons j rest =>
            cases hj : isJ j
            · simp [hj] at h
            · simp [hj] at h; obtain ⟨-, -, rfl⟩ := h; simp at hdl ⊢; omega
      · simp only [hs, Bool.false_eq_true, ite_false] at h
        cases hj : isJ c
        · simp [hj] at h; obtain ⟨-, -, rfl⟩ := h; simp at hdl ⊢; omega
        · simp [hj] at h; obtain ⟨-, -, rfl⟩ := h; simp at hdl ⊢; omega
  · simp only [h0, ite_false] at h
    cases t with
    | nil => simp at h
    | cons c u =>
      by_cases hs : isSign c = true
      · simp only [hs, ite_true] at h
        cases u with
        | nil => simp at h
        | cons j rest =>
          cases hj : isJ j
          · simp [hj] at h
          · simp [hj] at h; obtain ⟨-, -, rfl⟩ := h; simp; omega
      · simp only [hs, Bool.false_eq_true, ite_false] at h
        cases hj : isJ c
        · simp [hj] at h
        · simp [hj] at h; obtain ⟨-, -, rfl⟩ := h; simp

@[simp] theorem isSign_zero : isSign 0 = false := rfl
@[simp] theorem isJ_zero : isJ 0 = false := rfl

theorem parseBody_eq (sd : Strtod R) (hsd : ∀ p, (sd p).2 ≤ p.length) (p : List Nat) (i : Nat) :
    parseBody sd p i =
      (bodySpec sd p).map fun q => (q.1, q.2.1, q.2.2, i + (p.length - q.2.2.length)) := by
  unfold parseBody bodySpec
  rcases hz : sd p with ⟨z, n⟩
  have hn : n ≤ p.length := by have := hsd p; rw [hz] at this; exact this
  simp only [hz]
  by_cases h0 : n ≠ 0
  · simp only [h0, ne_eq, not_false_eq_true, ite_true]
    have hdl : (p.drop n).length = p.length - n := List.length_drop
    cases hd : p.drop n with
    | nil =>
      rw [hd] at hdl
      simp at hdl
      simp [cur]
      omega
    | cons c u =>
      rw [hd] at hdl
      simp only [cur, List.headD_cons, List.tail_cons]
      by_cases hs : isSign c = true
      · simp only [hs, ite_true]
        rcases hy : sd (c :: u) with ⟨y₀, m⟩
        have hm : m ≤ (c :: u).length := by have := hsd (c :: u); rw [hy] at this; exact this
        simp only [hy]
        by_cases hm0 : m ≠ 0
        · simp only [hm0, ne_eq, not_false_eq_true, ite_true]
          have hdl2 : ((c :: u).drop m).length = (c :: u).length - m := List.length_drop
          cases hd2 : (c :: u).drop m with
          | nil => simp [cur]
          | cons j rest =>
            rw [hd2] at hdl2
            simp only [cur, List.headD_cons, List.tail_cons]
            by_cases hj : isJ j = true
            · simp only [hj, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Option.map_some]
              simp at hdl hdl2 hm ⊢
              omega
            · simp [hj]
        · simp only [hm0, ite_false]
          cases u with
          | nil => simp [cur]
          | cons j rest =>
            simp only [cur, List.headD_cons, List.tail_cons]
            by_cases hj : isJ j = true
            · simp only [hj, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Option.map_some]
              simp at hdl ⊢
              omega
            · simp [hj]
      · simp only [hs, Bool.false_eq_true, ite_false]
        by_cases hj : isJ c = true
        · simp only [hj, ite_true, Option.map_some]
          simp at hdl ⊢
          omega
        · simp only [hj, Bool.false_eq_true, ite_false, Option.map_some]
          simp at hdl ⊢
          omega
  · simp only [h0, ite_false]
    cases p with
    | nil => simp [cur]
    | cons c u =>
      simp only [cur, List.headD_cons, List.tail_cons]
      by_cases hs : isSign c = true
      · simp only [hs, ite_true]
        cases u with
        | nil => simp [cur]
        | cons j rest =>
          simp only [cur, List.headD_cons, List.tail_cons]
          by_cases hj : isJ j = true
          · simp [hj]
            omega
          · simp [hj]
      · simp only [hs, Bool.false_eq_true, ite_false]
        by_cases hj : isJ c = true
        · simp [hj]
        · simp [hj]

/-- The part after the opening: the model from `parseBody` on, at offset `i` with `i` plus
what is left being the whole length. -/
theorem after_open (sd : Strtod R) (hsd : ∀ p, (sd p).2 ≤ p.length) (s : List Nat) (len : Nat)
    (br : Bool) (t : List Nat) (i : Nat) (hi : i + t.length = s.length) :
    (match parseBody sd t i with
      | none => (.error malformed : Py (Cx R))
      | some (x, y, p, i) =>
        let (p, i) := skipSpace p i
        let tail : Option (List Nat × Nat) :=
          if br then
            if cur p != chRParen then none
            else some (skipSpace p.tail (i + 1))
          else some (p, i)
        match tail with
        | none => .error malformed
        | some (_, i) =>
          if i != len then .error malformed
          else .ok ⟨x, y⟩) =
    (match bodySpec sd t with
      | none => .error malformed
      | some (x, y, rest) =>
        let rest := rest.dropWhile isSpaceC
        let fin : Option (List Nat) :=
          if br then
            match rest with
            | 41 :: u => some (u.dropWhile isSpaceC)
            | _ => none
          else some rest
        match fin with
        | some u => if s.length - u.length = len then .ok ⟨x, y⟩ else .error malformed
        | none => .error malformed) := by
  rw [parseBody_eq sd hsd]
  cases hb : bodySpec sd t with
  | none => rfl
  | some q =>
    obtain ⟨x, y, r⟩ := q
    have hr := bodySpec_length sd t hb
    simp only [Option.map_some, skipSpace_eq]
    have hd := dropWhile_length_le isSpaceC r
    cases br with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      by_cases he : s.length - (r.dropWhile isSpaceC).length = len
      · have : (i + (t.length - r.length) + (r.length - (r.dropWhile isSpaceC).length) != len) = false := by
          simp; omega
        simp [this, he]
      · have : (i + (t.length - r.length) + (r.length - (r.dropWhile isSpaceC).length) != len) = true := by
          simp; omega
        simp [this, he]
    | true =>
      simp only [ite_true]
      cases hq : r.dropWhile isSpaceC with
      | nil => simp [cur, chRParen]
      | cons c u =>
        by_cases hc : c = 41
        · subst hc
          simp only [cur, List.headD_cons, List.tail_cons, chRParen, bne_self_eq_false,
            Bool.false_eq_true, ite_false]
          rw [hq] at hd
          have hu := dropWhile_length_le isSpaceC u
          simp at hd
          by_cases he : s.length - (u.dropWhile isSpaceC).length = len
          · have : (i + (t.length - r.length) + (r.length - (u.length + 1)) + 1 +
                (u.length - (u.dropWhile isSpaceC).length) != len) = false := by
              simp; omega
            simp [this, he]
          · have : (i + (t.length - r.length) + (r.length - (u.length + 1)) + 1 +
                (u.length - (u.dropWhile isSpaceC).length) != len) = true := by
              simp; omega
            simp [this, he]
        · have : (c != chRParen) = true := by simp [chRParen, hc]
          simp only [cur, List.headD_cons, this, ite_true]
          split <;> simp_all

/-- `complex_from_string_inner`, complexobject.c:951-1071, for every float conversion that
consumes only what is there, every string and every length: exactly `parseSpec`. -/
def ParseWhole : Prop :=
  ∀ (R : Type) [CDouble R] (sd : Strtod R), (∀ p, (sd p).2 ≤ p.length) →
    ∀ (s : List Nat) (len : Nat), complex_from_string_inner sd s len = parseSpec sd s len

theorem parseWhole_proven : ParseWhole := by
  intro R _ sd hsd s len
  unfold complex_from_string_inner parseSpec
  rw [skipSpace_eq s 0]
  have h1 := dropWhile_length_le isSpaceC s
  cases hq : s.dropWhile isSpaceC with
  | nil =>
    have h0 : (cur ([] : List Nat) == chLParen) = false := rfl
    simp only [h0, Bool.false_eq_true, ite_false]
    refine after_open sd hsd s len false [] _ ?_
    rw [hq] at h1
    simp at h1 ⊢
  | cons c u =>
    rw [hq] at h1
    by_cases hc : c = 40
    · subst hc
      have h0 : (cur (40 :: u) == chLParen) = true := rfl
      simp only [h0, ite_true, List.tail_cons]
      rw [skipSpace_eq u]
      have h2 := dropWhile_length_le isSpaceC u
      refine after_open sd hsd s len true _ _ ?_
      simp at h1 ⊢
      omega
    · have h0 : (cur (c :: u) == chLParen) = false := by simp [cur, chLParen, hc]
      simp only [h0, Bool.false_eq_true, ite_false]
      have e : (match c :: u with
          | 40 :: u => (true, u.dropWhile isSpaceC)
          | _ => (false, c :: u) : Bool × List Nat) = (false, c :: u) := by
        split <;> simp_all
      rw [e]
      refine after_open sd hsd s len false _ _ ?_
      simp at h1 ⊢
      omega

end

/-! ### Witnesses against wrong parsers, with the conversion the difftest runs

Each was checked on 3.15.2: `complex('(1]')`, `complex('1+')` and `complex('1j\x00')` raise
`ValueError: complex() arg is a malformed string`; `complex('2j')` is `2j`, `complex(' 1 ')` is
`(1+0j)`, and `complex('-nan')` has the real part `0xfff8000000000000`. A parser that skips
any character where `)` belongs, accepts `<float><sign>` without the `j`, ignores the length
(stopping at a NUL), swaps the parts of `<float>j`, or drops the sign of `-nan` fails one. -/

theorem parse_witnesses :
    parseSpec Dbl.asciiStrtod [40, 49, 93] 3 = .error malformed ∧
    parseSpec Dbl.asciiStrtod [49, 43] 2 = .error malformed ∧
    parseSpec Dbl.asciiStrtod [49, 106, 0] 3 = .error malformed ∧
    parseSpec Dbl.asciiStrtod [50, 106] 2 = .ok ⟨⟨0⟩, ⟨0x4000000000000000⟩⟩ ∧
    parseSpec Dbl.asciiStrtod [32, 49, 32] 3 = .ok ⟨⟨0x3ff0000000000000⟩, ⟨0⟩⟩ ∧
    parseSpec Dbl.asciiStrtod [45, 110, 97, 110] 4 = .ok ⟨⟨0xfff8000000000000⟩, ⟨0⟩⟩ := by
  decide +kernel

end PyLean.LongObj.Cplx
