import PyLean.UnicodeObj.ObjectEscape

/-!
What `_PyUnicode_DecodeUnicodeEscapeInternal2` (Objects/unicodeobject.c:6522-6769, CPython 3.15.2)
decodes when nothing fails: every escape of the table in Doc/reference/lexical_analysis.rst
("Escape sequences", which Doc/library/codecs.rst gives for `unicode_escape`), stated as the
inductive relation `DocDec` over the bytes, independently of the step function of the model:

* a byte other than `\` is the character with that code (the Latin-1 reading, :6583-6587);
* `\` newline is nothing (:6601); `\\ \' \" \a \b \f \n \r \t \v` are their characters
  (:6602-6614);
* `\ooo`: one to three octal digits, as many as there are (:6617-6636), with the value they spell,
  also above 0o377 (which only warns);
* `\xhh`, `\uxxxx`, `\Uxxxxxxxx`: exactly 2, 4, 8 hex digits of either case, the value at most
  U+10FFFF (:6640-6683);
* `\N{name}`: a nonempty name without `}` that the name database knows (:6686-6724), the database
  being the parameter `names` (see `_PyUnicode_GetNameCAPI`);
* `\` before any other byte is both bytes (the deprecated `default:`, :6726-6736).
-/

namespace PyLean.UnicodeObj.EscDoc

open PyLean PyLean.UnicodeObj

/-- `c` is the hex digit of value `v` (`0-9`, `a-f`, `A-F`), stated from the value. -/
def HexDigit (c v : Nat) : Prop :=
  (v < 10 ∧ c = 48 + v) ∨ (10 ≤ v ∧ v < 16 ∧ (c = 87 + v ∨ c = 55 + v))

/-- The simple escapes of the table: the byte after `\` and the character. -/
def docSimple : List (Nat × Nat) :=
  [(92, 92), (39, 39), (34, 34), (97, 7), (98, 8), (102, 12), (110, 10), (114, 13), (116, 9), (118, 11)]

def isOct (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 55

/-- `b` decodes to `s` by the documented table, every escape complete and valid. -/
inductive DocDec (names : List Nat → Option Nat) : List Nat → Str → Prop
  | nil : DocDec names [] []
  | plain {c r s} : c ≠ 92 → DocDec names r s → DocDec names (c :: r) (c :: s)
  | cont {r s} : DocDec names r s → DocDec names (92 :: 10 :: r) s
  | simple {e v r s} : (e, v) ∈ docSimple → DocDec names r s → DocDec names (92 :: e :: r) (v :: s)
  | oct1 {a r s} : isOct a → (∀ x, r.head? = some x → ¬ isOct x) → DocDec names r s →
      DocDec names (92 :: a :: r) ((a - 48) :: s)
  | oct2 {a b r s} : isOct a → isOct b → (∀ x, r.head? = some x → ¬ isOct x) → DocDec names r s →
      DocDec names (92 :: a :: b :: r) (((a - 48) * 8 + (b - 48)) :: s)
  | oct3 {a b c r s} : isOct a → isOct b → isOct c → DocDec names r s →
      DocDec names (92 :: a :: b :: c :: r) (((a - 48) * 64 + (b - 48) * 8 + (c - 48)) :: s)
  | hex2 {a b va vb r s} : HexDigit a va → HexDigit b vb → DocDec names r s →
      DocDec names (92 :: 120 :: a :: b :: r) ((va * 16 + vb) :: s)
  | hex4 {d : Fin 4 → Nat} {v : Fin 4 → Nat} {r s} : (∀ i, HexDigit (d i) (v i)) → DocDec names r s →
      DocDec names (92 :: 117 :: d 0 :: d 1 :: d 2 :: d 3 :: r)
        ((v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3) :: s)
  | hex8 {d : Fin 8 → Nat} {v : Fin 8 → Nat} {r s} : (∀ i, HexDigit (d i) (v i)) →
      v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 + v 5 * 256 +
        v 6 * 16 + v 7 ≤ 0x10FFFF → DocDec names r s →
      DocDec names (92 :: 85 :: d 0 :: d 1 :: d 2 :: d 3 :: d 4 :: d 5 :: d 6 :: d 7 :: r)
        ((v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 + v 5 * 256 +
          v 6 * 16 + v 7) :: s)
  | named {name ch r s} : name ≠ [] → (∀ x ∈ name, x ≠ 125) → names name = some ch →
      DocDec names r s → DocDec names (92 :: 78 :: 123 :: (name ++ 125 :: r)) (ch :: s)
  | other {e r s} : e ≠ 10 → (∀ v, (e, v) ∉ docSimple) → ¬ isOct e → e ≠ 120 → e ≠ 117 → e ≠ 85 →
      e ≠ 78 → DocDec names r s → DocDec names (92 :: e :: r) (92 :: e :: s)

theorem hexValue_of {c v : Nat} (h : HexDigit c v) : hexValue c = some v := by
  unfold hexValue
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl | rfl⟩
  · rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem hexDigit_lt {c v : Nat} (h : HexDigit c v) : v < 16 := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega

theorem nameBytes_cons {c : Nat} (cs : List Nat) (h : c ≠ 125) :
    nameBytes (c :: cs) = (nameBytes cs).map (c :: ·) := by
  rw [nameBytes.eq_def]
  split
  · rename_i heq; cases heq
  · rename_i heq; cases heq; exact absurd rfl h
  · rename_i heq; cases heq; rfl

theorem nameBytes_app (name r : List Nat) (h : ∀ x ∈ name, x ≠ 125) :
    nameBytes (name ++ 125 :: r) = some name := by
  induction name with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, nameBytes_cons _ (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- The step on a `\` before byte `e` that is none of the letters with a meaning. -/
theorem step_bs (names : List Nat → Option Nat) (consumed : Bool) (e : Nat) (r : List Nat) :
    stepUnicodeEscape names consumed (92 :: e :: r) =
      if e == 10 then .multi [] 2
      else if e == 92 then .char 92 2
      else if e == 39 then .char 39 2
      else if e == 34 then .char 34 2
      else if e == 98 then .char 8 2
      else if e == 102 then .char 12 2
      else if e == 116 then .char 9 2
      else if e == 110 then .char 10 2
      else if e == 114 then .char 13 2
      else if e == 118 then .char 11 2
      else if e == 97 then .char 7 2
      else if 48 ≤ e ∧ e ≤ 55 then
        let (ch, n) := octalEscape (e - 48) r
        .char ch (2 + n)
      else if e == 120 then stepHex consumed 2 "truncated \\xXX escape" r
      else if e == 117 then stepHex consumed 4 "truncated \\uXXXX escape" r
      else if e == 85 then stepHex consumed 8 "truncated \\UXXXXXXXX escape" r
      else if e == 78 then stepName names consumed r
      else .multi [92, e] 2 := rfl

theorem step_oct (names : List Nat → Option Nat) (consumed : Bool) {e : Nat} (h : isOct e) (r : List Nat) :
    stepUnicodeEscape names consumed (92 :: e :: r) = .char (octalEscape (e - 48) r).1 (2 + (octalEscape (e - 48) r).2) := by
  unfold isOct at h
  rw [step_bs]
  simp only [beq_iff_eq]
  repeat rw [if_neg (by omega)]
  rw [if_pos h]

theorem drv_char {step : List Nat → DStep} {H : DH} {enc : String} {code : EncCode} {atEnd : Option Nat}
    {fuel : Nat} {input : Bytes} {hist : List DecView} {pos : Nat} {rest : List Nat} {out : Str} {c n : Nat}
    (h : step rest = .char c n) :
    decodeDriverX step H enc code atEnd (fuel + 1) input hist pos rest out =
      decodeDriverX step H enc code atEnd fuel input hist (pos + n) (rest.drop n) (out ++ [c]) := by
  simp only [decodeDriverX, h]

theorem drv_multi {step : List Nat → DStep} {H : DH} {enc : String} {code : EncCode} {atEnd : Option Nat}
    {fuel : Nat} {input : Bytes} {hist : List DecView} {pos : Nat} {rest : List Nat} {out : Str} {w : Str} {n : Nat}
    (h : step rest = .multi w n) :
    decodeDriverX step H enc code atEnd (fuel + 1) input hist pos rest out =
      decodeDriverX step H enc code atEnd fuel input hist (pos + n) (rest.drop n) (out ++ w) := by
  simp only [decodeDriverX, h]

theorem doc_run (names : List Nat → Option Nat) (consumed : Bool) (H : DH) (input : Bytes)
    (hist : List DecView) : ∀ {b : List Nat} {s : Str}, DocDec names b s →
    ∀ (fuel pos size : Nat) (out : Str), b.length < fuel → size = pos + b.length →
      decodeDriverX (stepUnicodeEscape names consumed) H "unicodeescape" .unknown (some size) fuel
        input hist pos b out = .ok (out ++ s, size) := by
  intro b s hd
  induction hd with
  | nil =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [decodeDriverX, stepUnicodeEscape, stopPos]
  | @plain c r s hc _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepUnicodeEscape names consumed (c :: r) = .char c 1 := by
      simp [stepUnicodeEscape, hc]
    rw [drv_char hst, List.drop_succ_cons, List.drop_zero, ih f (pos + 1) size (out ++ [c]) (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @cont r s _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [drv_multi (rfl : stepUnicodeEscape names consumed (92 :: 10 :: r) = .multi [] 2)]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
      ih f (pos + 2) size (out ++ []) (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @simple e v r s hm _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepUnicodeEscape names consumed (92 :: e :: r) = .char v 2 := by
      simp only [docSimple, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [drv_char hst, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero,
      ih f (pos + 2) size (out ++ [v]) (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @oct1 a r s ha hr _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have ho : octalEscape (a - 48) r = (a - 48, 0) := by
      match r, hr with
      | [], _ => rfl
      | [x], hr =>
        have := hr x rfl
        unfold isOct at this
        simp only [octalEscape]; rw [if_neg this]
      | x :: y :: t, hr =>
        have := hr x rfl
        unfold isOct at this
        simp only [octalEscape]; rw [if_neg this]
    rw [drv_char (step_oct names consumed ha r), ho]
    simp only [Nat.add_zero, List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 2) size (out ++ [a - 48]) (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @oct2 a b r s ha hb hr _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have ho : octalEscape (a - 48) (b :: r) = ((a - 48) * 8 + (b - 48), 1) := by
      unfold isOct at hb
      match r, hr with
      | [], _ => simp only [octalEscape]; rw [if_pos hb]
      | x :: t, hr =>
        have := hr x rfl
        unfold isOct at this
        simp only [octalEscape]; rw [if_pos hb, if_neg this]
    rw [drv_char (step_oct names consumed ha (b :: r)), ho]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + (2 + 1)) size (out ++ [(a - 48) * 8 + (b - 48)]) (by simp at hf ⊢; omega)
      (by simp at hs; omega)]
    simp
  | @oct3 a b c r s ha hb hc _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have ho : octalEscape (a - 48) (b :: c :: r) =
        ((a - 48) * 64 + (b - 48) * 8 + (c - 48), 2) := by
      unfold isOct at hb hc
      simp only [octalEscape]; rw [if_pos hb, if_pos hc]
      congr 1; rw [Nat.add_mul, Nat.mul_assoc]
    rw [drv_char (step_oct names consumed ha (b :: c :: r)), ho]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + (2 + 2)) size (out ++ [(a - 48) * 64 + (b - 48) * 8 + (c - 48)])
      (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @hex2 a b va vb r s ha hb _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have la := hexDigit_lt ha
    have lb := hexDigit_lt hb
    have hst : stepUnicodeEscape names consumed (92 :: 120 :: a :: b :: r) = .char (va * 16 + vb) 4 := by
      rw [step_bs]
      simp only [beq_iff_eq]
      repeat rw [if_neg (by omega)]
      rw [if_pos trivial]
      simp only [stepHex, hexEscape, hexValue_of ha, hexValue_of hb, maxUnicode]
      have hlt : ¬ ((0 * 16 + va) * 16 + vb > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 4) size (out ++ [va * 16 + vb]) (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @hex4 d v r s hd _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have l0 := hexDigit_lt (hd 0)
    have l1 := hexDigit_lt (hd 1)
    have l2 := hexDigit_lt (hd 2)
    have l3 := hexDigit_lt (hd 3)
    have hst : stepUnicodeEscape names consumed (92 :: 117 :: d 0 :: d 1 :: d 2 :: d 3 :: r) =
        .char (v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3) 6 := by
      rw [step_bs]
      simp only [beq_iff_eq]
      repeat rw [if_neg (by omega)]
      rw [if_pos trivial]
      simp only [stepHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), maxUnicode]
      have hlt : ¬ ((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 6) size _ (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @hex8 d v r s hd hmax _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepUnicodeEscape names consumed
        (92 :: 85 :: d 0 :: d 1 :: d 2 :: d 3 :: d 4 :: d 5 :: d 6 :: d 7 :: r) =
        .char (v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 +
          v 5 * 256 + v 6 * 16 + v 7) 10 := by
      rw [step_bs]
      simp only [beq_iff_eq]
      repeat rw [if_neg (by omega)]
      rw [if_pos trivial]
      simp only [stepHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), hexValue_of (hd 4), hexValue_of (hd 5), hexValue_of (hd 6),
        hexValue_of (hd 7), maxUnicode]
      have hlt : ¬ ((((((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3) * 16 + v 4) * 16 + v 5) * 16 + v 6) * 16 + v 7 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 10) size _ (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @named name ch r s hne hno hn _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepUnicodeEscape names consumed (92 :: 78 :: 123 :: (name ++ 125 :: r)) =
        .char ch (4 + name.length) := by
      rw [step_bs]
      simp only [beq_iff_eq]
      repeat rw [if_neg (by omega)]
      rw [if_pos trivial]
      simp only [stepName, nameBytes_app name r hno]
      match name, hne with
      | x :: xs, _ => simp only [hn]
    rw [drv_char hst]
    have hdrop : (92 :: 78 :: 123 :: (name ++ 125 :: r)).drop (4 + name.length) = r := by
      have e1 : (92 :: 78 :: 123 :: (name ++ 125 :: r)) = (92 :: 78 :: 123 :: (name ++ [125])) ++ r := by
        simp
      rw [e1, show 4 + name.length = (92 :: 78 :: 123 :: (name ++ [125])).length by simp; omega,
        List.drop_left]
    rw [hdrop, ih f (pos + (4 + name.length)) size _ (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp
  | @other e r s h10 hsim hoct h120 h117 h85 h78 _ ih =>
    intro fuel pos size out hf hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepUnicodeEscape names consumed (92 :: e :: r) = .multi [92, e] 2 := by
      have n92 : e ≠ 92 := fun h => hsim 92 (by simp [docSimple, h])
      have n39 : e ≠ 39 := fun h => hsim 39 (by simp [docSimple, h])
      have n34 : e ≠ 34 := fun h => hsim 34 (by simp [docSimple, h])
      have n98 : e ≠ 98 := fun h => hsim 8 (by simp [docSimple, h])
      have n102 : e ≠ 102 := fun h => hsim 12 (by simp [docSimple, h])
      have n116 : e ≠ 116 := fun h => hsim 9 (by simp [docSimple, h])
      have n110 : e ≠ 110 := fun h => hsim 10 (by simp [docSimple, h])
      have n114 : e ≠ 114 := fun h => hsim 13 (by simp [docSimple, h])
      have n118 : e ≠ 118 := fun h => hsim 11 (by simp [docSimple, h])
      have n97 : e ≠ 97 := fun h => hsim 7 (by simp [docSimple, h])
      unfold isOct at hoct
      rw [step_bs]
      simp only [beq_iff_eq, h10, n92, n39, n34, n98, n102, n116, n110, n114, n118, n97, hoct,
        h120, h117, h85, h78, if_false]
    rw [drv_multi hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [ih f (pos + 2) size _ (by simp at hf ⊢; omega) (by simp at hs; omega)]
    simp

/-- `_PyUnicode_DecodeUnicodeEscapeInternal2`, `_PyUnicode_DecodeUnicodeEscapeStateful` (final or
not) and `PyUnicode_DecodeUnicodeEscape`, for every input made of documented escapes (`DocDec`),
every error handler, every name database and final or not: the result is the documented text and
all of the input is consumed (no escape is complete only in part, so the non-final decoder keeps
nothing back); with warnings not errors it comes out of the stateful decoder unchanged (an invalid
escape there, `\8` or `\400`, is `unicodeobj-escape-warns`). `b.length < fuel` is the model's
budget. -/
def UnicodeEscapeDecodeDoc : Prop :=
  ∀ (names : List Nat → Option Nat) (b : Bytes) (s : Str), DocDec names b s →
    ∀ (H : DH) (final : Bool) (fuel : Nat), b.length < fuel →
      unicodeEscapeDecodeX b H names final fuel = .ok (s, b.length) ∧
      unicodeEscapeStateful b H names final false fuel = .ok (s, b.length)

theorem unicodeEscapeDecodeDoc_proven : UnicodeEscapeDecodeDoc := by
  intro names b s hd H final fuel hf
  have hx : unicodeEscapeDecodeX b H names final fuel = .ok (s, b.length) := by
    unfold unicodeEscapeDecodeX
    split
    · rename_i he
      have hb := List.isEmpty_iff.1 he
      subst hb
      cases hd
      rfl
    · rw [doc_run names (!final) H b [] hd fuel 0 b.length [] hf (by omega)]
      simp
  refine ⟨hx, ?_⟩
  have ht := escInternal_tie b H names final fuel
  rw [hx] at ht
  unfold unicodeEscapeStateful
  cases he : escInternal b H names final fuel with
  | error e => rw [he] at ht; cases ht
  | ok r =>
    obtain ⟨s', n', w⟩ := r
    rw [he] at ht
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp

end PyLean.UnicodeObj.EscDoc
