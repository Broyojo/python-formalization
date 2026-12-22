import PyLean.UnicodeObj.RawDecDoc
import PyLean.UnicodeObj.NameCapi

/-!
The failure and keep-back paths of `_PyUnicode_DecodeUnicodeEscapeInternal2`
(Objects/unicodeobject.c:6522-6769, CPython 3.15.2) and `_PyUnicode_DecodeRawUnicodeEscapeStateful`
(:6924-7057), for every input.

Which escapes are malformed, and the span each one reports, is stated as the relations `UEBad` and
`RawBad` over the bytes, independently of the model's step functions: hex digits are `HexDigit`
(the `0-9`, `a-f`, `A-F` of :6662-6670 and :7009-7017), a value is `HexVal` (the `ch <<= 4; ch += …`
of the loops), and a name is the bytes up to the first `}` (:6700-6705). Which escapes are kept back
by a non-final decode is `UEPartial` and `RawPartial`: an escape whose bytes end with the input, so
`goto incomplete` (:6591-6594, :6657-6658, :6697-6698, :6706-6707; :6978-6983, :7004-7005), which
sets `*consumed = startinpos` and leaves the loop (:6739-6743; :7029-7033).

Everything before the escape is any text the documented table decodes (`DocDec`, `RawDoc`), so the
statements say where the error is reported in the whole input.
-/

namespace PyLean.UnicodeObj.EscFail

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.EscDoc PyLean.UnicodeObj.RawDecDoc

/-- A hex digit of either case. -/
def IsHex (c : Nat) : Prop := ∃ v, HexDigit c v

/-- `HexVal acc ds v`: the digits `ds`, read after the value `acc`, give `v`, most significant first. -/
inductive HexVal : Nat → List Nat → Nat → Prop
  | nil {a : Nat} : HexVal a [] a
  | cons {a d v r : Nat} {ds : List Nat} : HexDigit d v → HexVal (a * 16 + v) ds r → HexVal a (d :: ds) r

theorem hexValue_none {d : Nat} (h : ¬ IsHex d) : hexValue d = none := by
  unfold hexValue
  split
  · exact absurd ⟨d - 48, Or.inl ⟨by omega, by omega⟩⟩ h
  · split
    · exact absurd ⟨d - 87, Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩⟩ h
    · split
      · exact absurd ⟨d - 55, Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩⟩ h
      · rfl

theorem hexEscape_bad {d : Nat} (hd : ¬ IsHex d) (r : List Nat) : ∀ (ds : List Nat) (count n acc : Nat),
    ds.length < count → (∀ x ∈ ds, IsHex x) →
    hexEscape count (ds ++ d :: r) n acc = .error (n + ds.length, false) := by
  intro ds
  induction ds with
  | nil =>
    intro count n acc hc _
    obtain ⟨k, rfl⟩ : ∃ k, count = k + 1 := ⟨count - 1, by simp at hc; omega⟩
    simp [hexEscape, hexValue_none hd]
  | cons x xs ih =>
    intro count n acc hc hx
    obtain ⟨k, rfl⟩ : ∃ k, count = k + 1 := ⟨count - 1, by simp at hc; omega⟩
    obtain ⟨v, hv⟩ := hx x List.mem_cons_self
    simp only [List.cons_append, hexEscape, hexValue_of hv]
    rw [ih k (n + 1) (acc * 16 + v) (by simp at hc; omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    rw [show n + 1 + xs.length = n + (x :: xs).length by simp; omega]

theorem hexEscape_end : ∀ (ds : List Nat) (count n acc : Nat),
    ds.length < count → (∀ x ∈ ds, IsHex x) → hexEscape count ds n acc = .error (n + ds.length, true) := by
  intro ds
  induction ds with
  | nil =>
    intro count n acc hc _
    obtain ⟨k, rfl⟩ : ∃ k, count = k + 1 := ⟨count - 1, by simp at hc; omega⟩
    simp [hexEscape]
  | cons x xs ih =>
    intro count n acc hc hx
    obtain ⟨k, rfl⟩ : ∃ k, count = k + 1 := ⟨count - 1, by simp at hc; omega⟩
    obtain ⟨v, hv⟩ := hx x List.mem_cons_self
    simp only [hexEscape, hexValue_of hv]
    rw [ih k (n + 1) (acc * 16 + v) (by simp at hc; omega) (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    rw [show n + 1 + xs.length = n + (x :: xs).length by simp; omega]

theorem hexEscape_val (r : List Nat) : ∀ {acc : Nat} {ds : List Nat} {v : Nat}, HexVal acc ds v →
    ∀ n, hexEscape ds.length (ds ++ r) n acc = .ok v := by
  intro acc ds v h
  induction h with
  | nil => intro n; simp [hexEscape]
  | cons hd _ ih =>
    intro n
    simp only [List.length_cons, List.cons_append, hexEscape, hexValue_of hd]
    exact ih (n + 1)

theorem nameBytes_none : ∀ (t : List Nat), (∀ x ∈ t, x ≠ 125) → nameBytes t = none := by
  intro t
  induction t with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [nameBytes_cons xs (h x List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- The three hex forms of `unicode_escape`: the byte after `\`, the number of digits, the reason
(:6640-6654). -/
def ueForms : List (Nat × Nat × String) :=
  [(120, 2, "truncated \\xXX escape"), (117, 4, "truncated \\uXXXX escape"),
    (85, 8, "truncated \\UXXXXXXXX escape")]

def malformed : String := "malformed \\N character escape"

/-- `UEBad names final b why a e`: the escape at the head of `b` cannot be read, and the decoder
calls the error handler with reason `why` and span `a`..`e` relative to the head
(`startinpos` is the backslash, `endinpos = s - starts` where the loop stopped, :6745):
* a hex form with a byte that is not a hex digit after `ds`, fewer digits than it needs: the span
  ends at that byte (:6671-6672), whichever digit position it is;
* a hex form whose digits stop at the end of the input, when final (:6657-6658, then `error:`);
* `\U` with eight digits whose value is above U+10FFFF, every such value (:6677-6679);
* a backslash as the last byte, when final (:6590-6594);
* `\N` as the last two bytes, when final; `\N` before anything but `{`; `\N{` with no `}` up to the
  end, when final, the span then running to the end; `\N{}` (:6696-6724);
* `\N{name}` with a nonempty name the name database does not know, of any length (:6710-6721).

Final or not, every case but the end-of-input ones fails. -/
inductive UEBad (names : List Nat → Option Nat) (final : Bool) : List Nat → String → Nat → Nat → Prop
  | badDigit {e count : Nat} {msg : String} {ds : List Nat} {d : Nat} {r : List Nat} :
      (e, count, msg) ∈ ueForms → ds.length < count → (∀ x ∈ ds, IsHex x) → ¬ IsHex d →
      UEBad names final (92 :: e :: (ds ++ d :: r)) msg 0 (2 + ds.length)
  | shortAtEnd {e count : Nat} {msg : String} {ds : List Nat} :
      (e, count, msg) ∈ ueForms → ds.length < count → (∀ x ∈ ds, IsHex x) → final = true →
      UEBad names final (92 :: e :: ds) msg 0 (2 + ds.length)
  | outOfRange {ds : List Nat} {v : Nat} {r : List Nat} : ds.length = 8 → HexVal 0 ds v → 0x10FFFF < v →
      UEBad names final (92 :: 85 :: (ds ++ r)) "illegal Unicode character" 0 10
  | bsAtEnd : final = true → UEBad names final [92] "\\ at end of string" 0 1
  | nAtEnd : final = true → UEBad names final [92, 78] malformed 0 2
  | nNoBrace {d : Nat} {r : List Nat} : d ≠ 123 → UEBad names final (92 :: 78 :: d :: r) malformed 0 2
  | nUnclosed {t : List Nat} : final = true → (∀ x ∈ t, x ≠ 125) →
      UEBad names final (92 :: 78 :: 123 :: t) malformed 0 (3 + t.length)
  | nEmpty {r : List Nat} : UEBad names final (92 :: 78 :: 123 :: 125 :: r) malformed 0 3
  | nUnknown {name r : List Nat} : name ≠ [] → (∀ x ∈ name, x ≠ 125) → names name = none →
      UEBad names final (92 :: 78 :: 123 :: (name ++ 125 :: r)) "unknown Unicode character name" 0
        (4 + name.length)

/-- An escape of `unicode_escape` whose bytes end with the input before it is complete: a lone
backslash, a hex form with fewer digits than it needs (all of them hex digits), `\N`, and `\N{`
with no `}`. -/
inductive UEPartial : List Nat → Prop
  | bs : UEPartial [92]
  | hex {e count : Nat} {msg : String} {ds : List Nat} :
      (e, count, msg) ∈ ueForms → ds.length < count → (∀ x ∈ ds, IsHex x) → UEPartial (92 :: e :: ds)
  | n : UEPartial [92, 78]
  | nUnclosed {t : List Nat} : (∀ x ∈ t, x ≠ 125) → UEPartial (92 :: 78 :: 123 :: t)

theorem ueForms_cases {e count : Nat} {msg : String} (h : (e, count, msg) ∈ ueForms) :
    (e = 120 ∧ count = 2 ∧ msg = "truncated \\xXX escape") ∨
    (e = 117 ∧ count = 4 ∧ msg = "truncated \\uXXXX escape") ∨
    (e = 85 ∧ count = 8 ∧ msg = "truncated \\UXXXXXXXX escape") := by
  simpa [ueForms] using h

theorem ueBad_step {names : List Nat → Option Nat} {final : Bool} {b : List Nat} {why : String}
    {a e : Nat} (h : UEBad names final b why a e) : stepUnicodeEscape names (!final) b = .fail why a e := by
  cases h with
  | @badDigit e count msg ds d r hm hl hx hd =>
    rcases ueForms_cases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · show stepHex _ 2 _ (ds ++ d :: r) = _
      simp [stepHex, hexEscape_bad hd r ds 2 0 0 hl hx]
    · show stepHex _ 4 _ (ds ++ d :: r) = _
      simp [stepHex, hexEscape_bad hd r ds 4 0 0 hl hx]
    · show stepHex _ 8 _ (ds ++ d :: r) = _
      simp [stepHex, hexEscape_bad hd r ds 8 0 0 hl hx]
  | @shortAtEnd e count msg ds hm hl hx hf =>
    subst hf
    rcases ueForms_cases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · show stepHex false 2 _ ds = _
      simp [stepHex, hexEscape_end ds 2 0 0 hl hx]
    · show stepHex false 4 _ ds = _
      simp [stepHex, hexEscape_end ds 4 0 0 hl hx]
    · show stepHex false 8 _ ds = _
      simp [stepHex, hexEscape_end ds 8 0 0 hl hx]
  | @outOfRange ds v r hl hv hgt =>
    show stepHex _ 8 _ (ds ++ r) = _
    have h := hexEscape_val r hv 0
    rw [hl] at h
    have hgt' : v > maxUnicode := hgt
    simp [stepHex, h, hgt']
  | bsAtEnd hf => subst hf; rfl
  | nAtEnd hf => subst hf; rfl
  | @nNoBrace d r hd => exact stepName_other names _ r hd
  | @nUnclosed t hf ht =>
    subst hf
    show stepName names false (123 :: t) = _
    simp [stepName, nameBytes_none t ht, malformed]
  | nEmpty => rfl
  | @nUnknown name r hne hno hn =>
    show stepName names _ (123 :: (name ++ 125 :: r)) = _
    simp only [stepName, EscDoc.nameBytes_app name r hno]
    match name, hne with
    | x :: xs, _ => simp only [hn]

theorem uePartial_step {names : List Nat → Option Nat} {b : List Nat} (h : UEPartial b) :
    stepUnicodeEscape names true b = .stop := by
  cases h with
  | bs => rfl
  | @hex e count msg ds hm hl hx =>
    rcases ueForms_cases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · show stepHex true 2 _ ds = _
      simp [stepHex, hexEscape_end ds 2 0 0 hl hx]
    · show stepHex true 4 _ ds = _
      simp [stepHex, hexEscape_end ds 4 0 0 hl hx]
    · show stepHex true 8 _ ds = _
      simp [stepHex, hexEscape_end ds 8 0 0 hl hx]
  | n => rfl
  | @nUnclosed t ht =>
    show stepName names true (123 :: t) = _
    simp [stepName, nameBytes_none t ht]

theorem ueBad_head {names : List Nat → Option Nat} {final : Bool} {b : List Nat} {why : String}
    {a e : Nat} (h : UEBad names final b why a e) : ∃ R, b = 92 :: R := by
  cases h <;> exact ⟨_, rfl⟩

theorem uePartial_head {b : List Nat} (h : UEPartial b) : ∃ R, b = 92 :: R := by
  cases h <;> exact ⟨_, rfl⟩

theorem head_not_oct {b : List Nat} (h : ∃ R, b = 92 :: R) : ∀ x, b.head? = some x → ¬ isOct x := by
  obtain ⟨R, rfl⟩ := h
  intro x hx
  simp only [List.head?_cons, Option.some.injEq] at hx
  subst hx
  unfold isOct
  omega

theorem head_app {r tail : List Nat} (hr : ∀ x, r.head? = some x → ¬ isOct x)
    (ht : ∀ x, tail.head? = some x → ¬ isOct x) : ∀ x, (r ++ tail).head? = some x → ¬ isOct x := by
  cases r with
  | nil => simpa using ht
  | cons y ys => simpa using hr

theorem oct_zero {d : Nat} {R : List Nat} (h : ∀ x, R.head? = some x → ¬ isOct x) :
    octalEscape d R = (d, 0) := by
  match R, h with
  | [], _ => rfl
  | [x], h =>
    have := h x rfl
    unfold isOct at this
    simp only [octalEscape]; rw [if_neg this]
  | x :: y :: t, h =>
    have := h x rfl
    unfold isOct at this
    simp only [octalEscape]; rw [if_neg this]

theorem oct_one {d b : Nat} {R : List Nat} (hb : isOct b) (h : ∀ x, R.head? = some x → ¬ isOct x) :
    octalEscape d (b :: R) = (d * 8 + (b - 48), 1) := by
  unfold isOct at hb
  match R, h with
  | [], _ => simp only [octalEscape]; rw [if_pos hb]
  | x :: t, h =>
    have := h x rfl
    unfold isOct at this
    simp only [octalEscape]; rw [if_pos hb, if_neg this]

theorem drv_eq {st : List Nat → DStep} {H : DH} {enc : String} {code : EncCode} {atEnd : Option Nat}
    {g : Nat} {input : Bytes} {hist : List DecView} {p1 p2 : Nat} {tl : List Nat} {o1 o2 : Str}
    (hp : p1 = p2) (ho : o1 = o2) :
    decodeDriverX st H enc code atEnd g input hist p1 tl o1 =
      decodeDriverX st H enc code atEnd g input hist p2 tl o2 := by
  subst hp; subst ho; rfl

theorem ne78 {e : Nat} (X : List Nat) (h : e ≠ 78) : ∀ r, (92 :: e :: X) ≠ 92 :: 78 :: r :=
  fun _ hh => h (List.cons.inj (List.cons.inj hh).2).1

theorem ne92 {x : Nat} (X : List Nat) (h : x ≠ 92) : ∀ r, (x :: X) ≠ 92 :: 78 :: r :=
  fun _ hh => h (List.cons.inj hh).1

/-- The decoder walks over any documented text `p` at the head of `p ++ tail`, one escape at a time,
and arrives at `tail` with the text of `p` written, for any handler. The step `st` is the step of
`unicode_escape` on everything but `\N`, and on `\N` too if the name database knows some name. -/
theorem doc_prefix (names : List Nat → Option Nat) (c : Bool) (st : List Nat → DStep)
    (hag : ∀ rest, (∀ r, rest ≠ 92 :: 78 :: r) → st rest = stepUnicodeEscape names c rest)
    (hnm : (∃ name ch, names name = some ch) → ∀ r,
      st (92 :: 78 :: r) = stepUnicodeEscape names c (92 :: 78 :: r))
    (H : DH) (enc : String) (code : EncCode) (atEnd : Option Nat) (input : Bytes) (hist : List DecView)
    (tail : List Nat) (htl : ∀ x, tail.head? = some x → ¬ isOct x) :
    ∀ {p : List Nat} {t : Str}, DocDec names p t →
    ∀ (fuel pos : Nat) (out : Str), p.length < fuel → ∃ f, fuel - p.length ≤ f ∧
      decodeDriverX st H enc code atEnd fuel input hist pos (p ++ tail) out =
        decodeDriverX st H enc code atEnd f input hist (pos + p.length) tail (out ++ t) := by
  intro p t hd
  induction hd with
  | nil =>
    intro fuel pos out _
    exact ⟨fuel, by omega, by simp⟩
  | @plain x r s hx _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : st (x :: (r ++ tail)) = .char x 1 := by
      rw [hag _ (ne92 _ hx)]
      simp [stepUnicodeEscape, hx]
    obtain ⟨g, hg, he⟩ := ih f (pos + 1) (out ++ [x]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    rw [List.cons_append, drv_char hst, List.drop_succ_cons, List.drop_zero, he]
    exact drv_eq (by simp; omega) (by simp)
  | @cont r s _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : st (92 :: 10 :: (r ++ tail)) = .multi [] 2 := by
      rw [hag _ (ne78 _ (by decide))]
      rfl
    obtain ⟨g, hg, he⟩ := ih f (pos + 2) (out ++ []) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_multi hst, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, he]
    exact drv_eq (by simp; omega) (by simp)
  | @simple e v r s hm _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h78 : e ≠ 78 := by
      intro h; subst h; simp [docSimple] at hm
    have hst : st (92 :: e :: (r ++ tail)) = .char v 2 := by
      rw [hag _ (ne78 _ h78)]
      simp only [docSimple, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    obtain ⟨g, hg, he⟩ := ih f (pos + 2) (out ++ [v]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, he]
    exact drv_eq (by simp; omega) (by simp)
  | @oct1 a r s ha hr _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h78 : a ≠ 78 := by unfold isOct at ha; omega
    have hst : st (92 :: a :: (r ++ tail)) = .char (a - 48) 2 := by
      rw [hag _ (ne78 _ h78), step_oct names c ha, oct_zero (head_app hr htl)]
      rfl
    obtain ⟨g, hg, he⟩ := ih f (pos + 2) (out ++ [a - 48]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, he]
    exact drv_eq (by simp; omega) (by simp)
  | @oct2 a b r s ha hb hr _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h78 : a ≠ 78 := by unfold isOct at ha; omega
    have hst : st (92 :: a :: b :: (r ++ tail)) = .char ((a - 48) * 8 + (b - 48)) 3 := by
      rw [hag _ (ne78 _ h78), step_oct names c ha, oct_one hb (head_app hr htl)]
      rfl
    obtain ⟨g, hg, he⟩ := ih f (pos + 3) (out ++ [(a - 48) * 8 + (b - 48)]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [he]
    exact drv_eq (by simp; omega) (by simp)
  | @oct3 a b d r s ha hb hc _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have h78 : a ≠ 78 := by unfold isOct at ha; omega
    have ho : octalEscape (a - 48) (b :: d :: (r ++ tail)) =
        ((a - 48) * 64 + (b - 48) * 8 + (d - 48), 2) := by
      unfold isOct at hb hc
      simp only [octalEscape]; rw [if_pos hb, if_pos hc]
      congr 1; rw [Nat.add_mul, Nat.mul_assoc]
    have hst : st (92 :: a :: b :: d :: (r ++ tail)) =
        .char ((a - 48) * 64 + (b - 48) * 8 + (d - 48)) 4 := by
      rw [hag _ (ne78 _ h78), step_oct names c ha, ho]
      rfl
    obtain ⟨g, hg, he⟩ := ih f (pos + 4) (out ++ [(a - 48) * 64 + (b - 48) * 8 + (d - 48)])
      (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [he]
    exact drv_eq (by simp; omega) (by simp)
  | @hex2 a b va vb r s ha hb _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have la := hexDigit_lt ha
    have lb := hexDigit_lt hb
    have hst : st (92 :: 120 :: a :: b :: (r ++ tail)) = .char (va * 16 + vb) 4 := by
      rw [hag _ (ne78 _ (by decide))]
      show stepHex _ 2 _ _ = _
      simp only [stepHex, hexEscape, hexValue_of ha, hexValue_of hb, maxUnicode]
      have hlt : ¬ ((0 * 16 + va) * 16 + vb > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    obtain ⟨g, hg, he⟩ := ih f (pos + 4) (out ++ [va * 16 + vb]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [he]
    exact drv_eq (by simp; omega) (by simp)
  | @hex4 d v r s hd _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have l0 := hexDigit_lt (hd 0)
    have l1 := hexDigit_lt (hd 1)
    have l2 := hexDigit_lt (hd 2)
    have l3 := hexDigit_lt (hd 3)
    have hst : st (92 :: 117 :: d 0 :: d 1 :: d 2 :: d 3 :: (r ++ tail)) =
        .char (v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3) 6 := by
      rw [hag _ (ne78 _ (by decide))]
      show stepHex _ 4 _ _ = _
      simp only [stepHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), maxUnicode]
      have hlt : ¬ ((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    obtain ⟨g, hg, he⟩ := ih f (pos + 6) (out ++ [v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3])
      (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [he]
    exact drv_eq (by simp; omega) (by simp)
  | @hex8 d v r s hd hmax _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : st (92 :: 85 :: d 0 :: d 1 :: d 2 :: d 3 :: d 4 :: d 5 :: d 6 :: d 7 :: (r ++ tail)) =
        .char (v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 +
          v 5 * 256 + v 6 * 16 + v 7) 10 := by
      rw [hag _ (ne78 _ (by decide))]
      show stepHex _ 8 _ _ = _
      simp only [stepHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), hexValue_of (hd 4), hexValue_of (hd 5), hexValue_of (hd 6),
        hexValue_of (hd 7), maxUnicode]
      have hlt : ¬ ((((((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3) * 16 + v 4) * 16 + v 5) *
        16 + v 6) * 16 + v 7 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    obtain ⟨g, hg, he⟩ := ih f (pos + 10) (out ++ [v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 +
      v 3 * 65536 + v 4 * 4096 + v 5 * 256 + v 6 * 16 + v 7]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [he]
    exact drv_eq (by simp; omega) (by simp)
  | @named name ch r s hne hno hn _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : st (92 :: 78 :: 123 :: (name ++ 125 :: (r ++ tail))) = .char ch (4 + name.length) := by
      rw [hnm ⟨name, ch, hn⟩]
      show stepName names c (123 :: (name ++ 125 :: (r ++ tail))) = _
      simp only [stepName, EscDoc.nameBytes_app name (r ++ tail) hno]
      match name, hne with
      | x :: xs, _ => simp only [hn]
    have hdrop : (92 :: 78 :: 123 :: (name ++ 125 :: (r ++ tail))).drop (4 + name.length) = r ++ tail := by
      have e1 : (92 :: 78 :: 123 :: (name ++ 125 :: (r ++ tail))) =
          (92 :: 78 :: 123 :: (name ++ [125])) ++ (r ++ tail) := by simp
      rw [e1, show 4 + name.length = (92 :: 78 :: 123 :: (name ++ [125])).length by simp; omega,
        List.drop_left]
    obtain ⟨g, hg, he⟩ := ih f (pos + (4 + name.length)) (out ++ [ch]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append, List.append_assoc]
    rw [drv_char hst, hdrop, he]
    exact drv_eq (by simp; omega) (by simp)
  | @other e r s h10 hsim hoct h120 h117 h85 h78 _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : st (92 :: e :: (r ++ tail)) = .multi [92, e] 2 := by
      rw [hag _ (ne78 _ h78)]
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
    obtain ⟨g, hg, he⟩ := ih f (pos + 2) (out ++ [92, e]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_multi hst, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, he]
    exact drv_eq (by simp; omega) (by simp)

/-- `_PyUnicode_DecodeUnicodeEscapeInternal2`, for every byte string that is documented text `p`
followed by an escape that cannot be read (`UEBad`), every name database and final or not:
* with `errors='strict'` the decode raises `UnicodeDecodeError` with that escape's reason and span,
  measured in the whole input (`p.length` plus the span at the head);
* with any handler, the decoder calls it with that reason and span once it has written the text of
  `p`, and goes on from the position the handler returns, in the object the handler leaves, with
  the replacement after the text of `p`; a handler that raises is the result (:6744-6754).
`p.length < fuel` is the model's budget. -/
def UnicodeEscapeBadAt : Prop :=
  ∀ (names : List Nat → Option Nat) (final : Bool) (p : Bytes) (t : Str) (tail : List Nat)
    (why : String) (a e : Nat), DocDec names p t → UEBad names final tail why a e →
    (∀ fuel, p.length < fuel →
      unicodeEscapeDecodeX (p ++ tail) (.std .strict) names final fuel =
        .error (decodeError "unicodeescape" (p ++ tail) (p.length + a) (p.length + e) why)) ∧
    (∀ (H : DH) (fuel : Nat), p.length < fuel → ∃ f, fuel - p.length - 1 ≤ f ∧
      unicodeEscapeDecodeX (p ++ tail) H names final fuel =
        match handlerStep H "unicodeescape" .unknown why (p ++ tail) [] (p.length + a) (p.length + e) with
        | .error x => .error x
        | .ok (hist', input', rep, newpos) =>
          decodeDriverX (stepUnicodeEscape names !final) H "unicodeescape" .unknown
            (some (p ++ tail).length) f input' hist' newpos (input'.drop newpos) (t ++ rep))

theorem ue_bad_any (names : List Nat → Option Nat) (final : Bool) (p : Bytes) (t : Str)
    (tail : List Nat) (why : String) (a e : Nat) (hd : DocDec names p t)
    (hb : UEBad names final tail why a e) (H : DH) (fuel : Nat) (hf : p.length < fuel) :
    ∃ f, fuel - p.length - 1 ≤ f ∧
      unicodeEscapeDecodeX (p ++ tail) H names final fuel =
        match handlerStep H "unicodeescape" .unknown why (p ++ tail) [] (p.length + a) (p.length + e) with
        | .error x => .error x
        | .ok (hist', input', rep, newpos) =>
          decodeDriverX (stepUnicodeEscape names !final) H "unicodeescape" .unknown
            (some (p ++ tail).length) f input' hist' newpos (input'.drop newpos) (t ++ rep) := by
  obtain ⟨R, hR⟩ := ueBad_head hb
  have hne : (p ++ tail).isEmpty = false := by
    rw [hR]; cases p <;> rfl
  obtain ⟨g, hg, he⟩ := doc_prefix names (!final) (stepUnicodeEscape names !final) (fun _ _ => rfl)
    (fun _ _ => rfl) H "unicodeescape" .unknown (some (p ++ tail).length) (p ++ tail) [] tail
    (head_not_oct ⟨R, hR⟩) hd fuel 0 [] hf
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  refine ⟨g', by omega, ?_⟩
  unfold unicodeEscapeDecodeX
  rw [hne]
  simp only [Bool.false_eq_true, if_false]
  rw [he]
  (simp only [decodeDriverX, ueBad_step hb, Nat.zero_add, List.nil_append]) <;> rfl

theorem unicodeEscapeBadAt_proven : UnicodeEscapeBadAt := by
  intro names final p t tail why a e hd hb
  refine ⟨?_, ue_bad_any names final p t tail why a e hd hb⟩
  intro fuel hf
  obtain ⟨f, _, h⟩ := ue_bad_any names final p t tail why a e hd hb (.std .strict) fuel hf
  rw [h]
  rfl

/-- `_PyUnicode_DecodeUnicodeEscapeInternal2` with `consumed` (`final` false), and
`_PyUnicode_DecodeUnicodeEscapeStateful` when warnings are not errors, for every byte string that is
documented text `p` followed by an escape cut short by the end of the input (`UEPartial`), every
handler and every name database: the text of `p` comes out and `*consumed` is `p.length`, so the
whole escape, and nothing before it, is left for the next call (:6739-6743). The same input with
`final` true is `UEBad` (`shortAtEnd`, `bsAtEnd`, `nAtEnd`, `nUnclosed`). `p.length < fuel` is the
model's budget. -/
def UnicodeEscapeKeepBack : Prop :=
  ∀ (names : List Nat → Option Nat) (p : Bytes) (t : Str) (tail : List Nat),
    DocDec names p t → UEPartial tail → ∀ (H : DH) (fuel : Nat), p.length < fuel →
      unicodeEscapeDecodeX (p ++ tail) H names false fuel = .ok (t, p.length) ∧
      unicodeEscapeStateful (p ++ tail) H names false false fuel = .ok (t, p.length)

theorem unicodeEscapeKeepBack_proven : UnicodeEscapeKeepBack := by
  intro names p t tail hd hp H fuel hf
  obtain ⟨R, hR⟩ := uePartial_head hp
  subst hR
  have hne : (p ++ 92 :: R).isEmpty = false := by
    cases p <;> rfl
  have hx : unicodeEscapeDecodeX (p ++ 92 :: R) H names false fuel = .ok (t, p.length) := by
    obtain ⟨g, hg, he⟩ := doc_prefix names true (stepUnicodeEscape names true) (fun _ _ => rfl)
      (fun _ _ => rfl) H "unicodeescape" .unknown (some (p ++ 92 :: R).length) (p ++ 92 :: R) []
      (92 :: R) (head_not_oct ⟨R, rfl⟩) hd fuel 0 [] hf
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    unfold unicodeEscapeDecodeX
    rw [hne]
    simp only [Bool.false_eq_true, if_false, Bool.not_false]
    rw [he]
    simp only [decodeDriverX, uePartial_step hp, stopPos, List.isEmpty_cons, Bool.false_eq_true,
      if_false, Nat.zero_add, List.nil_append]
  refine ⟨hx, ?_⟩
  have ht := escInternal_tie (p ++ 92 :: R) H names false fuel
  rw [hx] at ht
  unfold unicodeEscapeStateful
  cases he : escInternal (p ++ 92 :: R) H names false fuel with
  | error x => rw [he] at ht; cases ht
  | ok r =>
    obtain ⟨s', n', w⟩ := r
    rw [he] at ht
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    simp

/-! `_PyUnicode_GetNameCAPI` returning NULL at a `\N` escape. -/

/-- The exception of :6687-6693. -/
def noCapiError : PyExc :=
  .named "UnicodeError" "\\N escapes not supported (can't load unicodedata module)"

/-- One round of the loop with the name database as `_PyUnicode_GetNameCAPI` returns it at a `\N`
escape, `none` for NULL. The `case 'N':` arm calls it before it looks at anything after the `N`
(:6686-6694), and a NULL is raised directly (`goto onError`), not passed to the error handler. Every
other arm does not use the database. The import outcomes and the cache are
`NameCapi.getNameCAPI`; within one decode the first `\N` that finds NULL ends it, so one value
per decode is enough. -/
def stepUnicodeEscapeDb (db : Option (List Nat → Option Nat)) (consumed : Bool) (rest : List Nat) :
    DStep :=
  match db with
  | some names => stepUnicodeEscape names consumed rest
  | none =>
    match rest with
    | 92 :: 78 :: _ => .raise noCapiError
    | _ => stepUnicodeEscape (fun _ => none) consumed rest

/-- `_PyUnicode_DecodeUnicodeEscapeInternal2` with the name database of `_PyUnicode_GetNameCAPI`. -/
def unicodeEscapeDecodeDb (input : Bytes) (H : DH) (db : Option (List Nat → Option Nat)) (final : Bool)
    (fuel : Nat) : Py (Str × Nat) :=
  if input.isEmpty then .ok ([], 0)
  else
    decodeDriverX (stepUnicodeEscapeDb db !final) H "unicodeescape" .unknown (some input.length) fuel
      input [] 0 input []

theorem stepDb_none_other (c : Bool) (rest : List Nat) (h : ∀ r, rest ≠ 92 :: 78 :: r) :
    stepUnicodeEscapeDb none c rest = stepUnicodeEscape (fun _ => none) c rest := by
  simp only [stepUnicodeEscapeDb]

/-- With the name database loaded the decoder is `unicodeEscapeDecodeX`. Without it, for every byte
string that is documented text with no `\N` followed by `\N` and anything (also `\N` as the last
two bytes, which a non-final decode would otherwise keep back), every handler and final or not,
the decode raises `UnicodeError("\N escapes not supported (can't load unicodedata module)")`, and
the handler is not called. `p.length < fuel` is the model's budget. -/
def UnicodeEscapeNoNameDb : Prop :=
  (∀ (names : List Nat → Option Nat) (input : Bytes) (H : DH) (final : Bool) (fuel : Nat),
    unicodeEscapeDecodeDb input H (some names) final fuel = unicodeEscapeDecodeX input H names final fuel) ∧
  ∀ (p : Bytes) (t : Str) (r : List Nat), DocDec (fun _ => none) p t →
    ∀ (H : DH) (final : Bool) (fuel : Nat), p.length < fuel →
      unicodeEscapeDecodeDb (p ++ 92 :: 78 :: r) H none final fuel = .error noCapiError

theorem unicodeEscapeNoNameDb_proven : UnicodeEscapeNoNameDb := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_⟩
  intro p t r hd H final fuel hf
  have hne : (p ++ 92 :: 78 :: r).isEmpty = false := by cases p <;> rfl
  obtain ⟨g, hg, he⟩ := doc_prefix (fun _ => none) (!final) (stepUnicodeEscapeDb none !final)
    (fun rest h => stepDb_none_other _ rest h)
    (fun ⟨_, _, h⟩ => absurd h (by simp)) H "unicodeescape" .unknown
    (some (p ++ 92 :: 78 :: r).length) (p ++ 92 :: 78 :: r) [] (92 :: 78 :: r)
    (head_not_oct ⟨_, rfl⟩) hd fuel 0 [] hf
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  unfold unicodeEscapeDecodeDb
  rw [hne]
  simp only [Bool.false_eq_true, if_false]
  rw [he]
  rfl

/-! `raw_unicode_escape`. -/

/-- The two hex forms of `raw_unicode_escape` (:6987-6994). -/
def rawForms : List (Nat × Nat × String) :=
  [(117, 4, "truncated \\uXXXX escape"), (85, 8, "truncated \\UXXXXXXXX escape")]

/-- `RawBad final b why a e`: the escape at the head of `b` cannot be read: a hex form with a byte
that is not a hex digit after `ds` (:7015-7019), a hex form cut short by the end of the input when
final (:7004-7005, then `error:`), or `\U` with eight digits whose value is above U+10FFFF
(:7022-7024). -/
inductive RawBad (final : Bool) : List Nat → String → Nat → Nat → Prop
  | badDigit {e count : Nat} {msg : String} {ds : List Nat} {d : Nat} {r : List Nat} :
      (e, count, msg) ∈ rawForms → ds.length < count → (∀ x ∈ ds, IsHex x) → ¬ IsHex d →
      RawBad final (92 :: e :: (ds ++ d :: r)) msg 0 (2 + ds.length)
  | shortAtEnd {e count : Nat} {msg : String} {ds : List Nat} :
      (e, count, msg) ∈ rawForms → ds.length < count → (∀ x ∈ ds, IsHex x) → final = true →
      RawBad final (92 :: e :: ds) msg 0 (2 + ds.length)
  | outOfRange {ds : List Nat} {v : Nat} {r : List Nat} : ds.length = 8 → HexVal 0 ds v → 0x10FFFF < v →
      RawBad final (92 :: 85 :: (ds ++ r)) "\\Uxxxxxxxx out of range" 0 10

/-- An escape of `raw_unicode_escape` cut short by the end of the input: a lone backslash, or `\u`,
`\U` with fewer hex digits than it needs. -/
inductive RawPartial : List Nat → Prop
  | bs : RawPartial [92]
  | hex {e count : Nat} {msg : String} {ds : List Nat} :
      (e, count, msg) ∈ rawForms → ds.length < count → (∀ x ∈ ds, IsHex x) → RawPartial (92 :: e :: ds)

theorem rawForms_cases {e count : Nat} {msg : String} (h : (e, count, msg) ∈ rawForms) :
    (e = 117 ∧ count = 4 ∧ msg = "truncated \\uXXXX escape") ∨
    (e = 85 ∧ count = 8 ∧ msg = "truncated \\UXXXXXXXX escape") := by
  simpa [rawForms] using h

theorem rawBad_step {final : Bool} {b : List Nat} {why : String} {a e : Nat}
    (h : RawBad final b why a e) : stepRawEscape (!final) b = .fail why a e := by
  cases h with
  | @badDigit e count msg ds d r hm hl hx hd =>
    rcases rawForms_cases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · show rawHex _ 4 _ (ds ++ d :: r) = _
      simp [rawHex, hexEscape_bad hd r ds 4 0 0 hl hx]
    · show rawHex _ 8 _ (ds ++ d :: r) = _
      simp [rawHex, hexEscape_bad hd r ds 8 0 0 hl hx]
  | @shortAtEnd e count msg ds hm hl hx hf =>
    subst hf
    rcases rawForms_cases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · show rawHex false 4 _ ds = _
      simp [rawHex, hexEscape_end ds 4 0 0 hl hx]
    · show rawHex false 8 _ ds = _
      simp [rawHex, hexEscape_end ds 8 0 0 hl hx]
  | @outOfRange ds v r hl hv hgt =>
    show rawHex _ 8 _ (ds ++ r) = _
    have h := hexEscape_val r hv 0
    rw [hl] at h
    have hgt' : v > maxUnicode := hgt
    simp [rawHex, h, hgt']

theorem rawPartial_step {b : List Nat} (h : RawPartial b) : stepRawEscape true b = .stop := by
  cases h with
  | bs => rfl
  | @hex e count msg ds hm hl hx =>
    rcases rawForms_cases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · show rawHex true 4 _ ds = _
      simp [rawHex, hexEscape_end ds 4 0 0 hl hx]
    · show rawHex true 8 _ ds = _
      simp [rawHex, hexEscape_end ds 8 0 0 hl hx]

theorem rawBad_head {final : Bool} {b : List Nat} {why : String} {a e : Nat}
    (h : RawBad final b why a e) : ∃ R, b = 92 :: R := by
  cases h <;> exact ⟨_, rfl⟩

theorem rawPartial_head {b : List Nat} (h : RawPartial b) : ∃ R, b = 92 :: R := by
  cases h <;> exact ⟨_, rfl⟩

/-- The raw decoder walks over any documented text `p` (with no lone backslash at its end) at the
head of `p ++ tail`, for any handler. -/
theorem raw_prefix (c : Bool) (H : DH) (enc : String) (code : EncCode) (atEnd : Option Nat)
    (input : Bytes) (hist : List DecView) (tail : List Nat) :
    ∀ {p : List Nat} {t : Str}, RawDoc false p t →
    ∀ (fuel pos : Nat) (out : Str), p.length < fuel → ∃ f, fuel - p.length ≤ f ∧
      decodeDriverX (stepRawEscape c) H enc code atEnd fuel input hist pos (p ++ tail) out =
        decodeDriverX (stepRawEscape c) H enc code atEnd f input hist (pos + p.length) tail (out ++ t) := by
  intro p t hd
  induction hd with
  | nil =>
    intro fuel pos out _
    exact ⟨fuel, by omega, by simp⟩
  | @plain x r s hx _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepRawEscape c (x :: (r ++ tail)) = .char x 1 := by
      simp [stepRawEscape, hx]
    obtain ⟨g, hg, he⟩ := ih f (pos + 1) (out ++ [x]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    rw [List.cons_append, drv_char hst, List.drop_succ_cons, List.drop_zero, he]
    exact drv_eq (by simp; omega) (by simp)
  | lastBs hfin => cases hfin
  | @hex4 d v r s hd _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have l0 := hexDigit_lt (hd 0)
    have l1 := hexDigit_lt (hd 1)
    have l2 := hexDigit_lt (hd 2)
    have l3 := hexDigit_lt (hd 3)
    have hst : stepRawEscape c (92 :: 117 :: d 0 :: d 1 :: d 2 :: d 3 :: (r ++ tail)) =
        .char (v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3) 6 := by
      show rawHex _ 4 _ _ = _
      simp only [rawHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), maxUnicode]
      have hlt : ¬ ((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    obtain ⟨g, hg, he⟩ := ih f (pos + 6) (out ++ [v 0 * 4096 + v 1 * 256 + v 2 * 16 + v 3])
      (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [he]
    exact drv_eq (by simp; omega) (by simp)
  | @hex8 d v r s hd hmax _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepRawEscape c
        (92 :: 85 :: d 0 :: d 1 :: d 2 :: d 3 :: d 4 :: d 5 :: d 6 :: d 7 :: (r ++ tail)) =
        .char (v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 + v 3 * 65536 + v 4 * 4096 +
          v 5 * 256 + v 6 * 16 + v 7) 10 := by
      show rawHex _ 8 _ _ = _
      simp only [rawHex, hexEscape, hexValue_of (hd 0), hexValue_of (hd 1), hexValue_of (hd 2),
        hexValue_of (hd 3), hexValue_of (hd 4), hexValue_of (hd 5), hexValue_of (hd 6),
        hexValue_of (hd 7), maxUnicode]
      have hlt : ¬ ((((((((0 * 16 + v 0) * 16 + v 1) * 16 + v 2) * 16 + v 3) * 16 + v 4) * 16 + v 5) *
        16 + v 6) * 16 + v 7 > 1114111) := by omega
      simp only [hlt, if_false, DStep.char.injEq]
      first | omega | (constructor <;> omega) | (simp <;> omega) | simp
    obtain ⟨g, hg, he⟩ := ih f (pos + 10) (out ++ [v 0 * 268435456 + v 1 * 16777216 + v 2 * 1048576 +
      v 3 * 65536 + v 4 * 4096 + v 5 * 256 + v 6 * 16 + v 7]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_char hst]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [he]
    exact drv_eq (by simp; omega) (by simp)
  | @other e r s h117 h85 _ ih =>
    intro fuel pos out hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hst : stepRawEscape c (92 :: e :: (r ++ tail)) = .multi [92, e] 2 := by
      simp [stepRawEscape, h117, h85]
    obtain ⟨g, hg, he⟩ := ih f (pos + 2) (out ++ [92, e]) (by simp at hf; omega)
    refine ⟨g, by simp at hg ⊢; omega, ?_⟩
    simp only [List.cons_append]
    rw [drv_multi hst, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero, he]
    exact drv_eq (by simp; omega) (by simp)

/-- `_PyUnicode_DecodeRawUnicodeEscapeStateful`, for every byte string that is documented text `p`
followed by an escape that cannot be read (`RawBad`), final or not: strict raises with that
escape's reason and span in the whole input, and any handler is called with them after the text of
`p` is written, the decode going on where the handler says (:7034-7043). `p.length < fuel` is the
model's budget. -/
def RawEscapeBadAt : Prop :=
  ∀ (final : Bool) (p : Bytes) (t : Str) (tail : List Nat) (why : String) (a e : Nat),
    RawDoc false p t → RawBad final tail why a e →
    (∀ fuel, p.length < fuel →
      rawEscapeDecodeX (p ++ tail) (.std .strict) final fuel =
        .error (decodeError "rawunicodeescape" (p ++ tail) (p.length + a) (p.length + e) why)) ∧
    (∀ (H : DH) (fuel : Nat), p.length < fuel → ∃ f, fuel - p.length - 1 ≤ f ∧
      rawEscapeDecodeX (p ++ tail) H final fuel =
        match handlerStep H "rawunicodeescape" .unknown why (p ++ tail) [] (p.length + a) (p.length + e) with
        | .error x => .error x
        | .ok (hist', input', rep, newpos) =>
          decodeDriverX (stepRawEscape !final) H "rawunicodeescape" .unknown
            (some (p ++ tail).length) f input' hist' newpos (input'.drop newpos) (t ++ rep))

theorem raw_bad_any (final : Bool) (p : Bytes) (t : Str) (tail : List Nat) (why : String) (a e : Nat)
    (hd : RawDoc false p t) (hb : RawBad final tail why a e) (H : DH) (fuel : Nat)
    (hf : p.length < fuel) : ∃ f, fuel - p.length - 1 ≤ f ∧
      rawEscapeDecodeX (p ++ tail) H final fuel =
        match handlerStep H "rawunicodeescape" .unknown why (p ++ tail) [] (p.length + a) (p.length + e) with
        | .error x => .error x
        | .ok (hist', input', rep, newpos) =>
          decodeDriverX (stepRawEscape !final) H "rawunicodeescape" .unknown
            (some (p ++ tail).length) f input' hist' newpos (input'.drop newpos) (t ++ rep) := by
  obtain ⟨R, hR⟩ := rawBad_head hb
  have hne : (p ++ tail).isEmpty = false := by
    rw [hR]; cases p <;> rfl
  obtain ⟨g, hg, he⟩ := raw_prefix (!final) H "rawunicodeescape" .unknown (some (p ++ tail).length)
    (p ++ tail) [] tail hd fuel 0 [] hf
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  refine ⟨g', by omega, ?_⟩
  unfold rawEscapeDecodeX
  rw [hne]
  simp only [Bool.false_eq_true, if_false]
  rw [he]
  (simp only [decodeDriverX, rawBad_step hb, Nat.zero_add, List.nil_append]) <;> rfl

theorem rawEscapeBadAt_proven : RawEscapeBadAt := by
  intro final p t tail why a e hd hb
  refine ⟨?_, raw_bad_any final p t tail why a e hd hb⟩
  intro fuel hf
  obtain ⟨f, _, h⟩ := raw_bad_any final p t tail why a e hd hb (.std .strict) fuel hf
  rw [h]
  rfl

/-- `_PyUnicode_DecodeRawUnicodeEscapeStateful` with `consumed` (`final` false), for every byte
string that is documented text `p` followed by an escape cut short by the end of the input
(`RawPartial`: a lone backslash, `\u`/`\U` with too few digits) and every handler: the text of `p`
comes out and `*consumed` is `p.length`, the whole escape left for the next call (:6978-6983, :7004-7005,
:7029-7033). With `final` a lone last backslash is itself (`RawDoc.lastBs`) and a short hex form is
`RawBad.shortAtEnd`. `p.length < fuel` is the model's budget. -/
def RawEscapeKeepBack : Prop :=
  ∀ (p : Bytes) (t : Str) (tail : List Nat), RawDoc false p t → RawPartial tail →
    ∀ (H : DH) (fuel : Nat), p.length < fuel →
      rawEscapeDecodeX (p ++ tail) H false fuel = .ok (t, p.length)

theorem rawEscapeKeepBack_proven : RawEscapeKeepBack := by
  intro p t tail hd hp H fuel hf
  obtain ⟨R, hR⟩ := rawPartial_head hp
  subst hR
  have hne : (p ++ 92 :: R).isEmpty = false := by
    cases p <;> rfl
  obtain ⟨g, hg, he⟩ := raw_prefix true H "rawunicodeescape" .unknown (some (p ++ 92 :: R).length)
    (p ++ 92 :: R) [] (92 :: R) hd fuel 0 [] hf
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  unfold rawEscapeDecodeX
  rw [hne]
  simp only [Bool.false_eq_true, if_false, Bool.not_false]
  rw [he]
  simp only [decodeDriverX, rawPartial_step hp, stopPos, List.isEmpty_cons, Bool.false_eq_true,
    if_false, Nat.zero_add, List.nil_append]

end PyLean.UnicodeObj.EscFail
