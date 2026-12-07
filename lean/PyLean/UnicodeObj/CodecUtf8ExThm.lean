import PyLean.UnicodeObj.CodecUtf8EncThm

/-!
`_Py_EncodeUTF8Ex` (unicodeobject.c:5607-5728) against Table 3-6, the twin of `unicode_encode_utf8`
for the three handlers it takes.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- What `_Py_EncodeUTF8Ex` should write for one code point: Table 3-6 for anything but a surrogate
(any code point with `surrogatepass`), the byte a U+DC80..U+DCFF surrogate stands for with
`surrogateescape`, and nothing (an error) for any other surrogate. -/
def exChar (se sp : Bool) (c : Nat) : Option Bytes :=
  if isSurrogate c && !sp then (if se && escapable c then some [c - 0xdc00] else none)
  else some (specUtf8 c)

theorem bytes2 (ch : Nat) (h : ch < 0x800) :
    [0xc0 ||| (ch >>> 6), 0x80 ||| (ch &&& 0x3f)] = [0xc0 + ch / 64, 0x80 + ch % 64] := by
  rw [shr, and3f, orc0 _ (by simp only [Nat.reducePow]; omega), or80 _ (by omega)]

theorem bytes4 (ch : Nat) (h : ch ≤ 0x10FFFF) :
    [0xf0 ||| (ch >>> 18), 0x80 ||| ((ch >>> 12) &&& 0x3f), 0x80 ||| ((ch >>> 6) &&& 0x3f),
        0x80 ||| (ch &&& 0x3f)] =
      [0xf0 + ch / 262144, 0x80 + ch / 4096 % 64, 0x80 + ch / 64 % 64, 0x80 + ch % 64] := by
  rw [shr, shr, shr, and3f, and3f, and3f, orf0 _ (by simp only [Nat.reducePow]; omega),
    or80 _ (by omega), or80 _ (by omega), or80 _ (by omega)]

theorem andff (x : Nat) : x &&& 0xff = x % 256 := by
  first
  | exact Nat.and_two_pow_sub_one_eq_mod x 8
  | exact Nat.and_pow_two_sub_one_eq_mod x 8

/-- One round of the loop. -/
theorem ex_cons (se sp : Bool) (i ch : Nat) (t : List Nat) (out : Bytes) (hv : ch ≤ maxUnicode) :
    u8ExLoop se sp i (ch :: t) out =
      match exChar se sp ch with
      | none => .encodingError i
      | some b => u8ExLoop se sp (i + 1) t (out ++ b) := by
  unfold maxUnicode at hv
  simp only [u8ExLoop]
  unfold exChar
  rw [specUtf8_eq]
  unfold utf8EncodeChar
  by_cases a1 : ch < 0x80
  · have hs : isSurrogate ch = false := by simp [isSurrogate]; omega
    simp [a1, hs]
  · by_cases a2 : ch < 0x800
    · have hs : isSurrogate ch = false := by simp [isSurrogate]; omega
      simp [a1, a2, hs, bytes2 ch a2]
    · by_cases a3 : (isSurrogate ch && !sp) = true
      · have a4 : ch < 0x10000 := by simp [isSurrogate] at a3; omega
        simp only [a1, a2, a3, ↓reduceIte]
        have hb : escapable ch = true → ch &&& 0xff = ch - 0xdc00 := by
          intro he
          simp only [escapable, Bool.and_eq_true, decide_eq_true_eq] at he
          rw [andff]
          omega
        cases se <;> cases hesc : escapable ch <;> first | simp [hesc, hb hesc] | simp [hesc]
      · simp only [a1, a2, a3, ↓reduceIte, Bool.false_eq_true]
        by_cases a4 : ch < 0x10000
        · simp [a4, bytes3 ch a4]
        · simp [a4, bytes4 ch hv]

theorem ex_ok (se sp : Bool) : ∀ (t : List Nat) (i : Nat) (out : Bytes), (∀ c ∈ t, c ≤ maxUnicode) →
    (∀ c ∈ t, exChar se sp c ≠ none) →
    u8ExLoop se sp i t out = .ok (out ++ t.flatMap (fun c => (exChar se sp c).getD []) ++ [0])
  | [], i, out, _, _ => by simp [u8ExLoop]
  | c :: t, i, out, hv, hn => by
    rw [ex_cons se sp i c t out (hv c List.mem_cons_self)]
    cases h : exChar se sp c with
    | none => exact absurd h (hn c List.mem_cons_self)
    | some b =>
      dsimp only
      rw [ex_ok se sp t (i + 1) (out ++ b) (fun x hx => hv x (List.mem_cons_of_mem _ hx))
        (fun x hx => hn x (List.mem_cons_of_mem _ hx))]
      simp [h, List.append_assoc]

theorem ex_err (se sp : Bool) (c : Nat) (r : List Nat) (hc : exChar se sp c = none) :
    ∀ (pre : List Nat) (i : Nat) (out : Bytes),
      (∀ x ∈ pre ++ c :: r, x ≤ maxUnicode) → (∀ x ∈ pre, exChar se sp x ≠ none) →
      u8ExLoop se sp i (pre ++ c :: r) out = .encodingError (i + pre.length)
  | [], i, out, hv, _ => by
    rw [List.nil_append, ex_cons se sp i c r out (hv c (by simp)), hc]; rfl
  | x :: pre, i, out, hv, hn => by
    rw [List.cons_append, ex_cons se sp i x _ out (hv x (by simp))]
    cases h : exChar se sp x with
    | none => exact absurd h (hn x List.mem_cons_self)
    | some b =>
      dsimp only
      rw [ex_err se sp c r hc pre (i + 1) (out ++ b)
        (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (fun y hy => hn y (List.mem_cons_of_mem _ hy))]
      simp only [List.length_cons, U8ExResult.encodingError.injEq]
      omega

theorem pyEx_three (text : List Nat) (h : ErrHandler)
    (hh : h = .strict ∨ h = .surrogateescape ∨ h = .surrogatepass) :
    pyEncodeUtf8Ex text h =
      if ((text.takeWhile (· != 0)).length : Int) > ssizeMax / 4 - 1 then .noMemory
      else u8ExLoop (h == .surrogateescape) (h == .surrogatepass) 0 (text.takeWhile (· != 0)) [] := by
  rcases hh with rfl | rfl | rfl <;> rfl

/-- `_Py_EncodeUTF8Ex` on the `wchar_t` string up to its first NUL, with code points of a `str`
(at most U+10FFFF, as the `assert(ch <= MAX_UNICODE)` at unicodeobject.c:5696 requires). With `strict`, `surrogateescape` or
`surrogatepass`: `-1` (no memory) above `PY_SSIZE_T_MAX / 4 - 1` characters; otherwise Table 3-6 of
each code point and a NUL, except that without `surrogatepass` a surrogate is refused with its
index as the error position (`-2`), unless `surrogateescape` is given and it is U+DC80..U+DCFF, which
writes the byte it stands for. Any other handler is `-3`. These are the bytes `unicode_encode_utf8`
writes with the same handler (`Utf8EncodeStd`, `Utf8EncodeStrict`), and the error position is the
start of its `UnicodeEncodeError`. -/
def Utf8ExEncode : Prop :=
  ∀ (text : List Nat) (h : ErrHandler), (∀ c ∈ text, c ≤ maxUnicode) →
    let t := text.takeWhile (· != 0)
    let se := h == .surrogateescape
    let sp := h == .surrogatepass
    (h = .strict ∨ h = .surrogateescape ∨ h = .surrogatepass →
      (ssizeMax / 4 - 1 < (t.length : Int) → pyEncodeUtf8Ex text h = .noMemory) ∧
      ((t.length : Int) ≤ ssizeMax / 4 - 1 →
        ((∀ c ∈ t, exChar se sp c ≠ none) →
          pyEncodeUtf8Ex text h = .ok (t.flatMap (fun c => (exChar se sp c).getD []) ++ [0])) ∧
        (∀ pre c r, t = pre ++ c :: r → (∀ x ∈ pre, exChar se sp x ≠ none) → exChar se sp c = none →
          pyEncodeUtf8Ex text h = .encodingError pre.length))) ∧
    (h ≠ .strict ∧ h ≠ .surrogateescape ∧ h ≠ .surrogatepass → pyEncodeUtf8Ex text h = .badHandler)

theorem utf8ExEncode_proven : Utf8ExEncode := by
  intro text h hv
  dsimp only
  have hvt : ∀ c ∈ text.takeWhile (· != 0), c ≤ maxUnicode :=
    fun c hc => hv c ((List.takeWhile_sublist _).subset hc)
  refine ⟨fun hh => ⟨fun hb => ?_, fun hb => ⟨fun hn => ?_, fun pre c r ht hpre hc => ?_⟩⟩, fun hh => ?_⟩
  · rw [pyEx_three text h hh]
    simp only [gt_iff_lt, hb, ↓reduceIte]
  · rw [pyEx_three text h hh]
    have hb' : ¬ (ssizeMax / 4 - 1 < ((text.takeWhile (· != 0)).length : Int)) := by omega
    simp only [gt_iff_lt, hb', ↓reduceIte]
    rw [ex_ok _ _ _ 0 [] hvt hn, List.nil_append]
  · rw [pyEx_three text h hh]
    have hb' : ¬ (ssizeMax / 4 - 1 < ((text.takeWhile (· != 0)).length : Int)) := by omega
    simp only [gt_iff_lt, hb', ↓reduceIte]
    rw [ht] at hvt ⊢
    rw [ex_err _ _ c r hc pre 0 [] hvt hpre, Nat.zero_add]
  · obtain ⟨h1, h2, h3⟩ := hh
    cases h <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3

end PyLean.UnicodeObj
