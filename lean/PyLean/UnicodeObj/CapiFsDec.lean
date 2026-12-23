import PyLean.UnicodeObj.CapiFsEnc

/-!
`PyUnicode_DecodeFSDefaultAndSize` and `PyUnicode_DecodeFSDefault` with the UTF-8 filesystem codec
and `surrogateescape` (CapiFs.lean): the decoder writes the longest UTF-8 prefix of scalar values,
then each byte of the maximal subpart at the first error as U+DC00 + byte, then decodes the rest the
same way; and the encoder of `PyUnicode_EncodeFSDefault` gives the bytes back (PEP 383).
-/

namespace PyLean.UnicodeObj.CapiFs

open PyLean PyLean.UnicodeObj

/-- The `surrogateescape` loop from any position is the loop over what is left, shifted: the text
so far in front, the position added. By induction on the bytes left, for any fuel above that. -/
theorem se_shift : ∀ (L : Nat) (I : Bytes) (p : Nat) (out : Str) (f1 f2 : Nat),
    (I.drop p).length = L → Bytes.Valid (I.drop p) → L < f1 → L < f2 →
    utf8DecodeLoop I .surrogateescape false f1 p (I.drop p) out =
      (utf8DecodeLoop (I.drop p) .surrogateescape false f2 0 (I.drop p) []).map
        (fun q => (out ++ q.1, p + q.2)) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
  intro I p out f1 f2 hL hv h1 h2
  obtain ⟨f1, rfl⟩ : ∃ g, f1 = g + 1 := ⟨f1 - 1, by omega⟩
  obtain ⟨f2, rfl⟩ : ∃ g, f2 = g + 1 := ⟨f2 - 1, by omega⟩
  generalize hR : I.drop p = R at hL hv ⊢
  cases R with
  | nil => simp [utf8DecodeLoop, Except.map]
  | cons b0 tl =>
    have hlenI : I.length = p + (b0 :: tl).length := by
      have h0 : (I.drop p).length = tl.length + 1 := by rw [hR]; rfl
      rw [List.length_drop] at h0; simp only [List.length_cons]; omega
    have key : ∀ (m : Nat) (w : Str), 1 ≤ m →
        utf8DecodeLoop I .surrogateescape false f1 (p + m) ((b0 :: tl).drop m) (out ++ w) =
        (utf8DecodeLoop (b0 :: tl) .surrogateescape false f2 m ((b0 :: tl).drop m) ([] ++ w)).map
          (fun q => (out ++ q.1, p + q.2)) := by
      intro m w hm
      have hd : I.drop (p + m) = (b0 :: tl).drop m := by rw [← List.drop_drop, hR]
      have hlt : ((b0 :: tl).drop m).length < L := by
        rw [← hL]; simp only [List.length_drop, List.length_cons]; omega
      have hv' : Bytes.Valid ((b0 :: tl).drop m) := fun x hx => hv x (List.mem_of_mem_drop hx)
      have e1 := ih _ hlt I (p + m) (out ++ w) f1 f2 (by rw [hd]) (by rw [hd]; exact hv')
        (by omega) (by omega)
      have e2 := ih _ hlt (b0 :: tl) m ([] ++ w) f2 f2 rfl hv' (by omega) (by omega)
      rw [hd] at e1
      rw [e1, e2, except_map_map]
      congr 1; funext q; simp only [Function.comp, List.nil_append, List.append_assoc]
      congr 1; omega
    cases hst : utf8Step (b0 :: tl) with
    | char c n =>
      have hn : 1 ≤ n := by
        obtain ⟨_, ht⟩ := step_char_spec hv hst
        cases n with
        | zero => simp [specUtf8] at ht; split at ht <;> (try split at ht) <;> (try split at ht) <;> simp at ht
        | succ n => omega
      simp only [utf8DecodeLoop, hst]
      have := key n [c] hn
      simpa using this
    | stop =>
      simp only [utf8DecodeLoop, hst, Bool.false_eq_true, if_false]
      have := key (b0 :: tl).length (((b0 :: tl).take (b0 :: tl).length).map (· + 0xdc00))
        (by simp)
      rw [show I.length - p = (b0 :: tl).length by omega, hlenI]
      simpa using this
    | err k =>
      rcases step_err_spec hv hst with ⟨rfl, _⟩ | ⟨hk2, _, _⟩
      · simp only [utf8DecodeLoop, hst]
        have := key 1 (((b0 :: tl).take 1).map (· + 0xdc00)) (Nat.le_refl _)
        simpa using this
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        simp only [utf8DecodeLoop, hst]
        have := key (j + 1) (((b0 :: tl).take (j + 1)).map (· + 0xdc00)) (by omega)
        have e1 : p + (j + 2) - 1 = p + (j + 1) := by omega
        have e2 : p + (j + 1) - p = j + 1 := by omega
        have e3 : 0 + (j + 2) - 1 - 0 = j + 1 := by omega
        simp only [e1, e2, e3, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
        simpa using this

theorem bad8_true_none {r : List Nat} (h : bad8 true r = none) : r = [] := by
  unfold bad8 at h
  by_cases hr : r = []
  · exact hr
  · simp only [hr, if_false] at h
    split at h
    · cases h
    · split at h
      · simp at *
      · split at h
        · cases h
        · simp at h

theorem specUtf8_ne (c : Nat) : specUtf8 c ≠ [] := by
  unfold specUtf8; split <;> (try split) <;> (try split) <;> simp

theorem flatMap_len : ∀ (t : Str), t.length ≤ (t.flatMap specUtf8).length
  | [] => by simp
  | c :: u => by
    have := flatMap_len u
    have h1 : 1 ≤ (specUtf8 c).length := by
      cases h : specUtf8 c with
      | nil => exact absurd h (specUtf8_ne c)
      | cons _ _ => simp
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- The characters `surrogateescape` writes for the bytes of an error. -/
theorem esc_props (l : Bytes) (h : ∀ x ∈ l, 128 ≤ x ∧ x < 256) :
    firstBad (l.map (· + 0xdc00)) = none ∧ (l.map (· + 0xdc00)).flatMap (encG escByte) = l ∧
      ∀ c ∈ l.map (· + 0xdc00), c ≤ maxUnicode := by
  induction l with
  | nil => simp [firstBad]
  | cons a u ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    have hs : isSurrogate (a + 0xdc00) = true := by
      unfold isSurrogate; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have he : escapable (a + 0xdc00) = true := by
      unfold escapable; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hb : seBad (a + 0xdc00) = false := by
      unfold seBad; rw [he]; simp only [Bool.not_true, Bool.and_false]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, firstBad, hb, Bool.false_eq_true, if_false, i1, Option.map_none]
    · simp only [List.map_cons, List.flatMap_cons, encG, hs, if_true, escByte, i2,
        Nat.add_sub_cancel, List.singleton_append]
    · intro c hc
      simp only [List.map_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · unfold maxUnicode; omega
      · exact i3 c hc

/-- What the `surrogateescape` decoder does to a byte string: for every fuel above its length it
returns all of it consumed and the same text, which has no character `surrogateescape` refuses,
encodes back to the bytes, holds code points only, and is the longest UTF-8 prefix of scalar values,
the maximal subpart at the first error as U+DC00 + byte, and the decoding of what follows. -/
theorem se_dec : ∀ (L : Nat) (r : Bytes), r.length = L → Bytes.Valid r →
    ∃ s, (∀ fuel, r.length < fuel →
        utf8DecodeLoop r .surrogateescape false fuel 0 r [] = .ok (s, r.length)) ∧
      firstBad s = none ∧ s.flatMap (encG escByte) = r ∧ (∀ c ∈ s, c ≤ maxUnicode) ∧
      ∀ t rest, Scalar t → r = t.flatMap specUtf8 ++ rest → (∀ k, wfSeq (rest.take k) = false) →
        match bad8 true rest with
        | none => s = t
        | some (_, len) => ∃ s', (∀ fuel, (rest.drop len).length < fuel →
            utf8DecodeLoop (rest.drop len) .surrogateescape false fuel 0 (rest.drop len) [] =
              .ok (s', (rest.drop len).length)) ∧
            s = t ++ (rest.take len).map (· + 0xdc00) ++ s' := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
  intro r hL hv
  have fuelInd : ∀ fuel, r.length < fuel →
      utf8DecodeLoop r .surrogateescape false fuel 0 r [] =
        utf8DecodeLoop r .surrogateescape false (r.length + 1) 0 r [] := by
    intro fuel hf
    have := se_shift r.length r 0 [] fuel (r.length + 1) (by simp) (by simpa using hv) hf (by omega)
    simp only [List.drop_zero] at this
    rw [this]
    cases utf8DecodeLoop r .surrogateescape false (r.length + 1) 0 r [] <;> simp [Except.map]
  obtain ⟨t, rest, hts, hsplit, hno, hmatch⟩ := utf8DecodeStd_proven r true (r.length + 1) hv (by omega)
  have hP : r.drop (r.length - rest.length) = rest := by
    conv => lhs; rw [hsplit]
    rw [List.length_append, show (t.flatMap specUtf8).length + rest.length - rest.length =
      (t.flatMap specUtf8).length by omega, List.drop_left]
  have hrl : rest.length ≤ r.length := by rw [hsplit, List.length_append]; omega
  have htl := flatMap_len t
  have hlenr : r.length = (t.flatMap specUtf8).length + rest.length := by
    rw [hsplit, List.length_append]
  have uniq : ∀ t' rest', Scalar t' → r = t'.flatMap specUtf8 ++ rest' →
      (∀ k, wfSeq (rest'.take k) = false) → t' = t ∧ rest' = rest := by
    intro t' rest' h1 h2 h3
    obtain ⟨a, b⟩ := utf8_split_unique hts h1 (hsplit.symm.trans h2) hno h3
    exact ⟨a.symm, b.symm⟩
  have hdecX : ∀ h, utf8DecodeX r (.std h) false (r.length + 1) =
      utf8DecodeLoop r h false (r.length + 1) 0 r [] := by
    intro h; unfold utf8DecodeX; rw [utf8DecodeLoopX_std]
  have hclean : ∀ c ∈ t, isSurrogate c = false := hts.2
  have htenc : t.flatMap (encG escByte) = t.flatMap specUtf8 :=
    flatMap_congr' (fun c hc => by simp [encG, hclean c hc])
  cases hb : bad8 true rest with
  | none =>
    have hr0 : rest = [] := bad8_true_none hb
    simp only [hb] at hmatch
    have hd := hmatch .surrogateescape
    simp only [Bool.not_true, hdecX, hr0, List.length_nil, Nat.sub_zero] at hd
    refine ⟨t, fun fuel hf => by rw [fuelInd fuel hf, hd], firstBad_clean t hclean,
      by rw [htenc, hsplit, hr0, List.append_nil], hts.1, ?_⟩
    intro t' rest' h1 h2 h3
    obtain ⟨rfl, rfl⟩ := uniq t' rest' h1 h2 h3
    rw [hb]
  | some pr =>
    obtain ⟨reason, len⟩ := pr
    obtain ⟨l1, l3, lr, lbig⟩ := bad8_bytes hno hb
    simp only [hb] at hmatch
    obtain ⟨_, _, _, hse, _⟩ := hmatch
    simp only [Bool.not_true, hdecX, utf8DecodeLoopX_std] at hse
    -- the rest of the input after the error
    have hq : r.drop (r.length - rest.length + len) = rest.drop len := by
      rw [← List.drop_drop, hP]
    have hvq : Bytes.Valid (rest.drop len) := by
      rw [← hq]; exact fun x hx => hv x (List.mem_of_mem_drop hx)
    have hql : (rest.drop len).length < L := by rw [← hL, List.length_drop]; omega
    obtain ⟨s', hs'loop, hs'bad, hs'enc, hs'val, _⟩ := ih _ hql (rest.drop len) rfl hvq
    have hsh := se_shift (rest.drop len).length r (r.length - rest.length + len)
      (t ++ (rest.take len).map (· + 0xdc00)) (r.length + 1 - t.length - 1)
      ((rest.drop len).length + 1) (by rw [hq]) (by rw [hq]; exact hvq) (by rw [List.length_drop]; omega)
      (by omega)
    rw [hq] at hsh
    have hrt : (r.drop (r.length - rest.length)).take (r.length - rest.length + len -
        (r.length - rest.length)) = rest.take len := by
      rw [hP, show r.length - rest.length + len - (r.length - rest.length) = len by omega]
    rw [hq, hsh, hs'loop _ (by omega)] at hse
    simp only [Except.map] at hse
    have hbytes : ∀ x ∈ rest.take len, 128 ≤ x ∧ x < 256 := by
      intro x hx
      refine ⟨lbig x hx, ?_⟩
      have : x ∈ r := by rw [hsplit]; exact List.mem_append_right _ (List.mem_of_mem_take hx)
      exact hv x this
    obtain ⟨e1, e2, e3⟩ := esc_props (rest.take len) hbytes
    have hend : r.length - rest.length + len + (rest.drop len).length = r.length := by
      rw [List.length_drop]; omega
    refine ⟨t ++ (rest.take len).map (· + 0xdc00) ++ s', fun fuel hf => ?_, ?_, ?_, ?_, ?_⟩
    · rw [fuelInd fuel hf, hse, hend]
    · rw [firstBad_append_none _ (by rw [firstBad_append_none _ (firstBad_clean t hclean), e1]; rfl),
        hs'bad]; rfl
    · rw [List.flatMap_append, List.flatMap_append, htenc, e2, hs'enc, List.append_assoc,
        List.take_append_drop, ← hsplit]
    · intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact hts.1 c hc
      · exact e3 c hc
      · exact hs'val c hc
    · intro t' rest' h1 h2 h3
      obtain ⟨rfl, rfl⟩ := uniq t' rest' h1 h2 h3
      rw [hb]
      exact ⟨s', hs'loop, rfl⟩

/-! ## The C functions -/

/-- What the decoding of `b` must be: `PyUnicode_EncodeFSDefault` with every allocation succeeding
(`encodeFSCore`) gives the bytes back (PEP 383), and the text is the longest UTF-8 prefix of scalar
values `t` of `b`, then, at an error, the bytes of its maximal subpart as U+DC00 + byte and the
decoding of what follows (`next`; `decodeFSCore`, the decoder with every allocation succeeding). -/
def DecOK (next : Bytes → Prop) (b : Bytes) (s : Str) : Prop :=
  encodeFSCore .surrogateescape (.str s false) =
      (if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError else .ok b) ∧
    ∀ t rest, Scalar t → b = t.flatMap specUtf8 ++ rest → (∀ k, wfSeq (rest.take k) = false) →
      match bad8 true rest with
      | none => s = t
      | some (_, len) => next (rest.drop len) ∧ ∃ s',
          decodeFSCore .surrogateescape (rest.drop len) (rest.drop len).length =
            .ok (s', canonicalKind s') ∧ s = t ++ (rest.take len).map (· + 0xdc00) ++ s'

/-- The decoder of `decodeUtf8H` over the first `size` bytes is the loop. -/
theorem dec_eq (buf : Bytes) (size : Int) (h0 : 0 < size) (hs : size ≤ buf.length)
    (hmax : size ≤ ssizeMax - compactStructSize) (s : Str)
    (hl : utf8DecodeLoop (buf.take size.toNat) .surrogateescape false (size.toNat + 1) 0
      (buf.take size.toNat) [] = .ok (s, (buf.take size.toNat).length)) :
    decodeFSCore .surrogateescape buf size = .ok (s, canonicalKind s) := by
  have hbl : (buf.take size.toNat).length = size.toNat := by simp; omega
  have hspec := decodeUtf8Spec_proven (buf.take size.toNat) (.std .surrogateescape) false false
    (size.toNat + 1) (by omega) (by intro h; cases h)
  have hX : utf8DecodeX (buf.take size.toNat) (.std .surrogateescape) false (size.toNat + 1) =
      .ok (s, (buf.take size.toNat).length) := by
    unfold utf8DecodeX; rw [utf8DecodeLoopX_std]; exact hl
  rw [hX] at hspec
  simp only at hspec
  unfold decodeFSCore decodeUtf8H
  rw [if_neg (by omega)]
  have hst : sizeT size = size := by unfold sizeT; rw [if_neg (by omega)]
  by_cases h1 : size = 1 ∧ buf.getD 0 0 < 128
  · rw [if_pos h1]
    -- the one-byte branch: the loop gives that character
    obtain ⟨x, rest, hb⟩ : ∃ x rest, buf = x :: rest := by
      cases buf with
      | nil => simp at hs; omega
      | cons x rest => exact ⟨x, rest, rfl⟩
    subst hb
    simp only [List.getD_cons_zero] at h1
    have ht : (x :: rest).take size.toNat = [x] := by
      rw [show size.toNat = 1 by omega]; rfl
    rw [ht] at hspec
    simp only [unicodeDecodeUtf8, isStrict, List.isEmpty_cons, Bool.false_eq_true, if_false,
      List.length_singleton, List.getD_cons_zero, h1.2, and_self, if_true] at hspec
    simp only [List.getD_cons_zero]
    simp only [Except.ok.injEq, Prod.mk.injEq] at hspec
    obtain ⟨⟨e1, e2⟩, _⟩ := hspec
    subst e1; rw [← e2]
  · rw [if_neg h1, if_neg (by rw [hst]; omega)]
    simp only [isStrict]
    rw [hspec]

/-- **`decodeFSCore`: `PyUnicode_DecodeFSDefaultAndSize` with every allocation succeeding** (the lemma
`fsDecodeExact_proven` builds on; not registered). UTF-8 filesystem codec, `surrogateescape`. For every
buffer (of bytes) holding at least `size` bytes when `size >= 0` (the documented precondition: `str`
points at `size` bytes) and every `Py_ssize_t` size (at least `-2**63`, its type invariant): size 0 is the empty string; a negative size,
or one above `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject)`, is `MemoryError` (`(size_t)size`,
unicodeobject.c:5331-5334); otherwise it never fails, the result has its canonical kind, and its
text `s` is the decoding `DecOK` describes of the first `size` bytes: `PyUnicode_EncodeFSDefault(s)`
gives those bytes back (MemoryError only above the encoder's size limit), and `s` is the longest
UTF-8 prefix of scalar values, then the maximal subpart at the first error as U+DC00 + byte, then
what this function returns for the bytes after it. -/
def FsDecodeCore : Prop :=
  ∀ (buf : Bytes) (size : Int), Bytes.Valid buf → -2 ^ 63 ≤ size → size ≤ buf.length →
    let r := decodeFSCore .surrogateescape buf size
    (size = 0 → r = .ok ([], .ascii)) ∧
    (size < 0 → r = .error memoryError) ∧
    (ssizeMax - compactStructSize < size → r = .error memoryError) ∧
    (0 < size → size ≤ ssizeMax - compactStructSize →
      ∃ s, r = .ok (s, canonicalKind s) ∧ DecOK (fun _ => True) (buf.take size.toNat) s)

/-- The decoding of any byte string short enough, as `DecOK` says. -/
theorem fs_dec_any (b : Bytes) (hv : Bytes.Valid b) (hmax : (b.length : Int) ≤ ssizeMax - compactStructSize) :
    ∃ s, decodeFSCore .surrogateescape b b.length = .ok (s, canonicalKind s) ∧
      DecOK (fun _ => True) b s ∧ s.flatMap (encG escByte) = b ∧ firstBad s = none ∧
      (∀ fuel, b.length < fuel → utf8DecodeLoop b .surrogateescape false fuel 0 b [] = .ok (s, b.length)) ∧
      (∀ c ∈ s, c ≤ maxUnicode) := by
  obtain ⟨s, hloop, hbad, henc, hmaxu, hrec⟩ := se_dec b.length b rfl hv
  have hdec : decodeFSCore .surrogateescape b b.length = .ok (s, canonicalKind s) := by
    by_cases h0 : b.length = 0
    · have hb : b = [] := List.length_eq_zero_iff.1 h0
      subst hb
      have := hloop 1 (by simp)
      simp [utf8DecodeLoop] at this
      subst this
      rfl
    · have := dec_eq b b.length (by omega) (by omega) hmax s
        (by rw [List.take_of_length_le (by omega)]; exact hloop _ (by omega))
      simpa [List.take_of_length_le] using this
  refine ⟨s, hdec, ⟨?_, ?_⟩, henc, hbad, hloop, hmaxu⟩
  · rw [fsEncodeCore_proven.2 s false]
    split
    · rfl
    · simp only [seEncode, hbad, henc]
  · intro t rest h1 h2 h3
    have := hrec t rest h1 h2 h3
    revert this
    cases hb : bad8 true rest with
    | none => simp
    | some pr =>
      obtain ⟨reason, len⟩ := pr
      intro ⟨s', hl', heq⟩
      refine ⟨trivial, s', ?_, heq⟩
      have hvq : Bytes.Valid (rest.drop len) := by
        intro x hx; exact hv x (by rw [h2]; exact List.mem_append_right _ (List.mem_of_mem_drop hx))
      obtain ⟨s'', hl'', _, _, _, _⟩ := se_dec _ (rest.drop len) rfl hvq
      have hs : s'' = s' := by
        have a := hl'' ((rest.drop len).length + 1) (by omega)
        have b := hl' ((rest.drop len).length + 1) (by omega)
        rw [a] at b; simp only [Except.ok.injEq, Prod.mk.injEq] at b; exact b.1
      subst hs
      have hlen : ((rest.drop len).length : Int) ≤ ssizeMax - compactStructSize := by
        have : (rest.drop len).length ≤ b.length := by
          rw [h2, List.length_drop, List.length_append]; omega
        omega
      by_cases h0 : (rest.drop len).length = 0
      · have hb0 : rest.drop len = [] := List.length_eq_zero_iff.1 h0
        have := hl'' 1 (by omega)
        rw [hb0] at this ⊢
        simp [utf8DecodeLoop] at this
        subst this; rfl
      · have := dec_eq (rest.drop len) (rest.drop len).length (by omega) (by omega) hlen s''
          (by rw [List.take_of_length_le (by omega)]; exact hl'' _ (by omega))
        simpa [List.take_of_length_le] using this

theorem fsDecodeCore_proven : FsDecodeCore := by
  intro buf size hv hmin hsz
  dsimp only
  refine ⟨fun h => by simp [decodeFSCore, decodeUtf8H, h], fun h => ?_, fun h => ?_, ?_⟩
  · have hst : sizeT size = size + 2 ^ 64 := by unfold sizeT; rw [if_pos h]
    unfold decodeFSCore decodeUtf8H
    rw [if_neg (by omega), if_neg (by omega),
      if_pos (show ssizeMax - compactStructSize < sizeT size by
        rw [hst]; unfold compactStructSize ssizeMax; omega)]
  · have hst : sizeT size = size := by
      unfold sizeT; rw [if_neg (by unfold compactStructSize ssizeMax at h; omega)]
    unfold decodeFSCore decodeUtf8H
    rw [if_neg (by unfold compactStructSize ssizeMax at h; omega),
      if_neg (by unfold compactStructSize ssizeMax at h; omega),
      if_pos (show ssizeMax - compactStructSize < sizeT size by rw [hst]; exact h)]
  · intro h0 hmax
    have hbl : (buf.take size.toNat).length = size.toNat := by simp; omega
    have hvb : Bytes.Valid (buf.take size.toNat) := fun x hx => hv x (List.mem_of_mem_take hx)
    obtain ⟨s2, _, hok, _, _, hloop, _⟩ := fs_dec_any (buf.take size.toNat) hvb (by rw [hbl]; omega)
    exact ⟨s2, dec_eq buf size h0 hsz hmax s2 (hloop _ (by omega)), hok⟩

theorem dec_take (h : ErrHandler) (buf : Bytes) (size : Int) (h0 : 0 ≤ size) :
    decodeUtf8H h (buf.take size.toNat) size = decodeUtf8H h buf size := by
  unfold decodeUtf8H
  by_cases hs0 : size = 0
  · simp [hs0]
  by_cases hs1 : size = 1
  · subst hs1; cases buf <;> simp
  · simp [hs0, hs1, List.take_take]

theorem mem_takeWhile_p {p : Nat → Bool} : ∀ {l : List Nat} {x : Nat}, x ∈ l.takeWhile p → p x = true
  | [], x, h => by simp at h
  | a :: t, x, h => by
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, if_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact mem_takeWhile_p h
    · simp [List.takeWhile_cons, ha] at h

/-- **`decodeFSCoreZ`: `PyUnicode_DecodeFSDefault` with every allocation succeeding** (not
registered; `fsDecodeZExact_proven` is the theorem). UTF-8 filesystem codec, `surrogateescape`. For every
buffer holding a NUL-terminated C string (the documented precondition; a `bytes` buffer whose
bytes after the first NUL are anything): the decoding reads only the bytes before the first NUL
(`strlen`); `MemoryError` if there are more than `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject)`;
otherwise a string of canonical kind with no U+0000 that is the decoding `DecOK` describes of
those bytes. -/
def FsDecodeZCore : Prop :=
  ∀ (buf : Bytes), Bytes.Valid buf → 0 ∈ buf →
    let b := buf.takeWhile (· ≠ 0)
    ((b.length : Int) > ssizeMax - compactStructSize →
      decodeFSCoreZ .surrogateescape buf = .error memoryError) ∧
    ((b.length : Int) ≤ ssizeMax - compactStructSize →
      ∃ s, decodeFSCoreZ .surrogateescape buf = .ok (s, canonicalKind s) ∧ 0 ∉ s ∧
        DecOK (fun _ => True) b s)

theorem zero_mem_enc {s : Str} (h : 0 ∈ s) : 0 ∈ s.flatMap (encG escByte) := by
  rw [List.mem_flatMap]
  refine ⟨0, h, ?_⟩
  simp [encG, isSurrogate, specUtf8]

theorem fsDecodeZCore_proven : FsDecodeZCore := by
  intro buf hv _
  dsimp only
  have hpre : buf.takeWhile (· ≠ 0) = buf.take (buf.takeWhile (· ≠ 0)).length := by
    rw [take_takeWhile]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold decodeFSCoreZ
    have := (fsDecodeCore_proven buf (buf.takeWhile (· ≠ 0)).length hv (by omega)
      (by have := takeWhile_len_le (· ≠ 0) buf; omega)).2.2.1 h
    exact this
  · have hvb : Bytes.Valid (buf.takeWhile (· ≠ 0)) :=
      fun x hx => hv x ((List.takeWhile_sublist _).subset hx)
    obtain ⟨s, hdec, hok, henc, _⟩ := fs_dec_any (buf.takeWhile (· ≠ 0)) hvb h
    refine ⟨s, ?_, ?_, hok⟩
    · unfold decodeFSCoreZ
      rw [← hdec]
      unfold decodeFSCore
      rw [← dec_take _ buf _ (by omega)]
      congr 1
      rw [Int.toNat_natCast]; exact hpre.symm
    · intro h0
      have := zero_mem_enc h0
      rw [henc] at this
      have := mem_takeWhile_p this
      simp at this

end PyLean.UnicodeObj.CapiFs
