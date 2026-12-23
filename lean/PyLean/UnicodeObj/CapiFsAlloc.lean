import PyLean.UnicodeObj.CapiFsDec

/-!
`PyUnicode_EncodeFSDefault`, `PyUnicode_DecodeFSDefaultAndSize` and `PyUnicode_DecodeFSDefault` with
their allocations (CapiFs.lean): for every allocator, each is `MemoryError` or what it gives when
every allocation succeeds; with an allocator that never refuses, the size checks in front of the
allocations decide exactly when it is `MemoryError` or `OverflowError`; with one that refuses
everything, only the results that need no allocation (the singletons) are left.
-/

namespace PyLean.UnicodeObj.CapiFs

open PyLean PyLean.UnicodeObj

/-! ## `PyUnicode_New` and the writer -/

theorem newLimit_eq (m : Nat) : newLimit m =
    if m < 128 then 9223372036854775766 else if m < 256 then 9223372036854775750
    else if m < 65536 then 4611686018427387874 else 2305843009213693936 := by
  unfold newLimit newSizes asciiStructSize compactStructSize ssizeMax
  by_cases a : m < 128
  · simp only [a, if_true]; decide
  · by_cases b : m < 256
    · simp only [a, b, if_true, if_false, Bool.false_eq_true]; decide
    · by_cases c : m < 65536
      · simp only [a, b, c, if_true, if_false, Bool.false_eq_true]; decide
      · simp only [a, b, c, if_false]; decide

/-- `PyUnicode_New`'s limit only gets smaller as the kind gets wider. -/
theorem newLimit_anti {c d : Nat} (h : c ≤ d) : newLimit d ≤ newLimit c := by
  rw [newLimit_eq, newLimit_eq]
  by_cases a : c < 128 <;> by_cases b : c < 256 <;> by_cases e : c < 65536 <;>
    by_cases a' : d < 128 <;> by_cases b' : d < 256 <;> by_cases e' : d < 65536 <;>
    simp only [a, b, e, a', b', e', if_true, if_false, Bool.false_eq_true] <;> omega

theorem newLimit_127 : newLimit 127 = 9223372036854775766 := by rw [newLimit_eq]; rfl

theorem newLimit_capOf (c : Nat) : newLimit (capOf (kindOfMax c)) = newLimit c := by
  rw [newLimit_eq, newLimit_eq]
  unfold kindOfMax
  by_cases a : c < 128
  · simp [a, capOf]
  · by_cases b : c < 256
    · simp [a, b, capOf]
    · by_cases e : c < 65536
      · simp [a, b, e, capOf]
      · simp [a, b, e, capOf]

theorem uNew_cases (A : FsAlloc) {size : Int} {c : Nat} (hs : 0 < size) (hc : c ≤ maxUnicode) :
    uNew A size c = .ok () ∨ uNew A size c = .error memoryError := by
  unfold uNew
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem uNew_noFail {size : Int} {c : Nat} (hs : 0 < size) (hc : c ≤ maxUnicode) :
    uNew fsNoFail size c = if size > newLimit c then .error memoryError else .ok () := by
  unfold uNew
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split
  · rfl
  · simp [fsNoFail]

theorem uNew_objFail {A : FsAlloc} (hA : ∀ n, A (.obj n) = true) {size : Int} {c : Nat}
    (hs : 0 < size) (hc : c ≤ maxUnicode) : uNew A size c = .error memoryError := by
  unfold uNew
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  split
  · rfl
  · simp [hA]

theorem widen_cases (A : FsAlloc) {size : Int} (hs : 0 < size) :
    ∀ (s : Str) (cap : Nat), (∀ c ∈ s, c ≤ maxUnicode) →
      widen A size cap s = .error memoryError ∨ ∃ cap', widen A size cap s = .ok cap'
  | [], cap, _ => Or.inr ⟨cap, rfl⟩
  | c :: t, cap, hb => by
    have ih := fun cap => widen_cases A hs t cap (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    unfold widen
    split
    · exact ih cap
    · rcases uNew_cases A hs (hb c List.mem_cons_self) with h | h
      · rw [h]; exact ih _
      · rw [h]; exact Or.inl rfl

/-- With an allocator that never refuses, no character above `PyUnicode_New`'s limit for its kind:
the writer gets through, to a buffer whose limit still covers `size`. -/
theorem widen_ok_noFail {size : Int} (hs : 0 < size) :
    ∀ (s : Str) (cap : Nat), (∀ c ∈ s, c ≤ maxUnicode) → (∀ c ∈ s, size ≤ newLimit c) →
      size ≤ newLimit cap → ∃ cap', widen fsNoFail size cap s = .ok cap' ∧ size ≤ newLimit cap'
  | [], cap, _, _, hcap => ⟨cap, rfl, hcap⟩
  | c :: t, cap, hb, hl, hcap => by
    have hb' := fun x (hx : x ∈ t) => hb x (List.mem_cons_of_mem _ hx)
    have hl' := fun x (hx : x ∈ t) => hl x (List.mem_cons_of_mem _ hx)
    unfold widen
    split
    · exact widen_ok_noFail hs t cap hb' hl' hcap
    · rw [uNew_noFail hs (hb c List.mem_cons_self),
        if_neg (by have := hl c List.mem_cons_self; omega)]
      exact widen_ok_noFail hs t _ hb' hl' (by rw [newLimit_capOf]; exact hl c List.mem_cons_self)

/-- With an allocator that never refuses, a character above the buffer's `maxchar` whose kind's
limit is below `size` makes the writer fail (at it, or at a wider one before it). -/
theorem widen_err_noFail {size : Int} (hs : 0 < size) :
    ∀ (s : Str) (cap : Nat), (∀ c ∈ s, c ≤ maxUnicode) →
      (∃ c ∈ s, cap < c ∧ newLimit c < size) → widen fsNoFail size cap s = .error memoryError
  | [], _, _, ⟨_, hc, _⟩ => by simp at hc
  | c0 :: t, cap, hb, ⟨c, hc, h1, h2⟩ => by
    have hb' := fun x (hx : x ∈ t) => hb x (List.mem_cons_of_mem _ hx)
    unfold widen
    by_cases h0 : c0 ≤ cap
    · rw [if_pos h0]
      rcases List.mem_cons.1 hc with rfl | hct
      · omega
      · exact widen_err_noFail hs t cap hb' ⟨c, hct, h1, h2⟩
    · rw [if_neg h0, uNew_noFail hs (hb c0 List.mem_cons_self)]
      by_cases hl : size > newLimit c0
      · simp only [if_pos hl]
      · simp only [if_neg hl]
        rcases List.mem_cons.1 hc with rfl | hct
        · omega
        · refine widen_err_noFail hs t _ hb' ⟨c, hct, ?_, h2⟩
          apply Nat.lt_of_not_le
          intro hle
          have := newLimit_anti hle
          rw [newLimit_capOf] at this
          omega

theorem uResize_cases (A : FsAlloc) (cap len : Nat) :
    uResize A cap len = .ok () ∨ uResize A cap len = .error memoryError := by
  unfold uResize
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem canonicalKind_nil : canonicalKind [] = .ascii := rfl

theorem finishW_cases (A : FsAlloc) (cap : Nat) (size : Int) (s : Str) :
    finishW A cap size (s, canonicalKind s) = .ok (s, canonicalKind s) ∨
      finishW A cap size (s, canonicalKind s) = .error memoryError := by
  unfold finishW
  dsimp only
  split
  · rename_i h; rw [List.length_eq_zero_iff.1 h]; exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · rcases uResize_cases A cap s.length with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem finishW_noFail {cap : Nat} {size : Int} {s : Str} (hl : (s.length : Int) ≤ size)
    (hc : size ≤ newLimit cap) : finishW fsNoFail cap size (s, canonicalKind s) = .ok (s, canonicalKind s) := by
  unfold finishW
  dsimp only
  split
  · rename_i h; rw [List.length_eq_zero_iff.1 h]; rfl
  · split
    · rfl
    · unfold uResize; rw [if_neg (by omega)]; simp [fsNoFail]

/-! ## Facts about the decoding -/

theorem maxCharOf_mem_aux : ∀ (s : Str) (a : Nat), s.foldl max a = a ∨ s.foldl max a ∈ s
  | [], a => Or.inl rfl
  | x :: xs, a => by
    simp only [List.foldl_cons]
    rcases maxCharOf_mem_aux xs (max a x) with h | h
    · rw [h]
      by_cases hx : a ≤ x
      · right; rw [Nat.max_eq_right hx]; exact List.mem_cons_self
      · left; rw [Nat.max_eq_left (by omega)]
    · right; exact List.mem_cons_of_mem _ h

theorem maxCharOf_mem {s : Str} {c : Nat} (hc : c ∈ s) (h0 : 0 < c) : maxCharOf s ∈ s := by
  rcases maxCharOf_mem_aux s 0 with h | h
  · have := foldl_max_mem s 0 c hc
    unfold maxCharOf at *; omega
  · exact h

theorem maxCharOf_lt {s : Str} {k : Nat} (hk : 0 < k) (h : ∀ c ∈ s, c < k) : maxCharOf s < k := by
  rcases maxCharOf_mem_aux s 0 with h1 | h1
  · unfold maxCharOf; rw [h1]; exact hk
  · exact h _ h1

theorem takeWhile_self (p : Nat → Bool) :
    ∀ (l : List Nat), (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: t, h => by
    rw [List.takeWhile_cons, if_pos (h a List.mem_cons_self),
      takeWhile_self p t (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem encG_len_pos (c : Nat) : 1 ≤ (encG escByte c).length := by
  unfold encG
  split
  · simp [escByte]
  · cases h : specUtf8 c with
    | nil => exact absurd h (specUtf8_ne c)
    | cons _ _ => simp

theorem len_le_enc : ∀ (s : Str), s.length ≤ (s.flatMap (encG escByte)).length
  | [] => by simp
  | c :: t => by
    have := encG_len_pos c
    have := len_le_enc t
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- A decoding of bytes that are not all ASCII has a character of at least 128. -/
theorem nonascii_char {s : Str} {b : Bytes} (henc : s.flatMap (encG escByte) = b)
    (hasc : ¬ (asciiPrefix b).length = b.length) : ∃ c ∈ s, 128 ≤ c := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ c ∈ s, c < 128 := fun c hc => Nat.lt_of_not_le (fun h => hno ⟨c, hc, h⟩)
  have hid : s.flatMap (encG escByte) = s := by
    clear henc hasc hno
    induction s with
    | nil => rfl
    | cons c t ih =>
      have hc := hall c List.mem_cons_self
      have hs : isSurrogate c = false := by simp [isSurrogate]; omega
      simp only [List.flatMap_cons, encG, hs, Bool.false_eq_true, if_false,
        ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
      rw [show specUtf8 c = [c] by unfold specUtf8; rw [if_pos (by simp only [Nat.reducePow]; omega)]]
      rfl
  rw [hid] at henc
  subst henc
  apply hasc
  unfold asciiPrefix
  rw [takeWhile_self _ _ (fun x hx => by simpa using hall x hx)]

/-- The codec model of the loop, read off the decoding. -/
theorem udec_of_loop (b : Bytes) (s : Str) (fuel : Nat) (hf : b.length < fuel)
    (hl : utf8DecodeLoop b .surrogateescape false fuel 0 b [] = .ok (s, b.length)) :
    unicodeDecodeUtf8 b (.std .surrogateescape) false false fuel = .ok ((s, canonicalKind s), b.length) := by
  have hspec := decodeUtf8Spec_proven b (.std .surrogateescape) false false fuel hf
    (by intro h; cases h)
  have hX : utf8DecodeX b (.std .surrogateescape) false fuel = .ok (s, b.length) := by
    unfold utf8DecodeX; rw [utf8DecodeLoopX_std]; exact hl
  rw [hX] at hspec
  simpa using hspec

/-! ## `PyUnicode_DecodeFSDefaultAndSize` -/

/-- **`PyUnicode_DecodeFSDefaultAndSize`, UTF-8 filesystem codec with `surrogateescape`, with its
allocations.** For every allocator `A`, every buffer (of bytes) holding at least `size` bytes when
`size >= 0` (the documented precondition: `s` points at `size` bytes) and every `Py_ssize_t` size (at
least `-2**63`, its type invariant):
* size 0 is the empty string; a negative size, or one above
  `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject)`, is `MemoryError` (`(size_t)size`,
  unicodeobject.c:5331-5334);
* otherwise, with `s` the decoding `DecOK` describes of the first `size` bytes (the longest UTF-8
  prefix of scalar values, the maximal subpart at the first error as U+DC00 + byte, then the rest;
  `PyUnicode_EncodeFSDefault` with every allocation succeeding gives the bytes back): the result is
  `MemoryError` or `s` with its canonical kind;
* with an allocator that never refuses, it is `MemoryError` exactly when `size` is above
  `PyUnicode_New`'s limit for the kind of `s` (`newLimit (maxCharOf s)`: the buffer of `size`
  characters the decoder widens to that kind), and `s` otherwise;
* with an allocator that refuses every object allocation, it is `s` for size 0 and for one ASCII
  byte (the singletons) and `MemoryError` for every other size. -/
def FsDecodeExact : Prop :=
  ∀ (A : FsAlloc) (buf : Bytes) (size : Int), Bytes.Valid buf → -2 ^ 63 ≤ size → size ≤ buf.length →
    let r := decodeFSDefaultAndSize A buf size
    (size = 0 → r = .ok ([], .ascii)) ∧
    (size < 0 → r = .error memoryError) ∧
    (ssizeMax - compactStructSize < size → r = .error memoryError) ∧
    (0 ≤ size → size ≤ ssizeMax - compactStructSize →
      ∃ s, DecOK (fun _ => True) (buf.take size.toNat) s ∧
        (r = .error memoryError ∨ r = .ok (s, canonicalKind s)) ∧
        (A = fsNoFail → r = if size > newLimit (maxCharOf s) then .error memoryError
          else .ok (s, canonicalKind s)) ∧
        ((∀ n, A (.obj n) = true) → r = if size = 0 ∨ (size = 1 ∧ buf.getD 0 0 < 128) then
          .ok (s, canonicalKind s) else .error memoryError))

/-- The sizes the decoder runs on, with the encoding of the result exposed. -/
theorem dec_main (A : FsAlloc) (buf : Bytes) (size : Int) (hv : Bytes.Valid buf)
    (hsz : size ≤ buf.length) (h0 : 0 ≤ size) (hmax : size ≤ ssizeMax - compactStructSize) :
    ∃ s, DecOK (fun _ => True) (buf.take size.toNat) s ∧
      s.flatMap (encG escByte) = buf.take size.toNat ∧ firstBad s = none ∧
      (decodeFSDefaultAndSize A buf size = .error memoryError ∨
        decodeFSDefaultAndSize A buf size = .ok (s, canonicalKind s)) ∧
      (A = fsNoFail → decodeFSDefaultAndSize A buf size =
        if size > newLimit (maxCharOf s) then .error memoryError else .ok (s, canonicalKind s)) ∧
      ((∀ n, A (.obj n) = true) → decodeFSDefaultAndSize A buf size =
        if size = 0 ∨ (size = 1 ∧ buf.getD 0 0 < 128) then .ok (s, canonicalKind s)
        else .error memoryError) := by
  have hbl : (buf.take size.toNat).length = size.toNat := by simp; omega
  have hvb : Bytes.Valid (buf.take size.toNat) := fun x hx => hv x (List.mem_of_mem_take hx)
  obtain ⟨s, hdec, hok, henc, hbad, hloop, hmaxu⟩ :=
    fs_dec_any (buf.take size.toNat) hvb (by rw [hbl]; omega)
  refine ⟨s, hok, henc, hbad, ?_⟩
  -- size 0
  by_cases hz : size = 0
  · subst hz
    have hs : s = [] := by
      have := hdec
      simp [decodeFSCore, decodeUtf8H] at this
      exact this.1
    subst hs
    have hr : decodeFSDefaultAndSize A buf 0 = .ok ([], canonicalKind []) := by
      simp [decodeFSDefaultAndSize, decodeUtf8A, canonicalKind_nil]
    rw [hr]
    refine ⟨Or.inr rfl, fun _ => ?_, fun _ => ?_⟩
    · rw [if_neg (by rw [newLimit_eq]; decide)]
    · simp
  have hpos : 0 < size := by omega
  have hcore := dec_eq buf size hpos hsz hmax s (hloop _ (by omega))
  -- one ASCII byte
  by_cases h1 : size = 1 ∧ buf.getD 0 0 < 128
  · have hr : decodeFSDefaultAndSize A buf size = decodeFSCore .surrogateescape buf size := by
      simp only [decodeFSDefaultAndSize, decodeUtf8A, decodeFSCore, decodeUtf8H, if_neg hz, if_pos h1]
    rw [hr, hcore]
    have hs : s = [buf.getD 0 0] := by
      have := hcore
      simp only [decodeFSCore, decodeUtf8H, if_neg hz, if_pos h1, Except.ok.injEq, Prod.mk.injEq] at this
      exact this.1.symm
    refine ⟨Or.inr rfl, fun _ => ?_, fun _ => ?_⟩
    · have hm1 : maxCharOf s < 128 := by
        rw [hs]; simp only [maxCharOf, List.foldl_cons, List.foldl_nil, Nat.zero_max]; exact h1.2
      rw [if_neg (by rw [newLimit_eq, if_pos hm1]; unfold compactStructSize ssizeMax at hmax; omega)]
    · rw [if_pos (Or.inr h1)]
  -- the decoder proper
  have hst : sizeT size = size := by unfold sizeT; rw [if_neg (by omega)]
  have hu := udec_of_loop (buf.take size.toNat) s (size.toNat + 1) (by omega) (hloop _ (by omega))
  have hlen : (s.length : Int) ≤ size := by
    have := len_le_enc s; rw [henc, hbl] at this; omega
  have hr : decodeFSDefaultAndSize A buf size =
      if (asciiPrefix (buf.take size.toNat)).length = (buf.take size.toNat).length then
        (match uNew A size 127 with
          | .error e => .error e
          | .ok () => .ok (buf.take size.toNat, .ascii))
      else
        (match uNew A size 127 with
          | .error e => .error e
          | .ok () =>
            match widen A size 127 s with
            | .error e => .error e
            | .ok cap => finishW A cap size (s, canonicalKind s)) := by
    unfold decodeFSDefaultAndSize decodeUtf8A
    rw [if_neg hz, if_neg h1, if_neg (by rw [hst]; omega)]
    dsimp only
    by_cases hasc : (asciiPrefix (buf.take size.toNat)).length = (buf.take size.toNat).length
    · rw [if_pos hasc, if_pos hasc]; rfl
    · rw [if_neg hasc, if_neg hasc, hu]; rfl
  have hmax' : size ≤ 9223372036854775751 := by unfold compactStructSize ssizeMax at hmax; omega
  have h127 : (127 : Nat) ≤ maxUnicode := by decide
  have hnot : ¬ (size = 0 ∨ (size = 1 ∧ buf.getD 0 0 < 128)) := by omega
  rw [hr]
  by_cases hasc : (asciiPrefix (buf.take size.toNat)).length = (buf.take size.toNat).length
  · -- all ASCII: `PyUnicode_New(size, 127)` and a copy
    simp only [if_pos hasc]
    have hne : (buf.take size.toNat).isEmpty = false := by
      cases hb : buf.take size.toNat with
      | nil => rw [hb] at hbl; simp at hbl; omega
      | cons _ _ => rfl
    have hn1 : ¬ ((buf.take size.toNat).length = 1 ∧ (buf.take size.toNat).getD 0 0 < 128) := by
      rintro ⟨ha, hb⟩
      apply h1
      refine ⟨by omega, ?_⟩
      cases buf with
      | nil => simp at hsz; omega
      | cons x rest =>
        have : size.toNat = 1 := by omega
        rw [this] at hb; simpa using hb
    simp only [unicodeDecodeUtf8, hne, Bool.false_eq_true, if_false, if_neg hn1, if_pos hasc,
      Except.ok.injEq, Prod.mk.injEq] at hu
    obtain ⟨⟨e1, e2⟩, _⟩ := hu
    rw [e1, e2]
    refine ⟨?_, fun hA => ?_, fun hA => ?_⟩
    · rcases uNew_cases A hpos h127 with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl rfl
    · subst hA
      have hm : maxCharOf s < 128 := by
        rw [← e1]
        apply maxCharOf_lt (by omega)
        intro c hc
        unfold asciiPrefix at hasc
        have hall := all_takeWhile _ _ hasc
        simpa using List.all_eq_true.1 hall c hc
      rw [uNew_noFail hpos h127, if_neg (by rw [newLimit_127]; omega),
        if_neg (by rw [newLimit_eq, if_pos hm]; omega)]
    · simp only [uNew_objFail hA hpos h127, hnot, if_false]
  · -- not all ASCII: `PyUnicode_New(size, 127)`, the writer, `_PyUnicodeWriter_Finish`
    simp only [if_neg hasc]
    refine ⟨?_, fun hA => ?_, fun hA => ?_⟩
    · rcases uNew_cases A hpos h127 with h | h <;> rw [h]
      · dsimp only
        rcases widen_cases A hpos s 127 hmaxu with h2 | ⟨cap, h2⟩ <;> rw [h2]
        · exact Or.inl rfl
        · dsimp only
          rcases finishW_cases A cap size s with h3 | h3 <;> rw [h3]
          · exact Or.inr rfl
          · exact Or.inl rfl
      · exact Or.inl rfl
    · subst hA
      obtain ⟨c, hc, hc128⟩ := nonascii_char henc hasc
      have hmem := maxCharOf_mem hc (by omega)
      have hcm := foldl_max_mem s 0 c hc
      rw [uNew_noFail hpos h127, if_neg (by rw [newLimit_127]; omega)]
      dsimp only
      by_cases hm : size > newLimit (maxCharOf s)
      · rw [if_pos hm, widen_err_noFail hpos s 127 hmaxu
          ⟨maxCharOf s, hmem, by unfold maxCharOf at *; omega, by omega⟩]
      · rw [if_neg hm]
        obtain ⟨cap, h2, hcap⟩ := widen_ok_noFail hpos s 127 hmaxu
          (fun x hx => by
            have := newLimit_anti (foldl_max_mem s 0 x hx)
            unfold maxCharOf at hm; omega)
          (by rw [newLimit_127]; omega)
        rw [h2]
        exact finishW_noFail hlen hcap
    · simp only [uNew_objFail hA hpos h127, hnot, if_false]

theorem fsDecodeExact_proven : FsDecodeExact := by
  intro A buf size hv hmin hsz
  dsimp only
  refine ⟨fun h => by simp [decodeFSDefaultAndSize, decodeUtf8A, h], fun h => ?_, fun h => ?_,
    fun h0 hmax => ?_⟩
  · have hst : sizeT size = size + 2 ^ 64 := by unfold sizeT; rw [if_pos h]
    unfold decodeFSDefaultAndSize decodeUtf8A
    rw [if_neg (by omega), if_neg (by omega),
      if_pos (show ssizeMax - compactStructSize < sizeT size by
        rw [hst]; unfold compactStructSize ssizeMax; omega)]
  · have hst : sizeT size = size := by
      unfold sizeT; rw [if_neg (by unfold compactStructSize ssizeMax at h; omega)]
    unfold decodeFSDefaultAndSize decodeUtf8A
    rw [if_neg (by unfold compactStructSize ssizeMax at h; omega),
      if_neg (by unfold compactStructSize ssizeMax at h; omega),
      if_pos (show ssizeMax - compactStructSize < sizeT size by rw [hst]; exact h)]
  · obtain ⟨s, hok, _, _, hgen, hnf, haf⟩ := dec_main A buf size hv hsz h0 hmax
    exact ⟨s, hok, hgen, hnf, haf⟩

/-- **`PyUnicode_DecodeFSDefault`, UTF-8 filesystem codec with `surrogateescape`, with its
allocations.** For every allocator and every buffer holding a NUL-terminated C string (the
documented precondition): only the bytes `b` before the first NUL are read (`strlen`);
`MemoryError` if there are more than `PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject)`; otherwise,
with `s` the decoding `DecOK` describes of `b` (a string with no U+0000), the result is `MemoryError`
or `s` with its canonical kind; with an allocator that never refuses, `MemoryError` exactly when the
length of `b` is above `PyUnicode_New`'s limit for the kind of `s`; with one that refuses
everything, `s` only for no byte or one ASCII byte. -/
def FsDecodeZExact : Prop :=
  ∀ (A : FsAlloc) (buf : Bytes), Bytes.Valid buf → 0 ∈ buf →
    let b := buf.takeWhile (· ≠ 0)
    let r := decodeFSDefault A buf
    ((b.length : Int) > ssizeMax - compactStructSize → r = .error memoryError) ∧
    ((b.length : Int) ≤ ssizeMax - compactStructSize →
      ∃ s, 0 ∉ s ∧ DecOK (fun _ => True) b s ∧
        (r = .error memoryError ∨ r = .ok (s, canonicalKind s)) ∧
        (A = fsNoFail → r = if (b.length : Int) > newLimit (maxCharOf s) then .error memoryError
          else .ok (s, canonicalKind s)) ∧
        ((∀ n, A (.obj n) = true) → r = if b.length = 0 ∨ (b.length = 1 ∧ b.getD 0 0 < 128) then
          .ok (s, canonicalKind s) else .error memoryError))

theorem fsDecodeZExact_proven : FsDecodeZExact := by
  intro A buf hv _
  dsimp only
  have hle : (buf.takeWhile (· ≠ 0)).length ≤ buf.length := takeWhile_len_le _ _
  have hpre : buf.take (buf.takeWhile (· ≠ 0)).length = buf.takeWhile (· ≠ 0) := by
    rw [take_takeWhile]
  have key := fsDecodeExact_proven A buf (buf.takeWhile (· ≠ 0)).length hv (by omega) (by omega)
  dsimp only at key
  refine ⟨fun h => key.2.2.1 h, fun h => ?_⟩
  obtain ⟨s, hok, henc, _, hgen, hnf, haf⟩ :=
    dec_main A buf (buf.takeWhile (· ≠ 0)).length hv (by omega) (by omega) h
  simp only [Int.toNat_natCast, hpre] at hok henc
  have hz : 0 ∉ s := by
    intro h0
    have := zero_mem_enc h0
    rw [henc] at this
    have := mem_takeWhile_p this
    simp at this
  have hfirst : (buf.takeWhile (· ≠ 0)).getD 0 0 = buf.getD 0 0 ∨
      (buf.takeWhile (· ≠ 0)).length = 0 := by
    cases buf with
    | nil => right; rfl
    | cons x rest =>
      by_cases hx : x = 0
      · right; simp [hx]
      · left; simp [hx]
  refine ⟨s, hz, hok, ?_, ?_, ?_⟩
  · simpa [decodeFSDefault] using hgen
  · intro hA; simpa [decodeFSDefault] using hnf hA
  · intro hA
    have := haf hA
    simp only [decodeFSDefault]
    rw [this]
    rcases hfirst with hf | hf
    · rw [hf]
      by_cases hc : (buf.takeWhile (· ≠ 0)).length = 0 ∨
          ((buf.takeWhile (· ≠ 0)).length = 1 ∧ buf.getD 0 0 < 128)
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]
    · rw [if_pos (by omega), if_pos (Or.inl hf)]

/-! ## `PyUnicode_EncodeFSDefault` -/

theorem bfs_cases (A : FsAlloc) (b : Bytes) :
    bytesFromStr A b = .error memoryError ∨
      bytesFromStr A b = if (b.length : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
        else .ok b := by
  unfold bytesFromStr bytesFromSize
  by_cases h1 : b.length = 1
  · right; rw [if_pos h1, if_neg (by rw [h1]; unfold ssizeMax bytesObjSize; omega)]
  · by_cases h0 : b.length = 0
    · right
      have hb : b = [] := List.length_eq_zero_iff.1 h0
      subst hb; simp [ssizeMax, bytesObjSize]
    · by_cases ho : (b.length : Int) > ssizeMax - bytesObjSize
      · right; simp only [h1, h0, ho, if_true, if_false, Bool.false_eq_true]
      · by_cases hA : A (.obj (bytesObjSize + b.length).toNat) = true
        · left; simp only [h1, h0, ho, hA, if_true, if_false, Bool.false_eq_true]
        · right; simp only [h1, h0, ho, hA, if_true, if_false, Bool.false_eq_true]

theorem bfs_noFail (b : Bytes) :
    bytesFromStr fsNoFail b = if (b.length : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
      else .ok b := by
  unfold bytesFromStr bytesFromSize
  by_cases h1 : b.length = 1
  · rw [if_pos h1, if_neg (by rw [h1]; unfold ssizeMax bytesObjSize; omega)]
  · by_cases h0 : b.length = 0
    · have hb : b = [] := List.length_eq_zero_iff.1 h0
      subst hb; simp [ssizeMax, bytesObjSize]
    · by_cases ho : (b.length : Int) > ssizeMax - bytesObjSize
      · simp only [h1, h0, ho, if_true, if_false, Bool.false_eq_true]
      · simp only [h1, h0, ho, fsNoFail, Bool.false_eq_true, if_true, if_false, Bool.false_eq_true]

theorem bfs_objFail {A : FsAlloc} (hA : ∀ n, A (.obj n) = true) {b out : Bytes}
    (h : bytesFromStr A b = .ok out) : out.length ≤ 1 := by
  revert h
  unfold bytesFromStr bytesFromSize
  by_cases h1 : b.length = 1
  · rw [if_pos h1]; intro h; cases h; omega
  · by_cases h0 : b.length = 0
    · rw [if_neg h1, if_pos h0]; intro h; cases h; simp
    · by_cases ho : (b.length : Int) > ssizeMax - bytesObjSize
      · simp [h1, h0, ho]
      · simp [h1, h0, ho, hA]

theorem bwc_cases (A : FsAlloc) (n : Nat) :
    bwCreate A n = .error memoryError ∨
      ((n : Int) > ssizeMax - bytesObjSize ∧ bwCreate A n = .error bytesTooLarge) ∨
      ((n : Int) ≤ ssizeMax - bytesObjSize ∧ ∃ h, bwCreate A n = .ok h ∧ (h = false → n ≤ 256)) := by
  unfold bwCreate bytesFromSize
  by_cases hm : A (.mem bytesWriterSize) = true
  · left; simp only [hm, if_true]
  · by_cases hn : 1 ≤ n ∧ 256 < n
    · have hn0 : ¬ n = 0 := by omega
      by_cases ho : (n : Int) > ssizeMax - bytesObjSize
      · right; left; exact ⟨ho, by simp only [hm, hn, hn0, ho, if_true, if_false, and_self, Bool.false_eq_true]⟩
      · by_cases hA : A (.obj (bytesObjSize + n).toNat) = true
        · left; simp only [hm, hn, hn0, ho, hA, if_true, if_false, and_self, Bool.false_eq_true]
        · right; right
          exact ⟨by omega, true, by simp only [hm, hn, hn0, ho, hA, if_true, if_false, and_self, Bool.false_eq_true],
            by simp⟩
    · right; right
      refine ⟨by unfold ssizeMax bytesObjSize; omega, false, ?_, fun _ => by omega⟩
      simp only [hm, hn, if_false, Bool.false_eq_true]

theorem bwc_noFail (n : Nat) :
    bwCreate fsNoFail n = if (n : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
      else .ok (decide (1 ≤ n ∧ 256 < n)) := by
  unfold bwCreate bytesFromSize
  by_cases hn : 1 ≤ n ∧ 256 < n
  · have hn0 : ¬ n = 0 := by omega
    by_cases ho : (n : Int) > ssizeMax - bytesObjSize
    · simp only [fsNoFail, hn, hn0, ho, Bool.false_eq_true, if_true, if_false, and_self, Bool.false_eq_true]
    · simp only [fsNoFail, hn, hn0, ho, Bool.false_eq_true, if_true, if_false, and_self, decide_true]
  · have ho : ¬ ((n : Int) > ssizeMax - bytesObjSize) := by unfold ssizeMax bytesObjSize; omega
    simp only [fsNoFail, hn, ho, Bool.false_eq_true, if_false, decide_false]

theorem bwc_objFail {A : FsAlloc} (hA : ∀ n, A (.obj n) = true) {n : Nat} {h : Bool}
    (hb : bwCreate A n = .ok h) : h = false := by
  revert hb
  unfold bwCreate bytesFromSize
  by_cases hm : A (.mem bytesWriterSize) = true
  · simp [hm]
  · by_cases hn : 1 ≤ n ∧ 256 < n
    · have hn0 : ¬ n = 0 := by omega
      by_cases ho : (n : Int) > ssizeMax - bytesObjSize
      · simp [hm, hn, hn0, ho]
      · simp [hm, hn, hn0, ho, hA]
    · simp only [hm, hn, Bool.false_eq_true, if_false]
      intro e; cases e; rfl

theorem bwf_objFail {A : FsAlloc} (hA : ∀ n, A (.obj n) = true) {n : Nat} {out' out : Bytes}
    (h : bwFinish A false n out' = .ok out) : out.length ≤ 1 := by
  revert h
  unfold bwFinish
  by_cases h0 : out'.length = 0
  · rw [if_pos h0]; intro e; cases e; simp
  · rw [if_neg h0]
    simp only [Bool.false_eq_true, if_false]
    exact bfs_objFail hA

theorem bwf_cases (A : FsAlloc) (h : Bool) (n : Nat) (out : Bytes) (hl : out.length ≤ n)
    (hh : h = false → n ≤ 256) (hn : (n : Int) ≤ ssizeMax - bytesObjSize) :
    bwFinish A h n out = .error memoryError ∨ bwFinish A h n out = .ok out := by
  unfold bwFinish
  by_cases h0 : out.length = 0
  · right; rw [if_pos h0, List.length_eq_zero_iff.1 h0]
  · rw [if_neg h0]
    cases h with
    | true =>
      simp only [if_true]
      by_cases he : out.length = n
      · right; rw [if_pos he]
      · rw [if_neg he, if_neg (by omega)]
        by_cases hA : A (.realloc (bytesObjSize + out.length).toNat) = true
        · left; rw [if_pos hA]
        · right; rw [if_neg hA]
    | false =>
      have := hh rfl
      simp only [Bool.false_eq_true, if_false]
      rcases bfs_cases A out with e | e
      · left; exact e
      · right; rw [e, if_neg (by unfold ssizeMax bytesObjSize; omega)]

theorem bwf_noFail (h : Bool) (n : Nat) (out : Bytes) (hl : out.length ≤ n)
    (hh : h = false → n ≤ 256) (hn : (n : Int) ≤ ssizeMax - bytesObjSize) :
    bwFinish fsNoFail h n out = .ok out := by
  unfold bwFinish
  by_cases h0 : out.length = 0
  · rw [if_pos h0, List.length_eq_zero_iff.1 h0]
  · rw [if_neg h0]
    cases h with
    | true =>
      simp only [if_true]
      by_cases he : out.length = n
      · rw [if_pos he]
      · rw [if_neg he, if_neg (by omega)]; simp [fsNoFail]
    | false =>
      have := hh rfl
      simp only [Bool.false_eq_true, if_false]
      rw [bfs_noFail, if_neg (by unfold ssizeMax bytesObjSize; omega)]

/-- The bytes of each character fit `max_char_size`: an escaped surrogate is one byte. -/
theorem enc_char_fits (s : Str) (c : Nat) (hc : c ∈ s) : (encG escByte c).length ≤ u8Mcs s := by
  unfold encG u8Mcs
  split
  · simp only [escByte, List.length_singleton]
    cases canonicalKind s <;> simp [mcsOf]
  · rw [specUtf8_eq]; exact (char_fits s c hc).1

theorem flatMap_len_le {f : Nat → Bytes} {k : Nat} :
    ∀ (l : List Nat), (∀ c ∈ l, (f c).length ≤ k) → (l.flatMap f).length ≤ k * l.length
  | [], _ => by simp
  | c :: t, h => by
    have h1 := h c List.mem_cons_self
    have h2 := flatMap_len_le t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega

theorem seEncode_len {s : Str} {out : Bytes} (h : seEncode s = .ok out) :
    out.length ≤ u8Mcs s * s.length := by
  unfold seEncode at h
  split at h
  · cases h
  · cases h; exact flatMap_len_le s (enc_char_fits s)

/-- What `PyUnicode_EncodeFSDefault` gives when no allocation is refused: `MemoryError` for a
non-ASCII string whose length is above `PY_SSIZE_T_MAX / max_char_size` (codecs.h:282-287);
`OverflowError('byte string is too large')` when the bytes object asked for is longer than
`PY_SSIZE_T_MAX - PyBytesObject_SIZE` (bytesobject.c:101-105): the copy of the UTF-8 cache (the
characters of an ASCII string, or the cache `unicode_fill_utf8` filled), else the
`size * max_char_size` bytes of the writer; otherwise `seEncode`: Table 3-6 of every character
that is not a surrogate and the byte `c - 0xDC00` of every surrogate U+DC80..U+DCFF, unless some
surrogate is outside that range, and then `UnicodeEncodeError('utf-8', s, p, e,
'surrogates not allowed')` with `p` the first such surrogate and `e` the end of its run. -/
def encSpec (s : Str) (filled : Bool) : Py Bytes :=
  if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError
  else match utf8CacheOf s filled with
    | some b => if (b.length : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge else seEncode s
    | none =>
      if ((u8Mcs s * s.length : Nat) : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
      else seEncode s

theorem cache_se {s : Str} {filled : Bool} {b : Bytes} (hc : utf8CacheOf s filled = some b) :
    ¬ (canonicalKind s ≠ .ascii ∧ u8TooBig s = true) ∧ seEncode s = .ok b := by
  have hold := fsEncodeCore_proven.2 s filled
  have hcore : encodeFSCore .surrogateescape (.str s filled) = .ok b := by
    simp [encodeFSCore, unicodeEncodeUtf8, hc]
  rw [hcore] at hold
  split at hold
  · cases hold
  · rename_i h; exact ⟨h, hold.symm⟩

/-- The handler call `seCallFrom` finds, in closed form: at the first character `surrogateescape`
refuses, up to the end of its run of surrogates. -/
theorem seCall_eq (input : Str) : ∀ (fuel i : Nat), (input.drop i).length < fuel →
    seCallFrom input fuel i = (firstBad (input.drop i)).map
      (fun k => (i + k, i + k + 1 + surRunLen (input.drop (i + k + 1)))) := by
  intro fuel
  induction fuel with
  | zero => intro _ h; omega
  | succ fuel ih =>
    intro i hf
    cases hd : input.drop i with
    | nil => simp [seCallFrom, hd, firstBad]
    | cons ch rest =>
      rw [hd] at hf
      simp only [List.length_cons] at hf
      by_cases hs : isSurrogate ch = true
      · have hrun := run_eq hd
        rw [hd] at hrun
        have hrs := run_sur (rest := rest) hs
        have hsplit : ch :: rest = (ch :: rest.takeWhile isSurrogate) ++ rest.drop (surRunLen rest) := by
          unfold surRunLen
          conv => lhs; rw [← List.take_append_drop (rest.takeWhile isSurrogate).length rest]
          rw [take_takeWhile]; rfl
        have hdrop : input.drop (i + 1 + surRunLen rest) = rest.drop (surRunLen rest) := by
          rw [show i + 1 + surRunLen rest = (i + 1) + surRunLen rest by omega, ← List.drop_drop,
            drop_succ_of hd]
        simp only [seCallFrom, hd, hs, Bool.not_true, Bool.false_eq_true, if_false]
        rw [hrun]
        generalize hR : ch :: rest.takeWhile isSurrogate = run at hrs hsplit
        have hlen : run.length = surRunLen rest + 1 := by rw [← hR]; simp [surRunLen]
        have hkl : (run.takeWhile escapable).length ≤ run.length := takeWhile_len_le _ _
        have hfb := firstBad_run run hrs
        rw [hsplit]
        by_cases hk : (run.takeWhile escapable).length < run.length
        · rw [if_neg (by omega)]
          rw [if_pos hk] at hfb
          rw [firstBad_append_some _ hfb]
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
          generalize hk' : (run.takeWhile escapable).length = k at hk hkl
          have hd2 : input.drop (i + k + 1) = rest.drop k := by
            rw [show i + k + 1 = (i + 1) + k by omega, ← List.drop_drop, drop_succ_of hd]
          rw [hd2]
          unfold surRunLen
          rw [takeWhile_drop isSurrogate rest k (by unfold surRunLen at hlen; omega), List.length_drop]
          unfold surRunLen at hlen
          omega
        · rw [if_pos (by omega)]
          have hfb0 : firstBad run = none := by rw [hfb, if_neg hk]
          have hfl : (input.drop (i + 1 + surRunLen rest)).length < fuel := by
            rw [hdrop, List.length_drop]; omega
          rw [ih (i + 1 + surRunLen rest) hfl, hdrop, firstBad_append_none _ hfb0, Option.map_map]
          cases firstBad (rest.drop (surRunLen rest)) with
          | none => rfl
          | some k =>
            simp only [Option.map_some, Function.comp, Option.some.injEq, Prod.mk.injEq]
            rw [hlen]
            have e1 : i + (k + (surRunLen rest + 1)) = i + 1 + surRunLen rest + k := by omega
            rw [e1]
            exact ⟨rfl, rfl⟩
      · have hs' : isSurrogate ch = false := by simpa using hs
        have hb : seBad ch = false := by simp [seBad, hs']
        simp only [seCallFrom, hd, hs', Bool.not_false, if_true]
        rw [ih (i + 1) (by rw [drop_succ_of hd]; omega), drop_succ_of hd]
        simp only [firstBad, hb, Bool.false_eq_true, if_false, Option.map_map]
        cases firstBad rest with
        | none => rfl
        | some k =>
          simp only [Option.map_some, Function.comp, Option.some.injEq, Prod.mk.injEq]
          have e1 : i + (k + 1) = i + 1 + k := by omega
          rw [e1]
          exact ⟨rfl, rfl⟩

theorem firstBad_lt : ∀ {s : Str} {p : Nat}, firstBad s = some p → p < s.length
  | [], _, h => by simp [firstBad] at h
  | c :: t, p, h => by
    simp only [firstBad] at h
    split at h
    · cases h; simp
    · cases ht : firstBad t with
      | none => rw [ht] at h; cases h
      | some j =>
        rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
        have := firstBad_lt ht
        simp only [List.length_cons]; omega

/-- The end of the run of surrogates from the refused character `p` is within the string. -/
theorem runEnd_le {s : Str} {p : Nat} (h : firstBad s = some p) :
    p + 1 + surRunLen (s.drop (p + 1)) ≤ s.length := by
  have hl := firstBad_lt h
  have := takeWhile_len_le isSurrogate (s.drop (p + 1))
  unfold surRunLen
  rw [List.length_drop] at this
  omega

theorem enc_none (A : FsAlloc) {s : Str} {filled : Bool} (hc : utf8CacheOf s filled = none)
    (htb : ¬ (s.length : Int) > ssizeMax / (u8Mcs s : Int)) :
    encodeFSDefault A (.str s filled) =
      match bwCreate A (u8Mcs s * s.length) with
      | .error e => .error e
      | .ok h =>
        match seEncode s with
        | .error e =>
          match firstBad s with
          | some p => seHandlerCall A p (p + 1 + surRunLen (s.drop (p + 1))) e
          | none => .error e
        | .ok out => bwFinish A h (u8Mcs s * s.length) out := by
  have hold := fsEncodeCore_proven.2 s filled
  have hntb : ¬ (canonicalKind s ≠ .ascii ∧ u8TooBig s = true) := by
    simp only [u8TooBig, decide_eq_true_eq]; exact fun h => htb h.2
  rw [if_neg hntb] at hold
  unfold u8Mcs at htb ⊢
  have hcore : encodeFSCore .surrogateescape (.str s filled) =
      u8Finish (u8EncLoop (.std .surrogateescape) (fun _ => none) s (mcsOf (canonicalKind s))
          (s.length + 1) [] 0 { out := [], size := ((mcsOf (canonicalKind s) * s.length : Nat) : Int) }).1
        (u8EncLoop (.std .surrogateescape) (fun _ => none) s (mcsOf (canonicalKind s))
          (s.length + 1) [] 0 { out := [], size := ((mcsOf (canonicalKind s) * s.length : Nat) : Int) }).2 := by
    simp only [encodeFSCore, unicodeEncodeUtf8, hc, utf8Encoder, if_neg htb]
  rw [hcore] at hold
  have hcall := seCall_eq s (s.length + 1) 0 (by simp)
  simp only [List.drop_zero, Nat.zero_add] at hcall
  unfold encodeFSDefault
  simp only [hc, if_neg htb]
  rw [hold, hcall]
  cases bwCreate A (mcsOf (canonicalKind s) * s.length) with
  | error e => rfl
  | ok h =>
    cases seEncode s with
    | ok out => rfl
    | error e => cases firstBad s <;> rfl

/-- **What `PyUnicode_EncodeFSDefault` gives with the allocator `A`, every refusal placed.** After the
size check of codecs.h:282-287 (`MemoryError`):
* with a UTF-8 cache `b`, its copy (`PyBytes_FromStringAndSize`): no allocation for at most one
  byte, `OverflowError('byte string is too large')` above `PY_SSIZE_T_MAX - PyBytesObject_SIZE`, else
  `MemoryError` if `A` refuses `PyObject_Malloc(33 + len(b))`;
* otherwise, with `n = len(s) * max_char_size`: `MemoryError` if `A` refuses the writer's
  `PyMem_Malloc(sizeof(PyBytesWriter))`; for `n > 256` the writer's bytes object (the
  `OverflowError` check, then `PyObject_Malloc(33 + n)`); then, if `s` holds a surrogate outside
  U+DC80..U+DCFF, at the first one `p`, with `q` the end of its run of surrogates: `MemoryError` if
  `A` refuses the handler lookup, else the exception object, else the handler's
  `PyObject_Malloc(33 + (q - p))`, and otherwise `UnicodeEncodeError('utf-8', s, p, q, 'surrogates
  not allowed')`; with no such surrogate, the encoding `out` (Table 3-6, U+DC80..U+DCFF as their low
  byte), which for `n > 256` is the writer's object, cut by `PyObject_Realloc(33 + len(out))` unless it
  is `n` bytes long, and for `n <= 256` a copy of the inline buffer, `PyObject_Malloc(33 + len(out))`
  for more than one byte. -/
def encAllocSpec (A : FsAlloc) (s : Str) (filled : Bool) : Py Bytes :=
  if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError
  else match utf8CacheOf s filled with
  | some b =>
    if b.length ≤ 1 then .ok b
    else if (b.length : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
    else if A (.obj (bytesObjSize + b.length).toNat) then .error memoryError
    else .ok b
  | none =>
    let n := u8Mcs s * s.length
    if A (.mem bytesWriterSize) then .error memoryError
    else if 256 < n ∧ (n : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
    else if 256 < n ∧ A (.obj (bytesObjSize + n).toNat) then .error memoryError
    else match firstBad s with
    | some p =>
      let q := p + 1 + surRunLen (s.drop (p + 1))
      if A .lookup then .error memoryError
      else if A .excObj then .error memoryError
      else if A (.obj (bytesObjSize + ((q - p : Nat) : Int)).toNat) then .error memoryError
      else .error (encodeError "utf-8" s p q "surrogates not allowed")
    | none =>
      let out := s.flatMap (encG escByte)
      if 256 < n then
        if out.length = n then .ok out
        else if A (.realloc (bytesObjSize + out.length).toNat) then .error memoryError
        else .ok out
      else if out.length ≤ 1 then .ok out
      else if A (.obj (bytesObjSize + out.length).toNat) then .error memoryError
      else .ok out

/-- What `PyUnicode_EncodeFSDefault` gives when every object allocation is refused and the writer
comes from the free list (`fsObjFail`, `_testcapi.call_with_nomemory(0, 0, ...)`): only a result
of at most one byte with no object to allocate survives; a refused surrogate is `MemoryError` (the
handler lookup is refused). -/
def encObjFailSpec (s : Str) (filled : Bool) : Py Bytes :=
  if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError
  else match utf8CacheOf s filled with
  | some b =>
    if b.length ≤ 1 then .ok b
    else if (b.length : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
    else .error memoryError
  | none =>
    let n := u8Mcs s * s.length
    if (n : Int) > ssizeMax - bytesObjSize then .error bytesTooLarge
    else if 256 < n then .error memoryError
    else match seEncode s with
      | .error _ => .error memoryError
      | .ok out => if out.length ≤ 1 then .ok out else .error memoryError

/-- **`PyUnicode_EncodeFSDefault`, UTF-8 filesystem codec with `surrogateescape`, with its
allocations.** An object that is not a `str` is `TypeError('bad argument type for built-in
operation')` with every allocator; for every allocator `A`, every `str` and every UTF-8 cache state
the result is `encAllocSpec A`, which places every refusal, those of the error path (handler lookup,
exception object, the handler's bytes) included; with an allocator that never refuses it is
`encSpec` (the size limits, then the closed form `seEncode`); with one that refuses every object
allocation it is `encObjFailSpec`. No hypothesis. -/
def FsEncodeExact : Prop :=
  (∀ A, encodeFSDefault A .nonStr = .error badArgument) ∧
  (∀ (A : FsAlloc) (s : Str) (filled : Bool),
    encodeFSDefault A (.str s filled) = encAllocSpec A s filled) ∧
  (∀ (s : Str) (filled : Bool), encodeFSDefault fsNoFail (.str s filled) = encSpec s filled) ∧
  (∀ (s : Str) (filled : Bool), encodeFSDefault fsObjFail (.str s filled) = encObjFailSpec s filled)

theorem canonicalKind_ne_nil {s : Str} (h : canonicalKind s ≠ .ascii) : s ≠ [] := by
  rintro rfl; exact h canonicalKind_nil

theorem mcs_pos (s : Str) : 1 ≤ u8Mcs s := by
  unfold u8Mcs; cases canonicalKind s <;> simp [mcsOf]

theorem enc_alloc (A : FsAlloc) (s : Str) (filled : Bool) :
    encodeFSDefault A (.str s filled) = encAllocSpec A s filled := by
  cases hc : utf8CacheOf s filled with
  | some b =>
    obtain ⟨hntb, _⟩ := cache_se hc
    simp only [encodeFSDefault, encAllocSpec, hc, if_neg hntb]
    unfold bytesFromStr bytesFromSize
    by_cases h1 : b.length = 1
    · rw [if_pos h1, if_pos (by omega)]
    · by_cases h0 : b.length = 0
      · rw [if_neg h1, if_pos h0, if_pos (by omega), List.length_eq_zero_iff.1 h0]
      · rw [if_neg h1, if_neg h0, if_neg h0, if_neg (show ¬ b.length ≤ 1 by omega)]
        by_cases ho : (b.length : Int) > ssizeMax - bytesObjSize
        · rw [if_pos ho, if_pos ho]
        · rw [if_neg ho, if_neg ho]
          by_cases ha : A (.obj (bytesObjSize + b.length).toNat) = true
          · rw [if_pos ha, if_pos ha]
          · rw [if_neg ha, if_neg ha]
  | none =>
    have hna : canonicalKind s ≠ .ascii := fun h => by simp [utf8CacheOf, h] at hc
    have hne := canonicalKind_ne_nil hna
    have hlen : 1 ≤ s.length := by cases s with | nil => exact absurd rfl hne | cons _ _ => simp
    by_cases htb : (s.length : Int) > ssizeMax / (u8Mcs s : Int)
    · have hr : encodeFSDefault A (.str s filled) = .error wideMemoryError := by
        unfold encodeFSDefault u8Mcs at *; simp only [hc, if_pos htb]
      rw [hr]; unfold encAllocSpec; rw [if_pos ⟨hna, by simp [u8TooBig, htb]⟩]
    · have hntb : ¬ (canonicalKind s ≠ .ascii ∧ u8TooBig s = true) := by
        simp only [u8TooBig, decide_eq_true_eq]; exact fun h => htb h.2
      rw [enc_none A hc htb]
      unfold encAllocSpec
      rw [if_neg hntb]
      simp only [hc]
      have hmp := mcs_pos s
      generalize hn : u8Mcs s * s.length = n
      have hsn : s.length ≤ n := by rw [← hn]; exact Nat.le_mul_of_pos_left _ hmp
      unfold bwCreate
      by_cases hm : A (.mem bytesWriterSize) = true
      · simp only [hm, if_true]
      · simp only [hm, Bool.false_eq_true, if_false]
        -- the bytes the loop writes fit the writer
        have hfit : ∀ out, seEncode s = .ok out → out.length ≤ n := fun out h => by
          rw [← hn]; exact seEncode_len h
        have hpos : ∀ out, seEncode s = .ok out → 1 ≤ out.length := fun out h => by
          unfold seEncode at h; split at h
          · cases h
          · cases h; have := len_le_enc s; omega
        -- the error path
        have herr : ∀ p, firstBad s = some p → (n ≤ 256 ∨ (n : Int) ≤ ssizeMax - bytesObjSize) →
            seHandlerCall A p (p + 1 + surRunLen (s.drop (p + 1)))
              (encodeError "utf-8" s p (p + 1 + surRunLen (s.drop (p + 1))) "surrogates not allowed") =
            (if A .lookup then .error memoryError
             else if A .excObj then .error memoryError
             else if A (.obj (bytesObjSize + ((p + 1 + surRunLen (s.drop (p + 1)) - p : Nat) : Int)).toNat) then
               .error memoryError
             else .error (encodeError "utf-8" s p (p + 1 + surRunLen (s.drop (p + 1)))
               "surrogates not allowed")) := by
          intro p hp hb
          have hq := runEnd_le hp
          have hq1 : p + 1 ≤ p + 1 + surRunLen (s.drop (p + 1)) := by omega
          generalize p + 1 + surRunLen (s.drop (p + 1)) = q at hq hq1 ⊢
          have hz : ¬ (q - p = 0) := by omega
          have ho : ¬ (((q - p : Nat) : Int) > ssizeMax - bytesObjSize) := by
            unfold ssizeMax bytesObjSize at *; omega
          unfold seHandlerCall bytesFromSize
          simp only [hz, ho, ↓reduceIte]
          by_cases h1 : A .lookup = true <;> by_cases h2 : A .excObj = true <;>
            by_cases h3 : A (.obj (bytesObjSize + ((q - p : Nat) : Int)).toNat) = true <;>
            simp [h1, h2, h3]
        by_cases hbig : 256 < n
        · have hn0 : ¬ n = 0 := by omega
          have hc1 : 1 ≤ n ∧ 256 < n := ⟨by omega, hbig⟩
          unfold bytesFromSize
          simp only [hc1, hbig, hn0, true_and, and_self, ↓reduceIte]
          by_cases ho : (n : Int) > ssizeMax - bytesObjSize
          · simp only [ho, ↓reduceIte]
          · simp only [ho, ↓reduceIte]
            by_cases ha : A (.obj (bytesObjSize + n).toNat) = true
            · simp only [ha, ↓reduceIte]
            · simp only [ha, Bool.false_eq_true, ↓reduceIte]
              unfold seEncode
              cases hp : firstBad s with
              | some p =>
                exact herr p hp (Or.inr (by omega))
              | none =>
                have hs : seEncode s = .ok (s.flatMap (encG escByte)) := by simp [seEncode, hp]
                have h1 := hfit _ hs
                have h2 := hpos _ hs
                have f0 : ¬ (s.flatMap (encG escByte)).length = 0 := by omega
                have f2 : ¬ (((s.flatMap (encG escByte)).length : Nat) : Int) > ssizeMax - bytesObjSize := by
                  omega
                unfold bwFinish
                simp only [f0, f2, ↓reduceIte]
        · have hc1 : ¬ (1 ≤ n ∧ 256 < n) := fun h => hbig h.2
          simp only [hc1, hbig, and_false, false_and, ↓reduceIte]
          unfold seEncode
          cases hp : firstBad s with
          | some p =>
            exact herr p hp (Or.inl (by omega))
          | none =>
            have hs : seEncode s = .ok (s.flatMap (encG escByte)) := by simp [seEncode, hp]
            have h1 := hfit _ hs
            have h2 := hpos _ hs
            have f0 : ¬ (s.flatMap (encG escByte)).length = 0 := by omega
            have f2 : ¬ (((s.flatMap (encG escByte)).length : Nat) : Int) > ssizeMax - bytesObjSize := by
              unfold ssizeMax bytesObjSize; omega
            unfold bwFinish bytesFromStr bytesFromSize
            simp only [f0, f2, Bool.false_eq_true, ↓reduceIte]
            by_cases e1 : (s.flatMap (encG escByte)).length = 1
            · simp only [e1, ↓reduceIte, Nat.le_refl]
            · have f1 : ¬ (s.flatMap (encG escByte)).length ≤ 1 := by omega
              simp only [e1, f1, ↓reduceIte]
              by_cases ha : A (.obj (bytesObjSize + ((s.flatMap (encG escByte)).length : Int)).toNat) = true
              · simp only [ha, ↓reduceIte]
              · simp only [ha, Bool.false_eq_true, ↓reduceIte]

theorem fsEncodeExact_proven : FsEncodeExact := by
  refine ⟨fun _ => rfl, enc_alloc, fun s filled => ?_, fun s filled => ?_⟩
  · rw [enc_alloc]
    unfold encAllocSpec encSpec
    by_cases htb : canonicalKind s ≠ .ascii ∧ u8TooBig s = true
    · rw [if_pos htb, if_pos htb]
    · rw [if_neg htb, if_neg htb]
      cases hc : utf8CacheOf s filled with
      | some b =>
        obtain ⟨_, hse⟩ := cache_se hc
        simp only [hse, fsNoFail, Bool.false_eq_true, if_false]
        by_cases h1 : b.length ≤ 1
        · rw [if_pos h1, if_neg (by unfold ssizeMax bytesObjSize; omega)]
        · rw [if_neg h1]
      | none =>
        simp only [fsNoFail, Bool.false_eq_true, if_false, and_false]
        by_cases ho : ((u8Mcs s * s.length : Nat) : Int) > ssizeMax - bytesObjSize
        · rw [if_pos ⟨by unfold ssizeMax bytesObjSize at ho; omega, ho⟩, if_pos ho]
        · rw [if_neg (fun h => ho h.2), if_neg ho]
          unfold seEncode
          cases firstBad s with
          | some p => rfl
          | none =>
            dsimp only
            split
            · split <;> rfl
            · split <;> rfl
  · rw [enc_alloc]
    unfold encAllocSpec encObjFailSpec
    by_cases htb : canonicalKind s ≠ .ascii ∧ u8TooBig s = true
    · rw [if_pos htb, if_pos htb]
    · rw [if_neg htb, if_neg htb]
      cases hc : utf8CacheOf s filled with
      | some b => simp only [fsObjFail, if_true]
      | none =>
        simp only [fsObjFail, Bool.false_eq_true, if_false, and_true, if_true]
        by_cases ho : ((u8Mcs s * s.length : Nat) : Int) > ssizeMax - bytesObjSize
        · rw [if_pos ⟨by unfold ssizeMax bytesObjSize at ho; omega, ho⟩, if_pos ho]
        · rw [if_neg (fun h => ho h.2), if_neg ho]
          by_cases hbig : 256 < u8Mcs s * s.length
          · simp only [hbig, ↓reduceIte]
          · simp only [hbig, ↓reduceIte]
            unfold seEncode
            cases firstBad s with
            | some p => rfl
            | none => rfl

/-- An allocator that refuses exactly the request `q`. -/
def fsOnly (q : FsReq) : FsAlloc := fun r => decide (r = q)

/-- Witnesses that `FsEncodeExact` rejects wrong encoders, each with an allocator refusing one
request: the handler lookup and the exception object of a refused surrogate are `MemoryError`
(an encoder without the error-path refusal gives `UnicodeEncodeError`); so is the handler's own
`PyObject_Malloc(33 + 1)` for '\udc00' (an encoder that skips the handler's bytes gives
`UnicodeEncodeError`), and for '\udc80\ud800\udc80' the handler's request is `33 + 2`, from the
refused character to the end of the run (not `33 + 3`, from the start of the run); the writer's
`PyMem_Malloc` is asked for 'é' (an encoder that never asks gives `b'\xc3\xa9'`); and refusing
`PyObject_Malloc(34)` leaves 'ab' alone (an encoder refusing a fixed request for every result of
more than one byte gives `MemoryError`). -/
theorem enc_wrong_witnesses :
    encodeFSDefault (fsOnly .lookup) (.str [0xdc00] false) = .error memoryError ∧
    encodeFSDefault (fsOnly .excObj) (.str [0xdc00] false) = .error memoryError ∧
    encodeFSDefault (fsOnly (.obj 34)) (.str [0xdc00] false) = .error memoryError ∧
    encodeFSDefault (fsOnly (.obj 35)) (.str [0xdc80, 0xd800, 0xdc80] false) = .error memoryError ∧
    encodeFSDefault (fsOnly (.obj 36)) (.str [0xdc80, 0xd800, 0xdc80] false) =
      encodeFSDefault fsNoFail (.str [0xdc80, 0xd800, 0xdc80] false) ∧
    encodeFSDefault (fsOnly (.mem bytesWriterSize)) (.str [0xe9] false) = .error memoryError ∧
    encodeFSDefault fsNoFail (.str [0xe9] false) = .ok [0xc3, 0xa9] ∧
    encodeFSDefault (fsOnly (.obj 34)) (.str [97, 98] false) = .ok [97, 98] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PyLean.UnicodeObj.CapiFs
