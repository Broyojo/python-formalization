import PyLean.TextLibs.PlistBinFile

/-! Whole-body theorems for `_BinaryPlistWriter._write_object` (:774-869) on a file object, and
for the two `__init__`s of the binary parser (:483-485) and writer (:662-666). -/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64 PyLean.UnicodeObj

/-- The `fp.write` calls of `_write_object`'s branch (:777-869), with `r + 1` frames left in its
body (`r + 2` for the call): each call's frames (one fewer inside `_write_size`, :758-772) and its
exact bytes, or the exception raised before the first, for every kind of value. The containers'
elements are in the tables and their numbers fit `refSize` bytes (`write`'s invariant, as in
`WriteObjectSpec`). -/
def ObjChunksSpec : Prop :=
  ∀ (H : WHeap) (cfg : WCfg) (refSize : Nat) (st : WState) (c r : Nat),
      let one := fun (b : List Nat) => (.ok [(r + 1, b)] : Py (List (Nat × List Nat)))
      let two := fun (h b : List Nat) => (.ok [(r, h), (r + 1, b)] : Py (List (Nat × List Nat)))
      let W := objChunks (r + 1) H cfg refSize st c
      let v := H.getD c .none
      (v = .none → W = one [0x00]) ∧
      (v = .bool false → W = one [0x08]) ∧
      (v = .bool true → W = one [0x09]) ∧
      (∀ i, v = .int i → W =
        if -2 ^ 63 ≤ i ∧ i < 0 then one (0x13 :: beBytes (i + 2 ^ 64).toNat 8)
        else if 0 ≤ i ∧ i < 2 ^ 8 then one [0x10, i.toNat]
        else if 2 ^ 8 ≤ i ∧ i < 2 ^ 16 then one (0x11 :: beBytes i.toNat 2)
        else if 2 ^ 16 ≤ i ∧ i < 2 ^ 32 then one (0x12 :: beBytes i.toNat 4)
        else if 2 ^ 32 ≤ i ∧ i < 2 ^ 63 then one (0x13 :: beBytes i.toNat 8)
        else if 2 ^ 63 ≤ i ∧ i < 2 ^ 64 then one (0x14 :: beBytes i.toNat 16)
        else .error (.overflowError (toString i))) ∧
      (∀ bits, v = .float bits → W = one (0x23 :: beBytes bits 8)) ∧
      (∀ us, v = .date us none → cfg.awareDatetime = false → W = one (dateBytes us)) ∧
      (∀ us o, v = .date us (some o) → cfg.awareDatetime = false →
        W = .error (.typeError "can't subtract offset-naive and offset-aware datetimes")) ∧
      (∀ us o, v = .date us (some o) → cfg.awareDatetime = true →
        W = if o = 0 ∨ (dtMinUs ≤ us - o ∧ us - o ≤ dtMaxUs) then one (dateBytes (us - o))
          else .error (.overflowError "date value out of range")) ∧
      (∀ us, v = .date us none → cfg.awareDatetime = true →
        W = match cfg.localToUtc us with
          | .ok u => one (dateBytes u)
          | .error e => .error e) ∧
      (∀ b, (v = .bytes b ∨ v = .bytearray b) → W = two (writeSizeB 0x40 b.length) b) ∧
      (∀ s, v = .str s → (∀ ch ∈ s, ch < 128) → W = two (writeSizeB 0x50 s.length) s) ∧
      (∀ s, v = .str s → (∃ ch ∈ s, 128 ≤ ch) → (∀ ch ∈ s, isSurrogate ch = false) →
        W = two (writeSizeB 0x60 (s.length + (s.filter (fun ch => decide (0x10000 ≤ ch))).length))
          (s.flatMap (utf16Char false))) ∧
      (∀ s, v = .str s → (∃ ch ∈ s, isSurrogate ch = true) →
        ∃ e, W = .error e ∧ isInst e "UnicodeEncodeError" = true) ∧
      (∀ d, v = .uid d → W =
        if d < 0 then .error (.valueError "UIDs must be positive")
        else if d < 2 ^ 8 then one [0x80, d.toNat]
        else if d < 2 ^ 16 then one (0x81 :: beBytes d.toNat 2)
        else if d < 2 ^ 32 then one (0x83 :: beBytes d.toNat 4)
        else if d < 2 ^ 64 then one (0x87 :: beBytes d.toNat 8)
        else .error (.overflowError s!"UID({d})")) ∧
      (∀ xs, (v = .list xs ∨ v = .tuple xs) → (∀ x ∈ xs, (lookupW H st x).isSome) →
        (∀ x n, lookupW H st x = some n → n < 256 ^ refSize) →
        W = two (writeSizeB 0xA0 xs.length)
          ((xs.filterMap (lookupW H st)).flatMap fun n => beBytes n refSize)) ∧
      (∀ items, (v = .dict items ∨ v = .fdict items) →
        (∀ q ∈ items, (lookupW H st q.1).isSome ∧ (lookupW H st q.2).isSome) →
        (∀ x n, lookupW H st x = some n → n < 256 ^ refSize) →
        W = match dictItems H cfg items with
          | .error e => .error e
          | .ok its =>
            if cfg.skipkeys = false ∧ its.any (fun q => (keyStr H q.1).isNone) then
              .error (.typeError "keys must be strings")
            else
              let kept := its.filter fun q => (keyStr H q.1).isSome
              .ok [(r, writeSizeB 0xD0 kept.length),
                (r + 1, (kept.filterMap fun q => lookupW H st q.1).flatMap (fun n => beBytes n refSize)),
                (r + 1, (kept.filterMap fun q => lookupW H st q.2).flatMap (fun n => beBytes n refSize))]) ∧
      (∀ s ty, v = .other s ty → W = .error (.typeError s))


theorem objChunksSpec_proven : ObjChunksSpec := by
  intro H cfg refSize st c r
  simp only
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun i hc => ?_, fun bits hc => ?_,
    fun us hc ha => ?_, fun us o hc ha => ?_, fun us o hc ha => ?_, fun us hc ha => ?_,
    fun b hc => ?_, fun s hc hs => ?_, fun s hc hs hns => ?_, fun s hc hs => ?_, fun d hc => ?_,
    fun xs hc hx hfit => ?_, fun items hc hx hfit => ?_, fun s ty hc => ?_⟩
  · simp only [objChunks, hc]
  · simp only [objChunks, hc]
  · simp only [objChunks, hc]
  · simp only [objChunks, call, hc, bind, Except.bind, pure, Except.pure]
    rw [writeInt_eq]
    by_cases c1 : -2 ^ 63 ≤ i ∧ i < 0
    · simp only [c1, and_self, ↓reduceIte]
    simp only [c1, ↓reduceIte]
    by_cases c2 : 0 ≤ i ∧ i < 2 ^ 8
    · simp only [c2, and_self, ↓reduceIte]
    simp only [c2, ↓reduceIte]
    by_cases c3 : 2 ^ 8 ≤ i ∧ i < 2 ^ 16
    · simp only [c3, and_self, ↓reduceIte]
    simp only [c3, ↓reduceIte]
    by_cases c4 : 2 ^ 16 ≤ i ∧ i < 2 ^ 32
    · simp only [c4, and_self, ↓reduceIte]
    simp only [c4, ↓reduceIte]
    by_cases c5 : 2 ^ 32 ≤ i ∧ i < 2 ^ 63
    · simp only [c5, and_self, ↓reduceIte]
    simp only [c5, ↓reduceIte]
    by_cases c6 : 2 ^ 63 ≤ i ∧ i < 2 ^ 64
    · simp only [c6, and_self, ↓reduceIte]
    simp only [c6, ↓reduceIte]
  · simp only [objChunks, hc]
  · simp only [objChunks, call, hc, bind, Except.bind]; simp [pure, Except.pure, dateSeconds, ha, dateBytes, bind, Except.bind]
  · simp only [objChunks, call, hc, bind, Except.bind]; simp [pure, Except.pure, dateSeconds, ha, bind, Except.bind]
  · simp only [objChunks, call, hc, bind, Except.bind, pure, Except.pure, dateSeconds, ha,
      ite_true, dateBytes]
    by_cases h0 : o = 0
    · simp [h0]
    · by_cases hr : us - o < dtMinUs ∨ us - o > dtMaxUs
      · rw [if_neg h0, if_pos hr, if_neg (by omega)]
      · rw [if_neg h0, if_neg hr, if_pos (by omega)]
  · simp only [objChunks, call, hc, bind, Except.bind, pure, Except.pure, dateSeconds, ha,
      ite_true, dateBytes]
    cases cfg.localToUtc us <;> rfl
  · rcases hc with hc | hc <;>
      (simp only [objChunks, call, hc, bind, Except.bind]; simp [pure, Except.pure, writeSizeR, call])
  · have ha := ascii_encode_spec s
    have hok : ucs1Encode s 128 .strict (fun _ => none) = .ok s := by
      unfold ucs1Encode
      rw [ucs1Loop_ascii s _ s _ 0 [] (by omega) hs]; rfl
    simp only [objChunks, call, hc, bind, Except.bind]
    simp [pure, Except.pure, writeSizeR, hok, call]
  · have ha := ascii_encode_spec s
    cases hae : ucs1Encode s 128 .strict (fun _ => none) with
    | ok t =>
      rw [hae] at ha
      obtain ⟨ch, hch, h128⟩ := hs
      have := ha.2 ch hch; omega
    | error e =>
      rw [hae] at ha
      have hu : utf16EncodeFull s 1 .strict (fun _ => none) = .ok (s.flatMap (utf16Char false)) := by
        unfold utf16EncodeFull
        rw [encodeWide_plain _ _ _ _ _ _ s s hns _ _ _ (by omega)]
        simp
      simp only [objChunks, call, hc, bind, Except.bind, hae, ha, hu, writeSizeR]
      rw [utf16_len]
      simp [pure, Except.pure, call]
  · have hu := utf16_surrogate (fun _ => none) s s (s.length + 1) 0 [] (by omega) hs
    obtain ⟨e, he, hce⟩ := hu
    have ha := ascii_encode_spec s
    cases hae : ucs1Encode s 128 .strict (fun _ => none) with
    | ok t =>
      rw [hae] at ha
      obtain ⟨ch, hch, hsc⟩ := hs
      have := ha.2 ch hch
      simp [isSurrogate] at hsc; omega
    | error e' =>
      rw [hae] at ha
      refine ⟨e, ?_, hce⟩
      simp only [objChunks, call, hc, bind, Except.bind]
      all_goals simp [hae, ha, utf16EncodeFull, he]
  · simp only [objChunks, hc]
    by_cases c1 : d < 0
    · rw [if_pos c1, if_pos c1]
    rw [if_neg c1, if_neg c1]
    by_cases c2 : d < 2 ^ 8
    · rw [if_pos c2, if_pos c2]; rfl
    rw [if_neg c2, if_neg c2]
    by_cases c3 : d < 2 ^ 16
    · rw [if_pos c3, if_pos c3]; rfl
    rw [if_neg c3, if_neg c3]
    by_cases c4 : d < 2 ^ 32
    · rw [if_pos c4, if_pos c4]; rfl
    rw [if_neg c4, if_neg c4]
    by_cases c5 : d < 2 ^ 64
    · rw [if_pos c5, if_pos c5]; rfl
    rw [if_neg c5, if_neg c5]
  · have hm := mapM_lookup r H st xs hx
    rcases hc with hc | hc <;>
      (simp only [objChunks, call, hc, bind, Except.bind]
       simp [pure, Except.pure, writeSizeR, hm, packRefs, call, filterMap_len xs hx])
  · rcases hc with hc | hc <;>
    · simp only [objChunks, call, hc, bind, Except.bind, dictItemsR]
      cases hdi : dictItems H cfg items with
      | error e => rfl
      | ok its =>
        have hsub := dictItems_sub H cfg items its hdi
        simp only [keptItems_eq]
        by_cases hk : cfg.skipkeys = false ∧ its.any (fun q => (keyStr H q.1).isNone) = true
        · simp only [hk, and_self, ↓reduceIte]
        · simp only [hk, ↓reduceIte]
          have hk1 : ∀ q ∈ its.filter (fun q => (keyStr H q.1).isSome), (lookupW H st q.1).isSome := by
            intro q hq; exact (hx q (hsub q (List.mem_filter.1 hq).1)).1
          have hk2 : ∀ q ∈ its.filter (fun q => (keyStr H q.1).isSome), (lookupW H st q.2).isSome := by
            intro q hq; exact (hx q (hsub q (List.mem_filter.1 hq).1)).2
          rw [mapM_lookup_g r H st Prod.fst _ (fun q => by rcases q; rfl) _ hk1,
            mapM_lookup_g r H st Prod.snd _ (fun q => by rcases q; rfl) _ hk2]
          simp [pure, Except.pure, writeSizeR, call, packRefs, filterMap_len_f Prod.fst _ hk1]
  · simp only [objChunks, call, hc, bind, Except.bind]


theorem runWrites_fold {σ : Type} (F : WFile σ) : ∀ (cs : List (Nat × List Nat)) (acc : Py σ),
    (match acc with | .error e => .error e | .ok s => runWrites F s cs) =
      cs.foldl (fun (acc : Py σ) (x : Nat × List Nat) =>
        match acc with
        | .error e => .error e
        | .ok s => F.write s x.1 (.bytes x.2)) acc
  | [], acc => by cases acc <;> rfl
  | (r, b) :: cs, acc => by
    rw [List.foldl_cons, ← runWrites_fold F cs]
    cases acc with
    | error e => rfl
    | ok s =>
      simp only [runWrites]
      cases F.write s r (.bytes b) <;> rfl

/-- The branch of `_write_object` (:777-869) with `r + 1` frames left in its body, on any file
(`WFile`) in state `s`, for every kind of exception the file's `write` can raise:
- a negative int (:787-791): below `-2**63` `struct.pack` raises and the call is
  `OverflowError(value)` with no write; otherwise one `fp.write` of `0x13` and the 8-byte two's
  complement, and if that `write` raises, a `struct.error` (`isinstance(e, struct.error)`)
  becomes `OverflowError(value)` and any other exception propagates unchanged;
- an all-ASCII str (:820-829): the `0x5` header write (one frame deeper, inside `_write_size`),
  then the ASCII bytes; if the header write raises a `UnicodeEncodeError`, the `except` runs from
  the state that `write` left (`writeFail`): the `0x6` header with the UTF-16 unit count (here the
  length), then the UTF-16BE bytes, each of those writes' exceptions propagating; any other
  exception of the header write propagates; an exception of the data write propagates;
- a str with a non-ASCII character and no surrogate: the `0x6` header then the UTF-16BE bytes,
  nothing caught (the header write is in the `except` arm, the data write after the `try`);
- a str with a surrogate: a `UnicodeEncodeError` before any write;
- every other value: the writes of `objChunks` (`ObjChunksSpec`) in order, the first that raises
  ending the call with its exception, uncaught. -/
def WriteBranchSpec : Prop :=
  ∀ {σ : Type} (F : WFile σ) (H : WHeap) (cfg : WCfg) (refSize : Nat) (st : WState) (c r : Nat)
    (s : σ),
    let B := writeBranchF F (r + 1) H cfg refSize st c s
    let v := H.getD c .none
    (∀ i, v = .int i → i < 0 → B =
      if i < -2 ^ 63 then .error (.overflowError (toString i))
      else match F.write s (r + 1) (.bytes (0x13 :: beBytes (i + 2 ^ 64).toNat 8)) with
        | .ok s' => .ok s'
        | .error e => .error (if isInst e "error" then .overflowError (toString i) else e)) ∧
    (∀ u, v = .str u → (∀ ch ∈ u, ch < 128) → B =
      match F.write s r (.bytes (writeSizeB 0x50 u.length)) with
      | .ok s' => F.write s' (r + 1) (.bytes u)
      | .error e =>
        if isInst e "UnicodeEncodeError" then
          match F.write (F.writeFail s r (.bytes (writeSizeB 0x50 u.length))) r
              (.bytes (writeSizeB 0x60 u.length)) with
          | .error e' => .error e'
          | .ok s' => F.write s' (r + 1) (.bytes (u.flatMap (utf16Char false)))
        else .error e) ∧
    (∀ u, v = .str u → (∃ ch ∈ u, 128 ≤ ch) → (∀ ch ∈ u, isSurrogate ch = false) → B =
      match F.write s r (.bytes (writeSizeB 0x60
          (u.length + (u.filter (fun ch => decide (0x10000 ≤ ch))).length))) with
      | .error e => .error e
      | .ok s' => F.write s' (r + 1) (.bytes (u.flatMap (utf16Char false)))) ∧
    (∀ u, v = .str u → (∃ ch ∈ u, isSurrogate ch = true) →
      ∃ e, B = .error e ∧ isInst e "UnicodeEncodeError" = true) ∧
    ((∀ i, v = .int i → 0 ≤ i) → (∀ u, v ≠ .str u) → B =
      match objChunks (r + 1) H cfg refSize st c with
      | .error e => .error e
      | .ok cs => cs.foldl (fun (acc : Py σ) (x : Nat × List Nat) =>
          match acc with
          | .error e => .error e
          | .ok s => F.write s x.1 (.bytes x.2)) (.ok s))

theorem writeBranchSpec_proven : WriteBranchSpec := by
  intro σ F H cfg refSize st c r s
  simp only
  refine ⟨fun i hc hi => ?_, fun u hc hs => ?_, fun u hc hs hns => ?_, fun u hc hs => ?_,
    fun hi hu => ?_⟩
  · simp only [writeBranchF, hc, hi, if_true, writeNegIntF, bind, Except.bind]
    by_cases hm : i < -2 ^ 63
    · rw [if_neg (by omega), if_pos hm]; rfl
    · rw [if_pos (by omega), if_neg hm]
      cases F.write s (r + 1) _ with
      | ok s' => rfl
      | error e => by_cases he : isInst e "error" = true <;> simp [he]
  · have hok : ucs1Encode u 128 .strict (fun _ => none) = .ok u := by
      unfold ucs1Encode
      rw [ucs1Loop_ascii u _ u _ 0 [] (by omega) hs]; rfl
    have hns : ∀ ch ∈ u, isSurrogate ch = false := fun ch h => by
      have := hs ch h; simp [isSurrogate]; omega
    have hu : utf16EncodeFull u 1 .strict (fun _ => none) = .ok (u.flatMap (utf16Char false)) := by
      unfold utf16EncodeFull
      rw [encodeWide_plain _ _ _ _ _ _ u u hns _ _ _ (by omega)]
      simp
    have hl : (u.flatMap (utf16Char false)).length / 2 = u.length := by
      rw [utf16_len]
      have : u.filter (fun ch => decide (0x10000 ≤ ch)) = [] :=
        List.filter_eq_nil_iff.2 (fun ch h => by have := hs ch h; simp; omega)
      simp [this]
    simp only [writeBranchF, hc, writeStrF, hok, writeSizeR, call, Nat.add_sub_cancel]
    cases F.write s r (.bytes (writeSizeB 0x50 u.length)) with
    | ok s' => rfl
    | error e =>
      simp only
      by_cases he : isInst e "UnicodeEncodeError" = true
      · simp only [he, if_true, hu, hl, bind, Except.bind, pure, Except.pure]
        cases F.write (F.writeFail s r (.bytes (writeSizeB 0x50 u.length))) r
          (.bytes (writeSizeB 0x60 u.length)) <;> rfl
      · simp only [he]; rfl
  · have ha := ascii_encode_spec u
    cases hae : ucs1Encode u 128 .strict (fun _ => none) with
    | ok t =>
      rw [hae] at ha
      obtain ⟨ch, hch, h128⟩ := hs
      have := ha.2 ch hch; omega
    | error e =>
      rw [hae] at ha
      have hu : utf16EncodeFull u 1 .strict (fun _ => none) = .ok (u.flatMap (utf16Char false)) := by
        unfold utf16EncodeFull
        rw [encodeWide_plain _ _ _ _ _ _ u u hns _ _ _ (by omega)]
        simp
      simp only [writeBranchF, hc, writeStrF, hae, ha, if_true, hu, writeSizeR, call,
        Nat.add_sub_cancel, bind, Except.bind, pure, Except.pure]
      rw [utf16_len]
      cases F.write s r _ <;> rfl
  · have hu := utf16_surrogate (fun _ => none) u u (u.length + 1) 0 [] (by omega) hs
    obtain ⟨e, he, hce⟩ := hu
    have ha := ascii_encode_spec u
    cases hae : ucs1Encode u 128 .strict (fun _ => none) with
    | ok t =>
      rw [hae] at ha
      obtain ⟨ch, hch, hsc⟩ := hs
      have := ha.2 ch hch
      simp [isSurrogate] at hsc; omega
    | error e' =>
      rw [hae] at ha
      refine ⟨e, ?_, hce⟩
      simp only [writeBranchF, hc, writeStrF, hae, ha, if_true]
      simp [utf16EncodeFull, he, bind, Except.bind]
  · have key : writeBranchF F (r + 1) H cfg refSize st c s =
        match objChunks (r + 1) H cfg refSize st c with
        | .error e => .error e
        | .ok cs => runWrites F s cs := by
      unfold writeBranchF
      split
      · next v hv =>
        have := hi v hv
        rw [if_neg (by omega)]
        simp only [bind, Except.bind]
        cases objChunks (r + 1) H cfg refSize st c <;> rfl
      · next u hv => exact absurd hv (hu u)
      · simp only [bind, Except.bind]
        cases objChunks (r + 1) H cfg refSize st c <;> rfl
    rw [key]
    cases objChunks (r + 1) H cfg refSize st c with
    | error e => rfl
    | ok cs => exact runWrites_fold F cs (.ok s)

/-- `_write_object(value)` with `r` frames left, on any file (`WFile`) in state `s`, with
`self._object_offsets` `offs`: `RecursionError` with fewer than two frames (its own and
`_getrefnum`'s), before touching the file; `KeyError` from `_getrefnum` (:775) for a value
`_flatten` never recorded, before touching the file; otherwise `fp.tell()` is called first
(:776; its exception propagates), then the branch for the value (`writeBranchF`, given call by
call for every kind of value and every exception of the file's `write` by `WriteBranchSpec`); on
success the offsets have `ref`'s entry set to what `tell()` returned, and the file is in the state
the branch left. -/
def WriteObjectCallsSpec : Prop :=
  ∀ {σ : Type} (F : WFile σ) (H : WHeap) (cfg : WCfg) (refSize : Nat) (st : WState) (c r : Nat)
    (offs : List Nat) (s : σ),
    writeObjectF F 0 H cfg refSize st c offs s = .error recErr ∧
    writeObjectF F 1 H cfg refSize st c offs s = .error recErr ∧
    (lookupW H st c = none → writeObjectF F (r + 2) H cfg refSize st c offs s = .error (.keyError "~")) ∧
    ∀ ref, lookupW H st c = some ref →
      writeObjectF F (r + 2) H cfg refSize st c offs s =
        match F.tell s (r + 1) with
        | .error e => .error e
        | .ok (p, s1) =>
          match writeBranchF F (r + 1) H cfg refSize st c s1 with
          | .error e => .error e
          | .ok s2 => .ok (offs.set ref p, s2)

theorem writeObjectCallsSpec_proven : WriteObjectCallsSpec := by
  intro σ F H cfg refSize st c r offs s
  refine ⟨rfl, ?_, fun hn => ?_, fun ref hl => ?_⟩
  · simp [writeObjectF, getrefnumR, call, bind, Except.bind]
  · simp only [writeObjectF, getrefnum_none r H st c hn, bind, Except.bind]
  · have hg := getrefnum_of_lookup r H st c ref hl
    simp only [writeObjectF, hg, bind, Except.bind]
    cases F.tell s (r + 1) with
    | error e => rfl
    | ok ps =>
      obtain ⟨p, s1⟩ := ps
      simp only
      cases writeBranchF F (r + 1) H cfg refSize st c s1 <;> rfl

/-- `_BinaryPlistWriter(fp, sort_keys, skipkeys, aware_datetime)` (:662-666): a Python call, so
`RecursionError` without a frame; otherwise the four fields, in order `_fp`, `_sort_keys`,
`_skipkeys`, `_aware_datetime` (`False` when left out), and the writer's configuration is exactly
those three flags (`_dict_items(value, self._sort_keys, self._skipkeys)`, :736 and :854; `if
self._aware_datetime`, :809). -/
def BinWriterInitSpec : Prop :=
  ∀ {σ : Type} (r : Nat) (fp : σ) (sortKeys skipkeys : Bool) (aware : Option Bool)
    (ltu : Int → Py Int),
    (binWriterInitR r fp sortKeys skipkeys aware).map (fun w => (w.fp, w.cfg ltu)) =
      if r = 0 then .error recErr
      else .ok (fp, ⟨sortKeys, skipkeys, match aware with | none => false | some a => a, ltu⟩)

theorem binWriterInitSpec_proven : BinWriterInitSpec := by
  intro σ r fp sortKeys skipkeys aware ltu
  rcases r with _ | r <;> cases aware <;> rfl

end PyLean.TextLibs.Plist
