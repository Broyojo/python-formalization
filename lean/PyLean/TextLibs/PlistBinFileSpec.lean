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


/-- `_write_object(value)` with `r` frames left, on any file (`WFile`) in state `s`, with
`self._object_offsets` `offs`: `RecursionError` with fewer than two frames (its own and
`_getrefnum`'s), before touching the file; `KeyError` from `_getrefnum` (:775) for a value
`_flatten` never recorded, before touching the file; otherwise `fp.tell()` is called first
(:776; its exception propagates), then the branch's writes (`ObjChunksSpec` gives each one's
bytes and frames, or the exception raised before the first) are made in order, the first that
raises ending the call with its exception; on success the offsets have `ref`'s entry set to what
`tell()` returned, and the file is in the state the last write left. -/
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
          match objChunks (r + 1) H cfg refSize st c with
          | .error e => .error e
          | .ok cs =>
            -- the writes in order: the first that raises ends the call
            match cs.foldl (fun (acc : Py σ) (x : Nat × List Nat) =>
                match acc with
                | .error e => .error e
                | .ok s => F.write s x.1 (.bytes x.2)) (.ok s1) with
            | .error e => .error e
            | .ok s2 => .ok (offs.set ref p, s2)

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
      cases objChunks (r + 1) H cfg refSize st c with
      | error e => rfl
      | ok cs =>
        simp only
        rw [← runWrites_fold F cs (.ok s1)]
        simp only
        cases runWrites F s1 cs <;> rfl

/-- `_BinaryPlistParser(dict_type, aware_datetime)` (:483-485): a Python call, so
`RecursionError` without a frame; otherwise the fields `_dict_type` (scope limit: `dict`) and
`_aware_datime` = `aware_datetime`, `False` when left out. `parse` reads that field and nothing
else from the arguments: `load` makes the parser and calls `parse(fp)` (`loadR`, `PlistModel.lean`),
whose `0x33` token reads `cfg.aware` (`ReadTokenAll`, `PlistReadObj.lean`). -/
def BinParserInitSpec : Prop :=
  ∀ (r : Nat) (aware : Option Bool),
    binParserInitR r aware =
      if r = 0 then .error recErr else .ok ⟨(), match aware with | none => false | some a => a⟩

theorem binParserInitSpec_proven : BinParserInitSpec := by
  intro r aware
  rcases r with _ | r <;> cases aware <;> rfl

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
