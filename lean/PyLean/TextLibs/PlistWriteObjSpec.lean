import PyLean.TextLibs.PlistReadObj

/-! `_BinaryPlistWriter._write_object(value)`, :774-869, on every input: the bytes it writes for
each kind of object, in the file's terms (token byte, size field, big-endian payload), and each
refusal with its exception. -/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64 PyLean.UnicodeObj

/-- The bytes `struct.pack('>Bd', 0x33, f)` writes for the datetime branch, :808-815: `f` is the
double nearest `u / 10**6` for the microseconds `u` from 2001-01-01 (UTC when aware). -/
def dateBytes (u : Int) : List Nat := 0x33 :: beBytes (F64.ofRat (mkRat u 1000000)).bits 8

/-- `_write_object(value)` with `r` frames left: `RecursionError` with fewer than two (its own and
`_getrefnum`'s); `KeyError` for a value `_flatten` never recorded; otherwise `ref` and the bytes
written (the concatenation of its `fp.write` calls, :776-866: every refusal happens before the
first write), for every kind of value. The containers' elements are in the tables and their
numbers fit `refSize` bytes: what `write` establishes before calling it (`_flatten`, :681,
`_count_to_size(len(self._objlist))`, :687). -/
def WriteObjectSpec : Prop :=
  ∀ (H : WHeap) (cfg : WCfg) (refSize : Nat) (st : WState) (c r : Nat),
    writeObjectR 0 H cfg refSize st c = .error recErr ∧
    writeObjectR 1 H cfg refSize st c = .error recErr ∧
    -- ref = self._getrefnum(value) (:775): a value never flattened raises KeyError
    (lookupW H st c = none → writeObjectR (r + 2) H cfg refSize st c = .error (.keyError "~")) ∧
    ∀ ref, lookupW H st c = some ref →
      let out := fun (b : List Nat) => (.ok (ref, b) : Py (Nat × List Nat))
      let W := writeObjectR (r + 2) H cfg refSize st c
      let v := H.getD c .none
      (v = .none → W = out [0x00]) ∧
      (v = .bool false → W = out [0x08]) ∧
      (v = .bool true → W = out [0x09]) ∧
      (∀ i, v = .int i → W =
        if -2 ^ 63 ≤ i ∧ i < 0 then out (0x13 :: beBytes (i + 2 ^ 64).toNat 8)
        else if 0 ≤ i ∧ i < 2 ^ 8 then out [0x10, i.toNat]
        else if 2 ^ 8 ≤ i ∧ i < 2 ^ 16 then out (0x11 :: beBytes i.toNat 2)
        else if 2 ^ 16 ≤ i ∧ i < 2 ^ 32 then out (0x12 :: beBytes i.toNat 4)
        else if 2 ^ 32 ≤ i ∧ i < 2 ^ 63 then out (0x13 :: beBytes i.toNat 8)
        else if 2 ^ 63 ≤ i ∧ i < 2 ^ 64 then out (0x14 :: beBytes i.toNat 16)
        else .error (.overflowError (toString i))) ∧
      (∀ bits, v = .float bits → W = out (0x23 :: beBytes bits 8)) ∧
      (∀ us, v = .date us none → cfg.awareDatetime = false → W = out (dateBytes us)) ∧
      (∀ us o, v = .date us (some o) → cfg.awareDatetime = false →
        W = .error (.typeError "can't subtract offset-naive and offset-aware datetimes")) ∧
      (∀ us o, v = .date us (some o) → cfg.awareDatetime = true →
        W = if o = 0 ∨ (dtMinUs ≤ us - o ∧ us - o ≤ dtMaxUs) then out (dateBytes (us - o))
          else .error (.overflowError "date value out of range")) ∧
      (∀ us, v = .date us none → cfg.awareDatetime = true →
        W = match cfg.localToUtc us with
          | .ok u => out (dateBytes u)
          | .error e => .error e) ∧
      (∀ b, (v = .bytes b ∨ v = .bytearray b) → W = out (writeSizeB 0x40 b.length ++ b)) ∧
      (∀ s, v = .str s → (∀ ch ∈ s, ch < 128) → W = out (writeSizeB 0x50 s.length ++ s)) ∧
      (∀ s, v = .str s → (∃ ch ∈ s, 128 ≤ ch) → (∀ ch ∈ s, isSurrogate ch = false) →
        W = out (writeSizeB 0x60 (s.length + (s.filter (fun ch => decide (0x10000 ≤ ch))).length) ++
          s.flatMap (utf16Char false))) ∧
      (∀ s, v = .str s → (∃ ch ∈ s, isSurrogate ch = true) →
        ∃ e, W = .error e ∧ isInst e "UnicodeEncodeError" = true) ∧
      (∀ d, v = .uid d → W =
        if d < 0 then .error (.valueError "UIDs must be positive")
        else if d < 2 ^ 8 then out [0x80, d.toNat]
        else if d < 2 ^ 16 then out (0x81 :: beBytes d.toNat 2)
        else if d < 2 ^ 32 then out (0x83 :: beBytes d.toNat 4)
        else if d < 2 ^ 64 then out (0x87 :: beBytes d.toNat 8)
        else .error (.overflowError s!"UID({d})")) ∧
      (∀ xs, (v = .list xs ∨ v = .tuple xs) → (∀ x ∈ xs, (lookupW H st x).isSome) →
        (∀ x n, lookupW H st x = some n → n < 256 ^ refSize) →
        W = out (writeSizeB 0xA0 xs.length ++
          (xs.filterMap (lookupW H st)).flatMap fun n => beBytes n refSize)) ∧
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
              out (writeSizeB 0xD0 kept.length ++
                (kept.filterMap fun q => lookupW H st q.1).flatMap (fun n => beBytes n refSize) ++
                (kept.filterMap fun q => lookupW H st q.2).flatMap (fun n => beBytes n refSize))) ∧
      (∀ s ty, v = .other s ty → W = .error (.typeError s))

theorem getrefnum_none (k : Nat) (H : WHeap) (st : WState) (c : Nat) (h : lookupW H st c = none) :
    getrefnumR (k + 1) H st c = .error (.keyError "~") := by
  unfold lookupW isScalar at h
  simp only [getrefnumR, call]
  split at h <;> simp_all

theorem utf16_len (s : List Nat) : (s.flatMap (utf16Char false)).length / 2 =
    s.length + (s.filter (fun ch => decide (0x10000 ≤ ch))).length := by
  have : ∀ s : List Nat, (s.flatMap (utf16Char false)).length =
      2 * (s.length + (s.filter (fun ch => decide (0x10000 ≤ ch))).length) := by
    intro s
    induction s with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.filter_cons]
      simp only [utf16Char, unitBytes]
      by_cases hc : c < 0x10000
      · simp [hc, show ¬ 0x10000 ≤ c by omega]; omega
      · simp [hc, show 0x10000 ≤ c by omega]; omega
  rw [this]; omega

theorem mapM_lookup (r : Nat) (H : WHeap) (st : WState) :
    ∀ xs : List Nat, (∀ x ∈ xs, (lookupW H st x).isSome) →
      xs.mapM (getrefnumR (r + 1) H st) = .ok (xs.filterMap (lookupW H st))
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    simp only [List.mapM_cons, getrefnum_of_lookup r H st x n hn, List.filterMap_cons, hn,
      bind, Except.bind]
    rw [mapM_lookup r H st xs (fun y hy => h y (by simp [hy]))]
    rfl

theorem keptItems_eq (H : WHeap) (skip : Bool) : ∀ its : List (Nat × Nat),
    keptItems H skip its =
      if skip = false ∧ its.any (fun q => (keyStr H q.1).isNone) then
        .error (.typeError "keys must be strings")
      else .ok (its.filter fun q => (keyStr H q.1).isSome)
  | [] => by simp [keptItems]
  | (k, v) :: rest => by
    have ih := keptItems_eq H skip rest
    simp only [keptItems]
    cases hk : keyStr H k with
    | none =>
      cases skip
      · simp [hk]
      · simp only [Option.isNone_none, ↓reduceIte, ih]; simp [hk]
    | some s =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ih]
      split
      · rename_i h; rw [if_pos (by simpa [hk] using h)]; rfl
      · rename_i h; rw [if_neg (by simpa [hk] using h)]; simp [hk, bind, Except.bind, pure, Except.pure]

theorem filterMap_len {H : WHeap} {st : WState} : ∀ (xs : List Nat), (∀ x ∈ xs, (lookupW H st x).isSome) →
    (xs.filterMap (lookupW H st)).length = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    simp only [List.filterMap_cons, hn, List.length_cons]
    rw [filterMap_len xs (fun y hy => h y (by simp [hy]))]

theorem filterMap_len_f {H : WHeap} {st : WState} (f : Nat × Nat → Nat) :
    ∀ (xs : List (Nat × Nat)), (∀ x ∈ xs, (lookupW H st (f x)).isSome) →
      (xs.filterMap (fun q => lookupW H st (f q))).length = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    simp only [List.filterMap_cons, hn, List.length_cons]
    rw [filterMap_len_f f xs (fun y hy => h y (by simp [hy]))]

theorem mapM_lookup_g (r : Nat) (H : WHeap) (st : WState) (f : Nat × Nat → Nat)
    (g : Nat × Nat → Py Nat) (hg : ∀ q, g q = getrefnumR (r + 1) H st (f q)) :
    ∀ (l : List (Nat × Nat)), (∀ q ∈ l, (lookupW H st (f q)).isSome) →
      l.mapM g = .ok (l.filterMap fun q => lookupW H st (f q))
  | [], _ => rfl
  | q :: l, h => by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (h q (by simp))
    simp only [List.mapM_cons, hg, getrefnum_of_lookup r H st (f q) n hn, List.filterMap_cons, hn,
      bind, Except.bind]
    rw [mapM_lookup_g r H st f g hg l (fun y hy => h y (by simp [hy]))]
    rfl

theorem dictItems_sub (H : WHeap) (cfg : WCfg) (items its : List (Nat × Nat))
    (h : dictItems H cfg items = .ok its) : ∀ q ∈ its, q ∈ items := by
  intro q hq
  unfold dictItems at h
  split at h
  · split at h
    · cases h
      simp only [sortItems, List.mem_mergeSort, List.mem_filter] at hq
      exact hq.1
    · split at h
      · cases h
      · cases h
        simp only [sortItems, List.mem_mergeSort] at hq
        exact hq
  · cases h; exact hq

theorem writeInt_eq (i : Int) : writeInt i =
    if -2 ^ 63 ≤ i ∧ i < 0 then .ok (0x13 :: beBytes (i + 2 ^ 64).toNat 8)
    else if 0 ≤ i ∧ i < 2 ^ 8 then .ok [0x10, i.toNat]
    else if 2 ^ 8 ≤ i ∧ i < 2 ^ 16 then .ok (0x11 :: beBytes i.toNat 2)
    else if 2 ^ 16 ≤ i ∧ i < 2 ^ 32 then .ok (0x12 :: beBytes i.toNat 4)
    else if 2 ^ 32 ≤ i ∧ i < 2 ^ 63 then .ok (0x13 :: beBytes i.toNat 8)
    else if 2 ^ 63 ≤ i ∧ i < 2 ^ 64 then .ok (0x14 :: beBytes i.toNat 16)
    else .error (.overflowError (toString i)) := by
  have c1 : (-2 ^ 63 ≤ i ∧ i < 0) ↔ (i < 0 ∧ i ≥ -2 ^ 63) := by omega
  have c2 : (0 ≤ i ∧ i < 2 ^ 8) ↔ (¬ i < 0 ∧ i < 2 ^ 8) := by omega
  have c3 : (2 ^ 8 ≤ i ∧ i < 2 ^ 16) ↔ (¬ i < 0 ∧ ¬ i < 2 ^ 8 ∧ i < 2 ^ 16) := by omega
  have c4 : (2 ^ 16 ≤ i ∧ i < 2 ^ 32) ↔ (¬ i < 0 ∧ ¬ i < 2 ^ 16 ∧ i < 2 ^ 32) := by omega
  have c5 : (2 ^ 32 ≤ i ∧ i < 2 ^ 63) ↔ (¬ i < 0 ∧ ¬ i < 2 ^ 32 ∧ i < 2 ^ 63) := by omega
  have c6 : (2 ^ 63 ≤ i ∧ i < 2 ^ 64) ↔ (¬ i < 0 ∧ ¬ i < 2 ^ 63 ∧ i < 2 ^ 64) := by omega
  unfold writeInt
  by_cases h0 : i < 0
  · by_cases h1 : i ≥ -2 ^ 63
    · simp only [h0, h1, ↓reduceIte, c1, and_self]
    · have : ¬ i < 2 ^ 64 → True := fun _ => trivial
      simp only [h0, h1, ↓reduceIte, c1, c2, c3, c4, c5, c6, and_false, false_and, not_true_eq_false]
  · simp only [h0, ↓reduceIte, c1, c2, c3, c4, c5, c6, false_and, and_false, not_false_eq_true, true_and]
    by_cases h1 : i < 2 ^ 8
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte, not_false_eq_true, true_and]
      by_cases h2 : i < 2 ^ 16
      · simp only [h2, ↓reduceIte]
      · simp only [h2, ↓reduceIte, not_false_eq_true, true_and]
        by_cases h3 : i < 2 ^ 32
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte, not_false_eq_true, true_and]
          by_cases h4 : i < 2 ^ 63
          · simp only [h4, ↓reduceIte]
          · simp only [h4, ↓reduceIte, not_false_eq_true, true_and]

theorem writeObjectSpec_proven : WriteObjectSpec := by
  intro H cfg refSize st c r
  refine ⟨rfl, ?_, fun hn => ?_, fun ref hl => ?_⟩
  · simp [writeObjectR, call, getrefnumR, bind, Except.bind]
  · simp only [writeObjectR, call, getrefnum_none r H st c hn, bind, Except.bind]
  have hg := getrefnum_of_lookup r H st c ref hl
  simp only
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun i hc => ?_, fun bits hc => ?_,
    fun us hc ha => ?_, fun us o hc ha => ?_, fun us o hc ha => ?_, fun us hc ha => ?_,
    fun b hc => ?_, fun s hc hs => ?_, fun s hc hs hns => ?_, fun s hc hs => ?_, fun d hc => ?_,
    fun xs hc hx hfit => ?_, fun items hc hx hfit => ?_, fun s ty hc => ?_⟩
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind]; simp [pure, Except.pure]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind]; simp [pure, Except.pure]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind]; simp [pure, Except.pure]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind, pure, Except.pure]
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
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind]; simp [pure, Except.pure]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind]; simp [pure, Except.pure, dateSeconds, ha, dateBytes, bind, Except.bind]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind]; simp [pure, Except.pure, dateSeconds, ha, bind, Except.bind]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind, pure, Except.pure, dateSeconds, ha,
      ite_true, dateBytes]
    by_cases h0 : o = 0
    · simp [h0]
    · by_cases hr : us - o < dtMinUs ∨ us - o > dtMaxUs
      · rw [if_neg h0, if_pos hr, if_neg (by omega)]
      · rw [if_neg h0, if_neg hr, if_pos (by omega)]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind, pure, Except.pure, dateSeconds, ha,
      ite_true, dateBytes]
    cases cfg.localToUtc us <;> rfl
  · rcases hc with hc | hc <;>
      (simp only [writeObjectR, call, hg, hc, bind, Except.bind]; simp [pure, Except.pure, writeSizeR, call])
  · have ha := ascii_encode_spec s
    have hok : ucs1Encode s 128 .strict (fun _ => none) = .ok s := by
      unfold ucs1Encode
      rw [ucs1Loop_ascii s _ s _ 0 [] (by omega) hs]; rfl
    simp only [writeObjectR, call, hg, hc, bind, Except.bind]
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
      simp only [writeObjectR, call, hg, hc, bind, Except.bind, hae, ha, hu, writeSizeR]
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
      simp only [writeObjectR, call, hg, hc, bind, Except.bind]
      simp [hae, ha, utf16EncodeFull, he]
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind, pure, Except.pure]
    by_cases c1 : d < 0
    · simp only [c1, ↓reduceIte]
    simp only [c1, ↓reduceIte]
    by_cases c2 : d < 2 ^ 8
    · simp only [c2, ↓reduceIte]
    simp only [c2, ↓reduceIte]
    by_cases c3 : d < 2 ^ 16
    · simp only [c3, ↓reduceIte]
    simp only [c3, ↓reduceIte]
    by_cases c4 : d < 2 ^ 32
    · simp only [c4, ↓reduceIte]
    simp only [c4, ↓reduceIte]
    by_cases c5 : d < 2 ^ 64
    · simp only [c5, ↓reduceIte]
    simp only [c5, ↓reduceIte]
  · have hm := mapM_lookup r H st xs hx
    rcases hc with hc | hc <;>
      (simp only [writeObjectR, call, hg, hc, bind, Except.bind]
       simp [pure, Except.pure, writeSizeR, hm, packRefs, call, filterMap_len xs hx])
  · rcases hc with hc | hc <;>
    · simp only [writeObjectR, call, hg, hc, bind, Except.bind, dictItemsR]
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
  · simp only [writeObjectR, call, hg, hc, bind, Except.bind]

end PyLean.TextLibs.Plist
