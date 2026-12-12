import PyLean.TextLibs.PlistDateRead

/-! `_BinaryPlistParser._read_object(ref)`, :547-644, on every input: the `self._objects` cache,
the offset seek, the token byte, and each token's result in terms of the file's bytes, its
callees (`_get_size`, `_read`, `_read_refs`, pinned by their own specs) and the recursive call,
for any behaviour of the recursive call. -/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

/-- What token 0x33 stores, :587-595, for the 8 bytes after it (`struct.unpack('>d')`). -/
def dateToken (aware : Bool) (b : List Nat) : Py Obj :=
  let f := F64.ofBits (beVal b)
  if f.isNaN then .error (.valueError "cannot convert float NaN to integer")
  else if f.isInf then .error (.overflowError "cannot convert float infinity to integer")
  else (epochPlusUs (secondsToUs f)).map fun us => .date us aware

/-- One round of the array loop, :620-621: `result.append(self._read_object(refs[i]))`, the list in
slot `ref` then holding the first `i + 1` references. -/
def rdArrStep (rd : Nat → PState → Py PState) (ref : Nat) (refs : List Nat) (st : PState) (i : Nat) :
    Py PState := do
  let st ← rd (refs.getD i 0) st
  pure { st with objs := st.objs.set ref (some (.arr (refs.take (i + 1)))) }

/-- One round of the dict loop, :636-637, `result[self._read_object(k)] = self._read_object(o)`:
the value is read first, then the key; the key is hashed (`TypeError` for a list or dict) and
stored by `dict.__setitem__` (`dictSet`: an equal key keeps its slot and position). The
`modelFuel` branch is a slot left empty by the call, which `_read_object` never does. -/
def rdDictStep (rd : Nat → PState → Py PState) (ref : Nat) (acc : List (Nat × Nat) × PState)
    (ko : Nat × Nat) : Py (List (Nat × Nat) × PState) := do
  let st ← rd ko.2 acc.2
  let st ← rd ko.1 st
  match st.objs.getD ko.1 none with
  | some key =>
    if unhashable key then .error (.typeError "~unhashable type")
    else
      let items := dictSet st.objs ko.1 ko.2 acc.1
      pure (items, { st with objs := st.objs.set ref (some (.dict items)) })
  | none => .error .modelFuel

/-- Every token of `_read_object`, :562-641, read at position `p` of the file `B`, with `r` frames
left below `_read_object` and `rd` any function standing for the recursive call
`self._read_object(x)` (it may raise or change any slot). `leaf o q` stores `o` in slot `ref`
and leaves the file at `q` (`leafAt o fp`: the file as `_read` left it). -/
def ReadTokenAll : Prop :=
  ∀ (cfg : PCfg) (r : Nat) (rd : Nat → PState → Py PState) (ref : Nat) (objs : List (Option Obj))
    (B : List Nat) (p t L : Nat),
    let st : PState := ⟨⟨B, 0⟩, objs⟩
    let leaf := fun (o : Obj) (q : Nat) => (.ok ⟨⟨B, q⟩, objs.set ref (some o)⟩ : Py PState)
    let leafAt := fun (o : Obj) (fp : FP) => (.ok ⟨fp, objs.set ref (some o)⟩ : Py PState)
    let avail := B.length - p
    let tok := readToken cfg r rd ref st t ⟨B, p⟩
    (t = 0x00 → tok = leaf .none p) ∧
    (t = 0x08 → tok = leaf (.bool false) p) ∧
    (t = 0x09 → tok = leaf (.bool true) p) ∧
    (t = 0x0f → tok = leaf (.data []) p) ∧
    (L < 16 → t = 0x10 + L →
      tok = leaf (.int (fromBytes ((B.drop p).take (2 ^ L)) (decide (L ≥ 3)))) (p + min (2 ^ L) avail)) ∧
    (t = 0x22 → tok =
      if 4 ≤ avail then leaf (.real (Struct.pyFloatUnpack4Bits (beVal ((B.drop p).take 4)))) (p + 4)
      else .error (structErr "unpack requires a buffer of 4 bytes")) ∧
    (t = 0x23 → tok =
      if 8 ≤ avail then leaf (.real (beVal ((B.drop p).take 8))) (p + 8)
      else .error (structErr "unpack requires a buffer of 8 bytes")) ∧
    (t = 0x33 → tok =
      if 8 ≤ avail then
        match dateToken cfg.aware ((B.drop p).take 8) with
        | .ok o => leaf o (p + 8)
        | .error e => .error e
      else .error (structErr "unpack requires a buffer of 8 bytes")) ∧
    (L < 16 → t = 0x40 + L → tok = do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (d, fp) ← readR r fp s
      leafAt (.data d) fp) ∧
    (L < 16 → t = 0x50 + L → tok = do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (d, fp) ← readR r fp s
      let u ← UnicodeObj.asciiDecode d .strict
      leafAt (.str u) fp) ∧
    (L < 16 → t = 0x60 + L → tok = do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (d, fp) ← readR r fp (s * 2)
      let (u, _) ← UnicodeObj.utf16DecodeFull d 1 .strict true
      leafAt (.str u) fp) ∧
    (L < 16 → t = 0x80 + L → tok = do
      let d ← uidR r (beVal ((B.drop p).take (1 + L)))
      leaf (.uid d) (p + min (1 + L) avail)) ∧
    (L < 16 → t = 0xA0 + L → tok = do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (refs, fp) ← readRefsR r cfg fp s
      -- result = []; self._objects[ref] = result; for x in obj_refs: result.append(...)
      let res ← (List.range refs.length).foldlM (rdArrStep rd ref refs)
        (⟨fp, objs.set ref (some (.arr []))⟩ : PState)
      pure res) ∧
    (L < 16 → t = 0xD0 + L → tok = do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (keyRefs, fp) ← readRefsR r cfg fp s
      let (objRefs, fp) ← readRefsR r cfg fp s
      -- result = self._dict_type(); self._objects[ref] = result
      let loop := (keyRefs.zip objRefs).foldlM (rdDictStep rd ref)
        (([] : List (Nat × Nat)), (⟨fp, objs.set ref (some (.dict []))⟩ : PState))
      -- except TypeError: raise InvalidFileException()
      match loop with
      | .ok (_, st) => .ok st
      | .error e => if isInst e "TypeError" then raiseInvalid r else .error e) ∧
    (t ≠ 0x00 → t ≠ 0x08 → t ≠ 0x09 → t ≠ 0x0f → t ≠ 0x22 → t ≠ 0x23 → t ≠ 0x33 →
      t &&& 0xF0 ≠ 0x10 → t &&& 0xF0 ≠ 0x40 → t &&& 0xF0 ≠ 0x50 → t &&& 0xF0 ≠ 0x60 →
      t &&& 0xF0 ≠ 0x80 → t &&& 0xF0 ≠ 0xA0 → t &&& 0xF0 ≠ 0xD0 → tok = raiseInvalid r)

/-! ## Loops as folds -/

theorem arrLoop_fold (rd : Nat → PState → Py PState) (ref : Nat) (refs : List Nat) :
    ∀ (k : Nat) (st : PState), k ≤ refs.length →
      arrLoop rd ref (refs.take k) (refs.drop k) st =
        (List.range' k (refs.length - k)).foldlM (rdArrStep rd ref refs) st := by
  intro k st hk
  generalize hn : refs.length - k = n
  induction n generalizing k st with
  | zero =>
    have : refs.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [this]; rfl
  | succ n ih =>
    have hk' : k < refs.length := by omega
    have hd : refs.drop k = refs.getD k 0 :: refs.drop (k + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; simp only [Option.getD_some]; exact List.drop_eq_getElem_cons hk'
    have ht : refs.take k ++ [refs.getD k 0] = refs.take (k + 1) := by
      rw [List.getD_eq_getElem?_getD, List.take_succ, List.getElem?_eq_getElem hk']; rfl
    rw [hd, List.range'_succ]
    simp only [arrLoop, List.foldlM_cons, rdArrStep, bind, Except.bind]
    cases h : rd (refs.getD k 0) st with
    | error e => rfl
    | ok st1 =>
      simp only [pure, Except.pure]
      rw [ht]
      have := ih (k + 1) (st1.put ref (.arr (refs.take (k + 1)))) 
        (by omega) (by omega)
      exact this

theorem dictLoop_fold (rd : Nat → PState → Py PState) (ref : Nat) :
    ∀ (ps : List (Nat × Nat)) (items : List (Nat × Nat)) (st : PState),
      dictLoop rd ref items ps st =
        match ps.foldlM (rdDictStep rd ref) (items, st) with
        | .ok (_, st) => .ok st
        | .error e => .error e
  | [], items, st => rfl
  | (k, o) :: ps, items, st => by
    simp only [dictLoop, List.foldlM_cons, rdDictStep, bind, Except.bind]
    cases h1 : rd o st with
    | error e => rfl
    | ok st1 =>
      simp only
      cases h2 : rd k st1 with
      | error e => rfl
      | ok st2 =>
        simp only
        cases h3 : st2.objs.getD k none with
        | none => rfl
        | some key =>
          simp only
          split
          · rfl
          · exact dictLoop_fold rd ref ps _ _

theorem nib (L : Nat) (hL : L < 16) (H : Nat) (hH : H < 16) :
    (16 * H + L) &&& 0xF0 = 16 * H ∧ (16 * H + L) &&& 0x0F = L := by
  revert L H; decide

theorem dateToken_eq (aware : Bool) (b : List Nat) : dateToken aware b =
    (deltaFromSeconds (F64.ofBits (beVal b)) >>= epochPlus).map fun us => .date us aware := by
  unfold dateToken
  rw [date_read]
  simp only
  split
  · simp [*, Except.map]
  · split
    · simp [*, Except.map]
    · simp [*]

theorem readTokenAll_proven : ReadTokenAll := by
  intro cfg r rd ref objs B p t L
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [readToken, PState.put]
  · rintro rfl; simp [readToken, PState.put]
  · rintro rfl; simp [readToken, PState.put]
  · rintro rfl; simp [readToken, PState.put]
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 1 (by decide)
    have h1 : 0x10 + L ≠ 0 ∧ 0x10 + L ≠ 8 ∧ 0x10 + L ≠ 9 ∧ 0x10 + L ≠ 15 := by omega
    have e : 16 * 1 + L = 0x10 + L := by omega
    rw [e] at n1 n2
    simp only [readToken, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, n1, n2, ↓reduceIte]
    have := take_min_len (B.drop p) (2 ^ L)
    simp only [List.length_drop] at this
    simp [FP.read, PState.put]
    rw [this]
  · rintro rfl
    simp only [readToken]
    rw [read_gen B p 4]
    by_cases h : 4 ≤ B.length - p
    · have hl : ((B.drop p).take 4).length = 4 := by simp; omega
      simp [hl, h, unpackReal, bind, Except.bind, PState.put]
    · have hm : ¬ (min 4 (B.length - p) = 4) := by omega
      simp [hm, h, unpackReal, bind, Except.bind]
      rfl
  · rintro rfl
    simp only [readToken]
    rw [read_gen B p 8]
    by_cases h : 8 ≤ B.length - p
    · have hl : ((B.drop p).take 8).length = 8 := by simp; omega
      simp [hl, h, unpackReal, bind, Except.bind, PState.put]
    · have hm : ¬ (min 8 (B.length - p) = 8) := by omega
      simp [hm, h, unpackReal, bind, Except.bind]
      rfl
  · rintro rfl
    simp only [readToken]
    rw [read_gen B p 8]
    by_cases h : 8 ≤ B.length - p
    · have hl : ((B.drop p).take 8).length = 8 := by simp; omega
      have e0 : ((51 : Nat) = 0) = False := by decide
      have e8 : ((51 : Nat) = 8) = False := by decide
      have e9 : ((51 : Nat) = 9) = False := by decide
      have e15 : ((51 : Nat) = 15) = False := by decide
      have e16 : ((51 &&& 240 : Nat) = 16) = False := by decide
      have e34 : ((51 : Nat) = 34) = False := by decide
      have e35 : ((51 : Nat) = 35) = False := by decide
      simp only [e0, e8, e9, e15, e16, e34, e35, ite_false, ite_true, hl, ne_eq, not_true_eq_false,
        ↓reduceIte, h, unpackReal, bind, Except.bind]
      rw [dateToken_eq]
      simp only [Bool.false_eq_true, ite_false, not_true_eq_false]
      generalize F64.ofBits (beVal ((B.drop p).take 8)) = f
      simp only [bind, Except.bind]
      cases hd : deltaFromSeconds f with
      | error e => rfl
      | ok td =>
        simp only
        cases epochPlus td <;> rfl
    · have hm : ¬ (min 8 (B.length - p) = 8) := by omega
      simp [hm, h, unpackReal, bind, Except.bind]
      rfl
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 4 (by decide)
    have e : 16 * 4 + L = 0x40 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0x40 + L = 0) ∧ ¬ (0x40 + L = 8) ∧ ¬ (0x40 + L = 9) ∧ ¬ (0x40 + L = 15) ∧
      ¬ (0x40 + L = 0x22) ∧ ¬ (0x40 + L = 0x23) ∧ ¬ (0x40 + L = 0x33) := by omega
    simp only [readToken, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x40 : Nat) = 0x10) by decide]
    rfl
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 5 (by decide)
    have e : 16 * 5 + L = 0x50 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0x50 + L = 0) ∧ ¬ (0x50 + L = 8) ∧ ¬ (0x50 + L = 9) ∧ ¬ (0x50 + L = 15) ∧
      ¬ (0x50 + L = 0x22) ∧ ¬ (0x50 + L = 0x23) ∧ ¬ (0x50 + L = 0x33) := by omega
    simp only [readToken, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x50 : Nat) = 0x10) by decide,
      show ¬ ((0x50 : Nat) = 0x40) by decide]
    rfl
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 6 (by decide)
    have e : 16 * 6 + L = 0x60 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0x60 + L = 0) ∧ ¬ (0x60 + L = 8) ∧ ¬ (0x60 + L = 9) ∧ ¬ (0x60 + L = 15) ∧
      ¬ (0x60 + L = 0x22) ∧ ¬ (0x60 + L = 0x23) ∧ ¬ (0x60 + L = 0x33) := by omega
    simp only [readToken, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x60 : Nat) = 0x10) by decide,
      show ¬ ((0x60 : Nat) = 0x40) by decide, show ¬ ((0x60 : Nat) = 0x50) by decide]
    rfl
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 8 (by decide)
    have e : 16 * 8 + L = 0x80 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0x80 + L = 0) ∧ ¬ (0x80 + L = 8) ∧ ¬ (0x80 + L = 9) ∧ ¬ (0x80 + L = 15) ∧
      ¬ (0x80 + L = 0x22) ∧ ¬ (0x80 + L = 0x23) ∧ ¬ (0x80 + L = 0x33) := by omega
    simp only [readToken, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x80 : Nat) = 0x10) by decide,
      show ¬ ((0x80 : Nat) = 0x40) by decide, show ¬ ((0x80 : Nat) = 0x50) by decide,
      show ¬ ((0x80 : Nat) = 0x60) by decide]
    rw [read_gen B p (1 + L)]
    simp [PState.put]
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 10 (by decide)
    have e : 16 * 10 + L = 0xA0 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0xA0 + L = 0) ∧ ¬ (0xA0 + L = 8) ∧ ¬ (0xA0 + L = 9) ∧ ¬ (0xA0 + L = 15) ∧
      ¬ (0xA0 + L = 0x22) ∧ ¬ (0xA0 + L = 0x23) ∧ ¬ (0xA0 + L = 0x33) := by omega
    simp only [readToken, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0xA0 : Nat) = 0x10) by decide,
      show ¬ ((0xA0 : Nat) = 0x40) by decide, show ¬ ((0xA0 : Nat) = 0x50) by decide,
      show ¬ ((0xA0 : Nat) = 0x60) by decide, show ¬ ((0xA0 : Nat) = 0x80) by decide]
    simp only [bind, Except.bind]
    cases getSizeR r ⟨B, p⟩ L with
    | error e => rfl
    | ok sf =>
      simp only
      cases readRefsR r cfg sf.2 sf.1 with
      | error e => rfl
      | ok rf =>
        simp only
        have := arrLoop_fold rd ref rf.1 0 ⟨rf.2, objs.set ref (some (.arr []))⟩ (Nat.zero_le _)
        simp only [List.take_zero, List.drop_zero, Nat.sub_zero] at this
        rw [PState.put, this, List.range_eq_range']
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 13 (by decide)
    have e : 16 * 13 + L = 0xD0 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0xD0 + L = 0) ∧ ¬ (0xD0 + L = 8) ∧ ¬ (0xD0 + L = 9) ∧ ¬ (0xD0 + L = 15) ∧
      ¬ (0xD0 + L = 0x22) ∧ ¬ (0xD0 + L = 0x23) ∧ ¬ (0xD0 + L = 0x33) := by omega
    simp only [readToken, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0xD0 : Nat) = 0x10) by decide,
      show ¬ ((0xD0 : Nat) = 0x40) by decide, show ¬ ((0xD0 : Nat) = 0x50) by decide,
      show ¬ ((0xD0 : Nat) = 0x60) by decide, show ¬ ((0xD0 : Nat) = 0x80) by decide,
      show ¬ ((0xD0 : Nat) = 0xA0) by decide]
    simp only [bind, Except.bind]
    cases getSizeR r ⟨B, p⟩ L with
    | error e => rfl
    | ok sf =>
      simp only
      cases readRefsR r cfg sf.2 sf.1 with
      | error e => rfl
      | ok kf =>
        simp only
        cases readRefsR r cfg kf.2 sf.1 with
        | error e => rfl
        | ok of =>
          simp only
          rw [catchTypeError.eq_def, dictLoop_fold]
          simp only [PState.put]
          generalize List.foldlM (rdDictStep rd ref) _ _ = res
          cases res <;> rfl
  · intro h0 h8 h9 h15 h22 h23 h33 hA hB hC hD hE hF hG
    simp only [readToken, h0, h8, h9, h15, h22, h23, h33, hA, hB, hC, hD, hE, hF, hG, ↓reduceIte]

/-! ## The slot invariant: `_read_object(ref)` leaves an object in slot `ref` and empties none -/

/-- `st'` keeps the length of `self._objects` and every object already read. -/
def Mono (st st' : PState) : Prop :=
  st'.objs.length = st.objs.length ∧
    ∀ (i : Nat) (o : Obj), st.objs[i]? = some (some o) → ∃ o', st'.objs[i]? = some (some o')

theorem mono_refl (st : PState) : Mono st st := ⟨rfl, fun i o h => ⟨o, h⟩⟩

theorem mono_trans {a b c : PState} (h1 : Mono a b) (h2 : Mono b c) : Mono a c :=
  ⟨by rw [h2.1, h1.1], fun i o h => by
    obtain ⟨o1, h1'⟩ := h1.2 i o h
    exact h2.2 i o1 h1'⟩

theorem mono_put (st : PState) (fp : FP) (ref : Nat) (o : Obj) :
    Mono st ({ st with fp := fp }.put ref o) := by
  refine ⟨by simp [PState.put], fun i o' h => ?_⟩
  simp only [PState.put, List.getElem?_set]
  split
  · rename_i hi; subst hi
    have hl : ref < st.objs.length := (List.getElem?_eq_some_iff.1 h).1
    simp [hl]
  · exact ⟨o', h⟩

theorem put_has (st : PState) (fp : FP) (ref : Nat) (o : Obj) (h : ref < st.objs.length) :
    ({ st with fp := fp }.put ref o).objs[ref]? = some (some o) := by
  simp [PState.put, h]

def SlotOk (rd : Nat → PState → Py PState) : Prop :=
  ∀ x st st', rd x st = .ok st' → Mono st st' ∧ ∃ o, st'.objs[x]? = some (some o)

theorem has_of_mono {st st' : PState} {i : Nat} (hm : Mono st st') (h : ∃ o, st.objs[i]? = some (some o)) :
    ∃ o, st'.objs[i]? = some (some o) := by
  obtain ⟨o, ho⟩ := h; exact hm.2 i o ho

theorem arrLoop_slot (rd : Nat → PState → Py PState) (hrd : SlotOk rd) (ref : Nat) :
    ∀ (xs acc : List Nat) (st st' : PState), arrLoop rd ref acc xs st = .ok st' →
      (∃ o, st.objs[ref]? = some (some o)) → Mono st st' ∧ ∃ o, st'.objs[ref]? = some (some o)
  | [], acc, st, st', h, hs => by
    simp only [arrLoop] at h; cases h; exact ⟨mono_refl _, hs⟩
  | x :: xs, acc, st, st', h, hs => by
    simp only [arrLoop, bind, Except.bind] at h
    cases h1 : rd x st with
    | error e => rw [h1] at h; cases h
    | ok st1 =>
      rw [h1] at h
      obtain ⟨m1, _⟩ := hrd x st st1 h1
      have hs1 := has_of_mono m1 hs
      have hlen : ref < st1.objs.length := by
        obtain ⟨o, ho⟩ := hs1; exact (List.getElem?_eq_some_iff.1 ho).1
      have m2 := mono_put st1 st1.fp ref (.arr (acc ++ [x]))
      have e : st1.put ref (.arr (acc ++ [x])) = { st1 with fp := st1.fp }.put ref (.arr (acc ++ [x])) := rfl
      rw [← e] at m2
      obtain ⟨m3, h3⟩ := arrLoop_slot rd hrd ref xs _ _ st' h
        ⟨_, by rw [e]; exact put_has st1 st1.fp ref _ hlen⟩
      exact ⟨mono_trans m1 (mono_trans m2 m3), h3⟩

theorem dictLoop_slot (rd : Nat → PState → Py PState) (hrd : SlotOk rd) (ref : Nat) :
    ∀ (ps items : List (Nat × Nat)) (st st' : PState), dictLoop rd ref items ps st = .ok st' →
      (∃ o, st.objs[ref]? = some (some o)) → Mono st st' ∧ ∃ o, st'.objs[ref]? = some (some o)
  | [], items, st, st', h, hs => by
    simp only [dictLoop] at h; cases h; exact ⟨mono_refl _, hs⟩
  | (k, o) :: ps, items, st, st', h, hs => by
    simp only [dictLoop, bind, Except.bind] at h
    cases h1 : rd o st with
    | error e => rw [h1] at h; cases h
    | ok st1 =>
      rw [h1] at h
      simp only at h
      cases h2 : rd k st1 with
      | error e => rw [h2] at h; cases h
      | ok st2 =>
        rw [h2] at h
        simp only at h
        obtain ⟨m1, _⟩ := hrd o st st1 h1
        obtain ⟨m2, _⟩ := hrd k st1 st2 h2
        have hs2 := has_of_mono (mono_trans m1 m2) hs
        have hlen : ref < st2.objs.length := by
          obtain ⟨o, ho⟩ := hs2; exact (List.getElem?_eq_some_iff.1 ho).1
        split at h
        · split at h
          · cases h
          · rename_i its _ _
            have e : ∀ it, st2.put ref (.dict it) = { st2 with fp := st2.fp }.put ref (.dict it) := fun _ => rfl
            have m3 := mono_put st2 st2.fp ref (.dict (dictSet st2.objs k o items))
            rw [← e] at m3
            obtain ⟨m4, h4⟩ := dictLoop_slot rd hrd ref ps _ _ st' h
              ⟨_, by rw [e]; exact put_has st2 st2.fp ref _ hlen⟩
            exact ⟨mono_trans (mono_trans m1 m2) (mono_trans m3 m4), h4⟩
        · cases h

theorem readToken_slot (cfg : PCfg) (r : Nat) (rd : Nat → PState → Py PState) (hrd : SlotOk rd)
    (ref : Nat) (st st' : PState) (token : Nat) (fp : FP) (hlen : ref < st.objs.length)
    (h : readToken cfg r rd ref st token fp = .ok st') :
    Mono st st' ∧ ∃ o, st'.objs[ref]? = some (some o) := by
  have leafOk : ∀ (fp' : FP) (o : Obj), Mono st ({ st with fp := fp' }.put ref o) ∧
      ∃ o', ({ st with fp := fp' }.put ref o).objs[ref]? = some (some o') :=
    fun fp' o => ⟨mono_put st fp' ref o, o, put_has st fp' ref o hlen⟩
  unfold readToken at h
  simp only [bind, Except.bind] at h

  have leafEq : ∀ (fp' : FP) (o : Obj), (.ok (({ fp := fp', objs := st.objs } : PState).put ref o) : Py PState) = .ok st' →
      Mono st st' ∧ ∃ o, st'.objs[ref]? = some (some o) := by
    intro fp' o h; cases h; exact leafOk fp' o
  have rinv : ∀ (r : Nat), (raiseInvalid r : Py PState) ≠ .ok st' := by
    intro r h; cases r <;> cases h
  by_cases c0 : token = 0
  · rw [if_pos c0] at h; exact leafEq _ _ h
  rw [if_neg c0] at h
  by_cases c8 : token = 8
  · rw [if_pos c8] at h; exact leafEq _ _ h
  rw [if_neg c8] at h
  by_cases c9 : token = 9
  · rw [if_pos c9] at h; exact leafEq _ _ h
  rw [if_neg c9] at h
  by_cases c15 : token = 15
  · rw [if_pos c15] at h; exact leafEq _ _ h
  rw [if_neg c15] at h
  by_cases c1 : token &&& 240 = 16
  · rw [if_pos c1] at h; exact leafEq _ _ h
  rw [if_neg c1] at h
  by_cases c22 : token = 34
  · rw [if_pos c22] at h
    split at h
    · cases h
    exact leafEq _ _ h
  rw [if_neg c22] at h
  by_cases c23 : token = 35
  · rw [if_pos c23] at h
    split at h
    · cases h
    exact leafEq _ _ h
  rw [if_neg c23] at h
  by_cases c33 : token = 51
  · rw [if_pos c33] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    exact leafEq _ _ h
  rw [if_neg c33] at h
  by_cases c4 : token &&& 240 = 64
  · rw [if_pos c4] at h
    split at h
    · cases h
    split at h
    · cases h
    exact leafEq _ _ h
  rw [if_neg c4] at h
  by_cases c5 : token &&& 240 = 80
  · rw [if_pos c5] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    exact leafEq _ _ h
  rw [if_neg c5] at h
  by_cases c6 : token &&& 240 = 96
  · rw [if_pos c6] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    exact leafEq _ _ h
  rw [if_neg c6] at h
  by_cases c8' : token &&& 240 = 128
  · rw [if_pos c8'] at h
    split at h
    · cases h
    exact leafEq _ _ h
  rw [if_neg c8'] at h
  by_cases cA : token &&& 240 = 160
  · rw [if_pos cA] at h
    split at h
    · cases h
    split at h
    · cases h
    have := arrLoop_slot rd hrd ref _ _ _ _ h ⟨_, put_has st _ ref _ hlen⟩
    exact ⟨mono_trans (mono_put _ _ _ _) this.1, this.2⟩
  rw [if_neg cA] at h
  by_cases cD : token &&& 240 = 208
  · rw [if_pos cD] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    unfold catchTypeError at h
    split at h
    · rename_i hd
      cases h
      have := dictLoop_slot rd hrd ref _ _ _ _ hd ⟨_, put_has st _ ref _ hlen⟩
      exact ⟨mono_trans (mono_put _ _ _ _) this.1, this.2⟩
    · split at h
      · exact absurd h (rinv _)
      · cases h
  rw [if_neg cD] at h
  exact absurd h (rinv _)

/-- `_read_object(x)` that returns leaves an object in slot `x` and empties no slot, whatever the
file; so the `modelFuel` branch of `rdDictStep` is never taken by `_read_object`. -/
theorem readObj_slot (cfg : PCfg) : ∀ r, SlotOk (readObj cfg r)
  | 0 => by intro x st st' h; cases h
  | r + 1 => by
    intro x st st' h
    simp only [readObj] at h
    split at h
    · cases h
    · cases h; rename_i o ho; exact ⟨mono_refl _, _, ho⟩
    · rename_i hx
      have hlen : x < st.objs.length := (List.getElem?_eq_some_iff.1 hx).1
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · exact readToken_slot cfg r _ (readObj_slot cfg r) x st st' _ _ hlen h

theorem readToken_objs (cfg : PCfg) (r : Nat) (rd : Nat → PState → Py PState) (ref : Nat)
    (fp0 fp1 : FP) (objs : List (Option Obj)) (t : Nat) (fp : FP) :
    readToken cfg r rd ref ⟨fp0, objs⟩ t fp = readToken cfg r rd ref ⟨fp1, objs⟩ t fp := by
  simp only [readToken]

/-- `_read_object(ref)`, :547-644, with `dict_type=dict` (`readObj`, the instance of `readObjG`
for `dictD`: `readObjG_dict` in `PlistReadObjG.lean`), on every input. With no frame left the call raises
`RecursionError`. Otherwise `self._objects[ref]` raises `IndexError` for a reference past the
object count; an object already read (or being read: a container stores itself before its
elements, :618-619, :633-634, so a cycle ends here) is returned as it is, the file untouched;
else the offset `self._object_offsets[ref]` is sought (`OverflowError` past `PY_SSIZE_T_MAX`),
the token byte read (`IndexError` at the end of the file), and the token handled as
`ReadTokenAll` states for any recursive call, here `_read_object` itself with the frames left.
That call always leaves an object in the slot it read (`readObj_slot`), so `rdDictStep`'s
`modelFuel` branch is never taken. -/
def ReadObjectSpecDict : Prop :=
  ReadTokenAll ∧
  (∀ (cfg : PCfg) (ref : Nat) (st : PState), readObj cfg 0 ref st = .error recErr) ∧
  (∀ (cfg : PCfg) (r ref : Nat) (st : PState),
    readObj cfg (r + 1) ref st =
      match st.objs[ref]? with
      | none => .error (.indexError "list index out of range")
      | some (some _) => .ok st
      | some none =>
        let off := cfg.offsets.getD ref 0
        let B := st.fp.buf
        if 2 ^ 63 - 1 < off then .error (.overflowError "Python int too large to convert to C ssize_t")
        else if B.length ≤ off then .error (.indexError "index out of range")
        else readToken cfg r (readObj cfg r) ref ⟨⟨B, 0⟩, st.objs⟩ (B.getD off 0) ⟨B, off + 1⟩) ∧
  (∀ (cfg : PCfg) (r x : Nat) (st st' : PState), readObj cfg r x st = .ok st' →
    st'.objs.length = st.objs.length ∧
    (∀ (i : Nat) (o : Obj), st.objs[i]? = some (some o) → ∃ o', st'.objs[i]? = some (some o')) ∧
    ∃ o, st'.objs[x]? = some (some o))

theorem readObjectSpecDict_proven : ReadObjectSpecDict := by
  refine ⟨readTokenAll_proven, fun cfg ref st => rfl, fun cfg r ref st => ?_,
    fun cfg r x st st' h => ?_⟩
  · simp only [readObj]
    cases hx : st.objs[ref]? with
    | none => rfl
    | some o => cases o with
    | some v => rfl
    | none =>
      simp only [FP.seek, bind, Except.bind]
      generalize cfg.offsets.getD ref 0 = off
      generalize hB : st.fp.buf = B
      by_cases ho : 2 ^ 63 - 1 < off
      · rw [if_pos ho, if_pos ho]
      · rw [if_neg ho, if_neg ho]
        simp only [FP.read]
        by_cases hb : B.length ≤ off
        · rw [if_pos hb]
          have : B.length - off = 0 := by omega
          simp only [this, Nat.min_zero, List.take_zero]
        · rw [if_neg hb]
          have h1 : min 1 (B.length - off) = 1 := by omega
          have hl : off < B.length := by omega
          have e : List.take 1 (List.drop off B) = [B.getD off 0] := by
            have : B.getD off 0 = B[off] := by simp [List.getD_eq_getElem?_getD, hl]
            rw [this, List.drop_eq_getElem_cons hl]; rfl
          simp only [h1, e]
          rw [readToken_objs]
  · obtain ⟨m, hs⟩ := readObj_slot cfg r x st st' h
    exact ⟨m.1, m.2, hs⟩

end PyLean.TextLibs.Plist
