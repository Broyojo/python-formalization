import PyLean.TextLibs.PlistReadObj
import PyLean.TextLibs.PlistDictTypeSpec

/-! `_BinaryPlistParser._read_object(ref)`, :547-644, with the parser's `self._dict_type`: the
reader `readObjG`/`readTokenG` of `PlistDictType.lean`, for any `dict_type` (`DictType σ`).

1. `ReadTokenAllG`: every token, for any `dict_type` and any behaviour of the recursive call;
   the dict token calls `self._dict_type()` once (:633), after both ref lists, and stores what it
   returned in slot `ref` (:634) before the loop; no other token calls `dict_type` or touches its
   world.
2. `readObjG` itself: the cache, the seek, the token byte, and the slot invariant.
3. `dict_type=dict` (`dictD`): `readObjG dictD` equals `readObj` of `PlistModel.lean` through the
   projection that replaces each dict handle by its items (`readObjG_dict`), and `parseG` with it
   equals `parseR` (`parseG_dict`); so every statement about `readObj`/`parseR` is about
   `_read_object`/`parse` with `dict_type=dict`. -/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64

/-! ## Every token, for any `dict_type` -/

/-- One round of the array loop, :620-621, in the generic reader. -/
def rdArrStepG {σ : Type} (rd : Nat → GState σ → Py (GState σ)) (ref : Nat) (refs : List Nat)
    (st : GState σ) (i : Nat) : Py (GState σ) := do
  let st ← rd (refs.getD i 0) st
  pure (st.put ref (.obj (.arr (refs.take (i + 1)))))

/-- Every token of `_read_object`, :562-641, read at position `p` of the file `B`, with `r` frames
left below `_read_object`, `self._dict_type` being any `D` with world `w`, and `rd` any function
standing for the recursive call (it may raise, change any slot and the world). `leaf o q` stores
`o` in slot `ref`, leaves the file at `q` and the world `w` as it was (no token but the dict's
calls `dict_type`). The dict token: `_get_size`, both ref lists, then `self._dict_type()` once with
`r` frames (its exception propagates, outside the `try`), the object it returned (handle `h`) in
slot `ref` before any element is read, then per (key ref, value ref) pair in order: the value
read, the key read, `result[key] = value` (`dictStepG`); a `TypeError` of the loop becomes
`InvalidFileException()`. -/
def ReadTokenAllG : Prop :=
  ∀ {σ : Type} (D : DictType σ) (cfg : PCfg) (r : Nat) (rd : Nat → GState σ → Py (GState σ))
    (ref : Nat) (objs : List (Option GObj)) (w : σ) (B : List Nat) (p t L : Nat),
    let st : GState σ := ⟨⟨B, 0⟩, objs, w⟩
    let leaf := fun (o : Obj) (q : Nat) =>
      (.ok ⟨⟨B, q⟩, objs.set ref (some (.obj o)), w⟩ : Py (GState σ))
    let leafAt := fun (o : Obj) (fp : FP) =>
      (.ok ⟨fp, objs.set ref (some (.obj o)), w⟩ : Py (GState σ))
    let avail := B.length - p
    let tok := readTokenG D cfg r rd ref st t ⟨B, p⟩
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
      let res ← (List.range refs.length).foldlM (rdArrStepG rd ref refs)
        (⟨fp, objs.set ref (some (.obj (.arr []))), w⟩ : GState σ)
      pure res) ∧
    (L < 16 → t = 0xD0 + L → tok = do
      let (s, fp) ← getSizeR r ⟨B, p⟩ L
      let (keyRefs, fp) ← readRefsR r cfg fp s
      let (objRefs, fp) ← readRefsR r cfg fp s
      -- result = self._dict_type(); self._objects[ref] = result
      let (h, w') ← D.new w r
      -- try: for k, o in zip(...): result[self._read_object(k)] = self._read_object(o)
      match (keyRefs.zip objRefs).foldlM (dictStepG D r rd h)
          (⟨fp, objs.set ref (some (.map h)), w'⟩ : GState σ) with
      | .ok st => .ok st
      -- except TypeError: raise InvalidFileException()
      | .error e => if isInst e "TypeError" then raiseInvalid r else .error e) ∧
    (t ≠ 0x00 → t ≠ 0x08 → t ≠ 0x09 → t ≠ 0x0f → t ≠ 0x22 → t ≠ 0x23 → t ≠ 0x33 →
      t &&& 0xF0 ≠ 0x10 → t &&& 0xF0 ≠ 0x40 → t &&& 0xF0 ≠ 0x50 → t &&& 0xF0 ≠ 0x60 →
      t &&& 0xF0 ≠ 0x80 → t &&& 0xF0 ≠ 0xA0 → t &&& 0xF0 ≠ 0xD0 → tok = raiseInvalid r)

theorem arrLoopG_fold {σ : Type} (rd : Nat → GState σ → Py (GState σ)) (ref : Nat) (refs : List Nat) :
    ∀ (k : Nat) (st : GState σ), k ≤ refs.length →
      arrLoopG rd ref (refs.take k) (refs.drop k) st =
        (List.range' k (refs.length - k)).foldlM (rdArrStepG rd ref refs) st := by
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
      rw [List.getD_eq_getElem?_getD, List.take_add_one, List.getElem?_eq_getElem hk']; rfl
    rw [hd, List.range'_succ]
    simp only [arrLoopG, List.foldlM_cons, rdArrStepG, bind, Except.bind]
    cases h : rd (refs.getD k 0) st with
    | error e => rfl
    | ok st1 =>
      simp only [pure, Except.pure]
      rw [ht]
      exact ih (k + 1) (st1.put ref (.obj (.arr (refs.take (k + 1))))) (by omega) (by omega)

theorem readTokenAllG_proven : ReadTokenAllG := by
  intro σ D cfg r rd ref objs w B p t L
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp [readTokenG, GState.put]
  · rintro rfl; simp [readTokenG, GState.put]
  · rintro rfl; simp [readTokenG, GState.put]
  · rintro rfl; simp [readTokenG, GState.put]
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 1 (by decide)
    have h1 : 0x10 + L ≠ 0 ∧ 0x10 + L ≠ 8 ∧ 0x10 + L ≠ 9 ∧ 0x10 + L ≠ 15 := by omega
    have e : 16 * 1 + L = 0x10 + L := by omega
    rw [e] at n1 n2
    simp only [readTokenG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, n1, n2, ↓reduceIte]
    have := take_min_len (B.drop p) (2 ^ L)
    simp only [List.length_drop] at this
    simp [FP.read, GState.put]
    rw [this]
  · rintro rfl
    simp only [readTokenG]
    rw [read_gen B p 4]
    by_cases h : 4 ≤ B.length - p
    · have hl : ((B.drop p).take 4).length = 4 := by simp; omega
      simp [hl, h, unpackReal, bind, Except.bind, GState.put]
    · have hm : ¬ (min 4 (B.length - p) = 4) := by omega
      simp [hm, h, unpackReal, bind, Except.bind]
      rfl
  · rintro rfl
    simp only [readTokenG]
    rw [read_gen B p 8]
    by_cases h : 8 ≤ B.length - p
    · have hl : ((B.drop p).take 8).length = 8 := by simp; omega
      simp [hl, h, unpackReal, bind, Except.bind, GState.put]
    · have hm : ¬ (min 8 (B.length - p) = 8) := by omega
      simp [hm, h, unpackReal, bind, Except.bind]
      rfl
  · rintro rfl
    simp only [readTokenG]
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
    simp only [readTokenG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x40 : Nat) = 0x10) by decide]
    rfl
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 5 (by decide)
    have e : 16 * 5 + L = 0x50 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0x50 + L = 0) ∧ ¬ (0x50 + L = 8) ∧ ¬ (0x50 + L = 9) ∧ ¬ (0x50 + L = 15) ∧
      ¬ (0x50 + L = 0x22) ∧ ¬ (0x50 + L = 0x23) ∧ ¬ (0x50 + L = 0x33) := by omega
    simp only [readTokenG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x50 : Nat) = 0x10) by decide,
      show ¬ ((0x50 : Nat) = 0x40) by decide]
    rfl
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 6 (by decide)
    have e : 16 * 6 + L = 0x60 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0x60 + L = 0) ∧ ¬ (0x60 + L = 8) ∧ ¬ (0x60 + L = 9) ∧ ¬ (0x60 + L = 15) ∧
      ¬ (0x60 + L = 0x22) ∧ ¬ (0x60 + L = 0x23) ∧ ¬ (0x60 + L = 0x33) := by omega
    simp only [readTokenG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x60 : Nat) = 0x10) by decide,
      show ¬ ((0x60 : Nat) = 0x40) by decide, show ¬ ((0x60 : Nat) = 0x50) by decide]
    rfl
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 8 (by decide)
    have e : 16 * 8 + L = 0x80 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0x80 + L = 0) ∧ ¬ (0x80 + L = 8) ∧ ¬ (0x80 + L = 9) ∧ ¬ (0x80 + L = 15) ∧
      ¬ (0x80 + L = 0x22) ∧ ¬ (0x80 + L = 0x23) ∧ ¬ (0x80 + L = 0x33) := by omega
    simp only [readTokenG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
      h1.2.2.2.2.2.2, n1, n2, ↓reduceIte, show ¬ ((0x80 : Nat) = 0x10) by decide,
      show ¬ ((0x80 : Nat) = 0x40) by decide, show ¬ ((0x80 : Nat) = 0x50) by decide,
      show ¬ ((0x80 : Nat) = 0x60) by decide]
    rw [read_gen B p (1 + L)]
    simp [GState.put]
  · intro hL ht; subst ht
    obtain ⟨n1, n2⟩ := nib L hL 10 (by decide)
    have e : 16 * 10 + L = 0xA0 + L := by omega
    rw [e] at n1 n2
    have h1 : ¬ (0xA0 + L = 0) ∧ ¬ (0xA0 + L = 8) ∧ ¬ (0xA0 + L = 9) ∧ ¬ (0xA0 + L = 15) ∧
      ¬ (0xA0 + L = 0x22) ∧ ¬ (0xA0 + L = 0x23) ∧ ¬ (0xA0 + L = 0x33) := by omega
    simp only [readTokenG, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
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
        have := arrLoopG_fold rd ref rf.1 0 ⟨rf.2, objs.set ref (some (.obj (.arr []))), w⟩ (Nat.zero_le _)
        simp only [List.take_zero, List.drop_zero, Nat.sub_zero] at this
        rw [GState.put, this, List.range_eq_range']
  · intro hL ht; subst ht
    exact readTokenG_dict D cfg r rd ref _ B p L hL
  · intro h0 h8 h9 h15 h22 h23 h33 hA hB hC hD hE hF hG
    simp only [readTokenG, h0, h8, h9, h15, h22, h23, h33, hA, hB, hC, hD, hE, hF, hG, ↓reduceIte]

/-! ## The slot invariant of `readObjG`, for any `dict_type` -/

/-- `objs'` keeps the length of `objs` and every object already in it, the same object in the
same slot. -/
def KeepO (objs objs' : List (Option GObj)) : Prop :=
  objs'.length = objs.length ∧ ∀ (i : Nat) (x : GObj), objs[i]? = some (some x) → objs'[i]? = some (some x)

theorem keepO_refl (o : List (Option GObj)) : KeepO o o := ⟨rfl, fun _ _ h => h⟩

theorem keepO_trans {a b c : List (Option GObj)} (h1 : KeepO a b) (h2 : KeepO b c) : KeepO a c :=
  ⟨h2.1.trans h1.1, fun i x h => h2.2 i x (h1.2 i x h)⟩

/-- Writing slot `ref`, empty in `a`, keeps what `a` held. -/
theorem keepO_set {a b : List (Option GObj)} (h : KeepO a b) (ref : Nat) (ha : a[ref]? = some none)
    (v : Option GObj) : KeepO a (b.set ref v) := by
  refine ⟨by rw [List.length_set, h.1], fun i x hi => ?_⟩
  have hne : ref ≠ i := by rintro rfl; rw [ha] at hi; cases hi
  rw [List.getElem?_set_ne hne]; exact h.2 i x hi

theorem set_has (a : List (Option GObj)) (ref : Nat) (hl : ref < a.length) (x : GObj) :
    (a.set ref (some x))[ref]? = some (some x) := by simp [hl]

def SlotOkG {σ : Type} (rd : Nat → GState σ → Py (GState σ)) : Prop :=
  ∀ x st st', rd x st = .ok st' → KeepO st.objs st'.objs ∧ ∃ o, st'.objs[x]? = some (some o)

theorem has_of_keep {a b : List (Option GObj)} {i : Nat} (hm : KeepO a b)
    (h : ∃ o, a[i]? = some (some o)) : ∃ o, b[i]? = some (some o) := by
  obtain ⟨o, ho⟩ := h; exact ⟨o, hm.2 i o ho⟩

theorem len_of_has {a : List (Option GObj)} {i : Nat} (h : ∃ o, a[i]? = some (some o)) : i < a.length := by
  obtain ⟨o, ho⟩ := h; exact (List.getElem?_eq_some_iff.1 ho).1

theorem arrLoopG_slot {σ : Type} (rd : Nat → GState σ → Py (GState σ)) (hrd : SlotOkG rd) (ref : Nat)
    (o0 : List (Option GObj)) (hn : o0[ref]? = some none) :
    ∀ (xs acc : List Nat) (st st' : GState σ), arrLoopG rd ref acc xs st = .ok st' →
      KeepO o0 st.objs → (∃ o, st.objs[ref]? = some (some o)) →
      KeepO o0 st'.objs ∧ ∃ o, st'.objs[ref]? = some (some o)
  | [], acc, st, st', h, hk, hs => by
    simp only [arrLoopG] at h; cases h; exact ⟨hk, hs⟩
  | x :: xs, acc, st, st', h, hk, hs => by
    simp only [arrLoopG, bind, Except.bind] at h
    cases h1 : rd x st with
    | error e => rw [h1] at h; cases h
    | ok st1 =>
      rw [h1] at h
      obtain ⟨m1, _⟩ := hrd x st st1 h1
      have hs1 := has_of_keep m1 hs
      exact arrLoopG_slot rd hrd ref o0 hn xs _ _ st' h
        (keepO_set (keepO_trans hk m1) ref hn _) ⟨_, set_has _ ref (len_of_has hs1) _⟩

theorem dictLoopG_slot {σ : Type} (D : DictType σ) (r : Nat) (rd : Nat → GState σ → Py (GState σ))
    (hrd : SlotOkG rd) (ref h : Nat) (o0 : List (Option GObj)) :
    ∀ (ps : List (Nat × Nat)) (st st' : GState σ), dictLoopG D r rd h ps st = .ok st' →
      KeepO o0 st.objs → (∃ o, st.objs[ref]? = some (some o)) →
      KeepO o0 st'.objs ∧ ∃ o, st'.objs[ref]? = some (some o)
  | [], st, st', hh, hk, hs => by
    simp only [dictLoopG] at hh; cases hh; exact ⟨hk, hs⟩
  | (k, o) :: ps, st, st', hh, hk, hs => by
    simp only [dictLoopG, bind, Except.bind] at hh
    cases h1 : rd o st with
    | error e => rw [h1] at hh; cases hh
    | ok st1 =>
      rw [h1] at hh
      simp only at hh
      cases h2 : rd k st1 with
      | error e => rw [h2] at hh; cases hh
      | ok st2 =>
        rw [h2] at hh
        simp only at hh
        obtain ⟨m1, _⟩ := hrd o st st1 h1
        obtain ⟨m2, _⟩ := hrd k st1 st2 h2
        cases h3 : D.setitem st2.w r h st2.objs k o with
        | error e => rw [h3] at hh; cases hh
        | ok w' =>
          rw [h3] at hh
          exact dictLoopG_slot D r rd hrd ref h o0 ps _ st' hh (keepO_trans hk (keepO_trans m1 m2))
            (has_of_keep (keepO_trans m1 m2) hs)

theorem catchTypeErrorG_ok {σ : Type} (r : Nat) (res : Py (GState σ)) (st' : GState σ)
    (h : catchTypeErrorG r res = .ok st') : res = .ok st' := by
  unfold catchTypeErrorG at h
  split at h
  · exact h
  · split at h
    · cases r <;> cases h
    · cases h

theorem raiseInvalid_ne {α : Type} (r : Nat) (a : α) : (raiseInvalid r : Py α) ≠ .ok a := by
  intro h; cases r <;> cases h

theorem readTokenG_slot {σ : Type} (D : DictType σ) (cfg : PCfg) (r : Nat)
    (rd : Nat → GState σ → Py (GState σ)) (hrd : SlotOkG rd) (ref : Nat) (st st' : GState σ)
    (token : Nat) (fp : FP) (hlen : ref < st.objs.length) (hn : st.objs[ref]? = some none)
    (h : readTokenG D cfg r rd ref st token fp = .ok st') :
    KeepO st.objs st'.objs ∧ ∃ o, st'.objs[ref]? = some (some o) := by
  have leafEq : ∀ (fp' : FP) (o : Obj),
      (.ok (({ fp := fp', objs := st.objs, w := st.w } : GState σ).put ref (.obj o)) : Py (GState σ)) = .ok st' →
      KeepO st.objs st'.objs ∧ ∃ o, st'.objs[ref]? = some (some o) := by
    intro fp' o h; cases h
    exact ⟨keepO_set (keepO_refl _) ref hn _, _, set_has _ ref hlen _⟩
  unfold readTokenG at h
  simp only [bind, Except.bind] at h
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
    exact arrLoopG_slot rd hrd ref st.objs hn _ _ _ _ h (keepO_set (keepO_refl _) ref hn _)
      ⟨_, set_has _ ref hlen _⟩
  rw [if_neg cA] at h
  by_cases cD : token &&& 240 = 208
  · rw [if_pos cD] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    exact dictLoopG_slot D r rd hrd ref _ st.objs _ _ _ (catchTypeErrorG_ok r _ _ h)
      (keepO_set (keepO_refl _) ref hn _) ⟨_, set_has _ ref hlen _⟩
  rw [if_neg cD] at h
  exact absurd h (raiseInvalid_ne _ _)

/-- `_read_object(x)` with any `dict_type` that returns leaves an object in slot `x` and keeps
every object already read, in its slot. -/
theorem readObjG_slot {σ : Type} (D : DictType σ) (cfg : PCfg) : ∀ r, SlotOkG (readObjG D cfg r)
  | 0 => by intro x st st' h; cases h
  | r + 1 => by
    intro x st st' h
    simp only [readObjG] at h
    split at h
    · cases h
    · cases h; rename_i o ho; exact ⟨keepO_refl _, _, ho⟩
    · rename_i hx
      have hlen : x < st.objs.length := (List.getElem?_eq_some_iff.1 hx).1
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · exact readTokenG_slot D cfg r _ (readObjG_slot D cfg r) x st st' _ _ hlen hx h

theorem readTokenG_objs {σ : Type} (D : DictType σ) (cfg : PCfg) (r : Nat)
    (rd : Nat → GState σ → Py (GState σ)) (ref : Nat) (fp0 fp1 : FP) (objs : List (Option GObj))
    (w : σ) (t : Nat) (fp : FP) :
    readTokenG D cfg r rd ref ⟨fp0, objs, w⟩ t fp = readTokenG D cfg r rd ref ⟨fp1, objs, w⟩ t fp := by
  simp only [readTokenG]

theorem readObjG_closed {σ : Type} (D : DictType σ) (cfg : PCfg) (r ref : Nat) (st : GState σ) :
    readObjG D cfg (r + 1) ref st =
      match st.objs[ref]? with
      | none => .error (.indexError "list index out of range")
      | some (some _) => .ok st
      | some none =>
        let off := cfg.offsets.getD ref 0
        let B := st.fp.buf
        if 2 ^ 63 - 1 < off then .error (.overflowError "Python int too large to convert to C ssize_t")
        else if B.length ≤ off then .error (.indexError "index out of range")
        else readTokenG D cfg r (readObjG D cfg r) ref ⟨⟨B, 0⟩, st.objs, st.w⟩ (B.getD off 0)
          ⟨B, off + 1⟩ := by
  simp only [readObjG]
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
        rw [readTokenG_objs]

/-! ## `dict_type=dict`: `readObjG` with `dictD` is `readObj` -/

/-- The world of `dict_type=dict`: the items of every dict made so far, by handle. -/
abbrev DictWorld := List (List (Nat × Nat))

/-- A slot with each dict handle replaced by the dict's items. -/
def projO (w : DictWorld) : Option GObj → Option Obj
  | none => none
  | some (.obj o) => some o
  | some (.map h) => some (.dict (w.getD h []))

def projObjs (w : DictWorld) (objs : List (Option GObj)) : List (Option Obj) := objs.map (projO w)

/-- The `PState` of `PlistModel.lean` a generic state stands for. -/
def projS (g : GState DictWorld) : PState := ⟨g.fp, projObjs g.w g.objs⟩

/-- `dict_type=dict`: `dict()` (a C call: no frame, cannot fail) makes a new empty dict, and
`result[key] = value` is `dict.__setitem__` (C, no frame): `TypeError` for an unhashable key, else
`dictSet` on the dict's items, as `readObj`'s `dictLoop` does (its `modelFuel` branch included,
never taken: `readObjG_slot`). -/
def dictD : DictType DictWorld where
  new w _ := .ok (w.length, w ++ [[]])
  setitem w _ h objs k v :=
    match (projObjs w objs).getD k none with
    | some key =>
      if unhashable key then .error (.typeError "~unhashable type")
      else .ok (w.set h (dictSet (projObjs w objs) k v (w.getD h [])))
    | none => .error .modelFuel

theorem dictD_setitem (w : DictWorld) (r h : Nat) (objs : List (Option GObj)) (k v : Nat) :
    dictD.setitem w r h objs k v =
      match (projObjs w objs).getD k none with
      | some key =>
        if unhashable key then .error (.typeError "~unhashable type")
        else .ok (w.set h (dictSet (projObjs w objs) k v (w.getD h [])))
      | none => .error .modelFuel := rfl

/-- Each handle in a slot was made (`< w.length`), and no two slots hold the same handle. -/
def DInv (g : GState DictWorld) : Prop :=
  (∀ (i h : Nat), g.objs[i]? = some (some (GObj.map h)) → h < g.w.length) ∧
  (∀ (i j h : Nat), g.objs[i]? = some (some (GObj.map h)) → g.objs[j]? = some (some (GObj.map h)) → i = j)

/-- `g'` keeps `g`'s slots (length and filled slots) and the dicts `g` had made. -/
def DFrame (g g' : GState DictWorld) : Prop :=
  KeepO g.objs g'.objs ∧ g.w.length ≤ g'.w.length ∧ (∀ h, h < g.w.length → g'.w[h]? = g.w[h]?)

/-- The two readers agree from `g`: the same exception, or results related by `projS`. -/
def DSim (g : GState DictWorld) : Py (GState DictWorld) → Py PState → Prop
  | .ok g', .ok s => projS g' = s ∧ DInv g' ∧ DFrame g g'
  | .error e, .error e' => e = e'
  | _, _ => False

theorem dframe_refl (g : GState DictWorld) : DFrame g g := ⟨keepO_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem dframe_trans {a b c : GState DictWorld} (h1 : DFrame a b) (h2 : DFrame b c) : DFrame a c :=
  ⟨keepO_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1,
    fun h hh => (h2.2.2 h (Nat.lt_of_lt_of_le hh h1.2.1)).trans (h1.2.2 h hh)⟩

theorem dsim_err (g : GState DictWorld) (e : PyExc) : DSim g (.error e) (.error e) := rfl

theorem dsim_bind {α : Type} (g : GState DictWorld) (x : Py α) (f : α → Py (GState DictWorld))
    (f' : α → Py PState) (h : ∀ a, DSim g (f a) (f' a)) : DSim g (x >>= f) (x >>= f') := by
  cases x with
  | error e => exact dsim_err g e
  | ok a => exact h a

theorem dsim_seq {g0 g : GState DictWorld} {a : Py (GState DictWorld)} {b : Py PState}
    (hab : DSim g a b) (hF0 : DFrame g0 g) {f : GState DictWorld → Py (GState DictWorld)}
    {f' : PState → Py PState}
    (hf : ∀ g', DInv g' → DFrame g g' → DFrame g0 g' → DSim g0 (f g') (f' (projS g'))) :
    DSim g0 (a >>= f) (b >>= f') := by
  cases a with
  | error e =>
    cases b with
    | error e' => exact hab
    | ok _ => exact hab.elim
  | ok g' =>
    cases b with
    | error _ => exact hab.elim
    | ok s =>
      obtain ⟨hp, hI, hF⟩ := hab
      subst hp
      exact hf g' hI hF (dframe_trans hF0 hF)

theorem dsim_catch (g : GState DictWorld) (r : Nat) (a : Py (GState DictWorld)) (b : Py PState)
    (h : DSim g a b) : DSim g (catchTypeErrorG r a) (catchTypeError r b) := by
  cases a with
  | error e =>
    cases b with
    | error e' =>
      cases h
      unfold catchTypeErrorG catchTypeError
      split
      · cases r <;> rfl
      · rfl
    | ok _ => exact h.elim
  | ok g' =>
    cases b with
    | error _ => exact h.elim
    | ok s => exact h

theorem getElem?_projObjs (w : DictWorld) (objs : List (Option GObj)) (i : Nat) :
    (projObjs w objs)[i]? = (objs[i]?).map (projO w) := by
  simp [projObjs]

theorem projS_put (g : GState DictWorld) (fp : FP) (ref : Nat) (o : Obj) :
    projS ({ g with fp := fp }.put ref (.obj o)) = ({ projS g with fp := fp } : PState).put ref o := by
  simp [projS, GState.put, PState.put, projObjs, List.map_set, projO]

/-- Writing a non-dict object keeps the invariant. -/
theorem dinv_put (g : GState DictWorld) (hI : DInv g) (fp : FP) (ref : Nat) (o : Obj) :
    DInv ({ g with fp := fp }.put ref (.obj o)) := by
  have key : ∀ (i h : Nat), ({ g with fp := fp }.put ref (.obj o)).objs[i]? = some (some (GObj.map h)) →
      g.objs[i]? = some (some (GObj.map h)) := by
    intro i h hi
    simp only [GState.put] at hi
    by_cases hr : ref = i
    · subst hr
      rw [List.getElem?_set] at hi
      split at hi <;> simp_all
    · rwa [List.getElem?_set_ne hr] at hi
  exact ⟨fun i h hi => hI.1 i h (key i h hi), fun i j h hi hj => hI.2 i j h (key i h hi) (key j h hj)⟩

theorem dframe_put (g0 g : GState DictWorld) (hF : DFrame g0 g) (ref : Nat)
    (hn : g0.objs[ref]? = some none) (fp : FP) (o : GObj) : DFrame g0 ({ g with fp := fp }.put ref o) :=
  ⟨keepO_set hF.1 ref hn _, hF.2.1, hF.2.2⟩

theorem dsim_leaf (g : GState DictWorld) (hI : DInv g) (ref : Nat) (hn : g.objs[ref]? = some none)
    (fp : FP) (o : Obj) :
    DSim g (.ok ({ g with fp := fp }.put ref (.obj o)))
      (.ok (({ projS g with fp := fp } : PState).put ref o)) :=
  ⟨projS_put g fp ref o, dinv_put g hI fp ref o, dframe_put g g (dframe_refl g) ref hn fp _⟩

theorem arr_sim (rdG : Nat → GState DictWorld → Py (GState DictWorld)) (rdP : Nat → PState → Py PState)
    (hrd : ∀ x g, DInv g → DSim g (rdG x g) (rdP x (projS g))) (g0 : GState DictWorld) (ref : Nat)
    (hn0 : g0.objs[ref]? = some none) :
    ∀ (xs acc : List Nat) (g : GState DictWorld), DInv g → DFrame g0 g →
      DSim g0 (arrLoopG rdG ref acc xs g) (arrLoop rdP ref acc xs (projS g))
  | [], acc, g, hI, hF => ⟨rfl, hI, hF⟩
  | x :: xs, acc, g, hI, hF => by
    simp only [arrLoopG, arrLoop]
    refine dsim_seq (hrd x g hI) hF (fun g1 hI1 _ hF1 => ?_)
    have e := projS_put g1 g1.fp ref (.arr (acc ++ [x]))
    have e1 : ({ g1 with fp := g1.fp } : GState DictWorld) = g1 := rfl
    have e2 : ({ projS g1 with fp := g1.fp } : PState) = projS g1 := rfl
    rw [e1, e2] at e
    rw [← e]
    have hI' := dinv_put g1 hI1 g1.fp ref (.arr (acc ++ [x]))
    have hF' := dframe_put g0 g1 hF1 ref hn0 g1.fp (.obj (.arr (acc ++ [x])))
    rw [e1] at hI' hF'
    exact arr_sim rdG rdP hrd g0 ref hn0 xs (acc ++ [x]) _ hI' hF'

/-- `result[key] = value` on handle `h` changes only the slot that holds `h`. -/
theorem proj_setw (g : GState DictWorld) (hI : DInv g) (ref h : Nat)
    (hr : g.objs[ref]? = some (some (GObj.map h))) (it : List (Nat × Nat)) :
    projObjs (g.w.set h it) g.objs = (projObjs g.w g.objs).set ref (some (.dict it)) := by
  have hh : h < g.w.length := hI.1 ref h hr
  apply List.ext_getElem?
  intro i
  rw [getElem?_projObjs]
  by_cases hi : ref = i
  · subst hi
    have hl : ref < (projObjs g.w g.objs).length := by
      simp only [projObjs, List.length_map]; exact (List.getElem?_eq_some_iff.1 hr).1
    rw [hr, List.getElem?_set_self hl]
    simp [projO, List.getD_eq_getElem?_getD, List.getElem?_set_self hh]
  · rw [List.getElem?_set_ne hi, getElem?_projObjs]
    cases hx : g.objs[i]? with
    | none => rfl
    | some x =>
      cases x with
      | none => rfl
      | some y =>
        cases y with
        | obj o => rfl
        | map h' =>
          have hne : h ≠ h' := by
            rintro rfl; exact hi (hI.2 ref i h hr hx)
          simp [projO, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- `dict()` appends a fresh empty dict, whose handle goes into the empty slot `ref`. -/
theorem proj_new (g : GState DictWorld) (hI : DInv g) (ref : Nat) (fp : FP) :
    projS ⟨fp, g.objs.set ref (some (GObj.map g.w.length)), g.w ++ [[]]⟩ =
      ({ projS g with fp := fp } : PState).put ref (.dict []) := by
  simp only [projS, PState.put]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [getElem?_projObjs]
  by_cases hi : ref = i
  · subst hi
    by_cases hl : ref < g.objs.length
    · have hl' : ref < (projObjs g.w g.objs).length := by simp [projObjs, hl]
      rw [List.getElem?_set_self hl, List.getElem?_set_self hl']
      simp [projO, List.getD_eq_getElem?_getD]
    · have hl' : ¬ ref < (projObjs g.w g.objs).length := by simp [projObjs, hl]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp at hl' ⊢; omega)]
      rfl
  · rw [List.getElem?_set_ne hi, List.getElem?_set_ne hi, getElem?_projObjs]
    cases hx : g.objs[i]? with
    | none => rfl
    | some x =>
      cases x with
      | none => rfl
      | some y =>
        cases y with
        | obj o => rfl
        | map h' =>
          have hlt : h' < g.w.length := hI.1 i h' hx
          simp [projO, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

theorem dinv_new (g : GState DictWorld) (hI : DInv g) (ref : Nat) (fp : FP) :
    DInv ⟨fp, g.objs.set ref (some (GObj.map g.w.length)), g.w ++ [[]]⟩ := by
  have key : ∀ (i h : Nat), (g.objs.set ref (some (GObj.map g.w.length)))[i]? = some (some (GObj.map h)) →
      (i = ref ∧ h = g.w.length) ∨ (i ≠ ref ∧ g.objs[i]? = some (some (GObj.map h))) := by
    intro i h hi
    by_cases hr : ref = i
    · subst hr
      rw [List.getElem?_set] at hi
      left; split at hi <;> simp_all
    · right; rw [List.getElem?_set_ne hr] at hi; exact ⟨Ne.symm hr, hi⟩
  refine ⟨fun i h hi => ?_, fun i j h hi hj => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    rcases key i h hi with ⟨_, rfl⟩ | ⟨_, hg⟩
    · omega
    · have := hI.1 i h hg; omega
  · rcases key i h hi with ⟨hi1, hh⟩ | ⟨hi1, hg⟩ <;> rcases key j h hj with ⟨hj1, hh'⟩ | ⟨hj1, hg'⟩
    · rw [hi1, hj1]
    · subst hh; exact absurd (hI.1 j _ hg') (Nat.lt_irrefl _)
    · subst hh'; exact absurd (hI.1 i _ hg) (Nat.lt_irrefl _)
    · exact hI.2 i j h hg hg'

theorem dframe_new (g : GState DictWorld) (ref : Nat) (hn : g.objs[ref]? = some none) (fp : FP) :
    DFrame g ⟨fp, g.objs.set ref (some (GObj.map g.w.length)), g.w ++ [[]]⟩ :=
  ⟨keepO_set (keepO_refl _) ref hn _, by simp, fun h hh => List.getElem?_append_left hh⟩

theorem dict_sim (r : Nat) (rdG : Nat → GState DictWorld → Py (GState DictWorld))
    (rdP : Nat → PState → Py PState) (hrd : ∀ x g, DInv g → DSim g (rdG x g) (rdP x (projS g)))
    (g0 : GState DictWorld) (ref h : Nat) (hh0 : g0.w.length ≤ h) :
    ∀ (ps : List (Nat × Nat)) (items : List (Nat × Nat)) (g : GState DictWorld),
      DInv g → DFrame g0 g → g.objs[ref]? = some (some (GObj.map h)) → g.w[h]? = some items →
      DSim g0 (dictLoopG dictD r rdG h ps g) (dictLoop rdP ref items ps (projS g))
  | [], items, g, hI, hF, _, _ => ⟨rfl, hI, hF⟩
  | (k, o) :: ps, items, g, hI, hF, hr, hw => by
    simp only [dictLoopG, dictLoop]
    refine dsim_seq (hrd o g hI) hF (fun g1 hI1 hFg1 hF1 => ?_)
    refine dsim_seq (hrd k g1 hI1) hF1 (fun g2 hI2 hFg2 hF2 => ?_)
    have hFg : DFrame g g2 := dframe_trans hFg1 hFg2
    have hr2 : g2.objs[ref]? = some (some (GObj.map h)) := hFg.1.2 ref _ hr
    have hhl : h < g.w.length := hI.1 ref h hr
    have hw2 : g2.w[h]? = some items := (hFg.2.2 h hhl).trans hw
    have hgd : g2.w.getD h [] = items := by simp [List.getD_eq_getElem?_getD, hw2]
    have hpo : (projS g2).objs = projObjs g2.w g2.objs := rfl
    rw [dictD_setitem, hpo, hgd]
    cases hk : (projObjs g2.w g2.objs).getD k none with
    | none => exact dsim_err _ _
    | some key =>
      by_cases hu : unhashable key = true
      · simp only [hu, ite_true]; exact dsim_err _ _
      · simp only [hu]
        have hl2 : h < g2.w.length := hI2.1 ref h hr2
        have e : projS { g2 with w := g2.w.set h (dictSet (projObjs g2.w g2.objs) k o items) } =
            (projS g2).put ref (.dict (dictSet (projObjs g2.w g2.objs) k o items)) := by
          simp only [projS, PState.put]
          rw [proj_setw g2 hI2 ref h hr2]
        rw [← e]
        generalize hit : dictSet (projObjs g2.w g2.objs) k o items = it
        have hI3 : DInv { g2 with w := g2.w.set h it } :=
          ⟨fun i h' hi => by simp only [List.length_set]; exact hI2.1 i h' hi, hI2.2⟩
        have hF3 : DFrame g0 { g2 with w := g2.w.set h it } := by
          refine ⟨hF2.1, by simp only [List.length_set]; exact hF2.2.1, fun h' hh' => ?_⟩
          have hne : h ≠ h' := by omega
          simp only [List.getElem?_set_ne hne]; exact hF2.2.2 h' hh'
        have hw3 : ({ g2 with w := g2.w.set h it } : GState DictWorld).w[h]? = some it := by
          simp [List.getElem?_set_self hl2]
        exact dict_sim r rdG rdP hrd g0 ref h hh0 ps it _ hI3 hF3 hr2 hw3

theorem arr_start (rdG : Nat → GState DictWorld → Py (GState DictWorld)) (rdP : Nat → PState → Py PState)
    (hrd : ∀ x g, DInv g → DSim g (rdG x g) (rdP x (projS g))) (ref : Nat) (g : GState DictWorld)
    (hI : DInv g) (hn : g.objs[ref]? = some none) (fp : FP) (refs : List Nat) :
    DSim g (arrLoopG rdG ref [] refs ({ g with fp := fp }.put ref (.obj (.arr []))))
      (arrLoop rdP ref [] refs (({ projS g with fp := fp } : PState).put ref (.arr []))) := by
  have e := projS_put g fp ref (.arr [])
  have := arr_sim rdG rdP hrd g ref hn refs [] ({ g with fp := fp }.put ref (.obj (.arr [])))
    (dinv_put g hI fp ref (.arr [])) (dframe_put g g (dframe_refl g) ref hn fp (.obj (.arr [])))
  rw [e] at this
  exact this

theorem dict_start (r : Nat) (rdG : Nat → GState DictWorld → Py (GState DictWorld))
    (rdP : Nat → PState → Py PState) (hrd : ∀ x g, DInv g → DSim g (rdG x g) (rdP x (projS g)))
    (ref : Nat) (g : GState DictWorld) (hI : DInv g) (hn : g.objs[ref]? = some none) (fp : FP)
    (ps : List (Nat × Nat)) :
    DSim g (catchTypeErrorG r (dictLoopG dictD r rdG g.w.length ps
        ⟨fp, g.objs.set ref (some (GObj.map g.w.length)), g.w ++ [[]]⟩))
      (catchTypeError r (dictLoop rdP ref [] ps (({ projS g with fp := fp } : PState).put ref (.dict [])))) := by
  apply dsim_catch
  rw [← proj_new g hI ref fp]
  have hl : ref < g.objs.length := (List.getElem?_eq_some_iff.1 hn).1
  exact dict_sim r rdG rdP hrd g ref _ (Nat.le_refl _) ps [] _ (dinv_new g hI ref fp)
    (dframe_new g ref hn fp) (by simp [hl]) (by simp)

theorem dictD_new (w : DictWorld) (r : Nat) : dictD.new w r = .ok (w.length, w ++ [[]]) := rfl

/-- Every token: the generic reader with `dictD` and `readToken` agree, given that the
recursive calls agree. -/
theorem tok_sim (cfg : PCfg) (r : Nat) (rdG : Nat → GState DictWorld → Py (GState DictWorld))
    (rdP : Nat → PState → Py PState) (hrd : ∀ x g, DInv g → DSim g (rdG x g) (rdP x (projS g)))
    (ref : Nat) (g : GState DictWorld) (hI : DInv g) (hn : g.objs[ref]? = some none) (t : Nat)
    (fp : FP) :
    DSim g (readTokenG dictD cfg r rdG ref g t fp) (readToken cfg r rdP ref (projS g) t fp) := by
  have leaf := dsim_leaf g hI ref hn
  unfold readTokenG readToken
  simp only [bind, Except.bind, dictD_new]
  by_cases c0 : t = 0
  · rw [if_pos c0, if_pos c0]; exact leaf _ _
  rw [if_neg c0, if_neg c0]
  by_cases c8 : t = 8
  · rw [if_pos c8, if_pos c8]; exact leaf _ _
  rw [if_neg c8, if_neg c8]
  by_cases c9 : t = 9
  · rw [if_pos c9, if_pos c9]; exact leaf _ _
  rw [if_neg c9, if_neg c9]
  by_cases c15 : t = 15
  · rw [if_pos c15, if_pos c15]; exact leaf _ _
  rw [if_neg c15, if_neg c15]
  by_cases c1 : t &&& 240 = 16
  · rw [if_pos c1, if_pos c1]; exact leaf _ _
  rw [if_neg c1, if_neg c1]
  by_cases c22 : t = 34
  · rw [if_pos c22, if_pos c22]
    repeat' (first | exact leaf _ _ | exact dsim_err _ _ | split)
  rw [if_neg c22, if_neg c22]
  by_cases c23 : t = 35
  · rw [if_pos c23, if_pos c23]
    repeat' (first | exact leaf _ _ | exact dsim_err _ _ | split)
  rw [if_neg c23, if_neg c23]
  by_cases c33 : t = 51
  · rw [if_pos c33, if_pos c33]
    repeat' (first | exact leaf _ _ | exact dsim_err _ _ | split)
  rw [if_neg c33, if_neg c33]
  by_cases c4 : t &&& 240 = 64
  · rw [if_pos c4, if_pos c4]
    repeat' (first | exact leaf _ _ | exact dsim_err _ _ | split)
  rw [if_neg c4, if_neg c4]
  by_cases c5 : t &&& 240 = 80
  · rw [if_pos c5, if_pos c5]
    repeat' (first | exact leaf _ _ | exact dsim_err _ _ | split)
  rw [if_neg c5, if_neg c5]
  by_cases c6 : t &&& 240 = 96
  · rw [if_pos c6, if_pos c6]
    repeat' (first | exact leaf _ _ | exact dsim_err _ _ | split)
  rw [if_neg c6, if_neg c6]
  by_cases c8' : t &&& 240 = 128
  · rw [if_pos c8', if_pos c8']
    repeat' (first | exact leaf _ _ | exact dsim_err _ _ | split)
  rw [if_neg c8', if_neg c8']
  by_cases cA : t &&& 240 = 160
  · rw [if_pos cA, if_pos cA]
    repeat' (first | exact arr_start rdG rdP hrd ref g hI hn _ _ | exact dsim_err _ _ | split)
  rw [if_neg cA, if_neg cA]
  by_cases cD : t &&& 240 = 208
  · rw [if_pos cD, if_pos cD]
    repeat' (first | exact dict_start r rdG rdP hrd ref g hI hn _ _ | exact dsim_err _ _ | split)
  rw [if_neg cD, if_neg cD]
  cases r <;> exact dsim_err _ _

/-- `_read_object` with `dict_type=dict` (`readObjG dictD`) and `readObj` agree on every input
whose handles are made and distinct (`DInv`): the same exception, or states related by
`projS`. -/
theorem readObjG_sim (cfg : PCfg) : ∀ (r ref : Nat) (g : GState DictWorld), DInv g →
    DSim g (readObjG dictD cfg r ref g) (readObj cfg r ref (projS g))
  | 0, _, _, _ => rfl
  | r + 1, ref, g, hI => by
    have hget : (projS g).objs[ref]? = (g.objs[ref]?).map (projO g.w) := getElem?_projObjs _ _ _
    simp only [readObjG, readObj]
    rw [hget]
    cases hs : g.objs[ref]? with
    | none => exact dsim_err _ _
    | some o =>
      cases o with
      | some x =>
        cases x with
        | obj o => exact ⟨rfl, hI, dframe_refl g⟩
        | map h => exact ⟨rfl, hI, dframe_refl g⟩
      | none =>
        simp only [Option.map, projO]
        have hfp : (projS g).fp = g.fp := rfl
        rw [hfp]
        apply dsim_bind
        intro fp
        cases hq : (fp.read 1).fst with
        | nil => exact dsim_err _ _
        | cons t _ => exact tok_sim cfg r _ _ (fun x g hI => readObjG_sim cfg r x g hI) ref g hI hs _ _

/-- `_read_object` with `dict_type=dict` is `readObj`: mapping each dict handle to its items, the
generic reader returns what `readObj` returns, from any state whose handles are made and
distinct. -/
theorem readObjG_dict (cfg : PCfg) (r ref : Nat) (g : GState DictWorld) (hI : DInv g) :
    Except.map projS (readObjG dictD cfg r ref g) = readObj cfg r ref (projS g) := by
  have h := readObjG_sim cfg r ref g hI
  revert h
  cases readObjG dictD cfg r ref g <;> cases readObj cfg r ref (projS g) <;>
    intro h <;> simp only [DSim] at h
  all_goals first | (subst h; rfl) | exact h.elim | (rw [← h.1]; rfl)

/-- `parse`'s result with each dict handle replaced by its items. -/
def projRes (x : ResG DictWorld) : Res := ⟨projObjs x.w x.objs, x.root⟩

theorem map_bind_ok {α β γ : Type} (x : Py α) (k : α → Py β) (f : β → γ) :
    Except.map f (x >>= k) = x >>= fun a => Except.map f (k a) := by
  cases x <;> rfl

theorem parseBodyG_dict (r : Nat) (aware : Bool) (buf : List Nat) :
    Except.map projRes (parseBodyG dictD r aware buf []) = parseBody r aware buf := by
  simp only [parseBodyG, parseBody]
  split
  · cases r <;> rfl
  · rw [map_bind_ok]
    congr 1
    funext fp
    rw [map_bind_ok]
    congr 1
    funext ofp
    obtain ⟨offsets, fp2⟩ := ofp
    simp only
    rw [map_bind_ok]
    have e : (⟨fp2, List.replicate (Trailer.ofBytes (FP.read (FP.seekEnd ⟨buf, 0⟩ 32) 32).1).numObjects none⟩ : PState) =
        projS ⟨fp2, List.replicate (Trailer.ofBytes (FP.read (FP.seekEnd ⟨buf, 0⟩ 32) 32).1).numObjects none, []⟩ := by
      simp [projS, projObjs, List.map_replicate, projO]
    rw [e, ← readObjG_dict _ _ _ _ ⟨fun i h hi => by simp_all [List.getElem?_replicate],
      fun i j h hi => by simp_all [List.getElem?_replicate]⟩]
    cases readObjG dictD _ _ _ _ <;> rfl

/-- `p.parse(BytesIO(buf))` for a parser made with `dict_type=dict` is `parseR`. -/
theorem parseG_dict (r : Nat) (aware : Bool) (buf : List Nat) :
    Except.map projRes (parseG ⟨dictD, aware⟩ r buf []) = parseR r aware buf := by
  simp only [parseG, parseR]
  cases r with
  | zero => rfl
  | succ r =>
    simp only [call]
    have h := parseBodyG_dict r aware buf
    revert h
    cases parseBodyG dictD r aware buf [] <;> cases parseBody r aware buf <;> intro h <;>
      simp only [Except.map] at h
    · cases h
      simp only
      split
      · cases r <;> rfl
      · rfl
    · cases h
    · cases h
    · cases h; rfl

/-! ## The statement -/

/-- `_BinaryPlistParser._read_object(ref)`, :547-644, with the parser's `self._dict_type` any
`dict_type` `D` (any callable, fallible, with a world it may change) and any behaviour of the
recursive call:
1. every token as `ReadTokenAllG` states: the leaves (none of which calls `dict_type` or changes
   its world), the 0x33 date in closed form, `_get_size`/`_read`/`_read_refs` and their
   exceptions, the array storing itself before its elements, and the dict token: both ref lists,
   then `self._dict_type()` exactly once (its exception propagating), the object it returned
   stored in slot `ref` before any element is read (so a cycle ends at the cache), then per pair
   in order the value read, the key read, `result[key] = value` on that object; a `TypeError` of
   the loop becomes `InvalidFileException()`; an unknown token `InvalidFileException()`;
2. `RecursionError` without a frame; `IndexError('list index out of range')` for `ref` outside
   `self._objects`; the cached object (`self._objects` and the file untouched) when the slot is
   filled; else the seek (`OverflowError` past `PY_SSIZE_T_MAX`), the token byte (`IndexError` at
   the end of the file), and the token, with `_read_object` itself as the recursive call;
3. a call that returns leaves an object in slot `ref` and keeps every object already read, the
   same object in the same slot;
4. with `dict_type=dict` (`dictD`: `dict()` makes an empty dict, `dict.__setitem__` refuses an
   unhashable key with `TypeError`), mapping each dict to its items, the reader is `readObj`
   (from any state whose handles are made and distinct, a type invariant: `parse` starts with
   every slot empty), and `parse` with it is `parseR`; so `ReadObjectSpecDict` (every token of
   `readObj`, its slot invariant) and every statement about `parseR` and `loadR` hold of
   `_read_object` with `dict_type=dict`. -/
def ReadObjectSpec : Prop :=
  ReadTokenAllG ∧
  (∀ {σ : Type} (D : DictType σ) (cfg : PCfg) (ref : Nat) (st : GState σ),
    readObjG D cfg 0 ref st = .error recErr) ∧
  (∀ {σ : Type} (D : DictType σ) (cfg : PCfg) (r ref : Nat) (st : GState σ),
    readObjG D cfg (r + 1) ref st =
      match st.objs[ref]? with
      | none => .error (.indexError "list index out of range")
      | some (some _) => .ok st
      | some none =>
        let off := cfg.offsets.getD ref 0
        let B := st.fp.buf
        if 2 ^ 63 - 1 < off then .error (.overflowError "Python int too large to convert to C ssize_t")
        else if B.length ≤ off then .error (.indexError "index out of range")
        else readTokenG D cfg r (readObjG D cfg r) ref ⟨⟨B, 0⟩, st.objs, st.w⟩ (B.getD off 0)
          ⟨B, off + 1⟩) ∧
  (∀ {σ : Type} (D : DictType σ) (cfg : PCfg) (r x : Nat) (st st' : GState σ),
    readObjG D cfg r x st = .ok st' →
    st'.objs.length = st.objs.length ∧
    (∀ (i : Nat) (o : GObj), st.objs[i]? = some (some o) → st'.objs[i]? = some (some o)) ∧
    ∃ o, st'.objs[x]? = some (some o)) ∧
  (∀ (cfg : PCfg) (r ref : Nat) (g : GState DictWorld), DInv g →
    Except.map projS (readObjG dictD cfg r ref g) = readObj cfg r ref (projS g)) ∧
  (∀ (r : Nat) (aware : Bool) (buf : List Nat),
    Except.map projRes (parseG ⟨dictD, aware⟩ r buf []) = parseR r aware buf) ∧
  ReadObjectSpecDict

theorem readObjectSpec_proven : ReadObjectSpec :=
  ⟨readTokenAllG_proven, fun _ _ _ _ => rfl, fun D cfg r ref st => readObjG_closed D cfg r ref st,
    fun D cfg r x st st' h => by
      obtain ⟨⟨hl, hk⟩, hs⟩ := readObjG_slot D cfg r x st st' h
      exact ⟨hl, hk, hs⟩,
    readObjG_dict, parseG_dict, readObjectSpecDict_proven⟩

end PyLean.TextLibs.Plist
