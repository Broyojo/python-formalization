import PyLean.BytesObj.Bytes.SearchProps
import PyLean.BytesObj.Bytes.HeapProps2

/-!
`bytearray.find`, `rfind`, `index`, `rindex`, `count`, `in`, `startswith` and `endswith` are the
functions of Objects/bytes_methods.c on the contents (`Search.lean`), for every argument that can
refuse: a buffer request or an `__index__` that raises.

Scope: the methods of the arguments run no statement that touches the bytearray searched
(`Arg.Quiet`). An argument that is the bytearray itself is included.
-/

namespace PyLean.BytesObj.Bytes.Search

open PyLean PyLean.StrSearch PyLean.BytesObj.Bytes

/-- No method of the argument that these functions call touches the bytearray. (`__len__` of a `bytes`
subclass and `__next__` are not called.) -/
def Arg.Quiet : Arg → Prop
  | .idx acts _ => acts = []
  | .buf acts _ rel => acts = [] ∧ rel = []
  | _ => True

/-- The argument as the C code sees it; `s` is the contents of the bytearray searched. -/
def ofArg (s : Seq) : Arg → SArg
  | .obj o => { typeName := o.typeName,
                bytesVal := match o with | .bytes t => some t | _ => none,
                index := o.index?, buffer := o.buffer?.map .ok }
  | .idx _ r => { typeName := "RIdx", index := some r }
  | .buf _ r _ => { typeName := "RBuf", buffer := some r }
  | .slen _ _ t => { typeName := "RLen", bytesVal := some t, buffer := some (.ok t) }
  | .it .. => { typeName := "RIt" }
  | .me => { typeName := "bytearray", buffer := some (.ok s) }

def ofAffix (s : Seq) : AffixArg → Affixes
  | .one a => .one (ofArg s a)
  | .tuple items => .tuple (items.map (ofArg s))

def AffixArg.Quiet : AffixArg → Prop
  | .one a => Arg.Quiet a
  | .tuple items => ∀ a ∈ items, Arg.Quiet a

/-- The eight methods of `bytearray` give the C function's result on the contents and leave the
object as it was. `Inv` is the invariant that the views held are exports. -/
def BaSearchSpec : Prop :=
  ∀ (h : H), Inv h → ∀ (st en : Option Int),
    (∀ a : Arg, Arg.Quiet a →
      baFindE cRead a (bnd st) (bnd en) true h =
        ((pyBytesFind h.ba.seq (ofArg h.ba.seq a) (argStart st) (argEnd en)).1, h) ∧
      baFindE cRead a (bnd st) (bnd en) false h =
        ((pyBytesRfind h.ba.seq (ofArg h.ba.seq a) (argStart st) (argEnd en)).1, h) ∧
      baIndexE cRead a (bnd st) (bnd en) true h =
        ((pyBytesIndex h.ba.seq (ofArg h.ba.seq a) (argStart st) (argEnd en)).1, h) ∧
      baIndexE cRead a (bnd st) (bnd en) false h =
        ((pyBytesRindex h.ba.seq (ofArg h.ba.seq a) (argStart st) (argEnd en)).1, h) ∧
      baCountE cRead a (bnd st) (bnd en) h =
        ((pyBytesCount h.ba.seq (ofArg h.ba.seq a) (argStart st) (argEnd en)).1, h) ∧
      baContainsE cRead a h = ((pyBytesContains h.ba.seq (ofArg h.ba.seq a)).1, h)) ∧
    (∀ x : AffixArg, AffixArg.Quiet x →
      baTailmatchE cRead "startswith" x (bnd st) (bnd en) false h =
        ((pyBytesStartswith h.ba.seq (ofAffix h.ba.seq x) (argStart st) (argEnd en)).1, h) ∧
      baTailmatchE cRead "endswith" x (bnd st) (bnd en) true h =
        ((pyBytesEndswith h.ba.seq (ofAffix h.ba.seq x) (argStart st) (argEnd en)).1, h))

theorem name_ofArg (s : Seq) (a : Arg) : (ofArg s a).typeName = a.typeName := by
  cases a <;> rfl

theorem obj_cut (o : Obj) : cut 100 o.typeName = o.typeName ∧ cut 200 o.typeName = o.typeName := by
  cases o <;> simp only [Obj.typeName] <;> decide +kernel

theorem arg_cut (a : Arg) : cut 100 a.typeName = a.typeName ∧ cut 200 a.typeName = a.typeName := by
  cases a with
  | obj o => exact obj_cut o
  | _ => simp only [Arg.typeName]; decide +kernel

/-- What the buffer request on a quiet argument gives, and that a view got is read and released. -/
theorem getBuf_quiet (a : Arg) (q : Arg.Quiet a) (h : H) :
    match (ofArg h.ba.seq a).buffer with
    | none => a.bufferCheck = false ∧
        getBufE a h = (.error (.typeError
          ("a bytes-like object is required, not '" ++ cut 100 (ofArg h.ba.seq a).typeName ++ "'")), h)
    | some (.error e) => a.bufferCheck = true ∧ getBufE a h = (.error e, h)
    | some (.ok t) => a.bufferCheck = true ∧ ∃ b h2, getBufE a h = (.ok b, h2) ∧
        h2.gen = h.gen ∧ h2.kept = h.kept ∧ h.ba.exports ≤ h2.ba.exports ∧ h2.ptr = h.ptr ∧
        h2.ba.seq = h.ba.seq ∧ h2.ba.size = h.ba.size ∧
        b.read h2 = (.ok t, h2) ∧ b.rel h2 = (.ok (), h) := by
  rw [name_ofArg, (arg_cut a).1]
  cases a with
  | obj o =>
    simp only [ofArg]
    cases hb : o.buffer? with
    | none => exact ⟨by simp [Arg.bufferCheck, hb], getBuf_obj_none o hb h⟩
    | some t =>
      exact ⟨by simp [Arg.bufferCheck, hb], _, h, getBuf_obj o t hb h, rfl, rfl, Nat.le_refl _, rfl, rfl,
        rfl, rfl, rfl⟩
  | idx acts r => exact ⟨rfl, rfl⟩
  | buf acts r rel =>
    obtain ⟨rfl, rfl⟩ := q
    cases r with
    | error e => exact ⟨rfl, rfl⟩
    | ok t => exact ⟨rfl, _, h, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩
  | slen acts r t => exact ⟨rfl, _, h, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl⟩
  | it s f e => exact ⟨rfl, rfl⟩
  | me =>
    refine ⟨rfl, _, _, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_⟩
    · simp [baGetBuffer]
    · have := read_same h { h with ba := baGetBuffer h.ba } ⟨rfl, rfl, rfl, rfl⟩
      simp only [Buf.read, readE_app, this]
      rfl
    · simp only [exportsDown, E.modify_app]
      rw [release_get]

theorem index_quiet (a : Arg) (q : Arg.Quiet a) (s : Seq) (h : H) :
    asSsizeE none a h = ((asSsizeNull (ofArg s a)).1, h) ∧
      a.indexCheck = (ofArg s a).index.isSome := by
  cases a with
  | obj o =>
    refine ⟨?_, rfl⟩
    simp only [asSsizeE, indexE, asSsizeNull, ofArg, (obj_cut o).2]
    cases o.index? with
    | none => rfl
    | some r => cases r <;> rfl
  | idx acts r =>
    have q' : acts = [] := q
    subst q'
    cases r <;> exact ⟨rfl, rfl⟩
  | _ =>
    refine ⟨?_, rfl⟩
    simp only [asSsizeE, indexE, asSsizeNull, E.bind_app, E.throw_app, name_ofArg, (arg_cut _).2]
    rfl

/-- `parse_args_finds_byte` on a quiet argument. -/
theorem parse_quiet (n : String) (a : Arg) (q : Arg.Quiet a) (h : H) :
    parseFindsByteE a h =
      (match (parseArgsFindsByte n (ofArg h.ba.seq a)).1 with
        | .ok .keep => .ok (.obj a)
        | .ok (.byte c) => .ok (.byte (c : Int))
        | .error e => .error e, h) := by
  have hb : a.bufferCheck = (ofArg h.ba.seq a).buffer.isSome := by
    have := getBuf_quiet a q h
    cases hx : (ofArg h.ba.seq a).buffer with
    | none => rw [hx] at this; exact this.1
    | some r => rw [hx] at this; cases r <;> exact this.1
  obtain ⟨h1, h2⟩ := index_quiet a q h.ba.seq h
  have hn : a.typeName = cut 200 (ofArg h.ba.seq a).typeName := by rw [name_ofArg, (arg_cut a).2]
  unfold parseFindsByteE parseArgsFindsByte
  rw [hb, h2]
  cases (ofArg h.ba.seq a).buffer.isSome with
  | true => rfl
  | false =>
    cases hi : (ofArg h.ba.seq a).index.isSome with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, E.throw_app, Tr.raise_eq, E.bind_app, hn]
      rfl
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, E.bind_app, h1]
      rcases asSsizeNull (ofArg h.ba.seq a) with ⟨r, t⟩
      cases r with
      | error e => rfl
      | ok v =>
        simp only [Tr.bind_ok]
        by_cases hv : v < 0 ∨ v > 255
        · simp only [hv, ↓reduceIte]; rfl
        · simp only [hv, ↓reduceIte, E.pure_app, Tr.pure_eq]
          have : ((v.toNat : Nat) : Int) = v := by omega
          rw [this]

theorem live (h h2 : H) (hp : Pinned h) (_ : h2.gen = h.gen) (e2 : h2.kept = h.kept)
    (e3 : h.ba.exports ≤ h2.ba.exports) (e4 : h2.ptr = h.ptr) (e5 : h2.ba.seq = h.ba.seq)
    (e6 : h2.ba.size = h.ba.size) : cRead h.ptr h.ba.size h2 = (.ok h.ba.seq, h2) := by
  have hp2 : Pinned h2 := by unfold Pinned at hp ⊢; omega
  have := readE_live h2 h2 (Ok.refl _ hp2)
  rw [cRead, ← e4, ← e6, this, curSeq, e5]

theorem parse_byte_lt (n : String) (x : SArg) (c : Nat) (t : List Ev)
    (h : parseArgsFindsByte n x = (.ok (.byte c), t)) : c < 256 := by
  have hs := parseArgsSpec_proven n x
  cases hb : x.buffer with
  | some r => rw [hs.1 (by simp [hb])] at h; cases h
  | none =>
    obtain ⟨h1, h2, h3⟩ := hs.2 hb
    cases hi : x.index with
    | none => obtain ⟨_, _, e⟩ := h3 hi; rw [e] at h; cases h
    | some r =>
      cases r with
      | error e => rw [h2 e hi] at h; cases h
      | ok v =>
        by_cases hv : v < 0 ∨ 256 ≤ v
        · rw [(h1 v hi).2 hv] at h; cases h
        · rw [(h1 v hi).1 v.toNat (by omega) (by omega)] at h
          cases h; omega

theorem parse_keep_buf (n : String) (x : SArg) (t : List Ev)
    (h : parseArgsFindsByte n x = (.ok .keep, t)) : x.buffer ≠ none := by
  intro hb
  obtain ⟨h1, h2, h3⟩ := (parseArgsSpec_proven n x).2 hb
  cases hi : x.index with
  | none => obtain ⟨_, _, e⟩ := h3 hi; rw [e] at h; cases h
  | some r =>
    cases r with
    | error e => rw [h2 e hi] at h; cases h
    | ok v =>
      by_cases hv : v < 0 ∨ 256 ≤ v
      · rw [(h1 v hi).2 hv] at h; cases h
      · rw [(h1 v hi).1 v.toNat (by omega) (by omega)] at h; cases h

theorem bfi_buf (s t : Seq) (st en : Int) (fwd : Bool) :
    bytesFindInternal s (.buf t) st en fwd = .ok (findRes s t st en fwd) := by
  have : ∃ r, bytesFindInternal s (.buf t) st en fwd = .ok r := by
    simp only [bytesFindInternal, parseFindsByte, bind, Except.bind, pure, Except.pure]
    repeat' split
    all_goals exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := this
  simp only [findRes, hr]

theorem bfi_byte (s : Seq) (c : Nat) (hc : c < 256) (st en : Int) (fwd : Bool) :
    bytesFindInternal s (.byte c) st en fwd = .ok (findRes s [c] st en fwd) := by
  rw [← bfi_buf]
  unfold bytesFindInternal
  rw [BytesObj.Bytes.parse_byte c hc]
  rfl

theorem findInternal_quiet (n : String) (a : Arg) (q : Arg.Quiet a) (h : H) (hp : Pinned h) (st en dir : Int) :
    findInternalE cRead h.ptr h.ba.size a st en (decide (dir > 0)) h =
      ((findInternal h.ba.seq n (ofArg h.ba.seq a) st en dir).1, h) := by
  unfold findInternalE
  simp only [E.bind_app, parse_quiet n a q h]
  rcases hx : parseArgsFindsByte n (ofArg h.ba.seq a) with ⟨r, t⟩
  cases r with
  | error e => rw [findInternal_err _ _ _ _ _ _ _ _ hx]
  | ok p =>
    cases p with
    | byte c =>
      have hc := parse_byte_lt n _ c t hx
      simp only [E.bind_app, live h h hp rfl rfl (Nat.le_refl _) rfl rfl rfl, E.lift_app, bfi_byte _ c hc]
      rw [← findBody_eq]
      simp only [findInternal, hx, needle, releaseIf, Tr.bind_ok, Tr.pure_eq]
    | keep =>
      have hb := parse_keep_buf n _ t hx
      have hg := getBuf_quiet a q h
      cases hy : (ofArg h.ba.seq a).buffer with
      | none => exact absurd hy hb
      | some r =>
        rw [hy] at hg
        cases r with
        | error e =>
          rw [findInternal_buf_err _ _ _ e _ _ _ hy]
          simp only [E.bind_app, hg.2]
        | ok u =>
          obtain ⟨_, b, h2, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
          rw [findInternal_buf _ _ _ u _ _ _ hy]
          simp only [E.bind_app, g1, live h h2 hp g2 g3 g4 g5 g6 g7, g8, g9, E.lift_app, bfi_buf]

theorem bc_buf (s t : Seq) (st en : Int) :
    bytesCount s (.buf t) (some st) (some en) = .ok (countRes s t (clampSsize st) (clampSsize en)) := rfl

theorem count_quiet (a : Arg) (q : Arg.Quiet a) (h : H) (hp : Pinned h) (st en : Option Int) :
    countE cRead h.ptr h.ba.size a (argStart st) (argEnd en) h =
      ((pyBytesCount h.ba.seq (ofArg h.ba.seq a) (argStart st) (argEnd en)).1, h) := by
  have e1 : clampSsize (argStart st) = argStart st := argStart_idem st
  have e2 : clampSsize (argEnd en) = argEnd en := argEnd_idem en
  unfold countE
  simp only [E.bind_app, parse_quiet "count" a q h]
  rcases hx : parseArgsFindsByte "count" (ofArg h.ba.seq a) with ⟨r, t⟩
  cases r with
  | error e => rw [count_err _ _ _ _ _ _ hx]
  | ok p =>
    cases p with
    | byte c =>
      have hc := parse_byte_lt "count" _ c t hx
      have hb : bytesCount h.ba.seq (.byte c) (some (argStart st)) (some (argEnd en)) =
          bytesCount h.ba.seq (.buf [c]) (some (argStart st)) (some (argEnd en)) := by
        unfold bytesCount
        rw [BytesObj.Bytes.parse_byte c hc]
        rfl
      simp only [E.bind_app, live h h hp rfl rfl (Nat.le_refl _) rfl rfl rfl, E.lift_app, hb, bc_buf, e1, e2]
      simp only [pyBytesCount, hx, needle, releaseIf, Tr.bind_ok, Tr.pure_eq, countRes]
    | keep =>
      have hb := parse_keep_buf "count" _ t hx
      have hg := getBuf_quiet a q h
      cases hy : (ofArg h.ba.seq a).buffer with
      | none => exact absurd hy hb
      | some r =>
        rw [hy] at hg
        cases r with
        | error e =>
          rw [count_buf_err _ _ e _ _ hy]
          simp only [E.bind_app, hg.2]
        | ok u =>
          obtain ⟨_, b, h2, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
          rw [count_buf _ _ u _ _ hy]
          simp only [E.bind_app, g1, live h h2 hp g2 g3 g4 g5 g6 g7, g8, g9, E.lift_app, bc_buf, e1, e2]

theorem contains_quiet (a : Arg) (q : Arg.Quiet a) (h : H) (hi : Inv h) :
    baContainsE cRead a h = ((pyBytesContains h.ba.seq (ofArg h.ba.seq a)).1, h) := by
  unfold baContainsE
  apply withBuffer_seq h hi
  intro h1 e1
  have hp : Pinned h1 := by rw [e1]; exact pinned_up h hi
  have hs : h.ba.seq = h1.ba.seq := by rw [e1]; rfl
  rw [hs]
  clear hs e1
  simp only [E.bind_app, E.attempt_app, (index_quiet a q h1.ba.seq h1).1, pyBytesContains, Tr.attempt_eq,
    Tr.bind_ok]
  cases (asSsizeNull (ofArg h1.ba.seq a)).1 with
  | ok v =>
    by_cases hv : v < 0 ∨ v ≥ 256
    · simp only [hv, ↓reduceIte]; rfl
    · simp only [hv, ↓reduceIte, E.bind_app, live h1 h1 hp rfl rfl (Nat.le_refl _) rfl rfl rfl, E.pure_app,
        Tr.pure_eq]
  | error e =>
    have hg := getBuf_quiet a q h1
    cases hy : (ofArg h1.ba.seq a).buffer with
    | none =>
      rw [hy] at hg
      simp only [E.bind_app, hg.2, getBuffer, hy, Tr.bind_error]
    | some r =>
      rw [hy] at hg
      cases r with
      | error e => simp only [E.bind_app, hg.2, getBuffer, hy, Tr.bind_error]
      | ok u =>
        obtain ⟨_, b, h2, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
        simp only [E.bind_app, g1, live h1 h2 hp g2 g3 g4 g5 g6 g7, g8, g9, E.pure_app, getBuffer, hy,
          Tr.bind_ok, release, Tr.pure_eq]

theorem tailmatch_quiet (a : Arg) (q : Arg.Quiet a) (h : H) (hp : Pinned h) (st en dir : Int) :
    tailmatchE cRead h.ptr h.ba.size a st en (decide (dir ≥ 0)) h =
      ((tailmatch h.ba.seq (ofArg h.ba.seq a) st en dir).1, h) := by
  have hg := getBuf_quiet a q h
  have hv : ∀ t, (ofArg h.ba.seq a).bytesVal = some t → (ofArg h.ba.seq a).buffer = some (.ok t) := by
    intro t ht
    cases a with
    | obj o => cases o <;> simp_all [ofArg, Obj.buffer?]
    | _ => simp_all [ofArg]
  unfold tailmatchE tailmatch
  cases hy : (ofArg h.ba.seq a).buffer with
  | none =>
    rw [hy] at hg
    cases hz : (ofArg h.ba.seq a).bytesVal with
    | some t => rw [hv t hz] at hy; cases hy
    | none => simp only [E.bind_app, hg.2, getBuffer, hy, Tr.bind_error]
  | some r =>
    rw [hy] at hg
    cases r with
    | error e =>
      cases hz : (ofArg h.ba.seq a).bytesVal with
      | some t => rw [hv t hz] at hy; cases hy
      | none => simp only [E.bind_app, hg.2, getBuffer, hy, Tr.bind_error]
    | ok u =>
      obtain ⟨_, b, h2, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
      simp only [E.bind_app, g1, live h h2 hp g2 g3 g4 g5 g6 g7, g8, g9, E.pure_app]
      cases hz : (ofArg h.ba.seq a).bytesVal with
      | some t => rw [hv t hz] at hy; cases hy; rfl
      | none => simp only [getBuffer, hy, Tr.bind_ok, release, Tr.pure_eq]

theorem tailLoop_quiet (items : List Arg) (q : ∀ a ∈ items, Arg.Quiet a) (h : H) (hp : Pinned h)
    (st en dir : Int) :
    tailLoopE cRead h.ptr h.ba.size st en (decide (dir ≥ 0)) items h =
      ((tailLoop h.ba.seq st en dir (items.map (ofArg h.ba.seq))).1, h) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    have ih := ih fun b hb => q b (List.mem_cons_of_mem _ hb)
    simp only [tailLoopE, List.map_cons, tailLoop, E.bind_app,
      tailmatch_quiet a (q a List.mem_cons_self) h hp st en dir]
    rcases tailmatch h.ba.seq (ofArg h.ba.seq a) st en dir with ⟨r, t⟩
    cases r with
    | error e => rfl
    | ok b => cases b with
      | true => rfl
      | false => simpa only [Tr.bind_ok, Bool.false_eq_true, ↓reduceIte] using ih

theorem affix_quiet (fname : String) (x : AffixArg) (q : AffixArg.Quiet x) (h : H) (hi : Inv h)
    (st en : Option Int) (dir : Int) :
    baTailmatchE cRead fname x (bnd st) (bnd en) (decide (dir ≥ 0)) h =
      ((pyBytesTailmatch h.ba.seq fname (ofAffix h.ba.seq x) (argStart st) (argEnd en) dir).1, h) := by
  unfold baTailmatchE
  simp only [E.bind_app, sliceIndex_bnd]
  apply withBuffer_seq h hi
  intro h1 e1
  have hp : Pinned h1 := by rw [e1]; exact pinned_up h hi
  have hs : h.ba.seq = h1.ba.seq := by rw [e1]; rfl
  rw [hs, argStart_map, argEnd_map]
  clear hs e1
  cases x with
  | tuple items => exact tailLoop_quiet items q h1 hp _ _ dir
  | one a =>
    simp only [E.bind_app, E.attempt_app, tailmatch_quiet a q h1 hp, ofAffix, pyBytesTailmatch,
      Tr.attempt_eq, Tr.bind_ok]
    cases (tailmatch h1.ba.seq (ofArg h1.ba.seq a) (argStart st) (argEnd en) dir).1 with
    | ok b => rfl
    | error e =>
      have hm : (s!"{fname} first arg must be bytes or a tuple of bytes, not {a.typeName}" : String) =
          fname ++ " first arg must be bytes or a tuple of bytes, not " ++ (ofArg h1.ba.seq a).typeName := by
        rw [name_ofArg]; rfl
      simp only [hm]
      cases isTypeError e <;> rfl

theorem find_quiet (n : String) (a : Arg) (q : Arg.Quiet a) (h : H) (hi : Inv h) (st en : Option Int)
    (dir : Int) :
    baFindE cRead a (bnd st) (bnd en) (decide (dir > 0)) h =
      ((findInternal h.ba.seq n (ofArg h.ba.seq a) (argStart st) (argEnd en) dir).1, h) := by
  unfold baFindE
  simp only [E.bind_app, sliceIndex_bnd]
  apply withBuffer_seq h hi
  intro h1 e1
  have hp : Pinned h1 := by rw [e1]; exact pinned_up h hi
  have hs : h.ba.seq = h1.ba.seq := by rw [e1]; rfl
  rw [hs, argStart_map, argEnd_map]
  exact findInternal_quiet n a q h1 hp _ _ dir

theorem index_quiet' (n : String) (a : Arg) (q : Arg.Quiet a) (h : H) (hi : Inv h) (st en : Option Int)
    (dir : Int) :
    baIndexE cRead a (bnd st) (bnd en) (decide (dir > 0)) h =
      ((findInternal h.ba.seq n (ofArg h.ba.seq a) (argStart st) (argEnd en) dir >>= fun r =>
        if r = -1 then Tr.raise (.valueError "subsection not found") else pure r : Tr Int).1, h) := by
  unfold baIndexE
  simp only [E.bind_app, sliceIndex_bnd]
  apply withBuffer_seq h hi
  intro h1 e1
  have hp : Pinned h1 := by rw [e1]; exact pinned_up h hi
  have hs : h.ba.seq = h1.ba.seq := by rw [e1]; rfl
  rw [hs, argStart_map, argEnd_map]
  simp only [E.bind_app, findInternal_quiet n a q h1 hp]
  rcases findInternal h1.ba.seq n (ofArg h1.ba.seq a) (argStart st) (argEnd en) dir with ⟨r, t⟩
  cases r with
  | error e => rfl
  | ok v => by_cases hv : v = -1 <;> simp [hv]

theorem baSearchSpec_proven : BaSearchSpec := by
  intro h hi st en
  have p1 : decide ((1 : Int) > 0) = true := by decide
  have p2 : decide ((-1 : Int) > 0) = false := by decide
  have p3 : decide ((1 : Int) ≥ 0) = true := by decide
  have p4 : decide ((-1 : Int) ≥ 0) = false := by decide
  refine ⟨fun a q => ⟨?_, ?_, ?_, ?_, ?_, contains_quiet a q h hi⟩, fun x q => ⟨?_, ?_⟩⟩
  · have := find_quiet "find" a q h hi st en 1
    rw [p1] at this
    unfold pyBytesFind
    exact this
  · have := find_quiet "rfind" a q h hi st en (-1)
    rw [p2] at this
    unfold pyBytesRfind
    exact this
  · have := index_quiet' "index" a q h hi st en 1
    rw [p1] at this
    unfold pyBytesIndex
    exact this
  · have := index_quiet' "rindex" a q h hi st en (-1)
    rw [p2] at this
    unfold pyBytesRindex
    exact this
  · unfold baCountE
    simp only [E.bind_app, sliceIndex_bnd]
    apply withBuffer_seq h hi
    intro h1 e1
    have hp : Pinned h1 := by rw [e1]; exact pinned_up h hi
    have hs : h.ba.seq = h1.ba.seq := by rw [e1]; rfl
    rw [hs, argStart_map, argEnd_map]
    exact count_quiet a q h1 hp st en
  · have := affix_quiet "startswith" x q h hi st en (-1)
    rw [p4] at this
    unfold pyBytesStartswith
    exact this
  · have := affix_quiet "endswith" x q h hi st en 1
    rw [p3] at this
    unfold pyBytesEndswith
    exact this

end PyLean.BytesObj.Bytes.Search
