import PyLean.RangeSlice.SliceEffSpec
import PyLean.RangeSlice.SliceEffTape

/-!
The statements of `SliceEffSpec.lean` leave no choice: `x_unique` says that a function that satisfies one is the mirror, on
every input it is about and in every world. So a wrong function is rejected by running it next to the mirror in the world
of `SliceEffTape.lean`; here are at least three for each row, most of them ones that an earlier statement let through.
-/

namespace PyLean.RangeSlice.SliceEff

open PyLean PyLean.BytesObj.Seq
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops)

section
variable {σ α β : Type}

theorem then_det {r : Py α × σ} {R R' : Py β × σ} {k k' : α → σ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hr : r with ⟨e | a, s⟩
  · exact (h.1 e s hr).trans (h'.1 e s hr).symm
  · exact hk a s (h.2 a s hr) (h'.2 a s hr)

theorem index_det {W : World σ} {o : Ref} {s : σ} {R R' : Py β × σ} {k k' : Int → σ → Prop} (h : IndexThen W o s R k)
    (h' : IndexThen W o s R' k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  cases hv : W.int? o with
  | some v => exact hk v s (h.1 v hv) (h'.1 v hv)
  | none =>
    cases hi : W.hasIndex o s with
    | false => exact (h.2.1 hv hi).trans (h'.2.1 hv hi).symm
    | true =>
      refine then_det (h.2.2 hv hi) (h'.2.2 hv hi) fun res s1 a b => ?_
      cases res with
      | exact v => exact hk v s1 (a.1 v rfl) (b.1 v rfl)
      | other tp => exact (a.2.1 tp rfl).trans (b.2.1 tp rfl).symm
      | sub v tp => exact then_det (a.2.2 v tp rfl) (b.2.2 v tp rfl) fun _ s2 a b => hk v s2 a b

theorem part_det {W : World σ} {o : Ref} {s : σ} {R R' : Py β × σ} {k k' : Option Int → σ → Prop} (h : PartThen W o s R k)
    (h' : PartThen W o s R' k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  by_cases ho : o = W.none
  · exact hk none s (h.1 ho) (h'.1 ho)
  · cases hi : W.hasIndex o s with
    | false => exact (h.2.1 ho hi).trans (h'.2.1 ho hi).symm
    | true => exact index_det (h.2.2 ho hi) (h'.2.2 ho hi) fun v s a b => hk (some v) s a b

theorem long_det {W : World σ} {r : SliceOf Ref} {n : Int} {s : σ} {R R' : Py (Int × Int × Int) × σ}
    (h : LongThen W r n s R) (h' : LongThen W r n s R') : R = R' :=
  part_det h h' fun c _ a b => by
    by_cases hc : c = some 0
    · exact (a.1 hc).trans (b.1 hc).symm
    · exact part_det (a.2 hc) (b.2 hc) fun _ _ a b => part_det a b fun _ _ a b => a.trans b.symm

theorem getLong_unique {f : {σ : Type} → World σ → SliceOf Ref → Int → EM σ (Int × Int × Int)} (h : GetLongIs f)
    (W : World σ) (r : SliceOf Ref) (n : Int) (s : σ) (h0 : 0 ≤ n) : f W r n s = getLongE W r n s :=
  long_det (h σ W r n s h0) (getLongBody_proven σ W r n s h0)

theorem indices_unique {f : {σ : Type} → World σ → SliceOf Ref → Ref → EM σ (Int × Int × Int)} (h : IndicesIs f)
    (W : World σ) (r : SliceOf Ref) (len : Ref) (s : σ) : f W r len s = indicesE W r len s :=
  index_det (h σ W r len s) (indicesBody_proven σ W r len s) fun n _ a b => by
    by_cases hn : n < 0
    · exact (a.1 hn).trans (b.1 hn).symm
    · exact long_det (a.2 (by omega)) (b.2 (by omega))

theorem getIndices_unique {f : {σ : Type} → World σ → SliceOf Ref → Int → COut} (h : GetIndicesIs f)
    (W : World σ) (r : SliceOf Ref) (n : Int) (h0 : 0 ≤ n) (h1 : n < 2 ^ 63) : f W r n = getIndicesC W r n := by
  obtain ⟨a1, a2, a3, a4⟩ := h σ W r n h0 h1
  obtain ⟨b1, b2, b3, b4⟩ := getIndicesBody_proven σ W r n h0 h1
  by_cases hc : Usable W r.step
  · by_cases ha : Usable W r.start
    · by_cases hb : Usable W r.stop
      · exact (a4 hc ha hb).trans (b4 hc ha hb).symm
      · exact (a3 hc ha hb).trans (b3 hc ha hb).symm
    · exact (a2 hc ha).trans (b2 hc ha).symm
  · exact (a1 hc).trans (b1 hc).symm

theorem eq_det {W : World σ} {x y : Ref} {s : σ} {R R' : Py β × σ} {k k' : Bool → σ → Prop} (h : EqThen W x y s R k)
    (h' : EqThen W x y s R' k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  by_cases hxy : x = y
  · exact hk true s (h.1 hxy) (h'.1 hxy)
  · exact then_det (h.2 hxy) (h'.2 hxy) fun _ _ a b => then_det a b hk

theorem decides_det {W : World σ} {op : Op} {x y : Ref} {s : σ} {R R' : Py Ref × σ} (h : Decides W op x y s R)
    (h' : Decides W op x y s R') : R = R' := by
  by_cases h1 : op = .eq
  · exact (h.1 h1).trans (h'.1 h1).symm
  · by_cases h2 : op = .ne
    · exact (h.2.1 h2).trans (h'.2.1 h2).symm
    · exact (h.2.2 h1 h2).trans (h'.2.2 h1 h2).symm

theorem rich_unique {f : {σ : Type} → World σ → Ref → Ref → Op → EM σ Ref} (h : RichIs f) (W : World σ) (v w : Ref) (op : Op)
    (s : σ) : f W v w op s = richcompareE W v w op s := by
  obtain ⟨a, a'⟩ := h σ W v w op s
  obtain ⟨b, b'⟩ := richBody_proven σ W v w op s
  cases hv : W.slice? v with
  | none => exact (a (.inl hv)).trans (b (.inl hv)).symm
  | some x =>
    cases hw : W.slice? w with
    | none => exact (a (.inr hw)).trans (b (.inr hw)).symm
    | some y =>
      by_cases hvw : v = w
      · exact ((a' x y hv hw).1 hvw).trans ((b' x y hv hw).1 hvw).symm
      · refine eq_det ((a' x y hv hw).2 hvw) ((b' x y hv hw).2 hvw) fun e _ a b => ?_
        cases e
        · exact decides_det (a.1 rfl) (b.1 rfl)
        · refine eq_det (a.2 rfl) (b.2 rfl) fun e _ a b => ?_
          cases e
          · exact decides_det (a.1 rfl) (b.1 rfl)
          · refine eq_det (a.2 rfl) (b.2 rfl) fun e _ a b => ?_
            cases e
            · exact decides_det (a.1 rfl) (b.1 rfl)
            · exact (a.2 rfl).trans (b.2 rfl).symm

theorem hash_unique {f : {σ : Type} → World σ → SliceOf Ref → EM σ Int} (h : HashIs f) (W : World σ) (r : SliceOf Ref)
    (s : σ) : f W r s = hashE W r s :=
  then_det (h σ W r s) (hashBody_proven σ W r s) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b =>
    a.trans b.symm

end

/-! ### Wrong functions -/

namespace Wrong
open Tape

variable {σ : Type}

/-- Objects 1 .. 8 of the tests: `-1`, `2`, `2 ** 70`, `0`, two objects with `__index__`, one without, `5`. -/
def ks : List Kind := [.int (-1), .int 2, .int (2 ^ 70), .int 0, .obj, .obj, .plain, .int 5]

def run {β : Type} (f : World TS → EM TS β) (tape : List Out) (kinds : List Kind := ks) : Py β × TS :=
  f (world kinds false) ⟨tape, []⟩

/-! #### `_PySlice_GetLongIndices` -/

/-- In bounds, with the right step: what the old statement asked for. -/
def longZeros (W : World σ) (r : SliceOf Ref) (n : Int) : EM σ (Int × Int × Int) := do
  let (_, _, step) ← getLongE W r n
  return (0, 0, step)

/-- Bounds cut to `0 .. n` going backwards too. -/
def longForward (W : World σ) (r : SliceOf Ref) (n : Int) : EM σ (Int × Int × Int) := do
  let (a, b, step) ← getLongE W r n
  return (max a 0, max b 0, step)

/-- The start before the step. -/
def longStartFirst (W : World σ) (r : SliceOf Ref) (n : Int) : EM σ (Int × Int × Int) := do
  if r.start ≠ W.none then
    let _ ← evaluateE W r.start
  getLongE W r n

/-- An `__index__` that raises counts as `None`. -/
def longSwallow (W : World σ) (r : SliceOf Ref) (n : Int) : EM σ (Int × Int × Int) := fun s =>
  match getLongE W r n s with
  | (.error _, s) => (.ok (0, n, 1), s)
  | x => x

/-- A length cut to `sys.maxsize`. -/
def longClamp (W : World σ) (r : SliceOf Ref) (n : Int) : EM σ (Int × Int × Int) := getLongE W r (min n ssizeMax)

theorem longZeros_wrong : ¬GetLongIs longZeros := fun h =>
  absurd (getLong_unique h (world ks false) ⟨0, 0, 0⟩ 5 ⟨[], []⟩ (by decide)) (by decide)
theorem longForward_wrong : ¬GetLongIs longForward := fun h =>
  absurd (getLong_unique h (world ks false) ⟨0, 0, 1⟩ 5 ⟨[], []⟩ (by decide)) (by decide)
theorem longStartFirst_wrong : ¬GetLongIs longStartFirst := fun h =>
  absurd (getLong_unique h (world ks false) ⟨5, 0, 4⟩ 5 ⟨[], []⟩ (by decide)) (by decide)
theorem longSwallow_wrong : ¬GetLongIs longSwallow := fun h =>
  absurd (getLong_unique h (world ks false) ⟨5, 0, 0⟩ 5 ⟨[.exc (.valueError "x")], []⟩ (by decide)) (by decide)
theorem longClamp_wrong : ¬GetLongIs longClamp := fun h =>
  absurd (getLong_unique h (world ks false) ⟨0, 0, 0⟩ (2 ^ 70) ⟨[], []⟩ (by decide)) (by decide)

/-! #### `slice_indices` -/

/-- The parts first, then the length. -/
def indicesPartsFirst (W : World σ) (r : SliceOf Ref) (len : Ref) : EM σ (Int × Int × Int) := do
  let _ ← getLongE W r 0
  indicesE W r len

/-- An object without `__index__` as the length 0. -/
def indicesLax (W : World σ) (r : SliceOf Ref) (len : Ref) : EM σ (Int × Int × Int) := fun s =>
  if W.hasIndex len s then indicesE W r len s else getLongE W r 0 s

/-- No test for a negative length. -/
def indicesNegative (W : World σ) (r : SliceOf Ref) (len : Ref) : EM σ (Int × Int × Int) := do
  let n ← numberIndexE W len
  getLongE W r n

/-- The message for a part also for the length. -/
def indicesText (W : World σ) (r : SliceOf Ref) (len : Ref) : EM σ (Int × Int × Int) := do
  let n ← evaluateE W len
  if n < 0 then raise negLenErr else getLongE W r n

theorem indicesPartsFirst_wrong : ¬IndicesIs indicesPartsFirst := fun h =>
  absurd (indices_unique h (world ks false) ⟨0, 0, 4⟩ 1 ⟨[], []⟩) (by decide)
theorem indicesLax_wrong : ¬IndicesIs indicesLax := fun h =>
  absurd (indices_unique h (world ks false) ⟨0, 0, 0⟩ 7 ⟨[], []⟩) (by decide)
theorem indicesNegative_wrong : ¬IndicesIs indicesNegative := fun h =>
  absurd (indices_unique h (world ks false) ⟨0, 0, 0⟩ 1 ⟨[], []⟩) (by decide)
theorem indicesText_wrong : ¬IndicesIs indicesText := fun h =>
  absurd (indices_unique h (world ks false) ⟨0, 0, 0⟩ 0 ⟨[], []⟩) (by decide)

/-! #### `PySlice_GetIndices` -/

def giFail (_ : World σ) (_ : SliceOf Ref) (_ : Int) : COut := ⟨-1, none, none, none, none⟩

/-- The length added twice to a negative start. -/
def giTwice (W : World σ) (r : SliceOf Ref) (n : Int) : COut :=
  let o := getIndicesC W r n
  if (W.int? r.start).any (fun v => decide (v < 0)) then { o with start := o.start.map (· + n) } else o

/-- No test `*stop > length`. -/
def giStop (W : World σ) (r : SliceOf Ref) (n : Int) : COut :=
  let o := getIndicesC W r n
  if o.stop.any (fun v => decide (v > n)) then { o with ret := 0 } else o

/-- What the documentation says: -1 whenever an exception is set. -/
def giDoc (W : World σ) (r : SliceOf Ref) (n : Int) : COut :=
  let o := getIndicesC W r n
  if o.exc.isSome then { o with ret := -1 } else o

/-- The defaults of a positive step for every step. -/
def giDefaults (W : World σ) (r : SliceOf Ref) (n : Int) : COut :=
  let o := getIndicesC W r n
  if r.start = W.none ∧ o.start.isSome then { o with start := some 0 } else o

theorem giFail_wrong : ¬GetIndicesIs giFail := fun h =>
  absurd (getIndices_unique h (world ks false) ⟨0, 0, 0⟩ 5 (by decide) (by decide)) (by decide)
theorem giTwice_wrong : ¬GetIndicesIs giTwice := fun h =>
  absurd (getIndices_unique h (world ks false) ⟨1, 0, 0⟩ 5 (by decide) (by decide)) (by decide)
theorem giStop_wrong : ¬GetIndicesIs giStop := fun h =>
  absurd (getIndices_unique h (world ks false) ⟨0, 2, 0⟩ 1 (by decide) (by decide)) (by decide)
theorem giDoc_wrong : ¬GetIndicesIs giDoc := fun h =>
  absurd (getIndices_unique h (world ks false) ⟨3, 0, 0⟩ 5 (by decide) (by decide)) (by decide)
theorem giDefaults_wrong : ¬GetIndicesIs giDefaults := fun h =>
  absurd (getIndices_unique h (world ks false) ⟨0, 0, 1⟩ 5 (by decide) (by decide)) (by decide)

/-! #### `slice_richcompare` -/

/-- 9 is `slice(o5, o7, None)`, 10 is `slice(o6, 2, None)`, 11 has the parts of 9. -/
def ss : List Kind := ks ++ [.slice ⟨5, 7, 0⟩, .slice ⟨6, 2, 0⟩, .slice ⟨5, 7, 0⟩]

/-- Identity only. -/
def richIdentity (W : World σ) (v w : Ref) (op : Op) : EM σ Ref :=
  if (W.slice? v).isSome ∧ (W.slice? w).isSome ∧ v ≠ w then pure (W.bool (op = .ne)) else richcompareE W v w op

/-- The result as a `bool`. -/
def richBool (W : World σ) (v w : Ref) (op : Op) : EM σ Ref := do
  let r ← richcompareE W v w op
  if r = W.notImplemented then return r
  let b ← W.truth r
  return W.bool b

/-- A comparison that raises means unequal. -/
def richSwallow (W : World σ) (v w : Ref) (op : Op) : EM σ Ref := fun s =>
  match richcompareE W v w op s with
  | (.error _, s) => (.ok (W.bool (op = .ne)), s)
  | x => x

/-- `s != s` through the parts. -/
def richNoShortcut (W : World σ) (v w : Ref) (op : Op) : EM σ Ref := do
  if v = w then
    match W.slice? v with
    | some a =>
      let _ ← W.rich .eq a.start a.start
    | none => pure ()
  richcompareE W v w op

/-- An object that is no slice as unequal. -/
def richForeign (W : World σ) (v w : Ref) (op : Op) : EM σ Ref := do
  let r ← richcompareE W v w op
  return if r = W.notImplemented then W.bool (op = .ne) else r

theorem richIdentity_wrong : ¬RichIs richIdentity := fun h =>
  absurd (rich_unique h (world ss false) 9 11 .eq ⟨[], []⟩) (by decide)
theorem richBool_wrong : ¬RichIs richBool := fun h =>
  absurd (rich_unique h (world ss false) 9 10 .lt ⟨[.bool false, .int 3], []⟩) (by decide)
theorem richSwallow_wrong : ¬RichIs richSwallow := fun h =>
  absurd (rich_unique h (world ss false) 9 10 .eq ⟨[.exc (.valueError "x")], []⟩) (by decide)
theorem richNoShortcut_wrong : ¬RichIs richNoShortcut := fun h =>
  absurd (rich_unique h (world ss false) 9 9 .ne ⟨[], []⟩) (by decide)
theorem richForeign_wrong : ¬RichIs richForeign := fun h =>
  absurd (rich_unique h (world ss false) 9 2 .eq ⟨[], []⟩) (by decide)

/-! #### `slice_hash` -/

def hashConst (W : World σ) (r : SliceOf Ref) : EM σ Int := do
  let _ ← hashE W r
  return 7

/-- The step hashed, but not mixed in. -/
def hashNoStep (W : World σ) (r : SliceOf Ref) : EM σ Int := do
  let a ← hashPartE W r.start XXP5
  let b ← hashPartE W r.stop a
  let _ ← hashPartE W r.step b
  return toHash b

/-- The hash of the tuple `(start, stop, step)`, which mixes the length in. -/
def hashTuple (W : World σ) (r : SliceOf Ref) : EM σ Int := do
  let a ← hashPartE W r.start XXP5
  let b ← hashPartE W r.stop a
  let c ← hashPartE W r.step b
  return toHash (hashFinish c 3)

/-- The step first. -/
def hashBackwards (W : World σ) (r : SliceOf Ref) : EM σ Int := hashE W ⟨r.step, r.stop, r.start⟩

theorem hashConst_wrong : ¬HashIs hashConst := fun h =>
  absurd (hash_unique h (world ks false) ⟨1, 2, 0⟩ ⟨[], []⟩) (by decide)
theorem hashNoStep_wrong : ¬HashIs hashNoStep := fun h =>
  absurd (hash_unique h (world ks false) ⟨1, 2, 0⟩ ⟨[], []⟩) (by decide)
theorem hashTuple_wrong : ¬HashIs hashTuple := fun h =>
  absurd (hash_unique h (world ks false) ⟨1, 2, 0⟩ ⟨[], []⟩) (by decide)
theorem hashBackwards_wrong : ¬HashIs hashBackwards := fun h =>
  absurd (hash_unique h (world ks false) ⟨5, 6, 0⟩ ⟨[.exc (.valueError "x")], []⟩) (by decide)

end Wrong

end PyLean.RangeSlice.SliceEff
