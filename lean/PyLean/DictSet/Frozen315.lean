import PyLean.DictSet.Repr315
import PyLean.DictSet.SetHash
import PyLean.BytesObj.Seq.TupleModel

/-!
`hash(frozendict)` (CPython 3.15.2, `Objects/dictobject.c:8362-8449`): `_shuffle_bits`,
`frozendict_pair_hash` and `frozendict_hash`, with a `PyObject_Hash(value)` that is Python code: it
may raise, and it runs while `_PyDict_Next` walks the table, so the walk reads the table as each call
left it. The recursion guard `_Py_EnterRecursiveCall(" while hashing a frozendict")` may fail.

Two twins are stated: `frozendict_pair_hash` is the code of `tuple_hash` on a pair (the comment at
:8369 says it was copied from there), checked against the tuple model of `BytesObj.Seq`; and
`frozendict_hash` is `frozenset_hash` over those pair hashes (copied from `frozenset_hash`, :8401), so
`hash(frozendict(d)) == hash(frozenset(d.items()))`.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- `_shuffle_bits` (:8362-8366), on `Py_uhash_t`. -/
def fdShuffleBits (h : Nat) : Nat :=
  (((h ^^^ 89869747) ^^^ ((h <<< 16) % 2 ^ 64)) * 3644798167) % 2 ^ 64

/-- `_PyTuple_HASH_XXPRIME_1`, `_2`, `_5` and `_PyTuple_HASH_XXROTATE` on a 64-bit build
(`Include/internal/pycore_tuple.h:66-69`). -/
def fdXXP1 : Nat := 11400714785074694791
def fdXXP2 : Nat := 14029467366897019727
def fdXXP5 : Nat := 2870177450012600261
def fdRotate (x : Nat) : Nat := ((x <<< 31) % 2 ^ 64) ||| (x >>> 33)

/-- One lane of `frozendict_pair_hash`: `acc += lane * XXPRIME_2; acc = XXROTATE(acc);
acc *= XXPRIME_1` (:8379-8381 and :8387-8389). -/
def fdLane (acc lane : Nat) : Nat :=
  let acc := (acc + lane * fdXXP2) % 2 ^ 64
  let acc := fdRotate acc
  (acc * fdXXP1) % 2 ^ 64

/-- The value lane and the end of `frozendict_pair_hash` (:8387-8397), once `PyObject_Hash(value)`
answered `vh`. -/
def fdPairFinish (acc : Nat) (vh : Int) : Int :=
  let len : Nat := 2
  let acc := fdLane acc (toU64 vh)
  let acc := (acc + (len ^^^ (fdXXP5 ^^^ 3527539))) % 2 ^ 64
  let acc := if acc = 2 ^ 64 - 1 then 1546275796 else acc
  toI64 acc

/-- `hash((key, value))` as `frozendict_pair_hash` computes it, when the value's hash is `vh`. -/
def fdPairOf (keyHash vh : Int) : Int := fdPairFinish (fdLane fdXXP5 (toU64 keyHash)) vh

/-- What the caller of a hash that returned `-1` with no exception set raises: `PyObject_Hash` (or
`hash()`) checks the result (`_Py_CheckFunctionResult`). Only a C `tp_hash` can do it. -/
def fdHashNoExc : PyExc := .named "SystemError" "~error return without exception set"

/-- `frozendict_pair_hash(key_hash, value)` (:8370-8398). `vh` is `PyObject_Hash(value)`, which runs
Python code: it may raise and may change the state. The key lane is computed first, from the
`key_hash` stored in the table (`assert(key_hash != -1)`). A value hash of `-1` is the failure
test at :8384. -/
def fdPairHash (keyHash : Int) (vh : DM K V Int) : DM K V Int := fun s =>
  let acc := fdLane fdXXP5 (toU64 keyHash)
  match vh s with
  | (.error e, s') => (.error e, s')
  | (.ok h, s') =>
    if toU64 h = 2 ^ 64 - 1 then (.error fdHashNoExc, s')
    else (.ok (fdPairFinish acc h), s')

/-- The loop of `frozendict_hash` (:8425-8432): `_PyDict_Next(op, &pos, NULL, &value, &key_hash)`
on the table as the last value hash left it, `hash ^= _shuffle_bits(pair_hash)`; a failed pair
hash leaves the loop with its exception. -/
def fdHashLoop (vhash : V → DM K V Int) : Nat → Int → Nat → DM K V Nat
  | 0, _, _ => M.throw .modelFuel
  | fuel + 1, pos, acc => fun s =>
    match dictNext s pos with
    | none => (.ok acc, s)
    | some (pos', _, value, keyHash) =>
      match fdPairHash keyHash (vhash value) s with
      | (.error e, s') => (.error e, s')
      | (.ok ph, s') => fdHashLoop vhash fuel pos' (acc ^^^ fdShuffleBits (toU64 ph)) s'

/-- The end of `frozendict_hash` (:8436-8445), from the loop's result and `ma_used` as the loop
left it. -/
def fdHashFinish (h used : Nat) : Int :=
  let h := h ^^^ (((used + 1) * 1927868237) % 2 ^ 64)
  let h := h ^^^ ((h >>> 11) ^^^ (h >>> 25))
  let h := (h * 69069 + 907133923) % 2 ^ 64
  let h := if h == 2 ^ 64 - 1 then 590923713 else h
  toI64 h

/-- `frozendict_hash` (:8402-8449), guard at :8418, store at :8447. A stored `ma_hash` is the answer; then
`_Py_EnterRecursiveCall` (`enter`) may fail; then the loop, whose failure is the result with
nothing stored; then the end, stored in `ma_hash` of the object as the loop left it. -/
def frozendictHash315 (enter : Py Unit) (vhash : V → DM K V Int) (fuel : Nat) : DM K V Int :=
  fun mp =>
  if mp.fhash ≠ -1 then (.ok mp.fhash, mp)
  else
    match enter with
    | .error e => (.error e, mp)
    | .ok () =>
      match fdHashLoop vhash fuel 0 0 mp with
      | (.error e, s) => (.error e, s)
      | (.ok h, s) =>
        let r := fdHashFinish h s.used
        (.ok r, { s with fhash := r })

/-! ## The body -/

/-- `frozendict_hash` and `frozendict_pair_hash`, for every value hash, which may raise and may change
the frozendict: a stored hash is the answer, with nothing run; a failed recursion guard is the result;
the loop takes the next item by `_PyDict_Next` from the state the last value hash left, a raising
value hash is the result in the state it left, with nothing stored, a value hash of `-1` reported as
success is `SystemError`, and otherwise the pair hash of the stored key hash and the value's hash is
shuffled into the accumulator; at the end of the table the result is `fdHashFinish` of the
accumulator and `ma_used` as the loop left it, and it is stored in `ma_hash`. -/
def FrozendictHashBody : Prop :=
  ∀ (K V : Type) (enter : Py Unit) (vhash : V → DM K V Int) (fuel : Nat) (mp : PyDict K V),
    (mp.fhash ≠ -1 → frozendictHash315 enter vhash fuel mp = (.ok mp.fhash, mp)) ∧
    (mp.fhash = -1 → ∀ e, enter = .error e → frozendictHash315 enter vhash fuel mp = (.error e, mp)) ∧
    (mp.fhash = -1 → enter = .ok () →
      (∀ e s, fdHashLoop vhash fuel 0 0 mp = (.error e, s) →
        frozendictHash315 enter vhash fuel mp = (.error e, s)) ∧
      (∀ h s, fdHashLoop vhash fuel 0 0 mp = (.ok h, s) →
        frozendictHash315 enter vhash fuel mp =
          (.ok (fdHashFinish h s.used), { s with fhash := fdHashFinish h s.used }))) ∧
    (∀ pos acc (s : PyDict K V), dictNext s pos = none → fdHashLoop vhash (fuel + 1) pos acc s = (.ok acc, s)) ∧
    (∀ pos pos' acc (s : PyDict K V) (key : K) (value : V) (kh : Int),
      dictNext s pos = some (pos', key, value, kh) →
      (∀ e s1, vhash value s = (.error e, s1) → fdHashLoop vhash (fuel + 1) pos acc s = (.error e, s1)) ∧
      (∀ vh s1, vhash value s = (.ok vh, s1) → toU64 vh = 2 ^ 64 - 1 →
        fdHashLoop vhash (fuel + 1) pos acc s = (.error fdHashNoExc, s1)) ∧
      (∀ vh s1, vhash value s = (.ok vh, s1) → toU64 vh ≠ 2 ^ 64 - 1 →
        fdHashLoop vhash (fuel + 1) pos acc s =
          fdHashLoop vhash fuel pos' (acc ^^^ fdShuffleBits (toU64 (fdPairOf kh vh))) s1))

theorem frozendictHashBody_proven : FrozendictHashBody := by
  intro K V enter vhash fuel mp
  refine ⟨fun h => by simp [frozendictHash315, h], fun h e he => by simp [frozendictHash315, h, he],
    fun h he => ⟨fun e s hl => by simp [frozendictHash315, h, he, hl],
      fun hh s hl => by simp [frozendictHash315, h, he, hl]⟩,
    fun pos acc s hn => by simp [fdHashLoop, hn], ?_⟩
  intro pos pos' acc s key value kh hn
  refine ⟨fun e s1 hv => by simp [fdHashLoop, hn, fdPairHash, hv],
    fun vh s1 hv h1 => by simp [fdHashLoop, hn, fdPairHash, hv, h1],
    fun vh s1 hv h1 => by simp [fdHashLoop, hn, fdPairHash, hv, h1, fdPairOf]⟩

/-! ## The loop on a value hash that leaves the frozendict alone -/

/-- `_PyDict_Next` from `pos` reaches the end of the table within `f` calls. -/
def nextEnds (mp : PyDict K V) : Nat → Int → Prop
  | 0, _ => False
  | f + 1, pos =>
    match dictNext mp pos with
    | none => True
    | some (p', _, _, _) => nextEnds mp f p'

theorem nextEnds_mono (mp : PyDict K V) :
    ∀ (f : Nat) (pos : Int), nextEnds mp f pos → ∀ g, f ≤ g →
      nextEnds mp g pos ∧ dictNextAll mp g pos = dictNextAll mp f pos := by
  intro f
  induction f with
  | zero => intro pos h; exact absurd h id
  | succ f ih =>
    intro pos h g hg
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [nextEnds, dictNextAll] at h ⊢
    cases hn : dictNext mp pos with
    | none => simp
    | some t =>
      obtain ⟨p', key, value, kh⟩ := t
      rw [hn] at h
      have := ih p' h g (by omega)
      simp [this.1, this.2]

theorem nextEnds_combined (mp : PyDict K V) (k : Keys K V) (hb : mp.body = .combined k) :
    ∀ (n i : Nat), k.nentries - i ≤ n → nextEnds mp (n + 1) (i : Int) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    simp only [nextEnds]
    have : dictNext mp (i : Int) = none := by
      simp only [dictNext, hb]
      have : ¬ ((i : Int) < 0) := by omega
      have h2 : (i : Int) ≥ (k.nentries : Int) := by omega
      simp [h2]
    simp [this]
  | succ n ih =>
    intro i hi
    simp only [nextEnds]
    cases hn : dictNext mp (i : Int) with
    | none => simp
    | some t =>
      obtain ⟨p', key, value, kh⟩ := t
      obtain ⟨j, rfl, h1, h2⟩ := dictNext_step mp k hb i p' key value kh hn
      exact ih (j + 1) (by omega)

theorem nextEnds_split (mp : PyDict K V) (k : Keys K Unit) (v : Values V) (hb : mp.body = .split k v) :
    ∀ (n i : Nat), mp.used - i ≤ n → nextEnds mp (n + 1) (i : Int) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    simp only [nextEnds]
    have : dictNext mp (i : Int) = none := by
      simp only [dictNext, hb]
      have h2 : (i : Int) ≥ (mp.used : Int) := by omega
      simp [h2]
    simp [this]
  | succ n ih =>
    intro i hi
    simp only [nextEnds]
    cases hn : dictNext mp (i : Int) with
    | none => simp
    | some t =>
      obtain ⟨p', key, value, kh⟩ := t
      have hp : p' = ((i + 1 : Nat) : Int) := by
        simp only [dictNext, hb] at hn
        split at hn
        · simp at hn
        · split at hn
          · simp at hn; omega
          · simp at hn
      subst hp
      exact ih (i + 1) (by omega)

/-- The pair-hash step with a value hash that answers `hv` and changes nothing. -/
theorem fdPairHash_pure (kh hv : Int) (s : PyDict K V) (h : toU64 hv ≠ 2 ^ 64 - 1) :
    fdPairHash kh (fun s => (.ok hv, s)) s = (.ok (fdPairOf kh hv), s) := by
  simp [fdPairHash, h, fdPairOf]

theorem fdHashLoop_pure (hv : V → Int) (hok : ∀ v, toU64 (hv v) ≠ 2 ^ 64 - 1) (mp : PyDict K V) :
    ∀ (f : Nat) (pos : Int) (acc : Nat), nextEnds mp f pos →
      fdHashLoop (fun v s => (.ok (hv v), s)) f pos acc mp =
        (.ok ((dictNextAll mp f pos).foldl
          (fun a e => a ^^^ fdShuffleBits (toU64 (fdPairOf e.2.2 (hv e.2.1)))) acc), mp) := by
  intro f
  induction f with
  | zero => intro pos acc h; exact absurd h id
  | succ f ih =>
    intro pos acc h
    simp only [nextEnds] at h
    simp only [fdHashLoop, dictNextAll]
    cases hn : dictNext mp pos with
    | none => simp
    | some t =>
      obtain ⟨p', key, value, kh⟩ := t
      rw [hn] at h
      simp only [fdPairHash_pure kh (hv value) mp (hok value), List.foldl_cons]
      exact ih p' _ h

/-- A well-formed dict, combined or split: `_PyDict_Next` ends within `nentries + used + 1` calls,
and that many calls give `dictItems`, of length `ma_used`. -/
theorem wellFormed_ends [DecidableEq K] {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool} (mp : PyDict K V)
    (hd : DictInv hf eqv isStr mp ∨ SplitInv hf eqv isStr mp) (fuel : Nat)
    (hfuel : mp.body.nentries + mp.used < fuel) :
    nextEnds mp fuel 0 ∧ dictNextAll mp fuel 0 = dictItems mp ∧ (dictItems mp).length = mp.used := by
  rcases hd with hd | ⟨k, v, hb, w⟩
  · obtain ⟨k, hb, _, hu⟩ := hd.wf
    have hn : mp.body.nentries = k.nentries := by simp [Body.nentries, hb]
    have he := nextEnds_combined mp k hb k.nentries 0 (by omega)
    have h1 := nextEnds_mono mp (k.nentries + 1) 0 he fuel (by omega)
    have h2 := nextEnds_mono mp (k.nentries + 1) 0 he (mp.body.nentries + mp.used + 1) (by omega)
    refine ⟨h1.1, ?_, ?_⟩
    · simp only [dictItems]; rw [h1.2, h2.2]
    · rw [dictItems_spec mp k hb, hu]; simp [liveEntries]
  · have he := nextEnds_split mp k v hb mp.used 0 (by omega)
    have h1 := nextEnds_mono mp (mp.used + 1) 0 he fuel (by omega)
    have h2 := nextEnds_mono mp (mp.used + 1) 0 he (mp.body.nentries + mp.used + 1) (by omega)
    refine ⟨h1.1, ?_, ?_⟩
    · simp only [dictItems]; rw [h1.2, h2.2]
    · rw [dictItems_split mp k v hb w]; simp [live_length w]

/-! ## Twins -/

/-- `frozendict_pair_hash` is `tuple_hash` of the pair: for any element type and any element hash,
when the two elements hash to `ha` and `hb` (neither `-1`, which `PyObject_Hash` never answers on
success), `tuple_hash` of a fresh 2-tuple (`Objects/tupleobject.c:371-414`, modelled in
`BytesObj.Seq`) gives `fdPairOf ha hb` and caches it. A slip in any constant, the rotation, the
length term or the `-1` remap on either side breaks it. -/
def FrozendictPairIsTuple : Prop :=
  ∀ (α : Type) (hashE : α → Py Int) (a b : α) (ha hb : Int),
    hashE a = .ok ha → hashE b = .ok hb → toU64 ha ≠ 2 ^ 64 - 1 → toU64 hb ≠ 2 ^ 64 - 1 →
    BytesObj.Seq.tupleHash hashE { items := [a, b] } =
      .ok (fdPairOf ha hb, { items := [a, b], hash := fdPairOf ha hb })

theorem toUhash_eq (x : Int) : BytesObj.Seq.toUhash x = toU64 x := by
  simp [BytesObj.Seq.toUhash, toU64, BytesObj.Seq.U64]

theorem toHash_eq (x : Nat) (h : x < 2 ^ 64) : BytesObj.Seq.toHash x = toI64 x := by
  simp only [BytesObj.Seq.toHash, toI64, Nat.mod_eq_of_lt h, BytesObj.Seq.U64]
  by_cases h1 : x < 2 ^ 63
  · have : ¬ x ≥ 2 ^ 63 := by omega
    simp [h1, this]
  · have : x ≥ 2 ^ 63 := by omega
    simp [h1, this]

theorem hashFinish_lt (acc len : Nat) : BytesObj.Seq.hashFinish acc len < 2 ^ 64 := by
  by_cases h : (acc + (len ^^^ (BytesObj.Seq.XXP5 ^^^ 3527539))) % BytesObj.Seq.U64 = BytesObj.Seq.U64 - 1
  · simp only [BytesObj.Seq.hashFinish]; rw [if_pos h]; decide
  · simp only [BytesObj.Seq.hashFinish]; rw [if_neg h]; exact Nat.mod_lt _ (by decide)

theorem frozendictPairIsTuple_proven : FrozendictPairIsTuple := by
  intro α hashE a b ha hb hA hB nA nB
  have hm1 : BytesObj.Seq.toUhash (-1) ≠ BytesObj.Seq.U64 - 1 → False := by
    intro h; exact h (by decide)
  have nA' : BytesObj.Seq.toUhash ha ≠ BytesObj.Seq.U64 - 1 := by
    rw [toUhash_eq]; simpa [BytesObj.Seq.U64] using nA
  have nB' : BytesObj.Seq.toUhash hb ≠ BytesObj.Seq.U64 - 1 := by
    rw [toUhash_eq]; simpa [BytesObj.Seq.U64] using nB
  have hfin : BytesObj.Seq.toHash (BytesObj.Seq.hashFinish
      (BytesObj.Seq.hashRound (BytesObj.Seq.hashRound BytesObj.Seq.XXP5 (BytesObj.Seq.toUhash ha))
        (BytesObj.Seq.toUhash hb)) 2) = fdPairOf ha hb := by
    have hlt : BytesObj.Seq.hashFinish
        (BytesObj.Seq.hashRound (BytesObj.Seq.hashRound BytesObj.Seq.XXP5 (BytesObj.Seq.toUhash ha))
          (BytesObj.Seq.toUhash hb)) 2 < 2 ^ 64 := by
      exact hashFinish_lt _ _
    rw [toHash_eq _ hlt, toUhash_eq, toUhash_eq]
    rfl
  simp only [BytesObj.Seq.tupleHash, show BytesObj.Seq.toUhash (-1) = BytesObj.Seq.U64 - 1 by decide,
    ne_eq, not_true_eq_false, if_false, BytesObj.Seq.hashLoop, hA, hB, nA', nB', if_false,
    List.length_cons, List.length_nil]
  rw [hfin]

/-- `hash(frozendict(d)) == hash(frozenset(d.items()))`. For a well-formed frozendict, combined or
split, with no hash stored, and value hashes that answer without touching it (none `-1`, which
`PyObject_Hash` never answers on success): `frozendict_hash` answers `frozensetHashOf` of the pair
hashes of its items, in iteration order, and stores it; so any well-formed frozenset whose stored
hashes are those pair hashes in any order (what `frozenset(d.items())` holds, the tuples' hashes being
`fdPairOf` by `FrozendictPairIsTuple`) has the same `frozenset_hash`. The fuel is any amount above
the size of the table, so it is no assumption about the frozendict. -/
def FrozendictHashIsFrozensetHash : Prop :=
  ∀ (K V : Type) [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool)
    (hv : V → Int) (mp : PyDict K V) (fuel : Nat),
    (DictInv hf eqv isStr mp ∨ SplitInv hf eqv isStr mp) → mp.fhash = -1 →
    (∀ v, toU64 (hv v) ≠ 2 ^ 64 - 1) → mp.body.nentries + mp.used < fuel →
    let hs := (dictItems mp).map fun e => fdPairOf e.2.2 (hv e.2.1)
    frozendictHash315 (.ok ()) (fun v s => (.ok (hv v), s)) fuel mp =
      (.ok (frozensetHashOf hs), { mp with fhash := frozensetHashOf hs }) ∧
    ∀ (T : Type) (thf : T → Int) (teqv : T → T → Bool) (so : SetObj T), SetCore thf teqv so →
      ((setEntries so).map (·.2)).Perm hs → frozensetHashImpl so = frozensetHashOf hs

theorem frozendictHashIsFrozensetHash_proven : FrozendictHashIsFrozensetHash := by
  intro K V _ hf eqv isStr hv mp fuel hd hfh hok hfuel
  obtain ⟨hend, hall, hlen⟩ := wellFormed_ends mp hd fuel hfuel
  have hloop := fdHashLoop_pure hv hok mp fuel 0 0 hend
  rw [hall] at hloop
  have hres : fdHashFinish ((dictItems mp).foldl
      (fun a e => a ^^^ fdShuffleBits (toU64 (fdPairOf e.2.2 (hv e.2.1)))) 0) mp.used =
      frozensetHashOf ((dictItems mp).map fun e => fdPairOf e.2.2 (hv e.2.1)) := by
    simp only [frozensetHashOf, List.foldl_map, List.length_map, hlen, fdHashFinish]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [frozendictHash315, hfh, ne_eq, not_true_eq_false, if_false, hloop]
    rw [hres]
  · intro T thf teqv so w hp
    rw [frozensetHashActive_proven T thf teqv so w]
    simp only [frozensetHashOf, hp.length_eq]
    rw [foldl_xor_perm (fun x => shuffleBits (toU64 x)) hp]

end PyLean.DictSet
