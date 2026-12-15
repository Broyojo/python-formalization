import PyLean.TextLibs.ReModuleBind

/-! `_compile`, `Lib/re/__init__.py:332-374`, case by case: what it returns and what its two caches hold
afterwards, with every dict operation on its key tuple over the hash table itself (`Tab`): the probe
sequence, `DKIX_DUMMY` slots that an insertion reuses, resizes that rebuild the slots in dict order,
and comparisons that run the flags object's `__eq__` and may raise. -/

namespace PyLean.TextLibs.Re.Mod

open PyLean PyLean.TextLibs.Re

/-! ### The probe loops as scans of the probe sequence -/

/-- A scan of slots in order, as the lookup loop does it: `DKIX_EMPTY` ends it (not found), a
`DKIX_DUMMY` is passed, an entry is compared (`cmp`): its exception, a match, or go on. Past the end
of the list is model fuel. -/
def scanIx (cmp : Nat → Py Bool) : List Ix → Py (Option Nat)
  | [] => .error .modelFuel
  | .empty :: _ => .ok none
  | .dummy :: r => scanIx cmp r
  | .ent ix :: r =>
    match cmp ix with
    | .error e => .error e
    | .ok true => .ok (some ix)
    | .ok false => scanIx cmp r

/-- Every slot before position `j` is passed: not `DKIX_EMPTY`, and an entry there compared unequal. -/
def SBefore (cmp : Nat → Py Bool) (l : List Ix) (j : Nat) : Prop :=
  ∀ j' < j, ∀ s, l[j']? = some s → s ≠ .empty ∧ ∀ ix, s = .ent ix → cmp ix = .ok false

/-- Position `j` ends the scan with `r`: an empty slot (not found), an entry that compares equal (found)
or whose comparison raises (its exception), or the end of the list (model fuel). -/
def Stops (cmp : Nat → Py Bool) (l : List Ix) (j : Nat) (r : Py (Option Nat)) : Prop :=
  (l[j]? = some .empty ∧ r = .ok none) ∨
  (∃ ix, l[j]? = some (.ent ix) ∧
    ((cmp ix = .ok true ∧ r = .ok (some ix)) ∨ (∃ e, cmp ix = .error e ∧ r = .error e))) ∨
  (j = l.length ∧ r = .error .modelFuel)

theorem sbefore_succ (cmp : Nat → Py Bool) (s : Ix) (l : List Ix) (j : Nat) :
    SBefore cmp (s :: l) (j + 1) ↔
      (s ≠ .empty ∧ ∀ ix, s = .ent ix → cmp ix = .ok false) ∧ SBefore cmp l j := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.succ_pos j) s rfl, fun j' hj' s' hs' => h (j' + 1) (by omega) s' (by simpa using hs')⟩
  · rintro ⟨h0, h⟩ j' hj' s' hs'
    cases j' with
    | zero => simp at hs'; subst hs'; exact h0
    | succ j' => exact h j' (by omega) s' (by simpa using hs')

theorem stops_succ (cmp : Nat → Py Bool) (s : Ix) (l : List Ix) (j : Nat) (r : Py (Option Nat)) :
    Stops cmp (s :: l) (j + 1) r ↔ Stops cmp l j r := by
  simp [Stops]

theorem scanIx_spec (cmp : Nat → Py Bool) : ∀ (l : List Ix) (r : Py (Option Nat)),
    scanIx cmp l = r ↔ ∃ j, SBefore cmp l j ∧ Stops cmp l j r := by
  intro l
  induction l with
  | nil =>
    intro r
    constructor
    · intro h; exact ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero _), by simp [Stops, ← h, scanIx]⟩
    · rintro ⟨j, _, hs⟩
      simp [Stops] at hs
      rcases hs with ⟨_, rfl⟩; rfl
  | cons s l ih =>
    intro r
    have pass : (s ≠ .empty ∧ ∀ ix, s = .ent ix → cmp ix = .ok false) → scanIx cmp (s :: l) = scanIx cmp l := by
      rintro ⟨h0, h1⟩
      cases s with
      | empty => exact absurd rfl h0
      | dummy => rfl
      | ent ix => simp only [scanIx, h1 ix rfl]
    constructor
    · intro h
      cases s with
      | empty => exact ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero _), by simp [Stops, ← h, scanIx]⟩
      | dummy =>
        obtain ⟨j, hb, hs⟩ := (ih r).mp (by rw [← h]; rfl)
        exact ⟨j + 1, (sbefore_succ cmp _ l j).mpr ⟨⟨by simp, by simp⟩, hb⟩, (stops_succ cmp _ l j r).mpr hs⟩
      | ent ix =>
        cases hc : cmp ix with
        | error e =>
          have : r = .error e := by rw [← h]; simp [scanIx, hc]
          exact ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero _), Or.inr (Or.inl ⟨ix, by simp, Or.inr ⟨e, hc, this⟩⟩)⟩
        | ok b =>
          cases b with
          | true =>
            have : r = .ok (some ix) := by rw [← h]; simp [scanIx, hc]
            exact ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero _), Or.inr (Or.inl ⟨ix, by simp, Or.inl ⟨hc, this⟩⟩)⟩
          | false =>
            obtain ⟨j, hb, hs⟩ := (ih r).mp (by rw [← h]; simp [scanIx, hc])
            exact ⟨j + 1, (sbefore_succ cmp _ l j).mpr ⟨⟨by simp, fun ix' he => by cases he; exact hc⟩, hb⟩,
              (stops_succ cmp _ l j r).mpr hs⟩
    · rintro ⟨j, hb, hs⟩
      cases j with
      | zero =>
        rcases hs with ⟨h1, rfl⟩ | ⟨ix, h1, ⟨hc, rfl⟩ | ⟨e, hc, rfl⟩⟩ | ⟨h1, _⟩
        · simp at h1; subst h1; rfl
        · simp at h1; subst h1; simp [scanIx, hc]
        · simp at h1; subst h1; simp [scanIx, hc]
        · simp at h1
      | succ j =>
        obtain ⟨h0, hb'⟩ := (sbefore_succ cmp s l j).mp hb
        rw [pass h0]
        exact (ih r).mpr ⟨j, hb', (stops_succ cmp s l j r).mp hs⟩

/-- One probe step from the `k`-th slot gives the `k+1`-th, with `perturb` shifted `5 * (k+1)` bits. -/
theorem pstep_ppos (m u k : Nat) :
    pstep m (ppos m u k) (u >>> (5 * k)) = (ppos m u (k + 1), u >>> (5 * (k + 1))) := by
  have e : 5 * (k + 1) = 5 * k + 5 := by omega
  simp only [pstep, ppos, e, Nat.shiftRight_add]

theorem probeLook_range (t : Tab) (cmp : Nat → Py Bool) (u : Nat) : ∀ (n k : Nat),
    probeLook t cmp n (ppos t.mask u k) (u >>> (5 * k)) =
      scanIx cmp ((List.range' k n).map fun j => t.slot (ppos t.mask u j)) := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [List.range'_succ, List.map_cons]
    simp only [probeLook, pstep_ppos]
    cases t.slot (ppos t.mask u k) with
    | empty => rfl
    | dummy => simp only [scanIx]; exact ih (k + 1)
    | ent ix =>
      simp only [scanIx]
      cases cmp ix with
      | error e => rfl
      | ok b => cases b <;> simp [ih (k + 1)]

theorem findSlot_range (t : Tab) (stop : Ix → Bool) (u : Nat) : ∀ (n k : Nat),
    findSlot t stop n (ppos t.mask u k) (u >>> (5 * k)) =
      ((List.range' k n).map (ppos t.mask u)).find? (fun i => stop (t.slot i)) := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [List.range'_succ, List.map_cons, List.find?_cons]
    simp only [findSlot, pstep_ppos]
    cases stop (t.slot (ppos t.mask u k)) with
    | true => rfl
    | false => simp only [ite_false, Bool.false_eq_true]; exact ih (k + 1)

/-- The probe loops, `Objects/dictobject.c`, in primitive terms. The `n`-th slot of the probe sequence
of a `size_t` hash `u` is `u & mask` for `n = 0`, then `(slot * 5 + (u >> 5n) + 1) & mask` (`ppos`;
`do_lookup` keeps `perturb` and shifts it 5 bits per step, `pstep_ppos`). A lookup (`probeLook`, so
`lookD`) scans the slots of that sequence in order (`probeSlots`): its result is `r` exactly when some
position `j` stops it with `r` (an empty slot: not found; an entry comparing equal: found; one whose
comparison raises: its exception) and every earlier slot is a `DKIX_DUMMY` or an entry that compared
unequal (`scanIx_spec`). `find_empty_slot`, `build_indices_generic` and `lookdict_index`
(`findSlot`) take the first slot of the sequence that stops them. The comparison of a lookup key
(`cmpGeneric`) runs `stored == key` only on an entry with the same stored hash; the key tuples compare
item by item, the classes by identity, the patterns by their characters, the flags by identity, then
by value for two `int`s, and otherwise by `stored == new` (`feq`, Python code). -/
def LookLaw : Prop :=
  (∀ m u n, ppos m u 0 = u &&& m ∧
    ppos m u (n + 1) = (ppos m u n * 5 + (u >>> (5 * (n + 1))) + 1) &&& m) ∧
  (∀ m u k, pstep m (ppos m u k) (u >>> (5 * k)) = (ppos m u (k + 1), u >>> (5 * (k + 1)))) ∧
  (∀ (t : Tab) u, probeSlots t u = (List.range t.fuel).map fun j => t.slot (ppos t.mask u j)) ∧
  (∀ (t : Tab) (cmp : Nat → Py Bool) u,
    probeLook t cmp t.fuel (u &&& t.mask) u = scanIx cmp (probeSlots t u)) ∧
  (∀ (cmp : Nat → Py Bool) (l : List Ix) r, scanIx cmp l = r ↔ ∃ j, SBefore cmp l j ∧ Stops cmp l j r) ∧
  (∀ (t : Tab) (stop : Ix → Bool) u,
    findSlot t stop t.fuel (u &&& t.mask) u =
      ((List.range t.fuel).map (ppos t.mask u)).find? (fun i => stop (t.slot i))) ∧
  ∀ (E : Env),
    (∀ a b, flagsEq E (.int a) (.int b) = .ok (decide (a = b))) ∧
    (∀ a b : FObj, a.id = b.id → flagsEq E (.obj a) (.obj b) = .ok true) ∧
    (∀ a b : FObj, a.id ≠ b.id → flagsEq E (.obj a) (.obj b) = E.feq (.obj a) (.obj b)) ∧
    (∀ a (o : FObj), flagsEq E (.int a) (.obj o) = E.feq (.int a) (.obj o)) ∧
    (∀ (o : FObj) b, flagsEq E (.obj o) (.int b) = E.feq (.obj o) (.int b)) ∧
    (∀ sk k : KObj, keyEq E sk k =
      if sk.cls = k.cls ∧ sk.isbytes = k.isbytes ∧ sk.s = k.s then flagsEq E sk.f k.f else .ok false) ∧
    (∀ (t : Tab) k h ix, cmpGeneric E t k h ix =
      match t.entry ix with
      | none => .ok false
      | some (sk, eh, _) => if eh = h then keyEq E sk k else .ok false) ∧
    (∀ (t : Tab) j kj hj ix, cmpDel E t j kj hj ix = if ix = j then .ok true else cmpGeneric E t kj hj ix) ∧
    ∀ k h (t : Tab), lookD E k h t = scanIx (cmpGeneric E t k h) (probeSlots t (u64 h))

theorem lookLaw_proven : LookLaw := by
  have hp0 : ∀ (t : Tab) (cmp : Nat → Py Bool) u,
      probeLook t cmp t.fuel (u &&& t.mask) u = scanIx cmp (probeSlots t u) := by
    intro t cmp u
    have := probeLook_range t cmp u t.fuel 0
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at this
    rw [show u &&& t.mask = ppos t.mask u 0 from rfl, this, ← List.range_eq_range']
    rfl
  refine ⟨fun m u n => ⟨rfl, rfl⟩, pstep_ppos, fun t u => rfl, hp0, scanIx_spec, fun t stop u => ?_,
    fun E => ?_⟩
  · have := findSlot_range t stop u t.fuel 0
    simp only [Nat.mul_zero, Nat.shiftRight_zero] at this
    rw [show u &&& t.mask = ppos t.mask u 0 from rfl, this, ← List.range_eq_range']
  refine ⟨fun a b => rfl, fun a b h => by simp [flagsEq, h], fun a b h => by simp [flagsEq, h],
    fun a o => rfl, fun o b => rfl, fun sk k => ?_, fun t k h ix => rfl, fun t j kj hj ix => rfl,
    fun k h t => hp0 t _ (u64 h)⟩
  unfold keyEq
  by_cases h1 : sk.cls = k.cls <;> by_cases h2 : sk.isbytes = k.isbytes <;> by_cases h3 : sk.s = k.s <;>
    simp [h1, h2, h3]

/-! ### The table operations -/

/-- The table operations of `Objects/dictobject.c` that `_compile`'s dict operations use, each in terms
of the probe loops (`LookLaw`):

- `insert_to_emptydict`: a table of 8 slots, the entry at index 0 in slot `hash & 7`, `dk_usable` 4.
- `insert_combined_dict`: when `dk_usable` is 0, `dictresize` to `calculate_log2_keysize(3 * ma_used)`
  first (its `MemoryError` propagates); then the entry is appended to `dk_entries` and its index goes
  to the first slot of its probe sequence that is `DKIX_EMPTY` or `DKIX_DUMMY`; `dk_usable` drops by 1.
- `dictresize`: `MemoryError` at 64 bits or more; otherwise the live entries in dict order, each in the
  first empty slot of its probe sequence in a table of `DKIX_EMPTY` slots (`buildIdx`), and
  `dk_usable = USABLE_FRACTION(size) - ma_used`.
- `delitem_common`: the slot holding the entry on its probe sequence (`lookdict_index`) becomes
  `DKIX_DUMMY`, and the entry is cleared. -/
def TableLaw : Prop :=
  (Tab.emptyKeys = ⟨0, [.empty], [], 0⟩) ∧
  (∀ (n : Nat), newTab n = ⟨n, List.replicate (2 ^ n) .empty, [], (2 ^ n * 2) / 3⟩) ∧
  (∀ minsize, calcLog2 minsize = bitLength (max minsize 8 - 1)) ∧
  (∀ e : Ent, insertEmpty e =
    ⟨3, (List.replicate 8 .empty).set (u64 e.2.1 &&& 7) (.ent 0), [some e], 4⟩) ∧
  (∀ (t : Tab) (e : Ent),
    let r := if t.usable = 0 then resize t (calcLog2 (t.used * 3)) else .ok t
    (∀ x, r = .error x → insertCombined t e = .error x) ∧
    (∀ t', r = .ok t' →
      (findSlot t' (fun s => !unusable s) t'.fuel (u64 e.2.1 &&& t'.mask) (u64 e.2.1) = none →
        insertCombined t e = .error .modelFuel) ∧
      (∀ i, findSlot t' (fun s => !unusable s) t'.fuel (u64 e.2.1 &&& t'.mask) (u64 e.2.1) = some i →
        insertCombined t e = .ok { t' with idx := t'.idx.set i (.ent t'.ents.length),
                                           ents := t'.ents ++ [some e], usable := t'.usable - 1 }))) ∧
  (∀ (s : Ix), unusable s = true ↔ ∃ ix, s = .ent ix) ∧
  (∀ (t : Tab) (n : Nat), n ≥ 64 → resize t n = .error (.named "MemoryError" "")) ∧
  (∀ (t : Tab) (n : Nat), n < 64 →
    (∀ x, buildIdx (newTab n) t.live 0 = .error x → resize t n = .error x) ∧
    (∀ b, buildIdx (newTab n) t.live 0 = .ok b →
      resize t n = .ok { b with ents := t.live.map some, usable := usableFraction (2 ^ n) - t.used })) ∧
  (∀ (t : Tab) ix, buildIdx t [] ix = .ok t) ∧
  (∀ (t : Tab) (e : Ent) rest ix,
    (findSlot t (· == .empty) t.fuel (u64 e.2.1 &&& t.mask) (u64 e.2.1) = none →
      buildIdx t (e :: rest) ix = .error .modelFuel) ∧
    (∀ i, findSlot t (· == .empty) t.fuel (u64 e.2.1 &&& t.mask) (u64 e.2.1) = some i →
      buildIdx t (e :: rest) ix = buildIdx { t with idx := t.idx.set i (.ent ix) } rest (ix + 1))) ∧
  (∀ (t : Tab) h ix, indexSlot t h ix =
    match findSlot t (fun s => s == .ent ix || s == .empty) t.fuel (u64 h &&& t.mask) (u64 h) with
    | some i => if t.slot i = .ent ix then some i else none
    | none => none) ∧
  (∀ (t : Tab) h ix,
    (indexSlot t h ix = none → delItem t h ix = .error .modelFuel) ∧
    (∀ i, indexSlot t h ix = some i →
      delItem t h ix = .ok { t with idx := t.idx.set i .dummy, ents := t.ents.set ix none })) ∧
  (∀ (t : Tab), t.used = (t.ents.filterMap id).length ∧ t.live = t.ents.filterMap id ∧
    t.mask = 2 ^ t.log2 - 1 ∧ t.fuel = 2 ^ t.log2 + 64 ∧
    (∀ i, t.slot i = t.idx.getD i .empty) ∧ (∀ ix, t.entry ix = t.ents.getD ix none)) ∧
  (∀ h, u64 h = (h % (2 ^ 64 : Int)).toNat) ∧
  (∀ (t : Tab), firstLive t = t.ents.findIdx? Option.isSome)

theorem tableLaw_proven : TableLaw := by
  refine ⟨rfl, fun n => ?_, fun _ => rfl, fun e => rfl, fun t e => ?_, fun s => ?_, fun t n hn => ?_,
    fun t n hn => ?_, fun t ix => rfl, fun t e rest ix => ?_, fun t h ix => rfl, fun t h ix => ?_,
    fun t => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [newTab, usableFraction, Nat.shiftLeft_eq]
  · intro r
    refine ⟨fun x hx => ?_, fun t' ht' => ⟨fun hf => ?_, fun i hf => ?_⟩⟩
    · simp only [insertCombined]; rw [show (if t.usable = 0 then resize t (calcLog2 (t.used * 3)) else .ok t) = r from rfl, hx]
    · simp only [insertCombined]; rw [show (if t.usable = 0 then resize t (calcLog2 (t.used * 3)) else .ok t) = r from rfl, ht']
      simp only [hf]
    · simp only [insertCombined]; rw [show (if t.usable = 0 then resize t (calcLog2 (t.used * 3)) else .ok t) = r from rfl, ht']
      simp only [hf]
  · cases s <;> simp [unusable]
  · simp [resize, hn]
  · have hn' : ¬ n ≥ 64 := by omega
    refine ⟨fun x hx => by simp [resize, hn', hx], fun b hb => by simp [resize, hn', hb]⟩
  · refine ⟨fun hf => by simp [buildIdx, hf], fun i hf => by simp [buildIdx, hf]⟩
  · refine ⟨fun hf => by simp [delItem, hf], fun i hf => by simp [delItem, hf]⟩

/-! ### The dict operations -/

/-- The dict operations `_compile` runs on its key: the hash of the key tuple item by item
(`hash(type(pattern))` and `hash(pattern)` of a `str` or `bytes` cannot fail; `hash(flags)` is the
`int`'s or the object's own, which may raise); `d[key]` (a failed hash that is exactly a `TypeError`
becomes `cannot use 'tuple' as a dict key (...)`, a raising comparison propagates, a miss is `none`);
`d.pop(key, None)` (`ma_used == 0` returns `None` without hashing; otherwise as `d[key]`, the entry
found being deleted by `delitem_common`); `d[key] = p` (`Py_EMPTY_KEYS` takes `insert_to_emptydict`
without a lookup; otherwise an entry found keeps its key and stored hash and gets `p`, and a miss is
`insert_combined_dict`); and the eviction `del d[next(iter(d))]` under
`except (StopIteration, RuntimeError, KeyError)`: when `ma_used >= limit`, the first live entry `j`
(none: `StopIteration`, caught) is looked up by its own stored hash with `cmpDel` (identity for `j`,
`stored == key` for an earlier entry of that hash on the probe sequence); a raising comparison leaves
the dict as it was when `delCatch` holds and propagates otherwise, a miss (`KeyError`) leaves it, and
the entry found is deleted. -/
def DictOpsLaw : Prop :=
  ∀ (E : Env),
    (∀ v, fhashV E (.int v) = .ok (E.ihash v)) ∧ (∀ o, fhashV E (.obj o) = o.hash) ∧
    (∀ m, dictErr (.typeError m) = .typeError s!"cannot use 'tuple' as a dict key ({m})") ∧
    (∀ e, (∀ m, e ≠ .typeError m) → dictErr e = e) ∧
    (∀ pattern f,
      (∀ e, phash pattern = some e → keyHash E pattern f = .error e) ∧
      (phash pattern = none → ∀ e, fhashV E f = .error e → keyHash E pattern f = .error e) ∧
      (∀ fh, fhashV E f = .ok fh →
        (∀ c s, pattern = .str c s → keyHash E pattern f = .ok (some (⟨c, false, s, f⟩, E.thash ⟨c, false, s⟩ fh))) ∧
        (∀ c s, pattern = .bytes c s → keyHash E pattern f = .ok (some (⟨c, true, s, f⟩, E.thash ⟨c, true, s⟩ fh))) ∧
        (∀ o, pattern = .pat o → keyHash E pattern f = .ok none) ∧
        (∀ c, pattern = .obj c none → keyHash E pattern f = .ok none))) ∧
    (∀ (t : Tab),
      (∀ e, getD E (.error e) t = .error (dictErr e)) ∧ getD E (.ok none) t = .ok none ∧
      (∀ k h,
        (∀ e, lookD E k h t = .error e → getD E (.ok (some (k, h))) t = .error e) ∧
        (lookD E k h t = .ok none → getD E (.ok (some (k, h))) t = .ok none) ∧
        (∀ ix, lookD E k h t = .ok (some ix) →
          getD E (.ok (some (k, h))) t = .ok ((t.entry ix).map (·.2.2))))) ∧
    (∀ kh (t : Tab), t.used = 0 → popD E kh t = .ok (none, t)) ∧
    (∀ (t : Tab), t.used ≠ 0 →
      (∀ e, popD E (.error e) t = .error (dictErr e)) ∧ popD E (.ok none) t = .ok (none, t) ∧
      (∀ k h,
        (∀ e, lookD E k h t = .error e → popD E (.ok (some (k, h))) t = .error e) ∧
        (lookD E k h t = .ok none → popD E (.ok (some (k, h))) t = .ok (none, t)) ∧
        (∀ ix, lookD E k h t = .ok (some ix) →
          (∀ e, delItem t h ix = .error e → popD E (.ok (some (k, h))) t = .error e) ∧
          (∀ t', delItem t h ix = .ok t' →
            popD E (.ok (some (k, h))) t = .ok ((t.entry ix).map (·.2.2), t'))))) ∧
    (∀ (t : Tab) (p : PObj),
      (∀ e, setD E (.error e) p t = .error (dictErr e)) ∧ setD E (.ok none) p t = .ok t ∧
      (∀ k h,
        (t.log2 = 0 → setD E (.ok (some (k, h))) p t = .ok (insertEmpty (k, h, p))) ∧
        (t.log2 ≠ 0 →
          (∀ e, lookD E k h t = .error e → setD E (.ok (some (k, h))) p t = .error e) ∧
          (lookD E k h t = .ok none → setD E (.ok (some (k, h))) p t = insertCombined t (k, h, p)) ∧
          (∀ ix, lookD E k h t = .ok (some ix) → setD E (.ok (some (k, h))) p t =
            .ok { t with ents := t.ents.modify ix (Option.map fun q => (q.1, q.2.1, p)) })))) ∧
    (∀ limit (t : Tab),
      (t.used < limit → evict E limit t = .ok t) ∧
      (t.used ≥ limit →
        (firstLive t = none → evict E limit t = .ok t) ∧
        (∀ j, firstLive t = some j → t.entry j = none → evict E limit t = .ok t) ∧
        (∀ j kj hj v, firstLive t = some j → t.entry j = some (kj, hj, v) →
          let r := probeLook t (cmpDel E t j kj hj) t.fuel (u64 hj &&& t.mask) (u64 hj)
          (∀ e, r = .error e → E.delCatch e = true → e ≠ .modelFuel → evict E limit t = .ok t) ∧
          (∀ e, r = .error e → (E.delCatch e = false ∨ e = .modelFuel) → evict E limit t = .error e) ∧
          (r = .ok none → evict E limit t = .ok t) ∧
          (∀ ix, r = .ok (some ix) → evict E limit t = delItem t hj ix))))

theorem dictOpsLaw_proven : DictOpsLaw := by
  intro E
  refine ⟨fun v => rfl, fun o => rfl, fun m => rfl, fun e he => ?_, fun pattern f => ?_,
    fun t => ?_, fun kh t h0 => ?_, fun t hu => ?_, fun t p => ?_, fun limit t => ?_⟩
  · cases e with
    | typeError m => exact absurd rfl (he m)
    | _ => rfl
  · refine ⟨fun e he => by simp [keyHash, he], fun hp e he => by simp [keyHash, hp, he],
      fun fh hf => ⟨fun c s h => ?_, fun c s h => ?_, fun o h => ?_, fun c h => ?_⟩⟩ <;>
      subst h <;> simp [keyHash, phash, hf]
  · refine ⟨fun e => rfl, rfl, fun k h => ⟨fun e he => ?_, fun he => ?_, fun ix he => ?_⟩⟩
    · simp [getD, he]
    · simp [getD, he]
    · simp [getD, he]
  · simp [popD, h0]
  · refine ⟨fun e => by simp [popD, hu], by simp [popD, hu],
      fun k h => ⟨fun e he => ?_, fun he => ?_, fun ix he => ⟨fun e hd => ?_, fun t' hd => ?_⟩⟩⟩
    · simp [popD, hu, he]
    · simp [popD, hu, he]
    · simp [popD, hu, he, hd]
    · simp [popD, hu, he, hd]
  · refine ⟨fun e => rfl, rfl, fun k h => ⟨fun h0 => by simp [setD, h0], fun h0 => ⟨fun e he => ?_,
      fun he => ?_, fun ix he => ?_⟩⟩⟩
    · simp [setD, h0, he]
    · simp [setD, h0, he]
    · simp [setD, h0, he]
  · refine ⟨fun hl => ?_, fun hl => ⟨fun hf => ?_, fun j hf he => ?_, fun j kj hj v hf he => ?_⟩⟩
    · have : ¬ t.used ≥ limit := by omega
      simp [evict, this]
    · simp [evict, hl, hf]
    · simp [evict, hl, hf, he]
    · intro r
      have hr : probeLook t (cmpDel E t j kj hj) t.fuel (u64 hj &&& t.mask) (u64 hj) = r := rfl
      refine ⟨fun e hq hc hm => ?_, fun e hq hc => ?_, fun hq => ?_, fun ix hq => ?_⟩
      · simp [evict, hl, hf, he, hr, hq, hc, hm]
      · rcases hc with hc | hc
        · simp [evict, hl, hf, he, hr, hq, hc]
        · subst hc; simp [evict, hl, hf, he, hr, hq]
      · simp [evict, hl, hf, he, hr, hq]
      · simp [evict, hl, hf, he, hr, hq]

/-! ### `_compile` -/

/-- `_compile(pattern, flags)`, `Lib/re/__init__.py:332-374`, every path, for any state of the two
caches. `flags` is first replaced by its `.value` if it is a `RegexFlag` (`:334-335`). `kh` is the key
`(type(pattern), pattern, flags)` with its hash, or the exception hashing it raises (`DictOpsLaw`).

- `return _cache2[key]` (`:336-337`): a hit returns with nothing changed; an exception other than a
  `KeyError` propagates with nothing changed; a miss, or a `KeyError` (from a hash or a comparison:
  `except KeyError: pass`, `:338-339`), goes on.
- `p = _cache.pop(key, None)` (`:341-343`): its exception propagates with nothing changed; a hit (the
  entry deleted) goes to the tail (`StoreLaw`).
- Otherwise, with `_cache` as `pop` left it: a compiled pattern (`:345-349`) whose `flags` is false
  (`__bool__` may raise) is returned as it is, and one with true flags is a `ValueError`; another
  object that is not a `str` or `bytes` is a `TypeError` (`:350-351`); a string is compiled by
  `_compiler.compile` (`:352`), whose exception propagates; the new pattern object (the next identity)
  is returned uncached when `flags & DEBUG` (`:353-354`; may raise) is true, and otherwise the eviction
  from `_cache` runs when it holds `_MAXCACHE` or more (`:355-363`; its uncaught exception propagates
  with nothing stored) and the tail stores it. -/
def CompileLaw : Prop :=
  (∀ v, flagsValue (.int v) = .int v ∧ flagsValue (.rflag v) = .int v ∧
    truthF (.int v) = .ok (decide (v ≠ 0)) ∧ debugF (.int v) = .ok (decide (v / 128 % 2 = 1))) ∧
  (∀ o, flagsValue (.obj o) = .obj o ∧ truthF (.obj o) = o.truth ∧ debugF (.obj o) = o.band) ∧
  ∀ (E : Env) (st : St) (pattern : MArg) (flags : FArg),
    let f := flagsValue flags
    let kh := keyHash E pattern f
    (∀ p, getD E kh st.c2 = .ok (some p) → compileM E st pattern flags = (.ok p, st)) ∧
    (∀ e, getD E kh st.c2 = .error e → E.isKE e = false → compileM E st pattern flags = (.error e, st)) ∧
    ((getD E kh st.c2 = .ok none ∨ ∃ e, getD E kh st.c2 = .error e ∧ E.isKE e = true) →
      (∀ e, popD E kh st.c1 = .error e → compileM E st pattern flags = (.error e, st)) ∧
      (∀ p c1, popD E kh st.c1 = .ok (some p, c1) →
        compileM E st pattern flags = store E kh p { st with c1 }) ∧
      (∀ c1, popD E kh st.c1 = .ok (none, c1) →
        (∀ o, pattern = .pat o →
          (∀ e, truthF f = .error e → compileM E st pattern flags = (.error e, { st with c1 })) ∧
          (truthF f = .ok true → compileM E st pattern flags =
            (.error (.valueError "cannot process flags argument with a compiled pattern"), { st with c1 })) ∧
          (truthF f = .ok false → compileM E st pattern flags = (.ok o, { st with c1 }))) ∧
        (∀ c he, pattern = .obj c he → compileM E st pattern flags =
            (.error (.typeError "first argument must be string or compiled pattern"), { st with c1 })) ∧
        (∀ c s (b : Bool), pattern = (if b then .bytes c s else .str c s) →
          (∀ e, E.cc ⟨c, b, s⟩ f = .error e → compileM E st pattern flags = (.error e, { st with c1 })) ∧
          (∀ q, E.cc ⟨c, b, s⟩ f = .ok q →
            (∀ e, debugF f = .error e →
              compileM E st pattern flags = (.error e, { st with c1, next := st.next + 1 })) ∧
            (debugF f = .ok true →
              compileM E st pattern flags = (.ok ⟨st.next, q⟩, { st with c1, next := st.next + 1 })) ∧
            (debugF f = .ok false →
              (∀ e, evict E st.max1 c1 = .error e →
                compileM E st pattern flags = (.error e, { st with c1, next := st.next + 1 })) ∧
              (∀ c1', evict E st.max1 c1 = .ok c1' →
                compileM E st pattern flags = store E kh ⟨st.next, q⟩
                  { st with next := st.next + 1, c1 := c1' }))))))

/-- The tail of `_compile`, `:365-374`: `_cache[key] = p` (its exception propagates with `_cache` as it
was); then the eviction from `_cache2` when it holds `_MAXCACHE2` or more (its uncaught exception
propagates with `_cache` stored and `_cache2` as it was); then `_cache2[key] = p` (its exception
propagates with `_cache` stored and `_cache2` as the eviction left it); then `p`. -/
def StoreLaw : Prop :=
  ∀ (E : Env) (kh : Py (Option (KObj × Int))) (p : PObj) (st : St),
    (∀ e, setD E kh p st.c1 = .error e → store E kh p st = (.error e, st)) ∧
    (∀ c1, setD E kh p st.c1 = .ok c1 →
      (∀ e, evict E st.max2 st.c2 = .error e → store E kh p st = (.error e, { st with c1 })) ∧
      (∀ c2, evict E st.max2 st.c2 = .ok c2 →
        (∀ e, setD E kh p c2 = .error e → store E kh p st = (.error e, { st with c1, c2 })) ∧
        (∀ c2', setD E kh p c2 = .ok c2' → store E kh p st = (.ok p, { st with c1, c2 := c2' }))))

theorem storeLaw_proven : StoreLaw := by
  intro E kh p st
  refine ⟨fun e he => by simp [store, he], fun c1 h1 => ⟨fun e he => ?_, fun c2 h2 => ⟨fun e he => ?_,
    fun c2' he => ?_⟩⟩⟩
  · simp [store, h1, he]
  · simp [store, h1, h2, he]
  · simp [store, h1, h2, he]

theorem compileLaw_proven : CompileLaw := by
  unfold CompileLaw
  refine ⟨fun v => ⟨rfl, rfl, rfl, rfl⟩, fun o => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro E st pattern flags f kh
  have hkh : keyHash E pattern (flagsValue flags) = kh := rfl
  have hmiss : (getD E kh st.c2 = .ok none ∨ ∃ e, getD E kh st.c2 = .error e ∧ E.isKE e = true) →
      compileM E st pattern flags = compileMiss E st pattern f kh := by
    rintro (h | ⟨e, h, hk⟩)
    · simp only [compileM, hkh, h]; rfl
    · simp only [compileM, hkh, h, hk, ite_true]; rfl
  refine ⟨fun p h => ?_, fun e h hk => ?_, fun hm => ?_⟩
  · simp only [compileM, hkh, h]
  · simp only [compileM, hkh, h, hk, Bool.false_eq_true, ite_false]
  rw [hmiss hm]
  refine ⟨fun e he => by simp [compileMiss, he], fun p c1 he => by simp [compileMiss, he],
    fun c1 he => ⟨fun o ho => ?_, fun c he' ho => ?_, fun c s b ho => ?_⟩⟩
  · subst ho
    refine ⟨fun e ht => ?_, fun ht => ?_, fun ht => ?_⟩ <;> simp [compileMiss, he, ht]
  · subst ho; simp [compileMiss, he, isstring]
  · have hstr : isstring pattern = true := by subst ho; cases b <;> rfl
    have hsrc : srcOf pattern = ⟨c, b, s⟩ := by subst ho; cases b <;> rfl
    have hnp : ∀ o, pattern ≠ .pat o := by intro o h; subst ho; cases b <;> cases h
    have hmid : (∀ o, pattern ≠ .pat o) →
        compileMiss E st pattern f kh =
          (match E.cc (srcOf pattern) f with
           | .error e => (.error e, { st with c1 })
           | .ok q =>
             match debugF f with
             | .error e => (.error e, { st with c1, next := st.next + 1 })
             | .ok true => (.ok ⟨st.next, q⟩, { st with c1, next := st.next + 1 })
             | .ok false =>
               match evict E st.max1 c1 with
               | .error e => (.error e, { st with c1, next := st.next + 1 })
               | .ok c1' => store E kh ⟨st.next, q⟩ { st with next := st.next + 1, c1 := c1' }) := by
      intro hnp'
      cases pattern with
      | pat o => exact absurd rfl (hnp' o)
      | obj c' e' => cases hstr
      | _ =>
        simp only [compileMiss, he, hstr, Bool.not_true, Bool.false_eq_true, ite_false]
        cases E.cc _ f with
        | error e => rfl
        | ok q => cases debugF f with
          | error e => rfl
          | ok b =>
            cases b
            · cases evict E st.max1 c1 <;> rfl
            · rfl
    rw [hmid hnp, hsrc]
    refine ⟨fun e hc => by rw [hc], fun q hc => ⟨fun e hd => by rw [hc, hd], fun hd => by rw [hc, hd],
      fun hd => ⟨fun e hv => by rw [hc, hd]; simp only [hv], fun c1' hv => by rw [hc, hd]; simp only [hv]⟩⟩⟩

/-- `_compile`, `Lib/re/__init__.py:332-374`, whole: the probe loops of its two dicts (`LookLaw`), the
table operations (`TableLaw`), the dict operations on its key (`DictOpsLaw`), its tail (`StoreLaw`)
and its paths (`CompileLaw`). -/
def CompileCacheLaw : Prop := LookLaw ∧ TableLaw ∧ DictOpsLaw ∧ StoreLaw ∧ CompileLaw

theorem compileCacheLaw_proven : CompileCacheLaw :=
  ⟨lookLaw_proven, tableLaw_proven, dictOpsLaw_proven, storeLaw_proven, compileLaw_proven⟩

/-! ### Slot order is not insertion order -/

/-- A flags object of the witnesses below: an `int` subclass of value 0 whose `__hash__` is 12345. -/
def wF (i : Nat) : FObj := ⟨i, "F", .ok 12345, .ok false, .ok false⟩

/-- The environment of the witnesses: every key `('a', F)` has the same hash; `F.__eq__` follows
`rule` on the identities (stored, new); `except (StopIteration, RuntimeError, KeyError)`. -/
def wEnv (rule : Nat → Nat → Py Bool) : Env :=
  ⟨fun _ _ => .ok default,
   fun a b => match a, b with
     | .obj x, .obj y => rule x.id y.id
     | _, _ => .ok false,
   fun _ fh => fh, fun v => v, fun e => e.className == "KeyError",
   fun e => e.className == "StopIteration" || e.className == "RuntimeError" || e.className == "KeyError"⟩

/-- `re._compile('a', F_i)` for each `i` in turn, from `st`, the results and the final state. -/
def wRun (E : Env) (st : St) : List Nat → List (Py PObj) × St
  | [] => ([], st)
  | i :: rest =>
    let (r, st') := compileM E st (.str "str" [97]) (.obj (wF i))
    let (rs, st'') := wRun E st' rest
    (r :: rs, st'')

/-- The identities of the flags of the keys in dict order. -/
def wKeys (t : Tab) : List Nat :=
  t.live.map fun e => match e.1.f with
    | .obj o => o.id
    | .int _ => 0

/-- The lookup the earlier model made: the entries of the hash in dict order. -/
def insertionOrderLook (E : Env) (k : KObj) (h : Int) (t : Tab) : Py (Option Nat) :=
  scanIx (fun ix => match t.ents.getD ix none with
      | some (sk, eh, _) => if eh = h then keyEq E sk k else .ok false
      | none => .ok false)
    (((List.range t.ents.length).filter (fun ix => (t.ents.getD ix none).isSome)).map Ix.ent ++ [.empty])

/-- The reviewer's scenario, run on 3.15.2 with `re._MAXCACHE2 = 3` and `class F(int)` whose `__hash__`
is 12345 (`scratch` script, output `1 cache2 ['B', 'X', 'C']` and `1 returned C`): `_compile('a', F)`
for A (0), P (1), B (2), X (3: evicts A, takes its `DKIX_DUMMY` slot) and C (4: evicts P, takes its
slot), then K (5), where `B.__eq__(K)` raises `RuntimeError` and `C.__eq__(K)` is true. The probe
sequence meets X, then C, so K's lookup in `_cache2` returns C's pattern; scanning the same table in
dict order (B, X, C), as the earlier model did, raises `RuntimeError` at B. -/
theorem reviewer_scenario_witness :
    let E := wEnv (fun s n => if n = 5 ∧ s = 2 then .error (.named "RuntimeError" "B compared")
                              else if n = 5 ∧ s = 4 then .ok true else .ok (decide (s = n)))
    let st0 : St := { St.init 0 0 with max2 := 3 }
    let (rs, st) := wRun E st0 [0, 1, 2, 3, 4, 5]
    let k : KObj := ⟨"str", false, [97], .obj (wF 5)⟩
    wKeys st.c2 = [2, 3, 4] ∧
    (match rs.getD 5 (.error .modelFuel) with | .ok p => p.id == 4 | .error _ => false) = true ∧
    (match insertionOrderLook E k 12345 (wRun E st0 [0, 1, 2, 3, 4]).2.c2 with
      | .error (.named "RuntimeError" _) => true | _ => false) = true := by
  decide +kernel

/-- The eviction compares: on 3.15.2 with `re._MAXCACHE2 = 2` and the same `F`, after A (0), B (1)
and C (2) (C took A's `DKIX_DUMMY` slot, before B on the probe sequence), `_compile('a', D)` deletes
the oldest key B with `del _cache2[next(iter(_cache2))]`, whose lookup compares C first: with
`C.__eq__(B)` raising `ValueError` the call raises it, `_cache` holding D and `_cache2` unchanged
(B, C); with `C.__eq__(B)` true, C is the entry deleted (B, D); with `RuntimeError`, `except` swallows
it and nothing is deleted (B, C, D). (Output `2 raised ValueError C vs B`, `2 cache2 ['B', 'C'] cache
['A', 'B', 'C', 'D']`, `3 cache2 ['B', 'D']`, `4 cache2 ['B', 'C', 'D']`.) -/
theorem eviction_compare_witness :
    let run (r : Py Bool) :=
      wRun (wEnv (fun s n => if s = 2 ∧ n = 1 then r else .ok (decide (s = n))))
        { St.init 0 0 with max2 := 2 } [0, 1, 2, 3]
    (match (run (.error (.valueError "C vs B"))).1.getD 3 (.error .modelFuel) with
      | .error (.valueError _) => true | _ => false) = true ∧
    wKeys (run (.error (.valueError "C vs B"))).2.c2 = [1, 2] ∧
    wKeys (run (.error (.valueError "C vs B"))).2.c1 = [0, 1, 2, 3] ∧
    wKeys (run (.ok true)).2.c2 = [1, 3] ∧
    wKeys (run (.error (.named "RuntimeError" "C vs B"))).2.c2 = [1, 2, 3] := by
  decide +kernel

end PyLean.TextLibs.Re.Mod
