import PyLean.DictSet.Managed315

/-!
Properties of the instance-dictionary functions of `Managed315.lean` (CPython 3.15.2,
`Objects/dictobject.c`).
-/

namespace PyLean.DictSet

open PyLean

/-! ## `clone_combined_dict_keys` -/

/-- `clone_combined_dict_keys`, for every allocator, identity and keys object. It asks
`PyMem_Malloc` for exactly `_PyDict_KeysSize(orig->ma_keys)` bytes; when that fails the answer is
`MemoryError`. Otherwise the clone is the keys object byte for byte (size, kind, usable count, index
table, entries) under its new identity, except that its version is 0: "The keys version must be
unique per keys object: the specializer and the JIT optimizer rely on it to identify a dict's keys"
(:1007-1009). So the next version handed out for the clone is a new one: while the counter is above
every version handed out so far (the original's included), the clone never gets the original's.
It is the keys object the fast path of `dict.copy` (`cloneCombinedDictKeys`, difftested) builds. -/
def CloneKeysSpec : Prop :=
  ∀ (K V : Type) (malloc : Nat → Bool) (id : Nat) (k : Keys K V),
    (malloc k.bytes = false → cloneCombinedDictKeys315 malloc id k = .error memoryError) ∧
    (malloc k.bytes = true → ∃ k', cloneCombinedDictKeys315 malloc id k = .ok k' ∧
      k'.version = 0 ∧ k'.ident = id ∧ k'.log2Size = k.log2Size ∧ k'.kind = k.kind ∧
      k'.usable = k.usable ∧ k'.indices = k.indices ∧ k'.entries = k.entries ∧
      k'.bytes = k.bytes ∧ k' = cloneCombinedDictKeys id k ∧
      ∀ nxt, k.version < nxt → ∃ v k'' n', dictKeysGetVersionForCurrentState k' nxt = (.ok (v, k''), n') ∧
        v ≠ k.version)

theorem cloneKeysSpec_proven : CloneKeysSpec := by
  intro K V malloc id k
  refine ⟨fun h => by simp [cloneCombinedDictKeys315, h], fun h => ?_⟩
  refine ⟨{ k with ident := id, version := 0 }, by simp [cloneCombinedDictKeys315, h], rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, fun nxt hlt => ?_⟩
  have hn : nxt ≠ 0 := by omega
  refine ⟨nxt, { k with ident := id, version := nxt }, (nxt + 1) % 2 ^ 32, ?_, by omega⟩
  simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, hn]

/-! ## `_PyDict_NewKeysForClass` -/

section NewKeys
variable {K V : Type} [DecidableEq K] {P : Proto K (PyDict K V)} {hf : K → Int} {eqv : K → K → Bool}

omit [DecidableEq K] in
theorem appendEntry_entries {W : Type} {k k' : Keys K W} {key : K} {hash : Int} {v : W}
    (h : appendEntry k key hash v = .ok k') : k'.entries = k.entries ++ [some ⟨key, hash, v⟩] := by
  unfold appendEntry at h
  split at h
  · injection h with h
    rw [← h]
  · cases h

omit [DecidableEq K] in
theorem entry_append {W : Type} {k k' : Keys K W} {key : K} {hash : Int} {v : W}
    (h : k'.entries = k.entries ++ [some ⟨key, hash, v⟩]) (ix : Nat) (e : Ent K W)
    (he : k'.entry ix = some e) : k.entry ix = some e ∨ e = ⟨key, hash, v⟩ := by
  simp only [Keys.entry, h] at he
  by_cases hlt : ix < k.entries.length
  · left
    simpa [Keys.entry, List.getElem?_append_left hlt] using he
  · right
    rw [List.getElem?_append_right (by omega)] at he
    by_cases h0 : ix - k.entries.length = 0
    · rw [h0] at he
      simpa using he.symm
    · have : [some (⟨key, hash, v⟩ : Ent K W)][ix - k.entries.length]? = none := by
        simp; omega
      rw [this] at he
      simp at he

/-- An attribute `_PyDict_NewKeysForClass` puts in the keys: an exact `str` with its hash cached. -/
def Eligible (P : Proto K (PyDict K V)) (cached : K → Option Int) (a : K) : Prop :=
  P.isStr a = true ∧ (cached a).isSome = true

/-- The keys hold an entry equal to `a`. -/
def Holds (eqv : K → K → Bool) (k : Keys K Unit) (a : K) : Prop :=
  ∃ ix e, k.entry ix = some e ∧ eqv e.key a = true

theorem insertSplitKey_cases (H : Honest P hf eqv) {k : Keys K Unit} (w : SharedOK hf eqv P.isStr k)
    (a : K) (hs : P.isStr a = true) :
    ∃ ix k', insertSplitKey P k a (hf a) = .ok (ix, k') ∧ SharedOK hf eqv P.isStr k' ∧
      (∀ b, Holds eqv k b → Holds eqv k' b) ∧
      (∀ jx e, k'.entry jx = some e → k.entry jx = some e ∨ e.key = a) ∧
      ((ix == DKIX_EMPTY) = false → Holds eqv k' a) ∧
      ((ix == DKIX_EMPTY) = true → k' = k ∧ k.usable ≤ 0) ∧
      ((ix == DKIX_EMPTY) = true → ¬ Holds eqv k a) ∧
      ((ix == DKIX_EMPTY) = false → ∃ j : Nat, ix = j ∧ ∃ e, k'.entry j = some e ∧ eqv e.key a = true ∧
        (k.entry j = some e ∨ (j = k.nentries ∧ ∀ e', k.entry j = some e' → False))) ∧
      sharedKeysUsableSize k' = sharedKeysUsableSize k := by
  rcases dichotomy (eqv := eqv) k a with ⟨jx, e, he, heq⟩ | hno
  · have hl := lookupUnicode_found H k w.core w.kind a hs jx e he heq
    have h1 : ((jx : Int) == DKIX_EMPTY) = false := by simp [DKIX_EMPTY]
    have hr : insertSplitKey P k a (hf a) = .ok ((jx : Int), k) := by
      simp [insertSplitKey, hl, h1]
    exact ⟨_, _, hr, w, fun b hb => hb, fun jx e he => Or.inl he, fun _ => ⟨jx, e, he, heq⟩,
      fun h => (by rw [h1] at h; cases h), fun h => (by rw [h1] at h; cases h),
      fun _ => ⟨jx, rfl, e, he, heq, Or.inl he⟩, rfl⟩
  · have hl := lookupUnicode_missing H k w.core w.kind a hs hno
    by_cases hus : k.usable ≤ 0
    · have h1 : decide (k.usable > 0) = false := by simp; omega
      have hr : insertSplitKey P k a (hf a) = .ok (DKIX_EMPTY, k) := by
        simp [insertSplitKey, hl, h1]
      exact ⟨_, _, hr, w, fun b hb => hb, fun jx e he => Or.inl he,
        fun h => (by simp at h), fun _ => ⟨rfl, hus⟩,
        fun _ ⟨jx, e, he, heq⟩ => (by rw [hno jx e he] at heq; cases heq),
        fun h => (by simp at h), rfl⟩
    · have hpos : 0 < k.usable := by omega
      obtain ⟨k2, h1, _, _, hn2, hu2, _, _, hold, hnew⟩ :=
        appendEntry_core H k w.core hpos a () hno (fun _ => hs)
      have h2 : decide (k.usable > 0) = true := by simp; omega
      have hr : insertSplitKey P k a (hf a) = .ok ((k.nentries : Int), k2) := by
        simp [insertSplitKey, hl, h2, h1]
      have hent := appendEntry_entries h1
      have hne : ((k.nentries : Int) == DKIX_EMPTY) = false := by simp [DKIX_EMPTY]
      refine ⟨_, _, hr, sharedOK_insert H w a hs _ hr, fun b ⟨jx, e, he, heq⟩ => ⟨jx, e, hold jx e he, heq⟩,
        fun jx e he => ?_, fun _ => ⟨k.nentries, _, hnew, H.refl a⟩, fun h => (by rw [hne] at h; cases h),
        fun h => (by rw [hne] at h; cases h),
        fun _ => ⟨k.nentries, rfl, _, hnew, H.refl a, Or.inr ⟨rfl, fun e' he' => by
          have := entry_lt k _ e' he'; omega⟩⟩, ?_⟩
      · rcases entry_append hent jx e he with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [h])
      · simp only [sharedKeysUsableSize]
        have : k2.entries.length = k.entries.length + 1 := hn2
        rw [this, hu2]
        congr 1
        omega

/-- The loop of `_PyDict_NewKeysForClass` on keys that are there. -/
theorem newKeysLoop_ok (H : Honest P hf eqv) (cached : K → Option Int)
    (hc : ∀ a h, cached a = some h → h = hf a) :
    ∀ (items : List K) (k : Keys K Unit), SharedOK hf eqv P.isStr k →
      ∃ k', newKeysForClassLoop P cached items (some k) = .ok (some k') ∧ SharedOK hf eqv P.isStr k' ∧
        (∀ b, Holds eqv k b → Holds eqv k' b) ∧
        (∀ jx e, k'.entry jx = some e → k.entry jx = some e ∨ ∃ a ∈ items, Eligible P cached a ∧ e.key = a) ∧
        (∀ a ∈ items, Eligible P cached a → Holds eqv k' a ∨ k'.usable ≤ 0) := by
  intro items
  induction items with
  | nil =>
    intro k w
    exact ⟨k, rfl, w, fun b hb => hb, fun jx e he => Or.inl he, fun a ha => by simp at ha⟩
  | cons a rest ih =>
    intro k w
    by_cases hs : P.isStr a = true
    · cases hca : cached a with
      | none =>
        obtain ⟨k', hr, w', hk, hent, hall⟩ := ih k w
        refine ⟨k', by simp [newKeysForClassLoop, hs, hca, hr], w', hk, fun jx e he => ?_, ?_⟩
        · rcases hent jx e he with h | ⟨b, hb, hel, heq⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hel, heq⟩
        · intro b hb hel
          rcases List.mem_cons.mp hb with rfl | hb
          · simp [Eligible, hca] at hel
          · exact hall b hb hel
      | some h =>
        have hh : h = hf a := hc a h hca
        subst hh
        obtain ⟨ix, k1, hi, w1, hk1, hent1, hhold, hempty, -, -, -⟩ := insertSplitKey_cases H w a hs
        have hela : Eligible P cached a := ⟨hs, by simp [hca]⟩
        by_cases hix : (ix == DKIX_EMPTY) = true
        · obtain ⟨rfl, hus⟩ := hempty hix
          refine ⟨k1, by simp [newKeysForClassLoop, hs, hca, hi, hix], w, fun b hb => hb,
            fun jx e he => Or.inl he, fun b _ _ => Or.inr hus⟩
        · have hix : (ix == DKIX_EMPTY) = false := by simpa using hix
          obtain ⟨k', hr, w', hk, hent, hall⟩ := ih k1 w1
          refine ⟨k', by simp [newKeysForClassLoop, hs, hca, hi, hix, hr], w', fun b hb => hk b (hk1 b hb),
            fun jx e he => ?_, ?_⟩
          · rcases hent jx e he with h | ⟨b, hb, hel, heq⟩
            · rcases hent1 jx e h with h' | h'
              · exact Or.inl h'
              · exact Or.inr ⟨a, List.mem_cons_self .., hela, h'⟩
            · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hel, heq⟩
          · intro b hb hel
            rcases List.mem_cons.mp hb with rfl | hb
            · exact Or.inl (hk _ (hhold hix))
            · exact hall b hb hel
    · have hs' : P.isStr a = false := by simpa using hs
      obtain ⟨k', hr, w', hk, hent, hall⟩ := ih k w
      refine ⟨k', by simp [newKeysForClassLoop, hs', hr], w', hk, fun jx e he => ?_, ?_⟩
      · rcases hent jx e he with h | ⟨b, hb, hel, heq⟩
        · exact Or.inl h
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hel, heq⟩
      · intro b hb hel
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd hel.1 (by simp [hs'])
        · exact hall b hb hel

/-- The loop with NULL keys: nothing to do when no attribute qualifies. -/
theorem newKeysLoop_null (cached : K → Option Int) :
    ∀ (items : List K), (∀ a ∈ items, Eligible P cached a → False) →
      newKeysForClassLoop P cached items none = .ok none := by
  intro items
  induction items with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro hno
    have hr := ih (fun b hb => hno b (List.mem_cons_of_mem _ hb))
    by_cases hs : P.isStr a = true
    · cases hca : cached a with
      | none => simp [newKeysForClassLoop, hs, hca, hr]
      | some h => exact absurd ⟨hs, by simp [hca]⟩ (hno a List.mem_cons_self)
    · simp [newKeysForClassLoop, hs, hr]

/-- The loop with NULL keys reaching a qualifying attribute: `insert_split_key(NULL, ...)`. -/
theorem newKeysLoop_null_crash (cached : K → Option Int) (pre : List K) (a : K) (rest : List K)
    (hpre : ∀ b ∈ pre, Eligible P cached b → False) (ha : Eligible P cached a) :
    newKeysForClassLoop P cached (pre ++ a :: rest) none = .error (crash "insert_split_key(NULL)") := by
  induction pre with
  | nil =>
    obtain ⟨hs, hc⟩ := ha
    cases hca : cached a with
    | none => simp [hca] at hc
    | some h => simp [newKeysForClassLoop, hs, hca]
  | cons b pre ih =>
    have hr := ih (fun c hc => hpre c (List.mem_cons_of_mem _ hc))
    by_cases hs : P.isStr b = true
    · cases hcb : cached b with
      | none => simp [newKeysForClassLoop, hs, hcb, hr]
      | some h => exact absurd ⟨hs, by simp [hcb]⟩ (hpre b List.mem_cons_self)
    · simp [newKeysForClassLoop, hs, hr]

/-- An attribute `_PyDict_NewKeysForClass` puts in the keys, as a test: an exact `str` with its hash
cached. -/
def eligB (P : Proto K (PyDict K V)) (cached : K → Option Int) (a : K) : Bool :=
  P.isStr a && (cached a).isSome

/-- The shared-key entry of attribute `a`: the key, its hash, no value. -/
def entOf (hf : K → Int) (a : K) : Option (Ent K Unit) := some ⟨a, hf a, ()⟩

omit [DecidableEq K] in
/-- The keys `_PyDict_NewKeysForClass` should end with, as a list operation on
`__static_attributes__` that knows nothing of the table: walking the attributes in order, one that
qualifies (`elig`) and is not already kept (under `eqv`) is kept while fewer than
`SHARED_KEYS_MAX_SIZE` are; the first one that qualifies, is new, and does not fit ends the walk. -/
def staticKeyList (eqv : K → K → Bool) (elig : K → Bool) : List K → List K → List K
  | acc, [] => acc
  | acc, a :: rest =>
    if elig a then
      if acc.any (fun b => eqv b a) then staticKeyList eqv elig acc rest
      else if acc.length < SHARED_KEYS_MAX_SIZE then staticKeyList eqv elig (acc ++ [a]) rest
      else acc
    else staticKeyList eqv elig acc rest

omit [DecidableEq K] in
theorem holds_entOf {k : Keys K Unit} {acc : List K} (hk : k.entries = acc.map (entOf hf)) (a : K) :
    Holds eqv k a ↔ acc.any (fun b => eqv b a) = true := by
  constructor
  · rintro ⟨ix, e, he, heq⟩
    simp only [Keys.entry, hk, List.getElem?_map] at he
    cases hb : acc[ix]? with
    | none => simp [hb] at he
    | some b =>
      simp only [hb, Option.map_some, entOf, Option.join_some, Option.some.injEq] at he
      subst he
      exact List.any_eq_true.mpr ⟨b, List.mem_of_getElem? hb, heq⟩
  · intro h
    obtain ⟨b, hb, heq⟩ := List.any_eq_true.mp h
    obtain ⟨ix, hix⟩ := List.getElem?_of_mem hb
    exact ⟨ix, ⟨b, hf b, ()⟩, by simp [Keys.entry, hk, List.getElem?_map, hix, entOf], heq⟩

/-- `insert_split_key` on well-formed shared keys, for an exact `str` with its true hash, case by
case: a key already there is its index with the keys unchanged; a new key with no room is
`DKIX_EMPTY` with the keys unchanged; a new key with room is appended at `dk_nentries`, one fewer
usable. -/
theorem insertSplitKey_exact (H : Honest P hf eqv) {k : Keys K Unit} (w : SharedOK hf eqv P.isStr k)
    (a : K) (hs : P.isStr a = true) :
    (Holds eqv k a → ∃ ix, insertSplitKey P k a (hf a) = .ok (ix, k) ∧ (ix == DKIX_EMPTY) = false) ∧
    (¬ Holds eqv k a → k.usable ≤ 0 → insertSplitKey P k a (hf a) = .ok (DKIX_EMPTY, k)) ∧
    (¬ Holds eqv k a → 0 < k.usable → ∃ k', insertSplitKey P k a (hf a) = .ok ((k.nentries : Int), k') ∧
      k'.entries = k.entries ++ [entOf hf a] ∧ k'.usable = k.usable - 1 ∧
      k'.log2Size = k.log2Size ∧ k'.kind = k.kind ∧ SharedOK hf eqv P.isStr k') := by
  refine ⟨fun ⟨jx, e, he, heq⟩ => ?_, fun hn hus => ?_, fun hn hpos => ?_⟩
  · have hl := lookupUnicode_found H k w.core w.kind a hs jx e he heq
    have h1 : ((jx : Int) == DKIX_EMPTY) = false := by simp [DKIX_EMPTY]
    exact ⟨jx, by simp [insertSplitKey, hl, h1], h1⟩
  · have hno : ∀ ix e, k.entry ix = some e → eqv e.key a = false := by
      intro ix e he
      cases h : eqv e.key a with
      | false => rfl
      | true => exact absurd ⟨ix, e, he, h⟩ hn
    have hl := lookupUnicode_missing H k w.core w.kind a hs hno
    have h1 : decide (k.usable > 0) = false := by simp; omega
    simp [insertSplitKey, hl, h1]
  · have hno : ∀ ix e, k.entry ix = some e → eqv e.key a = false := by
      intro ix e he
      cases h : eqv e.key a with
      | false => rfl
      | true => exact absurd ⟨ix, e, he, h⟩ hn
    have hl := lookupUnicode_missing H k w.core w.kind a hs hno
    obtain ⟨k2, h1, _, hkind, _, hu2, _, hlog, _, _⟩ :=
      appendEntry_core H k w.core hpos a () hno (fun _ => hs)
    have h2 : decide (k.usable > 0) = true := by simp; omega
    have hr : insertSplitKey P k a (hf a) = .ok ((k.nentries : Int), k2) := by
      simp [insertSplitKey, hl, h2, h1]
    exact ⟨k2, hr, appendEntry_entries h1, hu2, hlog, hkind, sharedOK_insert H w a hs _ hr⟩

/-- The loop of `_PyDict_NewKeysForClass` keeps exactly `staticKeyList`, and the usable count is
what is left of `SHARED_KEYS_MAX_SIZE`. -/
theorem newKeysLoop_exact (H : Honest P hf eqv) (cached : K → Option Int)
    (hc : ∀ a h, cached a = some h → h = hf a) :
    ∀ (items acc : List K) (k : Keys K Unit), SharedOK hf eqv P.isStr k →
      k.entries = acc.map (entOf hf) → k.usable + (acc.length : Int) = SHARED_KEYS_MAX_SIZE →
      ∃ k', newKeysForClassLoop P cached items (some k) = .ok (some k') ∧
        k'.entries = (staticKeyList eqv (eligB P cached) acc items).map (entOf hf) ∧
        k'.usable + ((staticKeyList eqv (eligB P cached) acc items).length : Int) = SHARED_KEYS_MAX_SIZE ∧
        k'.log2Size = k.log2Size ∧ k'.kind = k.kind := by
  intro items
  induction items with
  | nil =>
    intro acc k _ he hu
    exact ⟨k, rfl, he, hu, rfl, rfl⟩
  | cons a rest ih =>
    intro acc k w he hu
    by_cases hs : P.isStr a = true
    · cases hca : cached a with
      | none =>
        have hsp : staticKeyList eqv (eligB P cached) acc (a :: rest) =
            staticKeyList eqv (eligB P cached) acc rest := by
          simp [staticKeyList, eligB, hca]
        obtain ⟨k', hr, h1, h2, h3, h4⟩ := ih acc k w he hu
        exact ⟨k', by simp [newKeysForClassLoop, hs, hca, hr], hsp ▸ h1, hsp ▸ h2, h3, h4⟩
      | some h =>
        have hh : h = hf a := hc a h hca
        subst hh
        have hel : eligB P cached a = true := by simp [eligB, hs, hca]
        obtain ⟨hfound, hfull, hadd⟩ := insertSplitKey_exact H w a hs
        by_cases hho : Holds eqv k a
        · obtain ⟨ix, hi, hix⟩ := hfound hho
          have hany := (holds_entOf he a).mp hho
          have hsp : staticKeyList eqv (eligB P cached) acc (a :: rest) =
              staticKeyList eqv (eligB P cached) acc rest := by
            simp [staticKeyList, hel, hany]
          obtain ⟨k', hr, h1, h2, h3, h4⟩ := ih acc k w he hu
          exact ⟨k', by simp [newKeysForClassLoop, hs, hca, hi, hix, hr], hsp ▸ h1, hsp ▸ h2, h3, h4⟩
        · have hany : acc.any (fun b => eqv b a) = false := by
            cases hq : acc.any (fun b => eqv b a) with
            | false => rfl
            | true => exact absurd ((holds_entOf he a).mpr hq) hho
          by_cases hus : k.usable ≤ 0
          · have hi := hfull hho hus
            have hlen : ¬ acc.length < SHARED_KEYS_MAX_SIZE := by
              simp only [SHARED_KEYS_MAX_SIZE] at hu ⊢
              omega
            have hsp : staticKeyList eqv (eligB P cached) acc (a :: rest) = acc := by
              simp only [staticKeyList, hel, hany, if_true, Bool.false_eq_true, if_false, hlen]
            refine ⟨k, by simp [newKeysForClassLoop, hs, hca, hi], ?_, ?_, rfl, rfl⟩
            · rw [hsp]; exact he
            · rw [hsp]; exact hu
          · obtain ⟨k1, hi, he1, hu1, hl1, hk1, w1⟩ := hadd hho (by omega)
            have hlen : acc.length < SHARED_KEYS_MAX_SIZE := by
              simp only [SHARED_KEYS_MAX_SIZE] at hu ⊢
              omega
            have hsp : staticKeyList eqv (eligB P cached) acc (a :: rest) =
                staticKeyList eqv (eligB P cached) (acc ++ [a]) rest := by
              simp only [staticKeyList, hel, hany, if_true, Bool.false_eq_true, if_false, hlen]
            have hne : ((k.nentries : Int) == DKIX_EMPTY) = false := by simp [DKIX_EMPTY]
            obtain ⟨k', hr, h1, h2, h3, h4⟩ := ih (acc ++ [a]) k1 w1
              (by rw [he1, he]; simp)
              (by rw [hu1]; simp only [List.length_append, List.length_singleton]; push_cast; omega)
            refine ⟨k', by simp [newKeysForClassLoop, hs, hca, hi, hne, hr], hsp ▸ h1, hsp ▸ h2,
              h3.trans hl1, h4.trans hk1⟩
    · have hs' : P.isStr a = false := by simpa using hs
      have hsp : staticKeyList eqv (eligB P cached) acc (a :: rest) =
          staticKeyList eqv (eligB P cached) acc rest := by
        simp [staticKeyList, eligB, hs']
      obtain ⟨k', hr, h1, h2, h3, h4⟩ := ih acc k w he hu
      exact ⟨k', by simp [newKeysForClassLoop, hs', hr], hsp ▸ h1, hsp ▸ h2, h3, h4⟩

end NewKeys

/-- `_PyDict_NewKeysForClass`, for every key protocol, hash cache and `__static_attributes__`. When
`new_keys_object` fails and no attribute is an exact `str` with a cached hash (or there is no tuple),
the answer is NULL with no exception (the caller, `type_ready_managed_dict`, raises `MemoryError`).
When it succeeds, for an honest protocol whose cached hashes are the hashes: the keys are shared keys
fit for `new_dict_with_shared_keys` (`SharedOK`: well placed, split, no holes, within
`USABLE_FRACTION`); every entry is one of the attributes that are exact `str` with a cached hash (no
other attribute is added); and every such attribute is in the keys unless they are full
(`dk_usable <= 0`, `insert_split_key` answering `DKIX_EMPTY` and the loop stopping). Exactly: the
entries are `staticKeyList` of the attributes (each qualifying attribute not already kept, in tuple
order, with its hash, until `SHARED_KEYS_MAX_SIZE` are kept and a new one does not fit), `dk_usable`
is `SHARED_KEYS_MAX_SIZE` minus their number (the `SHARED_KEYS_MAX_SIZE` set at :7241, one less per
key `insert_split_key` adds), and the table has `2**NEXT_LOG2_SHARED_KEYS_MAX_SIZE` slots (:7234).
Difftested through `_testinternalcapi.get_object_dict_values` (the keys' order and count) and the
number of attributes the first instance takes inline. Source: the
comment at :7229-7230 ("Returns NULL if cannot allocate a new PyDictKeysObject, but does not set an
error") and `__static_attributes__` (Doc/reference/datamodel.rst: "A tuple containing names of
attributes of this class which are assigned through self.X from any function in its body"). -/
def NewKeysForClassSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool)
    (cached : K → Option Int) (attrs : Option (List K)),
    (∀ items, attrs = some items → (∀ a ∈ items, Eligible P cached a → False) →
      dictNewKeysForClass315 P false cached attrs = .ok none) ∧
    dictNewKeysForClass315 P false cached none = .ok none ∧
    (Honest P hf eqv → (∀ a h, cached a = some h → h = hf a) →
      ∃ k, dictNewKeysForClass315 P true cached attrs = .ok (some k) ∧ SharedOK hf eqv P.isStr k ∧
        (∀ ix e, k.entry ix = some e → ∃ items, attrs = some items ∧ ∃ a ∈ items, Eligible P cached a ∧ e.key = a) ∧
        (∀ items, attrs = some items → ∀ a ∈ items, Eligible P cached a → Holds eqv k a ∨ k.usable ≤ 0) ∧
        k.entries = (staticKeyList eqv (eligB P cached) [] (attrs.getD [])).map (entOf hf) ∧
        k.usable + ((staticKeyList eqv (eligB P cached) [] (attrs.getD [])).length : Int) =
          SHARED_KEYS_MAX_SIZE ∧
        k.log2Size = NEXT_LOG2_SHARED_KEYS_MAX_SIZE)

theorem newClassKeys0_eq {K : Type} : (newClassKeys0 : Keys K Unit) = sharedKeys0 K := rfl

theorem newKeysForClassSpec_proven : NewKeysForClassSpec := by
  intro K V _ P hf eqv cached attrs
  refine ⟨fun items ha hno => ?_, rfl, fun H hc => ?_⟩
  · subst ha
    exact newKeysLoop_null cached items hno
  · have w0 : SharedOK hf eqv P.isStr (newClassKeys0 : Keys K Unit) := sharedOK_keys0
    have hnone : ∀ ix (e : Ent K Unit), (newClassKeys0 : Keys K Unit).entry ix = some e → False := by
      intro ix e h
      simp [newClassKeys0, Keys.entry, newKeysObject] at h
    cases attrs with
    | none =>
      exact ⟨_, rfl, w0, fun ix e he => (hnone ix e he).elim, fun items h => (by cases h), rfl, rfl, rfl⟩
    | some items =>
      obtain ⟨k', hr, w', _, hent, hall⟩ := newKeysLoop_ok H cached hc items _ w0
      obtain ⟨k'', hr', he'', hu'', hl'', _⟩ := newKeysLoop_exact H cached hc items [] _ w0
        (by simp [newClassKeys0, newKeysObject]) (by simp [newClassKeys0])
      have hk : k'' = k' := by
        rw [hr] at hr'
        injection hr' with hr'
        injection hr' with hr'
        exact hr'.symm
      subst hk
      refine ⟨k'', by simp [dictNewKeysForClass315, hr], w', fun ix e he => ?_, fun items' h => ?_,
        he'', hu'', hl''⟩
      · rcases hent ix e he with h | h
        · exact (hnone ix e h).elim
        · exact ⟨items, rfl, h⟩
      · injection h with h
        subst h
        exact hall

/-- That `_PyDict_NewKeysForClass` never crashes, whatever the allocator does. False: when
`new_keys_object` fails (`PyErr_Clear`, `keys = NULL`, :7235-7237) the loop over
`__static_attributes__` still runs, and the first exact `str` with a cached hash goes to
`insert_split_key(NULL, ...)`, which reads through NULL. Reproduced on 3.15.2 with
`_testcapi.set_nomemory` (bugs/dictset-newkeysforclass-null-keys.yaml). -/
def NewKeysForClassNoCrash : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (keysAlloc : Bool) (cached : K → Option Int)
    (attrs : Option (List K)), dictNewKeysForClass315 P keysAlloc cached attrs ≠ .error (crash "insert_split_key(NULL)")

theorem newKeysForClassNoCrash_refuted : ¬ NewKeysForClassNoCrash := by
  intro h
  let P : Proto Unit (PyDict Unit Unit) :=
    { hash := fun _ => .ok 5, isStr := fun _ => true, isStrLike := fun _ => true,
      strEq := fun _ _ => true, reprStr := fun _ => "'x'", repr := fun _ => .ok "'x'",
      typeName := fun _ => "str", eq := fun _ _ s => (.ok true, s) }
  apply h Unit Unit P false (fun _ => some 5) (some [()])
  exact newKeysLoop_null_crash (P := P) (fun _ => some 5) [] () [] (fun _ h => by simp at h)
    ⟨rfl, rfl⟩

/-! ## `_PyObject_InitInlineValues` -/

/-- `_PyObject_InitInlineValues`, for every shared keys object. The keys give up one usable slot
while more than one is left (so instances made later get smaller arrays) and are otherwise
unchanged; the new instance has no dict, and inline values that are valid, embedded, in no insertion
order, with every slot NULL, and (for the fewer than 256 slots the assert requires) exactly
`shared_keys_usable_size` of the keys afterwards slots, one for every key the shared keys hold or
can still take. Such an instance has an empty `__dict__` (`_PyObject_IsInstanceDictEmpty`) and no
attribute on the inline path (`_PyObject_TryGetInstanceAttribute` answers "absent" or a NULL slot). -/
def InitInlineSpec : Prop :=
  ∀ (K V : Type) (keys : Keys K Unit),
    let r := initInlineValues315 (V := V) keys
    r.1.usable = (if keys.usable > 1 then keys.usable - 1 else keys.usable) ∧
    { r.1 with usable := keys.usable } = keys ∧
    r.2.dict = none ∧ r.2.inlineV.valid = true ∧ r.2.inlineV.embedded = true ∧
    r.2.inlineV.order = [] ∧ (∀ j, r.2.inlineV.get j = none) ∧
    (sharedKeysUsableSize r.1 < 256 → r.2.inlineV.capacity = sharedKeysUsableSize r.1) ∧
    ∀ (nd : Nat), isInstanceDictEmpty315 (.managed true) { keys := r.1, inst := r.2, nextDict := nd } none = true

theorem initInlineSpec_proven : InitInlineSpec := by
  intro K V keys
  have hget : ∀ (n j : Nat),
      ({ values := List.replicate n none, order := [], embedded := true, valid := true } : Values V).get j
        = none := by
    intro n j
    simp only [Values.get]
    by_cases hj : j < n <;> simp [List.getElem?_replicate, hj]
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, fun j => hget _ j, fun h => ?_, fun nd => ?_⟩
  · simp only [initInlineValues315]
    split <;> rfl
  · simp only [initInlineValues315]
    split <;> rfl
  · simp only [initInlineValues315, Values.capacity, List.length_replicate] at h ⊢
    exact Nat.mod_eq_of_lt h
  · simp [isInstanceDictEmpty315, initInlineValues315, Inst.values, hget]


/-! ## Materializing `__dict__` -/

section Count
variable {K V : Type} {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool}

/-- The count of `make_dict_from_instance_attributes` on well-formed inline values is their number of
items. -/
theorem count_used {k : Keys K Unit} {v : Values V} {n : Nat} (w : SplitWF hf eqv isStr k v n) :
    ((List.range (sharedKeysUsableSize k)).filter fun i => (v.get i).isSome).length = n := by
  rw [w.used]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) w.nodup).mpr
  intro i
  rw [w.order i]
  have hu := w.core.usableNN
  simp only [List.mem_filter, List.mem_range, sharedKeysUsableSize]
  constructor
  · rintro ⟨_, hs⟩
    refine ⟨?_, hs⟩
    rcases Nat.lt_or_ge i k.nentries with hlt | hge
    · exact hlt
    · have := w.high i hge
      rw [this] at hs
      simp at hs
  · rintro ⟨hlt, hs⟩
    refine ⟨?_, hs⟩
    simp only [Keys.nentries] at hlt
    omega

end Count

/-- `make_dict_from_instance_attributes`, `_PyObject_MaterializeManagedDict_LockHeld`,
`_PyObject_MaterializeManagedDict` and `ensure_managed_dict`, for every allocation outcome and
instance state: what `o.__dict__` does on an instance with a managed dict. A dict already attached
is the answer, nothing changing. With none and valid inline values: a failed allocation is the error,
the pointer left NULL; otherwise the dict holds the instance's own inline values (no copy) and the
class's shared keys, its `ma_used` is the number of attributes, so it is a well-formed split dict
(for inline values well formed with that many attributes, the invariant of `SplitWF`); it is
published, and asking again gives the same dict and changes nothing. With none and inline values no
longer valid, materializing gives `PyDict_New()` (an empty combined dict) and `ensure_managed_dict`
gives `new_dict_with_shared_keys` (as for a type without inline values), published, NULL included.
`new_dict_with_shared_keys` asks for `values_size_from_count(shared_keys_usable_size(keys))` bytes
(NULL: `MemoryError`, the object never allocated), then the object; and gives an empty split dict
whose slots are all NULL. Source: the data model, "object.__dict__: A dictionary or other mapping
object used to store an object's (writable) attributes" (Doc/reference/datamodel.rst). -/
def MaterializeSpec : Prop :=
  ∀ (K V : Type) (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool) (alloc : Py Unit)
    (malloc : Nat → Option (RawValuesBlock V)) (inl : Bool) (s : ObjSt K V),
    (∀ d, s.inst.dict = some d →
      materializeManagedDict315 alloc s = (.ok d, s) ∧ ensureManagedDict315 inl malloc alloc s = (.ok d, s)) ∧
    (s.inst.dict = none → s.inst.inlineV.valid = true →
      ensureManagedDict315 true malloc alloc s = materializeManagedDict315 alloc s ∧
      (∀ e, alloc = .error e →
        materializeManagedDict315 alloc s = (.error e, { s with inst := { s.inst with dict := none } })) ∧
      (alloc = .ok () → ∀ n, SplitWF hf eqv isStr s.keys s.inst.inlineV n →
        ∃ d : PyDict K V, materializeManagedDict315 alloc s =
            (.ok d, { s with inst := { s.inst with dict := some d }, nextDict := s.nextDict + 1 }) ∧
          d.body = .split s.keys s.inst.inlineV ∧ d.used = n ∧ SplitInv hf eqv isStr d ∧
          d.ident = s.nextDict ∧ d.frozen = false ∧
          materializeManagedDict315 alloc { s with inst := { s.inst with dict := some d }, nextDict := s.nextDict + 1 } =
            (.ok d, { s with inst := { s.inst with dict := some d }, nextDict := s.nextDict + 1 }))) ∧
    (s.inst.dict = none → s.inst.inlineV.valid = false →
      materializeManagedDict315 alloc s = publishDict (pyDictNew (allocId alloc s.nextDict)) s ∧
      (alloc = .ok () → ∃ d : PyDict K V, materializeManagedDict315 alloc s =
          (.ok d, { s with inst := { s.inst with dict := some d }, nextDict := s.nextDict + 1 }) ∧
        d.used = 0 ∧ d.body = .combined emptyKeys ∧ d.frozen = false)) ∧
    (s.inst.dict = none → (inl = false ∨ s.inst.inlineV.valid = false) →
      ensureManagedDict315 inl malloc alloc s = publishDict (newDictWithSharedKeys315 malloc alloc s.nextDict s.keys) s) ∧
    (∀ (keys : Keys K Unit) (id : Nat),
      (malloc (valuesSizeFromCount (sharedKeysUsableSize keys)) = none →
        newDictWithSharedKeys315 malloc alloc id keys = .error memoryError) ∧
      (∀ raw, malloc (valuesSizeFromCount (sharedKeysUsableSize keys)) = some raw →
        (∀ e, alloc = .error e → newDictWithSharedKeys315 malloc alloc id keys = .error e) ∧
        (alloc = .ok () → sharedKeysUsableSize keys < 256 →
          ∃ d : PyDict K V, newDictWithSharedKeys315 malloc alloc id keys = .ok d ∧ d.used = 0 ∧
            d.ident = id ∧ d.frozen = false ∧ ∃ v, d.body = .split keys v ∧
            v.capacity = sharedKeysUsableSize keys ∧ v.order = [] ∧ v.embedded = false ∧ ∀ j, v.get j = none)))

theorem materializeSpec_proven : MaterializeSpec := by
  intro K V hf eqv isStr alloc malloc inl s
  refine ⟨fun d hd => ?_, fun hd hv => ?_, fun hd hv => ?_, fun hd hor => ?_, fun keys id => ?_⟩
  · simp [materializeManagedDict315, ensureManagedDict315, hd]
  · have hvals : s.inst.values = s.inst.inlineV := by simp [Inst.values, hd]
    refine ⟨by simp [ensureManagedDict315, materializeManagedDict315, hd, hvals, hv], fun e he => ?_,
      fun ha n w => ?_⟩
    · simp [materializeManagedDict315, materializeManagedDictLockHeld315, hd, hvals, hv,
        makeDictFromInstanceAttributes315, newDict, newDictImpl, allocId, he, publishDict]
    · have hc := count_used w
      let d : PyDict K V := { ident := s.nextDict, used := n, body := .split s.keys s.inst.inlineV,
                              nextId := 2, frozen := false }
      have hm : materializeManagedDict315 alloc s =
          (.ok d, { s with inst := { s.inst with dict := some d }, nextDict := s.nextDict + 1 }) := by
        simp [materializeManagedDict315, materializeManagedDictLockHeld315, hd, hvals, hv,
          makeDictFromInstanceAttributes315, newDict, newDictImpl, allocId, ha, publishDict, hc, d]
      exact ⟨d, hm, rfl, rfl, ⟨_, _, rfl, w⟩, rfl, rfl, by simp [materializeManagedDict315]⟩
  · have hvals : s.inst.values = s.inst.inlineV := by simp [Inst.values, hd]
    refine ⟨by simp [materializeManagedDict315, materializeManagedDictLockHeld315, hd, hvals, hv], fun ha => ?_⟩
    exact ⟨({ ident := s.nextDict } : PyDict K V), by simp [materializeManagedDict315,
      materializeManagedDictLockHeld315, hd, hvals, hv, pyDictNew, newDict, newDictImpl, allocId, ha,
      publishDict], rfl, rfl, rfl⟩
  · have hvals : s.inst.values = s.inst.inlineV := by simp [Inst.values, hd]
    rcases hor with h | h
    · simp [ensureManagedDict315, hd, h]
    · simp [ensureManagedDict315, hd, hvals, h]
  · refine ⟨fun h => by simp [newDictWithSharedKeys315, newValues315, h], fun raw h => ⟨fun e he => ?_, fun ha hs => ?_⟩⟩
    · simp [newDictWithSharedKeys315, newValues315, h, newDict, newDictImpl, allocId, he]
    · have hm : sharedKeysUsableSize keys % 256 = sharedKeysUsableSize keys := Nat.mod_eq_of_lt hs
      refine ⟨_, by simp only [newDictWithSharedKeys315, newValues315, h, newDict, newDictImpl, allocId, ha]; rfl,
        rfl, rfl, rfl, _, rfl, ?_, rfl, rfl, fun j => ?_⟩
      · simp [Values.capacity, hm]
      · simp only [Values.get, List.getElem?_map]
        cases (List.range (sharedKeysUsableSize keys % 256))[j]? <;> rfl

/-- `ensure_nonmanaged_dict` and `PyObject_GenericGetDict`, for every allocation outcome and object:
`o.__dict__` (and `vars(o)`) through the generic getter. A type with a managed dict gives
`ensure_managed_dict`. An object with no `__dict__` slot raises `AttributeError("This object has no
__dict__")`, nothing changing. With a slot: the dict in it, nothing changing; else a new one,
published: `PyDict_New()` (an empty combined dict) when the type is not a heap type with cached keys,
its failure leaving the slot NULL; `new_dict_with_shared_keys` on the cached keys otherwise. -/
def GenericGetDictSpec : Prop :=
  ∀ (K V : Type) (alloc : Py Unit) (malloc : Nat → Option (RawValuesBlock V))
    (cached : Option (Keys K Unit)) (s : ObjSt K V) (slot : Option (PyDict K V)),
    (∀ inl, genericGetDict315 (.managed inl) malloc alloc cached s slot =
      ((ensureManagedDict315 inl malloc alloc s).1, (ensureManagedDict315 inl malloc alloc s).2, slot)) ∧
    genericGetDict315 .none malloc alloc cached s slot =
      (.error (attributeError "This object has no __dict__"), s, slot) ∧
    (∀ d, slot = some d → genericGetDict315 .slot malloc alloc cached s slot = (.ok d, s, slot)) ∧
    (slot = none → cached = none →
      (∀ e, alloc = .error e → genericGetDict315 .slot malloc alloc cached s slot = (.error e, s, none)) ∧
      (alloc = .ok () → ∃ d : PyDict K V,
        genericGetDict315 .slot malloc alloc cached s slot = (.ok d, { s with nextDict := s.nextDict + 1 }, some d) ∧
        d.used = 0 ∧ d.body = .combined emptyKeys ∧ d.frozen = false ∧ d.ident = s.nextDict)) ∧
    (∀ k, slot = none → cached = some k →
      ensureNonmanagedDict315 malloc alloc s.nextDict cached slot =
        match newDictWithSharedKeys315 malloc alloc s.nextDict k with
        | .ok d => (.ok d, some d)
        | .error e => (.error e, none))

theorem genericGetDictSpec_proven : GenericGetDictSpec := by
  intro K V alloc malloc cached s slot
  refine ⟨fun inl => rfl, rfl, fun d hd => by simp [genericGetDict315, ensureNonmanagedDict315, hd],
    fun hs hc => ⟨fun e he => ?_, fun ha => ?_⟩, fun k hs hc => ?_⟩
  · simp [genericGetDict315, ensureNonmanagedDict315, hs, hc, pyDictNew, newDict, newDictImpl, allocId, he]
  · exact ⟨({ ident := s.nextDict } : PyDict K V), by simp [genericGetDict315, ensureNonmanagedDict315,
      hs, hc, pyDictNew, newDict, newDictImpl, allocId, ha], rfl, rfl, rfl, rfl⟩
  · simp only [ensureNonmanagedDict315, hs, hc]
    cases newDictWithSharedKeys315 malloc alloc s.nextDict k <;> rfl

/-! ## `_PyObject_IsInstanceDictEmpty` -/

/-- `_PyObject_IsInstanceDictEmpty`, for every object state: what `object.__getstate__` and
`copyreg`'s reduction test to give `None` instead of `__dict__`. An object with no `__dict__` slot is
empty; a dict (managed, or in the slot) is empty when it holds no item, and no dict is empty.
Valid inline values with `n` attributes (well formed, `SplitWF`) are empty exactly when `n = 0`,
which is when the dict they would materialize (`MaterializeSpec`) is empty: the answer does not
depend on whether `__dict__` has been asked for. -/
def IsInstanceDictEmptySpec : Prop :=
  ∀ (K V : Type) (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool) (s : ObjSt K V)
    (slot : Option (PyDict K V)) (inl : Bool),
    isInstanceDictEmpty315 .none s slot = true ∧
    isInstanceDictEmpty315 .slot s slot = (match slot with | none => true | some d => d.used == 0) ∧
    ((inl = false ∨ s.inst.values.valid = false) →
      isInstanceDictEmpty315 (.managed inl) s slot =
        (match s.inst.dict with | none => true | some d => d.used == 0)) ∧
    (s.inst.values.valid = true → ∀ n, SplitWF hf eqv isStr s.keys s.inst.values n →
      isInstanceDictEmpty315 (.managed true) s slot = (n == 0))

theorem isInstanceDictEmptySpec_proven : IsInstanceDictEmptySpec := by
  intro K V hf eqv isStr s slot inl
  refine ⟨rfl, by cases slot <;> rfl, fun h => ?_, fun hv n w => ?_⟩
  · rcases h with h | h <;> cases hdict : s.inst.dict <;> simp [isInstanceDictEmpty315, h, hdict]
  · simp only [isInstanceDictEmpty315, hv, Bool.true_and, if_true]
    rw [w.used]
    cases ho : s.inst.values.order with
    | nil =>
      simp only [List.length_nil, beq_self_eq_true, List.all_eq_true, List.mem_range]
      intro i hi
      cases hg : s.inst.values.get i with
      | none => rfl
      | some x =>
        have : i ∈ s.inst.values.order := (w.order i).mpr ⟨hi, by simp [hg]⟩
        rw [ho] at this
        simp at this
    | cons i rest =>
      have hi : i ∈ s.inst.values.order := by rw [ho]; simp
      obtain ⟨hlt, hs⟩ := (w.order i).mp hi
      simp only [List.length_cons]
      have : ((List.range s.keys.nentries).all fun i => (s.inst.values.get i).isNone) = false := by
        rw [List.all_eq_false]
        exact ⟨i, List.mem_range.mpr hlt, by cases hg : s.inst.values.get i <;> simp_all⟩
      rw [this]
      simp

/-! ## A store into a small split dict -/

section SmallStore
variable {K V : Type} {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool}

/-- A table of fewer than 256 items is never too big to grow: `calculate_log2_keysize` of
`GROWTH_RATE` is then at most 10. -/
theorem not_tooBig_lt {n : Nat} (h : n < 256) : ¬ TooBig n := by
  intro ht
  unfold TooBig calculateLog2Keysize growthRate PyDict_MINSIZE bitLength at ht
  by_cases hx : max (n * 3) 8 - 1 = 0
  · rw [if_pos hx] at ht
    omega
  · rw [if_neg hx] at ht
    have h1 := Nat.log2_self_le hx
    have h2 : 2 ^ 63 ≤ 2 ^ Nat.log2 (max (n * 3) 8 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
    omega

/-- A well-formed split table holds no more items than its values array has slots, so fewer than
256 when that array's `capacity` (a `uint8_t`) is. -/
theorem splitWF_used_lt {k : Keys K Unit} {v : Values V} {n : Nat} (w : SplitWF hf eqv isStr k v n)
    (hc : v.capacity < 256) : n < 256 := by
  have hl := List.length_filter_le (fun i => (v.get i).isSome) (List.range (sharedKeysUsableSize k))
  rw [count_used w, List.length_range] at hl
  have h1 := w.cap
  have h2 := w.core.usableNN
  simp only [sharedKeysUsableSize, Keys.nentries] at hl h1
  omega

/-- A split table on shared keys with no item (every slot NULL, no insertion order, as many slots as
`shared_keys_usable_size`) is well formed: what `new_dict_with_shared_keys` makes. -/
theorem splitWF_empty {k : Keys K Unit} (w : SharedOK hf eqv isStr k) {v : Values V}
    (hcap : v.capacity = sharedKeysUsableSize k) (hord : v.order = []) (hget : ∀ j, v.get j = none) :
    SplitWF hf eqv isStr k v 0 :=
  { core := w.core
    kind := w.kind
    notEmpty := w.notEmpty
    small := w.small
    entries := w.entries
    cap := by
      have h0 := w.core.usableNN
      rw [hcap]
      simp only [sharedKeysUsableSize, Keys.nentries]
      omega
    nent := w.nent
    nodup := by rw [hord]; exact List.nodup_nil
    order := fun j => by
      rw [hord, hget j]
      simp
    high := fun j _ => hget j
    used := by rw [hord]; rfl }

theorem syncDict_dict (b : Bool) (d : PyDict K V) (s : ObjSt K V) :
    (syncDict b d s).inst.dict = some d := by
  unfold syncDict
  cases d.body with
  | split k v => by_cases he : v.embedded = true <;> simp [he]
  | combined k => cases b <;> simp

end SmallStore

/-- `_PyDict_SetItem_LockHeld` storing into a well-formed split dict (not frozen) of fewer than 256
items, for an honest protocol: it succeeds, and the dict afterwards holds what `assocSet` gives. -/
theorem setItemLockHeld_split_store {K V : Type} [DecidableEq K] (P : Proto K (PyDict K V))
    (hf : K → Int) (eqv : K → K → Bool) (H : Honest P hf eqv) (mp : PyDict K V)
    (hd : SplitInv hf eqv P.isStr mp) (hfz : mp.frozen = false) (hsmall : mp.used < 256) (name : K)
    (v : V) :
    ∃ d', dictSetItemLockHeld315 P true name (some v) mp = (.ok (), d') ∧
      AssocEq eqv (dictAssoc d') (assocSet eqv (dictAssoc mp) name v) := by
  obtain ⟨_, hs, _⟩ := splitRefines_proven K V P hf eqv H mp hd name v
  have hc : dictSetItemLockHeld315 P true name (some v) mp = dictSetItem P name v mp := by
    simp [dictSetItemLockHeld315, setitemLockHeld, hfz]
  rw [hc]
  rcases hs with ⟨htb, _⟩ | ⟨d', h1, _, h3⟩
  · exact absurd htb (not_tooBig_lt hsmall)
  · exact ⟨d', h1, h3⟩

/-- `_PyObjectDict_SetItem` with the slot empty and the type's cached keys `k` (a heap type with a
managed dict but no inline values, such as `class C(int)`: the first `c.x = v`).
`ensure_nonmanaged_dict` makes `new_dict_with_shared_keys(k)`; when its `new_values` fails the answer
is `MemoryError` and the slot stays NULL; otherwise, for an honest protocol, the new dict is published
in the slot and holds exactly the item (`c.__dict__ == {'x': v}`). -/
theorem objectDictSetItem_cached {K V : Type} [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int)
    (eqv : K → K → Bool) (H : Honest P hf eqv) (malloc : Nat → Option (RawValuesBlock V)) (id : Nat)
    (k : Keys K Unit) (w : SharedOK hf eqv P.isStr k) (name : K) (value : Option V) :
    (malloc (valuesSizeFromCount (sharedKeysUsableSize k)) = none →
      objectDictSetItem315 P malloc (.ok ()) id (some k) none name value = (.error memoryError, none)) ∧
    (∀ raw, malloc (valuesSizeFromCount (sharedKeysUsableSize k)) = some raw →
      sharedKeysUsableSize k < 256 → ∀ v, value = some v →
      ∃ d', objectDictSetItem315 P malloc (.ok ()) id (some k) none name value = (.ok (), some d') ∧
        AssocEq eqv (dictAssoc d') [(name, v)]) := by
  refine ⟨fun hm => ?_, fun raw hm hs v hv => ?_⟩
  · simp [objectDictSetItem315, ensureNonmanagedDict315, newDictWithSharedKeys315, newValues315, hm]
  · subst hv
    have hmod : sharedKeysUsableSize k % 256 = sharedKeysUsableSize k := Nat.mod_eq_of_lt hs
    let vals : List (Option V) :=
      List.map (fun _ => none) (List.map raw.slots (List.range (sharedKeysUsableSize k % 256)))
    let vv : Values V := { values := vals, order := [], embedded := false, valid := raw.valid }
    let d : PyDict K V := { ident := id, used := 0, body := .split k vv, nextId := 2, frozen := false }
    have hnd : newDictWithSharedKeys315 malloc (.ok ()) id k = .ok d := by
      simp only [newDictWithSharedKeys315, newValues315, hm, newDict, newDictImpl, allocId]
      rfl
    have hget : ∀ j, vv.get j = none := by
      intro j
      simp only [Values.get, vv, vals, List.getElem?_map]
      cases (List.range (sharedKeysUsableSize k % 256))[j]? <;> rfl
    have hcap : vv.capacity = sharedKeysUsableSize k := by simp [Values.capacity, vv, vals, hmod]
    have w' : SplitWF hf eqv P.isStr k vv d.used := splitWF_empty w hcap rfl hget
    have ha0 : dictAssoc d = [] := by
      rw [dictAssoc_split d k vv rfl w']
      rfl
    obtain ⟨d', h1, h2⟩ := setItemLockHeld_split_store P hf eqv H d ⟨k, vv, rfl, w'⟩ rfl
      (show 0 < 256 by decide) name v
    refine ⟨d', ?_, ?_⟩
    · simp only [objectDictSetItem315, ensureNonmanagedDict315, hnd, h1]
    · rw [ha0] at h2
      simpa [assocSet] using h2

/-! ## `_PyDict_SetItem_LockHeld` and `_PyObjectDict_SetItem` -/

/-- `_PyDict_SetItem_LockHeld` and `_PyObjectDict_SetItem`, for every key protocol and object. On an
object that is not a dict the answer is `SystemError` (bad internal call), before any hashing; on a
frozendict `TypeError("frozendict object does not support item deletion")` or `... assignment`, also
before hashing. On a dict, storing is `PyDict_SetItem` and deleting is `PyDict_DelItem` exactly
(hash, `dict_unhashable_type`, then the known-hash deletion); so for an honest protocol on a
well-formed split dict (an instance `__dict__`) a store does what `assocSet` does (or `MemoryError`
on a table too big to grow), and a deletion `assocDel`, a missing key raising `KeyError` with the dict
unchanged. `_PyObjectDict_SetItem` makes the slot's dict first (`ensure_nonmanaged_dict`, whose
failure is the answer, the slot left NULL) and stores into it, keeping it in the slot. With the slot
empty and no cached keys (a function object's first `setattr`), for an honest protocol: the new dict
(`PyDict_New()`, the next identity) is published and holds exactly the item, `f.x = v` giving
`f.__dict__ == {x: v}`; a deletion raises `KeyError` (which `delattr` turns into `AttributeError`)
and leaves the new, empty dict in the slot. With the slot empty and cached keys `k` (a heap type with
a managed dict but no inline values, `class C(int)`: the first `c.x = v`), for an honest protocol and
keys a class can have (`SharedOK`): when `new_values` fails the answer is `MemoryError` and the slot
stays NULL; otherwise the dict `new_dict_with_shared_keys(k)` makes is published in the slot and
holds exactly the item, up to the shared key object equal to the name (`c.__dict__ == {'x': v}`).
`shared_keys_usable_size(k) < 256` is the assert of `new_values` (:887); a class's keys hold at most
`SHARED_KEYS_MAX_SIZE` = 30. -/
def SetItemLockHeldSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (name : K) (value : Option V)
    (mp : PyDict K V),
    dictSetItemLockHeld315 P false name value mp = (.error badInternalCallT, mp) ∧
    (mp.frozen = true →
      dictSetItemLockHeld315 P true name none mp = (.error (frozendictNoSupport "deletion"), mp) ∧
      ∀ v, dictSetItemLockHeld315 P true name (some v) mp = (.error (frozendictNoSupport "assignment"), mp)) ∧
    (∀ isAny v, dictSetItemLockHeld315 P isAny name (some v) mp = dictSetItemChecked P isAny name v mp) ∧
    (mp.frozen = false → dictSetItemLockHeld315 P true name none mp = dictDelItemChecked P true name mp) ∧
    (∀ hf eqv, Honest P hf eqv → SplitInv hf eqv P.isStr mp → mp.frozen = false →
      (∀ v, (TooBig mp.used ∧ dictSetItemLockHeld315 P true name (some v) mp = (.error memoryError, mp)) ∨
        ∃ d', dictSetItemLockHeld315 P true name (some v) mp = (.ok (), d') ∧
          (SplitInv hf eqv P.isStr d' ∨ DictInv hf eqv P.isStr d') ∧
          AssocEq eqv (dictAssoc d') (assocSet eqv (dictAssoc mp) name v)) ∧
      ((assocGet eqv (dictAssoc mp) name = none ∧
          dictSetItemLockHeld315 P true name none mp = (.error (keyErr P name), mp)) ∨
        ∃ d', dictSetItemLockHeld315 P true name none mp = (.ok (), d') ∧ SplitInv hf eqv P.isStr d' ∧
          dictAssoc d' = assocDel eqv (dictAssoc mp) name)) ∧
    (∀ (malloc : Nat → Option (RawValuesBlock V)) (alloc : Py Unit) (id : Nat) (cached : Option (Keys K Unit)),
      (∀ d, objectDictSetItem315 P malloc alloc id cached (some d) name value =
        ((dictSetItemLockHeld315 P true name value d).1, some (dictSetItemLockHeld315 P true name value d).2)) ∧
      (∀ e, alloc = .error e → objectDictSetItem315 P malloc alloc id none none name value = (.error e, none))) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), Honest P hf eqv →
      ∀ (malloc : Nat → Option (RawValuesBlock V)) (id : Nat),
        (∀ v, value = some v → ∃ d', objectDictSetItem315 P malloc (.ok ()) id none none name value =
          (.ok (), some d') ∧ d'.ident = id ∧ dictAssoc d' = [(name, v)]) ∧
        (value = none → ∃ d', objectDictSetItem315 P malloc (.ok ()) id none none name value =
          (.error (keyErr P name), some d') ∧ d'.ident = id ∧ dictAssoc d' = [])) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), Honest P hf eqv →
      ∀ (malloc : Nat → Option (RawValuesBlock V)) (id : Nat) (k : Keys K Unit),
        SharedOK hf eqv P.isStr k →
        (malloc (valuesSizeFromCount (sharedKeysUsableSize k)) = none →
          objectDictSetItem315 P malloc (.ok ()) id (some k) none name value = (.error memoryError, none)) ∧
        (∀ raw, malloc (valuesSizeFromCount (sharedKeysUsableSize k)) = some raw →
          sharedKeysUsableSize k < 256 → ∀ v, value = some v →
          ∃ d', objectDictSetItem315 P malloc (.ok ()) id (some k) none name value = (.ok (), some d') ∧
            AssocEq eqv (dictAssoc d') [(name, v)]))

/-- `_PyDict_SetItem_LockHeld` deleting from a dict is `PyDict_DelItem`. -/
theorem setItemLockHeld_del {K V : Type} [DecidableEq K] (P : Proto K (PyDict K V)) (name : K)
    (mp : PyDict K V) (hf : mp.frozen = false) :
    dictSetItemLockHeld315 P true name none mp = dictDelItemChecked P true name mp := by
  simp only [dictSetItemLockHeld315, hf, dictDelItemChecked, hashKey]
  simp
  cases P.hash name <;> rfl

/-- `_PyObjectDict_SetItem` with the slot empty and no cached keys (a function object's first
`setattr`/`delattr`): the dict `ensure_nonmanaged_dict` publishes is `PyDict_New()`, and the store
goes into it. -/
theorem objectDictSetItem_fresh {K V : Type} [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int)
    (eqv : K → K → Bool) (H : Honest P hf eqv) (malloc : Nat → Option (RawValuesBlock V)) (id : Nat)
    (name : K) (value : Option V) :
    (∀ v, value = some v → ∃ d', objectDictSetItem315 P malloc (.ok ()) id none none name value =
      (.ok (), some d') ∧ d'.ident = id ∧ dictAssoc d' = [(name, v)]) ∧
    (value = none → ∃ d', objectDictSetItem315 P malloc (.ok ()) id none none name value =
      (.error (keyErr P name), some d') ∧ d'.ident = id ∧ dictAssoc d' = []) := by
  let d0 : PyDict K V := { ident := id, nextId := 1 }
  have hobj : ∀ val, objectDictSetItem315 P malloc (.ok ()) id none none name val =
      ((dictSetItemLockHeld315 P true name val d0).1, some (dictSetItemLockHeld315 P true name val d0).2) := by
    intro val
    simp only [objectDictSetItem315, ensureNonmanagedDict315, pyDictNew, newDict, newDictImpl, allocId]
    rfl
  have ha0 : dictAssoc d0 = [] := by simp [d0, dictAssoc, Keys.items, liveEntries, emptyKeys]
  refine ⟨fun v hv => ?_, fun hv => ?_⟩
  · subst hv
    have hs : dictSetItemLockHeld315 P true name (some v) d0 = insertToEmptyDict P name (hf name) v d0 := by
      simp [dictSetItemLockHeld315, setitemLockHeld, dictSetItem, H.hash_ok, H.hash_quiet, d0,
        Body.isEmptyKeys, Body.log2Size, emptyKeys]
    rw [hobj, hs]
    refine ⟨_, rfl, rfl, ?_⟩
    simp [insertToEmptyDict, dictAssoc, Keys.items, liveEntries, Keys.setIndex]
  · subst hv
    rw [hobj, setItemLockHeld_del P name d0 rfl]
    rcases delItemRefines_proven K V P hf eqv H d0 (dictInv_new hf eqv P.isStr id 1) name with
      ⟨hfz, _⟩ | ⟨_, ⟨_, herr⟩ | ⟨hany, _⟩⟩
    · simp [d0] at hfz
    · rw [herr]
      exact ⟨d0, rfl, rfl, ha0⟩
    · rw [ha0] at hany
      simp at hany

theorem setItemLockHeldSpec_proven : SetItemLockHeldSpec := by
  intro K V _ P name value mp
  have hset : ∀ isAny v, dictSetItemLockHeld315 P isAny name (some v) mp = dictSetItemChecked P isAny name v mp := by
    intro isAny v
    cases isAny <;> cases hf : mp.frozen <;>
      simp [dictSetItemLockHeld315, dictSetItemChecked, hf, setitemLockHeld]
  have hdel : mp.frozen = false → dictSetItemLockHeld315 P true name none mp = dictDelItemChecked P true name mp := by
    intro hf
    simp only [dictSetItemLockHeld315, hf, dictDelItemChecked, hashKey]
    simp
    cases P.hash name <;> rfl
  refine ⟨by simp [dictSetItemLockHeld315], fun hf => ⟨by simp [dictSetItemLockHeld315, hf],
    fun v => by simp [dictSetItemLockHeld315, hf]⟩, hset, hdel, fun hf eqv H hd hfz => ?_,
    fun malloc alloc id cached => ⟨fun d => ?_, fun e he => ?_⟩,
    fun hf eqv H malloc id => objectDictSetItem_fresh P hf eqv H malloc id name value,
    fun hf eqv H malloc id k w => objectDictSetItem_cached P hf eqv H malloc id k w name value⟩
  · refine ⟨fun v => ?_, ?_⟩
    · obtain ⟨_, hs, _⟩ := splitRefines_proven K V P hf eqv H mp hd name v
      rw [hset true v]
      have hc : dictSetItemChecked P true name v mp = dictSetItem P name v mp := by
        simp [dictSetItemChecked, hfz]
      rw [hc]
      exact hs
    · obtain ⟨k, v, hb, w⟩ := hd
      rw [hdel hfz, dictDelItemChecked_dict H name mp hfz]
      exact dictDelItem_split H mp k v hb w name
  · simp only [objectDictSetItem315, ensureNonmanagedDict315]
  · simp [objectDictSetItem315, ensureNonmanagedDict315, pyDictNew, newDict, newDictImpl, allocId, he]

/-! ## Reading an attribute from the inline values -/

/-- `_PyObject_TryGetInstanceAttribute`, for every key protocol, hash cache and instance state. Inline
values that are no longer valid answer "look in the dict". For valid ones, an honest protocol, an
exact `str` name (its cached hash, if any, being its hash) and shared keys that are well placed: the
answer is the slot of the shared key equal to the name, NULL meaning absent, or "absent" when no
shared key equals it. So reading through the inline values agrees with reading the dict they would
materialize, which holds the same slots under the same keys (`MaterializeSpec`). -/
def TryGetSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (cached : K → Option Int) (s : ObjSt K V)
    (name : K),
    (s.inst.values.valid = false → tryGetInstanceAttribute315 P cached s name = .ok none) ∧
    (∀ hf eqv, Honest P hf eqv → Core hf eqv P.isStr s.keys → s.keys.kind = .split →
      P.isStr name = true → (∀ h, cached name = some h → h = hf name ∧ h ≠ -1) →
      s.inst.values.valid = true →
      (∀ ix e, s.keys.entry ix = some e → eqv e.key name = true →
        tryGetInstanceAttribute315 P cached s name = .ok (some (s.inst.values.get ix))) ∧
      ((∀ ix e, s.keys.entry ix = some e → eqv e.key name = false) →
        tryGetInstanceAttribute315 P cached s name = .ok (some none)))

theorem tryGetSpec_proven : TryGetSpec := by
  intro K V _ P cached s name
  refine ⟨fun hv => by simp [tryGetInstanceAttribute315, hv], fun hf eqv H c hk hs hcache hv => ?_⟩
  have h5 := (stringLookupSpec_proven K V Unit P s.keys (cached name) name 0).2.2.2.2 hf eqv H c
    (by rw [hk]; simp) hs hcache
  refine ⟨fun ix e he heq => ?_, fun hno => ?_⟩
  · have hl := (h5.1 ix e he heq).2.2.2.1
    simp [tryGetInstanceAttribute315, hv, hl, DKIX_EMPTY]
  · have hl := (h5.2 hno).2.2.2.1
    simp [tryGetInstanceAttribute315, hv, hl]

/-! ## Storing an attribute -/

section Store
variable {K V : Type} [DecidableEq K] (P : Proto K (PyDict K V))

omit [DecidableEq K] in
theorem storedValues_props (values : Values V) (ix : Nat) (old value : Option V) :
    (storedValues values ix old value).values = (values.set ix value).values ∧
    (storedValues values ix old value).valid = values.valid ∧
    (storedValues values ix old value).embedded = values.embedded := by
  unfold storedValues
  cases old with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some _ => cases value <;> exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq K] in
theorem withValues_values (i : Inst K V) (v2 : Values V) (du : Nat → Nat) (h : v2.embedded = true) :
    (i.withValues v2 du).values = v2 := by
  unfold Inst.withValues Inst.values
  cases hd : i.dict with
  | none => rfl
  | some d =>
    cases hb : d.body with
    | combined _ => simp [hb]
    | split k _ => simp [hb, h]

/-- The inline store at index `ix` that succeeds: the inline array as C sees it afterwards is still
valid, and holds the value at `ix` when `ix` is inside it. -/
theorem storeAtIndex_ok (tpName : String) (name : K) (value : Option V) (ix : Nat) (s : ObjSt K V)
    (hemb : s.inst.values.embedded = true) (hne : s.inst.values.get ix ≠ none ∨ value ≠ none) :
    ∃ s', storeAtIndex315 P tpName name value ix s = (.ok (), s') ∧ s'.keys = s.keys ∧
      s'.inst.values.valid = s.inst.values.valid ∧
      (ix < s.inst.values.capacity → s'.inst.values.get ix = value) := by
  have hres : storeAtIndex315 P tpName name value ix s = (.ok (),
      { s with inst := (s.inst.withValues (storedValues s.inst.values ix (s.inst.values.get ix) value)
                         (usedAfter (s.inst.values.get ix) value)) }) := by
    unfold storeAtIndex315
    dsimp only
    cases hold : s.inst.values.get ix with
    | none =>
      cases value with
      | none => simp [hold] at hne
      | some y => rfl
    | some x => cases value <;> rfl
  obtain ⟨h1, h2, h3⟩ := storedValues_props s.inst.values ix (s.inst.values.get ix) value
  have hv := withValues_values s.inst (storedValues s.inst.values ix (s.inst.values.get ix) value)
    (usedAfter (s.inst.values.get ix) value) (h3.trans hemb)
  refine ⟨_, hres, rfl, by simp only [hv, h2], fun hlt => ?_⟩
  simp only [hv]
  have : (storedValues s.inst.values ix (s.inst.values.get ix) value).get ix =
      (s.inst.values.set ix value).get ix := by
    unfold Values.get; exact congrArg (fun l => (l[ix]?).join) h1
  rw [this]
  exact Values.get_set_self _ ix value hlt

/-- The inline store at index `ix` that succeeds, in full: the keys untouched, the inline array the
one `storedValues` describes (the slot, the insertion order), and the attached dict's `ma_used`
updated by `usedAfter`, when the dict is the one on the inline values (the assert at :7403). -/
theorem storeAtIndex_full (tpName : String) (name : K) (value : Option V) (ix : Nat) (s : ObjSt K V)
    (hemb : s.inst.values.embedded = true) (hdict : ∀ d, s.inst.dict = some d → isInlineDict d = true)
    (hne : s.inst.values.get ix ≠ none ∨ value ≠ none) :
    ∃ s', storeAtIndex315 P tpName name value ix s = (.ok (), s') ∧ s'.keys = s.keys ∧
      s'.inst.values = storedValues s.inst.values ix (s.inst.values.get ix) value ∧
      s'.inst.dict.map (·.used) =
        s.inst.dict.map (fun d => usedAfter (s.inst.values.get ix) value d.used) := by
  have hres : storeAtIndex315 P tpName name value ix s = (.ok (),
      { s with inst := (s.inst.withValues (storedValues s.inst.values ix (s.inst.values.get ix) value)
                         (usedAfter (s.inst.values.get ix) value)) }) := by
    unfold storeAtIndex315
    dsimp only
    cases hold : s.inst.values.get ix with
    | none =>
      cases value with
      | none => simp [hold] at hne
      | some y => rfl
    | some x => cases value <;> rfl
  obtain ⟨_, _, h3⟩ := storedValues_props s.inst.values ix (s.inst.values.get ix) value
  refine ⟨_, hres, rfl, withValues_values _ _ _ (h3.trans hemb), ?_⟩
  simp only [Inst.withValues]
  cases hd : s.inst.dict with
  | none => rfl
  | some d =>
    have hi := hdict d hd
    cases hb : d.body with
    | combined _ => simp [isInlineDict, hb] at hi
    | split k v => simp [hb]

omit [DecidableEq K] in
theorem storedValues_get (values : Values V) (ix : Nat) (old value : Option V) (i : Nat) :
    (storedValues values ix old value).get i = (values.set ix value).get i := by
  obtain ⟨h1, _, _⟩ := storedValues_props values ix old value
  unfold Values.get
  rw [h1]

omit [DecidableEq K] in
theorem refreshKeys_frozen (k : Keys K Unit) (d : PyDict K V) : (refreshKeys k d).frozen = d.frozen := by
  unfold refreshKeys
  split <;> rfl

/-- `_PyDict_SetItem_LockHeld` on a dict when the name's `__hash__` raises: the store and the
deletion both fail with `dict_unhashable_type`'s exception, in the state `__hash__` left. -/
theorem setItemLockHeld_hash_err (name : K) (value : Option V) (mp : PyDict K V) (e : PyExc)
    (hfz : mp.frozen = false) (hh : P.hash name = .error e) :
    dictSetItemLockHeld315 P true name value mp =
      (.error (dictUnhashableType P (P.hashEff name mp).frozen name e), P.hashEff name mp) := by
  cases value with
  | none => simp [dictSetItemLockHeld315, hfz, hashKey, hh]
  | some v => simp [dictSetItemLockHeld315, hfz, setitemLockHeld, dictSetItem, hh]

/-- `_PyDict_SetItem_LockHeld` on a split dict, for a name that is not an exact `str`, when the
lookup (the name's `__eq__` against a shared key of equal hash) raises: the store and the deletion
both fail with that exception, in the state the lookup left. -/
theorem setItemLockHeld_lookup_err (name : K) (value : Option V) (mp d1 : PyDict K V) (h : Int)
    (e : PyExc) (hfz : mp.frozen = false) (hh : P.hash name = .ok h) (hq : P.hashEff name mp = mp)
    (hstr : P.isStr name = false) (k : Keys K Unit) (v : Values V) (hb : mp.body = .split k v)
    (hne : 0 < k.log2Size) (hl : dictLookup P name h mp = (.error e, d1)) :
    dictSetItemLockHeld315 P true name value mp = (.error e, d1) := by
  have hE : (Body.split k v : Body K V).isEmptyKeys = false := by
    simp [Body.isEmptyKeys, Body.log2Size]
    omega
  cases value with
  | none =>
    simp [dictSetItemLockHeld315, hfz, hashKey, hh, hq, dictDelItemKnownHashChecked,
      dictDelItemKnownHash, hl]
  | some x =>
    simp [dictSetItemLockHeld315, hfz, setitemLockHeld, dictSetItem, hh, hq, hE, insertDict, hb,
      hstr, hl]

omit [DecidableEq K] in
theorem makeDict_ok {alloc : Py Unit} {id : Nat} {keys : Keys K Unit} {values : Values V}
    {d : PyDict K V} (h : makeDictFromInstanceAttributes315 alloc id keys values = .ok d) :
    d.frozen = false ∧ d.body = .split keys values := by
  unfold makeDictFromInstanceAttributes315 newDict newDictImpl allocId at h
  cases alloc with
  | error e => simp at h
  | ok u =>
    simp at h
    subst h
    exact ⟨rfl, rfl⟩

/-- `store_instance_attr_lock_held` reaches `DKIX_EMPTY` (:7430) for a name that is not an exact
`str`, and for an exact `str` that the shared keys lack once they are full (`insert_split_key` finds
no slot and has no room, leaving the keys as they were). -/
theorem storeInstanceAttr_emptyIx {hf : K → Int} {eqv : K → K → Bool} (H : Honest P hf eqv)
    (cached : K → Option Int) (hc : ∀ a h, cached a = some h → h = hf a ∧ h ≠ -1)
    (alloc : Py Unit) (tpName : String) (name : K) (value : Option V) (s : ObjSt K V)
    (c : Core hf eqv P.isStr s.keys) (hk : s.keys.kind = .split)
    (hcase : P.isStr name = false ∨ (¬ Holds eqv s.keys name ∧ s.keys.usable ≤ 0)) :
    storeInstanceAttr315 P cached alloc tpName name value s =
      match s.inst.dict with
      | none =>
        match makeDictFromInstanceAttributes315 alloc s.nextDict s.keys s.inst.values with
        | .error e => (.error e, s)
        | .ok d =>
          match dictSetItemLockHeld315 P true name value d with
          | (.error e, _) => (.error e, s)
          | (.ok (), d') => (.ok (), { (syncDict true d' s) with nextDict := s.nextDict + 1 })
      | some d => onInstDict (dictSetItemLockHeld315 P true name value) d s := by
  cases hs : P.isStr name with
  | false =>
    simp only [storeInstanceAttr315, hs, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
    rfl
  | true =>
    have ⟨hno, hus⟩ : ¬ Holds eqv s.keys name ∧ s.keys.usable ≤ 0 := by
      rcases hcase with h | h
      · rw [hs] at h; cases h
      · exact h
    have hhash : hashUnicodeKey P (cached name) name = .ok (hf name) := by
      cases hcn : cached name with
      | none => simp [hashUnicodeKey, H.hash_ok]
      | some h =>
        obtain ⟨rfl, hne⟩ := hc name h hcn
        simp [hashUnicodeKey, hne]
    have hno' : ∀ ix e, s.keys.entry ix = some e → eqv e.key name = false := by
      intro ix e he
      cases hq : eqv e.key name with
      | false => rfl
      | true => exact absurd ⟨ix, e, he, hq⟩ hno
    have hl := lookupUnicode_missing H s.keys c hk name hs hno'
    have h1 : decide (s.keys.usable > 0) = false := by simp; omega
    have hins : insertSplitKey P s.keys name (hf name) = .ok (DKIX_EMPTY, s.keys) := by
      simp [insertSplitKey, hl, h1]
    simp only [storeInstanceAttr315, hs, ite_true, hhash, hins, beq_self_eq_true]
    rfl

/-- The `DKIX_EMPTY` store of `store_instance_attr_lock_held` with no dict attached (:7432-7444),
when it succeeds: the dict made from the inline values (`make_dict_from_instance_attributes`) gets
the item and is published in the managed dict pointer. -/
theorem storeInstanceAttr_empty_none {hf : K → Int} {eqv : K → K → Bool} (H : Honest P hf eqv)
    (cached : K → Option Int) (hc : ∀ a h, cached a = some h → h = hf a ∧ h ≠ -1)
    (tpName : String) (name : K) (s : ObjSt K V)
    (hcase : P.isStr name = false ∨ (¬ Holds eqv s.keys name ∧ s.keys.usable ≤ 0))
    (hd : s.inst.dict = none) (n : Nat) (w : SplitWF hf eqv P.isStr s.keys s.inst.values n)
    (hcap : s.inst.values.capacity < 256) (v : V) :
    ∃ d0 d' s', makeDictFromInstanceAttributes315 (.ok ()) s.nextDict s.keys s.inst.values = .ok d0 ∧
      storeInstanceAttr315 P cached (.ok ()) tpName name (some v) s = (.ok (), s') ∧
      s'.inst.dict = some d' ∧ s'.nextDict = s.nextDict + 1 ∧
      AssocEq eqv (dictAssoc d') (assocSet eqv (dictAssoc d0) name v) := by
  let d0 : PyDict K V := { ident := s.nextDict, used := n, body := .split s.keys s.inst.values,
                           nextId := 2, frozen := false }
  have hm : makeDictFromInstanceAttributes315 (.ok ()) s.nextDict s.keys s.inst.values = .ok d0 := by
    simp only [makeDictFromInstanceAttributes315, newDict, newDictImpl, allocId, count_used w]
    rfl
  obtain ⟨d', h1, h2⟩ := setItemLockHeld_split_store P hf eqv H d0 ⟨_, _, rfl, w⟩ rfl
    (splitWF_used_lt w hcap) name v
  refine ⟨d0, d', { (syncDict true d' s) with nextDict := s.nextDict + 1 }, hm, ?_,
    syncDict_dict true d' s, rfl, h2⟩
  rw [storeInstanceAttr_emptyIx P H cached hc _ tpName name _ s w.core w.kind hcase, hd]
  simp only [hm, h1]

/-- The `DKIX_EMPTY` store of `store_instance_attr_lock_held` with the inline dict attached
(:7446-7449): `_PyDict_SetItem_LockHeld` on that dict, which stays published and gets the item. -/
theorem storeInstanceAttr_empty_some {hf : K → Int} {eqv : K → K → Bool} (H : Honest P hf eqv)
    (cached : K → Option Int) (hc : ∀ a h, cached a = some h → h = hf a ∧ h ≠ -1)
    (alloc : Py Unit) (tpName : String) (name : K) (s : ObjSt K V)
    (hcase : P.isStr name = false ∨ (¬ Holds eqv s.keys name ∧ s.keys.usable ≤ 0))
    (d : PyDict K V) (kd : Keys K Unit) (vd : Values V) (hd : s.inst.dict = some d)
    (hb : d.body = .split kd vd) (hfz : d.frozen = false) (w : SplitWF hf eqv P.isStr s.keys vd d.used)
    (hcap : vd.capacity < 256) (v : V) :
    ∃ d' s', storeInstanceAttr315 P cached alloc tpName name (some v) s = (.ok (), s') ∧
      s'.inst.dict = some d' ∧
      AssocEq eqv (dictAssoc d') (assocSet eqv (dictAssoc (refreshKeys s.keys d)) name v) := by
  have hb' : (refreshKeys s.keys d).body = .split s.keys vd := by simp [refreshKeys, hb]
  have hu : (refreshKeys s.keys d).used = d.used := by simp [refreshKeys, hb]
  obtain ⟨d', h1, h2⟩ := setItemLockHeld_split_store P hf eqv H (refreshKeys s.keys d)
    ⟨_, _, hb', by rw [hu]; exact w⟩ (by rw [refreshKeys_frozen]; exact hfz)
    (by rw [hu]; exact splitWF_used_lt w hcap) name v
  refine ⟨d', syncDict (isInlineDict d) d' s, ?_, syncDict_dict _ d' s, h2⟩
  rw [storeInstanceAttr_emptyIx P H cached hc alloc tpName name _ s w.core w.kind hcase, hd]
  simp only [onInstDict, h1]

end Store

/-- `store_instance_attr_lock_held`, `store_instance_attr_dict` and `_PyObject_StoreInstanceAttribute`
(`setattr(o, name, value)` and `delattr(o, name)` on an instance with inline values), for every key
protocol, hash cache, allocation outcome and instance state. Branch by branch: inline values no
longer valid send the store to the dict (the attached one, or the one `PyObject_GenericGetDict`
makes, whose failure is the answer); a dict not on the inline values gets `_PyDict_SetItem_LockHeld`;
a name that is not an exact `str`, with no dict, goes into a dict made from the inline values, which
is published only if that store succeeds (an allocation failure, or a failing store, is the answer
and no dict is attached). The name's `__hash__` and `__eq__` are callbacks that may raise (a `str`
subclass, :7404 failing `PyUnicode_CheckExact`): when `__hash__` raises, the store and the deletion
fail with `dict_unhashable_type`'s exception (a `TypeError` reworded "cannot use '<type>' as a dict
key (...)"), and when the lookup in the dict (its `__eq__` against a shared key of equal hash) raises,
with that exception; with no dict, nothing is published and the instance is unchanged. Scope: these
callbacks act on the dict only (`Proto`), so a callback re-entering the instance itself is outside the
model (registry entry `dict-store-instance-attr-reentry`, open).
For an honest protocol and an exact `str` name (cached hash being the hash),
on valid inline values with well-formed shared keys and at least
`shared_keys_usable_size` slots (what `_PyObject_InitInlineValues` makes, `InitInlineSpec`), where
the keys hold the name or have room for it: `setattr` succeeds and the inline values stay valid and
then answer the value for that name (`_PyObject_TryGetInstanceAttribute`); and `delattr` of a name
with no value (no slot filled under an equal key, and slots past the shared entries empty) raises
`AttributeError("'<type>' object has no attribute '<name>'")` and changes no slot. And, when an
attached dict is the one on the inline values (the assert at :7403), the name has one slot `j` in the
keys, and a store that does not fail writes exactly that slot (every other slot unchanged, the value
read back): a value into an empty slot is appended to the insertion order
(`_PyDictValues_AddToInsertionOrder`, :7472) and adds one to the dict's `ma_used` (`STORE_USED`,
:7475); overwriting keeps both; deleting a present attribute empties the slot, removes `j` from the
order (`delete_index_from_values`, :7480) and takes one from `ma_used` (:7483).
The `DKIX_EMPTY` path (:7430-7450) when it succeeds, for an honest protocol, a name that is not an
exact `str` (a `str` subclass) or an exact `str` the shared keys lack once they are full (the 31st
attribute: `SHARED_KEYS_MAX_SIZE` is 30), inline values well formed on the class's keys (`SplitWF`)
and a values array of `capacity < 256` (a `uint8_t`): with no dict attached, the dict made from the
inline values (`make_dict_from_instance_attributes`, the instance's attributes) is published in the
managed dict pointer (the next identity used) and holds those attributes with the item stored
(`assocSet`); with the inline dict attached, the store goes into it and it stays published, holding
what it held with the item stored. -/
def StoreInstanceSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (cached : K → Option Int)
    (malloc : Nat → Option (RawValuesBlock V)) (alloc : Py Unit) (tpName : String) (name : K)
    (value : Option V) (s : ObjSt K V),
    (s.inst.values.valid = false → ∀ d, s.inst.dict = some d →
      storeInstanceAttribute315 P cached malloc alloc tpName name value s =
        storeInstanceAttrDict315 P cached alloc tpName d name value s) ∧
    (s.inst.values.valid = false → s.inst.dict = none →
      storeInstanceAttribute315 P cached malloc alloc tpName name value s =
        match ensureManagedDict315 true malloc alloc s with
        | (.error e, s') => (.error e, s')
        | (.ok d, s') => storeInstanceAttrDict315 P cached alloc tpName d name value s') ∧
    (s.inst.values.valid = true → storeInstanceAttribute315 P cached malloc alloc tpName name value s =
      storeInstanceAttr315 P cached alloc tpName name value s) ∧
    (∀ d, isInlineDict d = false → storeInstanceAttrDict315 P cached alloc tpName d name value =
      onInstDict (dictSetItemLockHeld315 P true name value) d) ∧
    (∀ d, isInlineDict d = true → storeInstanceAttrDict315 P cached alloc tpName d name value =
      storeInstanceAttr315 P cached alloc tpName name value) ∧
    (P.isStr name = false → s.inst.dict = none →
      (∀ e, alloc = .error e → storeInstanceAttr315 P cached alloc tpName name value s = (.error e, s)) ∧
      (∀ d e d', makeDictFromInstanceAttributes315 alloc s.nextDict s.keys s.inst.values = .ok d →
        dictSetItemLockHeld315 P true name value d = (.error e, d') →
        storeInstanceAttr315 P cached alloc tpName name value s = (.error e, s))) ∧
    (P.isStr name = false →
      (∀ e, P.hash name = .error e →
        (s.inst.dict = none → ∀ d0,
          makeDictFromInstanceAttributes315 alloc s.nextDict s.keys s.inst.values = .ok d0 →
          storeInstanceAttr315 P cached alloc tpName name value s =
            (.error (dictUnhashableType P (P.hashEff name d0).frozen name e), s)) ∧
        (∀ d, s.inst.dict = some d → d.frozen = false →
          (storeInstanceAttr315 P cached alloc tpName name value s).1 =
            .error (dictUnhashableType P (P.hashEff name (refreshKeys s.keys d)).frozen name e))) ∧
      (∀ h e d1, P.hash name = .ok h → 0 < s.keys.log2Size →
        (s.inst.dict = none → ∀ d0,
          makeDictFromInstanceAttributes315 alloc s.nextDict s.keys s.inst.values = .ok d0 →
          P.hashEff name d0 = d0 → dictLookup P name h d0 = (.error e, d1) →
          storeInstanceAttr315 P cached alloc tpName name value s = (.error e, s)) ∧
        (∀ d kd vd, s.inst.dict = some d → d.body = .split kd vd → d.frozen = false →
          P.hashEff name (refreshKeys s.keys d) = refreshKeys s.keys d →
          dictLookup P name h (refreshKeys s.keys d) = (.error e, d1) →
          (storeInstanceAttr315 P cached alloc tpName name value s).1 = .error e))) ∧
    (∀ hf eqv, Honest P hf eqv → (∀ a h, cached a = some h → h = hf a ∧ h ≠ -1) →
      SharedOK hf eqv P.isStr s.keys → sharedKeysUsableSize s.keys ≤ s.inst.values.capacity →
      s.inst.values.valid = true → s.inst.values.embedded = true → P.isStr name = true →
      (Holds eqv s.keys name ∨ 0 < s.keys.usable) →
      (∀ v, ∃ s', storeInstanceAttribute315 P cached malloc alloc tpName name (some v) s = (.ok (), s') ∧
        s'.inst.values.valid = true ∧ tryGetInstanceAttribute315 P cached s' name = .ok (some (some v))) ∧
      ((∀ ix e, s.keys.entry ix = some e → eqv e.key name = true → s.inst.values.get ix = none) →
        (∀ j, s.keys.nentries ≤ j → s.inst.values.get j = none) →
        ∃ s', storeInstanceAttribute315 P cached malloc alloc tpName name none s =
          (.error (noAttrError P tpName name), s') ∧ s'.inst = s.inst) ∧
      ((∀ d, s.inst.dict = some d → isInlineDict d = true) →
        ∃ j, j < s.inst.values.capacity ∧
          (Holds eqv s.keys name → ∃ e, s.keys.entry j = some e ∧ eqv e.key name = true) ∧
          ∀ value, (s.inst.values.get j ≠ none ∨ value ≠ none) →
            ∃ s', storeInstanceAttribute315 P cached malloc alloc tpName name value s = (.ok (), s') ∧
              (∃ e, s'.keys.entry j = some e ∧ eqv e.key name = true) ∧
              (Holds eqv s.keys name → s'.keys = s.keys) ∧
              s'.inst.values.valid = true ∧
              s'.inst.values.get j = value ∧
              (∀ i, i ≠ j → s'.inst.values.get i = s.inst.values.get i) ∧
              tryGetInstanceAttribute315 P cached s' name = .ok (some value) ∧
              (s.inst.values.get j = none →
                s'.inst.values.order = s.inst.values.order ++ [j] ∧
                s'.inst.dict.map (·.used) = s.inst.dict.map (·.used + 1)) ∧
              (s.inst.values.get j ≠ none → value ≠ none →
                s'.inst.values.order = s.inst.values.order ∧
                s'.inst.dict.map (·.used) = s.inst.dict.map (·.used)) ∧
              (s.inst.values.get j ≠ none → value = none →
                s'.inst.values.order = s.inst.values.order.erase j ∧
                s'.inst.dict.map (·.used) = s.inst.dict.map (·.used - 1)))) ∧
    (∀ hf eqv, Honest P hf eqv → (∀ a h, cached a = some h → h = hf a ∧ h ≠ -1) → alloc = .ok () →
      (P.isStr name = false ∨ (¬ Holds eqv s.keys name ∧ s.keys.usable ≤ 0)) →
      (s.inst.dict = none → ∀ n, SplitWF hf eqv P.isStr s.keys s.inst.values n →
        s.inst.values.capacity < 256 → ∀ v,
        ∃ d0 d' s', makeDictFromInstanceAttributes315 alloc s.nextDict s.keys s.inst.values = .ok d0 ∧
          storeInstanceAttr315 P cached alloc tpName name (some v) s = (.ok (), s') ∧
          s'.inst.dict = some d' ∧ s'.nextDict = s.nextDict + 1 ∧
          AssocEq eqv (dictAssoc d') (assocSet eqv (dictAssoc d0) name v)) ∧
      (∀ d kd vd, s.inst.dict = some d → d.body = .split kd vd → d.frozen = false →
        SplitWF hf eqv P.isStr s.keys vd d.used → vd.capacity < 256 → ∀ v,
        ∃ d' s', storeInstanceAttr315 P cached alloc tpName name (some v) s = (.ok (), s') ∧
          s'.inst.dict = some d' ∧
          AssocEq eqv (dictAssoc d') (assocSet eqv (dictAssoc (refreshKeys s.keys d)) name v)))

theorem storeInstanceSpec_proven : StoreInstanceSpec := by
  intro K V _ P cached malloc alloc tpName name value s
  have hnostr : P.isStr name = false → s.inst.dict = none → ∀ d e d',
      makeDictFromInstanceAttributes315 alloc s.nextDict s.keys s.inst.values = .ok d →
      dictSetItemLockHeld315 P true name value d = (.error e, d') →
      storeInstanceAttr315 P cached alloc tpName name value s = (.error e, s) := by
    intro hs hd d e d' hm hst
    simp only [storeInstanceAttr315, hs, hd, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, hm, hst]
  have hondict : P.isStr name = false → ∀ d, s.inst.dict = some d →
      (storeInstanceAttr315 P cached alloc tpName name value s).1 =
        (dictSetItemLockHeld315 P true name value (refreshKeys s.keys d)).1 := by
    intro hs d hd
    simp only [storeInstanceAttr315, hs, hd, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true,
      onInstDict]
  refine ⟨fun hv d hd => ?_, fun hv hd => ?_, fun hv => ?_, fun d hd => ?_, fun d hd => ?_,
    fun hs hd => ⟨fun e he => ?_, hnostr hs hd⟩,
    fun hs => ⟨fun e hh => ⟨fun hd d0 hm => ?_, fun d hd hfz => ?_⟩,
      fun h e d1 hh hlog => ⟨fun hd d0 hm hq hl => ?_, fun d kd vd hd hb hfz hq hl => ?_⟩⟩,
    fun hf eqv H hc w hcap hv hemb hs hroom => ?_,
    fun hf eqv H hc ha hcase => ?_⟩
  rotate_right
  · subst ha
    exact ⟨fun hd n w hcap v => storeInstanceAttr_empty_none P H cached hc tpName name s hcase hd n w hcap v,
      fun d kd vd hd hb hfz w hcap v =>
        storeInstanceAttr_empty_some P H cached hc (.ok ()) tpName name s hcase d kd vd hd hb hfz w hcap v⟩
  · simp [storeInstanceAttribute315, hv, hd]
  · simp only [storeInstanceAttribute315, hv, hd, Bool.not_false, ite_true]
    rfl
  · simp [storeInstanceAttribute315, hv]
  · simp [storeInstanceAttrDict315, hd]
  · simp [storeInstanceAttrDict315, hd]
  · simp [storeInstanceAttr315, hs, hd, makeDictFromInstanceAttributes315, newDict, newDictImpl, allocId, he,
      DKIX_EMPTY]
  · exact hnostr hs hd d0 _ _ hm (setItemLockHeld_hash_err P name value d0 e (makeDict_ok hm).1 hh)
  · rw [hondict hs d hd,
      setItemLockHeld_hash_err P name value _ e (by rw [refreshKeys_frozen]; exact hfz) hh]
  · obtain ⟨hfz, hb⟩ := makeDict_ok hm
    exact hnostr hs hd d0 _ _ hm
      (setItemLockHeld_lookup_err P name value d0 d1 h e hfz hh hq hs s.keys s.inst.values hb hlog hl)
  · have hb' : (refreshKeys s.keys d).body = .split s.keys vd := by simp [refreshKeys, hb]
    rw [hondict hs d hd,
      setItemLockHeld_lookup_err P name value _ d1 h e (by rw [refreshKeys_frozen]; exact hfz) hh hq hs
        s.keys vd hb' hlog hl]
  · have hhash : hashUnicodeKey P (cached name) name = .ok (hf name) := by
      cases hcn : cached name with
      | none => simp [hashUnicodeKey, H.hash_ok]
      | some h =>
        obtain ⟨rfl, hne⟩ := hc name h hcn
        simp [hashUnicodeKey, hne]
    obtain ⟨ix, k1, hi, w1, _, _, _, hempty, hnotin, hfound, hsize⟩ := insertSplitKey_cases H w name hs
    have hix : (ix == DKIX_EMPTY) = false := by
      cases h : (ix == DKIX_EMPTY) with
      | false => rfl
      | true =>
        obtain ⟨_, hus⟩ := hempty h
        rcases hroom with hh | hu
        · exact absurd hh (hnotin h)
        · omega
    obtain ⟨j, rfl, e, he, heq, hej⟩ := hfound hix
    have hpre : ∀ val, storeInstanceAttribute315 P cached malloc alloc tpName name val s =
        storeAtIndex315 P tpName name val j { s with keys := k1 } := by
      intro val
      simp [storeInstanceAttribute315, hv, storeInstanceAttr315, hs, hhash, hi, DKIX_EMPTY]
    have hjcap : j < s.inst.values.capacity := by
      have := entry_lt k1 j e he
      have hu := w1.core.usableNN
      have h2 : sharedKeysUsableSize k1 ≤ s.inst.values.capacity := hsize ▸ hcap
      simp only [sharedKeysUsableSize, Keys.nentries] at this h2
      omega
    refine ⟨fun v => ?_, fun hab hhigh => ?_, fun hdict => ?_⟩
    · obtain ⟨s', hst, hk, hval, hget⟩ := storeAtIndex_ok P tpName name (some v) j { s with keys := k1 } hemb
        (Or.inr (by simp))
      refine ⟨s', by rw [hpre]; exact hst, by rw [hval]; exact hv, ?_⟩
      have hg := hget hjcap
      have hcore : Core hf eqv P.isStr s'.keys := by rw [hk]; exact w1.core
      have hkind : s'.keys.kind = .split := by rw [hk]; exact w1.kind
      have he' : s'.keys.entry j = some e := by rw [hk]; exact he
      rw [(tryGetSpec_proven K V P cached s' name).2 hf eqv H hcore hkind hs (hc name)
        (by rw [hval]; exact hv) |>.1 j e he' heq, hg]
    · have hnone : s.inst.values.get j = none := by
        rcases hej with h | ⟨rfl, _⟩
        · exact hab j e h heq
        · exact hhigh _ (Nat.le_refl _)
      refine ⟨{ s with keys := k1 }, ?_, rfl⟩
      rw [hpre]
      simp [storeAtIndex315, hnone]
    · have hk1 : Holds eqv s.keys name → k1 = s.keys := by
        intro hho
        obtain ⟨ix', hi', _⟩ := (insertSplitKey_exact H w name hs).1 hho
        rw [hi] at hi'
        simp only [Except.ok.injEq, Prod.mk.injEq] at hi'
        exact hi'.2
      refine ⟨j, hjcap, fun hho => ⟨e, by rw [← hk1 hho]; exact he, heq⟩, fun value hne => ?_⟩
      obtain ⟨s', hst, hk, hval, hused⟩ := storeAtIndex_full P tpName name value j { s with keys := k1 }
        hemb hdict hne
      have hcore : Core hf eqv P.isStr s'.keys := by rw [hk]; exact w1.core
      have hkind : s'.keys.kind = .split := by rw [hk]; exact w1.kind
      have he' : s'.keys.entry j = some e := by rw [hk]; exact he
      have hval' : s'.inst.values = storedValues s.inst.values j (s.inst.values.get j) value := hval
      have hget : ∀ i, s'.inst.values.get i = (s.inst.values.set j value).get i := by
        intro i
        rw [hval', storedValues_get]
      have hgj : s'.inst.values.get j = value := by
        rw [hget]; exact Values.get_set_self _ j value hjcap
      have hvalid : s'.inst.values.valid = true := by
        rw [hval', (storedValues_props _ _ _ _).2.1]; exact hv
      have hused' : s'.inst.dict.map (·.used) =
          s.inst.dict.map (fun d => usedAfter (s.inst.values.get j) value d.used) := hused
      refine ⟨s', by rw [hpre]; exact hst, ⟨e, he', heq⟩, fun hho => by rw [hk]; exact hk1 hho,
        hvalid, hgj, fun i hij => by rw [hget]; exact Values.get_set_ne _ j i value hij, ?_,
        fun hold => ?_, fun hold hvn => ?_, fun hold hvn => ?_⟩
      · rw [(tryGetSpec_proven K V P cached s' name).2 hf eqv H hcore hkind hs (hc name)
          hvalid |>.1 j e he' heq, hgj]
      · refine ⟨by rw [hval', hold]; rfl, ?_⟩
        rw [hused', hold]
        cases s.inst.dict <;> rfl
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hold
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hvn
        subst hy
        refine ⟨by rw [hval', hx]; rfl, ?_⟩
        rw [hused', hx]
        cases s.inst.dict <;> rfl
      · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hold
        subst hvn
        refine ⟨by rw [hval', hx]; rfl, ?_⟩
        rw [hused', hx]
        cases s.inst.dict <;> rfl

/-- A scope limit of the store, recorded as an open entry rather than proved. On the path for a name
that is not an exact `str` (:7430-7444), `store_instance_attr_lock_held` makes a dict from the inline
values, runs `_PyDict_SetItem_LockHeld` on it (the name's `__hash__`, and its `__eq__` against a shared
key of equal hash), and only then publishes it in the managed dict pointer (:7442). Those callbacks
are Python code and can reach the instance itself (for example by reading `obj.__dict__`, which
materializes and publishes another dict on the same inline values). This proposition says the mirror
can express that: some protocol, name and instance with no dict where a failing store leaves the
instance changed. It does not hold of the model, whose `Proto` callbacks act on the dict being probed
only (that dict is then dropped, `StoreInstanceSpec`), so re-entry into the instance is outside it.
Expressing it needs callbacks with effects on `ObjSt`; what CPython then does was not investigated. -/
def StoreInstanceReentry : Prop :=
  ∃ (K V : Type) (_ : DecidableEq K) (P : Proto K (PyDict K V)) (cached : K → Option Int)
    (alloc : Py Unit) (tpName : String) (name : K) (value : Option V) (s s' : ObjSt K V) (e : PyExc),
    P.isStr name = false ∧ s.inst.dict = none ∧
    storeInstanceAttr315 P cached alloc tpName name value s = (.error e, s') ∧ s'.inst ≠ s.inst

/-! ## Replacing and clearing `__dict__` -/

/-- `clear_inline_values`, `set_dict_inline_values`, `detach_dict_from_object`,
`_PyDict_DetachFromObject`, `_PyObject_SetManagedDict` and `PyObject_ClearManagedDict`, for every
allocator, instance state and new dict: `o.__dict__ = new`, `del o.__dict__`, and the instance being
freed. Without inline values the pointer is replaced (cleared), nothing else changing. With them and
no dict yet, the new dict is published and the inline values cleared (valid ones become invalid with
every slot NULL; invalid ones are left). A dict not on the inline values is replaced and keeps what
it holds. The dict on the inline values is detached first: `copy_values` asks for
`values_size_from_count(capacity)` bytes, and when that fails `o.__dict__ = new` raises `MemoryError`
with nothing changed, while freeing the instance reports `MemoryError` as unraisable, empties that
dict (`Py_EMPTY_KEYS`, `ma_used = 0`) and clears the inline values. When it succeeds, the old dict
keeps every slot and the insertion order in its own (not embedded) copy, so a reference to it still
sees the attributes, while the instance's inline values are invalidated and cleared, and the pointer
holds the new dict (or NULL). Source: the data model ("__dict__ ... used to store an object's
(writable) attributes"; assigning `__dict__` replaces it) and `PyObject_ClearManagedDict`'s
documentation (Doc/c-api/object.rst: "Clear the managed dictionary of obj"). -/
def SetManagedDictSpec : Prop :=
  ∀ (K V : Type) (malloc : Nat → Option (RawValuesBlock V)) (s : ObjSt K V) (new : Option (PyDict K V)),
    setManagedDict315 false malloc s new = (.ok (), { s with inst := { s.inst with dict := new } }, s.inst.dict) ∧
    clearManagedDict315 false malloc s = ({ s with inst := { s.inst with dict := none } }, s.inst.dict, none) ∧
    (∀ v : Values V, (v.valid = true → (clearInlineValues315 v).valid = false ∧
        (∀ j, (clearInlineValues315 v).get j = none) ∧ (clearInlineValues315 v).order = v.order) ∧
      (v.valid = false → clearInlineValues315 v = v) ∧
      (invalidateInline v).valid = false ∧ ∀ j, (invalidateInline v).get j = none) ∧
    (s.inst.dict = none →
      setManagedDict315 true malloc s new =
        (.ok (), { s with inst := { inlineV := clearInlineValues315 s.inst.inlineV, dict := new } }, none) ∧
      clearManagedDict315 true malloc s =
        ({ s with inst := { s.inst with inlineV := clearInlineValues315 s.inst.inlineV } }, none, none)) ∧
    (∀ d, s.inst.dict = some d → isInlineDict d = false →
      setManagedDict315 true malloc s new = (.ok (), { s with inst := { s.inst with dict := new } }, some d) ∧
      clearManagedDict315 true malloc s = ({ s with inst := { s.inst with dict := none } }, some d, none)) ∧
    (∀ d k v, s.inst.dict = some d → d.body = .split k v → v.embedded = true →
      (malloc (valuesSizeFromCount v.capacity) = none →
        setManagedDict315 true malloc s new = (.error memoryError, s, some d) ∧
        clearManagedDict315 true malloc s =
          ({ s with inst := { inlineV := clearInlineValues315 v, dict := none } },
            some { d with body := .combined emptyKeys, used := 0 }, some memoryError)) ∧
      (∀ raw, malloc (valuesSizeFromCount v.capacity) = some raw →
        ∃ v' : Values V, v'.embedded = false ∧ v'.order = v.order ∧ (∀ j, v'.get j = v.get j) ∧
          setManagedDict315 true malloc s new =
            (.ok (), { s with inst := { inlineV := invalidateInline v, dict := new } },
              some { d with body := .split k v' }) ∧
          clearManagedDict315 true malloc s =
            ({ s with inst := { inlineV := invalidateInline v, dict := none } },
              some { d with body := .split k v' }, none)))

theorem setManagedDictSpec_proven : SetManagedDictSpec := by
  intro K V malloc s new
  refine ⟨rfl, rfl, fun v => ⟨fun hv => ⟨?_, fun j => ?_, ?_⟩, fun hv => ?_, rfl, fun j => ?_⟩,
    fun hd => ⟨?_, ?_⟩, fun d hd hi => ⟨?_, ?_⟩, fun d k v hd hb he => ⟨fun hm => ⟨?_, ?_⟩, fun raw hm => ?_⟩⟩
  · simp [clearInlineValues315, hv]
  · simp only [clearInlineValues315, hv, ite_true, Values.get, List.getElem?_map]
    cases v.values[j]? <;> rfl
  · simp [clearInlineValues315, hv]
  · simp [clearInlineValues315, hv]
  · simp only [invalidateInline, Values.get, List.getElem?_map]
    cases v.values[j]? <;> rfl
  · simp [setManagedDict315, hd, setDictInlineValues315]
  · simp [clearManagedDict315, hd]
  · simp [setManagedDict315, hd, dictDetachFromObject315, detachDictFromObject315, hi]
  · simp [clearManagedDict315, hd, hi]
  · have hi : isInlineDict d = true := by simp [isInlineDict, hb, he]
    have hvals : s.inst.values = v := by simp [Inst.values, hd, hb, he]
    simp [setManagedDict315, hd, dictDetachFromObject315, detachDictFromObject315, hi, hb, copyValues315,
      newValues315, hm]
  · have hi : isInlineDict d = true := by simp [isInlineDict, hb, he]
    have hvals : s.inst.values = v := by simp [Inst.values, hd, hb, he]
    simp [clearManagedDict315, hd, detachDictFromObject315, hi, hb, copyValues315, newValues315,
      hm, hvals]
  · have hi : isInlineDict d = true := by simp [isInlineDict, hb, he]
    let nv : Values V :=
      { values := (List.range (v.capacity % 256)).map raw.slots, order := [], embedded := false,
        valid := raw.valid }
    refine ⟨{ nv with order := v.order, values := v.values }, rfl, rfl, fun j => rfl, ?_, ?_⟩
    · simp [setManagedDict315, hd, dictDetachFromObject315, detachDictFromObject315, hi, hb, copyValues315,
        newValues315, hm, nv]
    · simp [clearManagedDict315, hd, detachDictFromObject315, hi, hb, copyValues315, newValues315,
        hm, nv]

end PyLean.DictSet
