import PyLean.CoreLibs.EnumDC.DcHashTabProps

/-!
The loop of `make_dataclass` (Lib/dataclasses.py:1687-1707, `fieldLoop`) over an iterator of exact `str`s: the hash
containers (CPython's tables, `DcHashTab.lean`), the keyword frozenset and the checks together accept the names
exactly when each is an identifier, not a keyword and not seen before, in order, and then `annotations` maps each
name, in order, to `_ANY_MARKER` and `defaults` stays empty; otherwise the first refused name gives its `TypeError`
with `repr(name)`. This is the docstring's "If type is omitted, use the string 'typing.Any'" and the comment of
:1682-1683 ("validate that they are identifiers, are not keywords, and not duplicates"), for every iterator of exact
`str`s, every `str.isidentifier` and every hash function of the texts (the tables' layout, which depends on the
hashes, never changes the outcome; the walks visit every slot and keys stay on the walk of their hash).

Hypotheses (`StrLaw`, `StrIter`): what CPython does for exact `str`s, stated as type invariants: `isinstance(s, str)`
is true, `hash(s)` is the cached hash of its text, `s.isidentifier()` is a function of the text, `==` on two exact
`str`s compares the texts, two identical objects have the same text, the object is an exact `str` of its text, and
`repr(s)` is `unicode_repr`; none of them runs code or changes the state. The iterator hands out exact `str`s from a
list held in the state, one per `next`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- Exact `str`s, as CPython treats them. -/
structure StrLaw (E : DcEnv σ O) (M : MkEnv σ O) (idP : List Char → Bool) : Prop where
  isStr : ∀ t s, E.isStrInst (E.ofStr t) s = .ok true s
  hash : ∀ t s, E.hash (E.ofStr t) s = .ok (M.strHash t) s
  ident : ∀ t s, thenR (E.getattr (E.ofStr t) "isidentifier".toList s)
    (fun m s1 => thenR (E.call m [] s1) fun r s2 => truthOf E r s2) = .ok (idP t) s
  eq : ∀ t t' s, M.eqB (E.ofStr t) (E.ofStr t') s = .ok (decide (t = t')) s
  same : ∀ t t', E.same (E.ofStr t) (E.ofStr t') = true → t = t'
  asStr : ∀ t, E.asStr (E.ofStr t) = some t
  repr : ∀ t s, E.repr (E.ofStr t) s = .ok (strRepr t) s

/-- An iterator over the exact `str`s `cur s`: `next` hands out the first and advances. -/
structure StrIter (E : DcEnv σ O) (it : O) (cur : σ → List (List Char)) (adv : σ → σ) : Prop where
  next : ∀ s, E.next it s = match cur s with
    | [] => .ok none s
    | t :: _ => .ok (some (E.ofStr t)) (adv s)
  adv : ∀ s t r, cur s = t :: r → cur (adv s) = r

/-- What the loop decides for the texts `l`, after the texts `seen`. -/
def strFieldsSpec (idP : List Char → Bool) : List (List Char) → List (List Char) → Except PyExc (List (List Char))
  | [], seen => .ok seen
  | t :: r, seen =>
    if !idP t then .error (.typeError (String.ofList ("Field names must be valid identifiers: ".toList ++ strRepr t)))
    else if (kwList.map String.toList).contains t then
      .error (.typeError (String.ofList ("Field names must not be keywords: ".toList ++ strRepr t)))
    else if seen.contains t then .error (.typeError (String.ofList ("Field name duplicated: ".toList ++ strRepr t)))
    else strFieldsSpec idP r (seen ++ [t])

/-- The loop over exact `str`s, every outcome: accepted exactly as `strFieldsSpec` decides, `annotations` then holding
every name in order mapped to `_ANY_MARKER` and `defaults` still `{}`; refused with `strFieldsSpec`'s exception. -/
def MakeStrFields : Prop :=
  ∀ (E : DcEnv σ O) (M : MkEnv σ O) (idP : List Char → Bool), StrLaw E M idP →
  ∀ (it : O) (cur : σ → List (List Char)) (adv : σ → σ), StrIter E it cur adv →
  ∀ (s : σ) (fuel : Nat), (cur s).length < fuel →
    match strFieldsSpec idP (cur s) [] with
    | .ok names => names = cur s ∧ ∃ acc s', fieldLoop E M it fuel {} s = .ok acc s' ∧
        acc.anns.items = names.map (fun t => (E.ofStr t, M.anyMarker)) ∧ acc.dflts = none
    | .error e => ∃ s', fieldLoop E M it fuel {} s = .error e s'

/-! ### A set of exact `str`s -/

/-- A set table holding the exact `str`s `texts`, each with its cached hash: `2 ^ n` slots, `fill` the occupied ones,
one at least empty, every key on the walk of its hash. -/
structure SGood (E : DcEnv σ O) (M : MkEnv σ O) (t : STab O) (texts : List (List Char)) : Prop where
  pow : ∃ n, t.mask = 2 ^ n - 1 ∧ t.slots.length = 2 ^ n
  cnt : occ t.slots = t.fill
  room : t.fill < t.slots.length
  chain : Chain t.slots t.mask
  ents : ∀ j k h, t.at j = some (k, h) → ∃ w ∈ texts, k = E.ofStr w ∧ h = M.strHash w
  mem : ∀ w ∈ texts, ∃ j, t.at j = some (E.ofStr w, M.strHash w)

section
variable {E : DcEnv σ O} {M : MkEnv σ O} {idP : List Char → Bool}

theorem getD_replicate_none {α : Type} (n j : Nat) : (List.replicate n (none : Option α)).getD j none = none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem sgood_empty : SGood E M ({} : STab O) [] where
  pow := ⟨3, rfl, by simp⟩
  cnt := occ_replicate 8
  room := by simp
  chain := chain_empty 8
  ents := by
    intro j k h hj
    rw [show ({} : STab O).at j = (List.replicate 8 none).getD j none from rfl, getD_replicate_none] at hj
    cases hj
  mem := by simp

theorem findSome?_prefix {α β : Type} (g : α → Option β) (r : β) :
    ∀ (pre : List α) (x : α) (suf : List α), (∀ y ∈ pre, g y = none ∨ g y = some r) → g x = some r →
      (pre ++ x :: suf).findSome? g = some r := by
  intro pre
  induction pre with
  | nil => intro x suf _ hx; simp [List.findSome?_cons, hx]
  | cons a pre ih =>
    intro x suf hall hx
    simp only [List.cons_append, List.findSome?_cons]
    rcases hall a (by simp) with ha | ha
    · rw [ha]; exact ih x suf (fun y hy => hall y (by simp [hy])) hx
    · rw [ha]

/-- A lookup of an exact `str` in a set of exact `str`s, with a compare function that, on an entry, finds the key
exactly when the texts agree, without running code: the membership of the text. -/
theorem setDoLookup_str (hL : StrLaw E M idP) (t : STab O) (texts : List (List Char)) (hg : SGood E M t texts)
    (w : List Char) (cmp : Option (O × Int) → PyS σ SLook) (hnone : ∀ s, cmp none s = .ok .empty s)
    (hsome : ∀ w' s, cmp (some (E.ofStr w', M.strHash w')) s = .ok (if w' = w then .found else .noMatch) s)
    (s : σ) : setDoLookup cmp t (M.strHash w) s = .ok (texts.contains w) s := by
  let g : Nat → Option Bool := fun j => match t.at j with
    | none => some false
    | some (k, _) => if E.asStr k = some w then some true else none
  unfold setDoLookup
  rw [setProbe_pure _ g]
  rotate_left
  · intro j s
    simp only [g]
    cases ha : t.at j with
    | none => simp only [bindR, hnone, thenR]; rfl
    | some e =>
      obtain ⟨k, h⟩ := e
      obtain ⟨w', _, rfl, rfl⟩ := hg.ents j k h ha
      simp only [bindR, hsome, thenR, hL.asStr, Option.some.injEq]
      by_cases hw : w' = w <;> simp [hw] <;> rfl
  obtain ⟨n, hm, hl⟩ := hg.pow
  have hvis : setVisits t.mask t.fuel (DictSet.toU64 (M.strHash w) &&& t.mask) (DictSet.toU64 (M.strHash w)) =
      setVisits (2 ^ n - 1) (2 ^ n - 1 + 15) (DictSet.toU64 (M.strHash w) &&& (2 ^ n - 1))
        (DictSet.toU64 (M.strHash w)) := by simp only [STab.fuel, hm]
  have hres : (setVisits t.mask t.fuel (DictSet.toU64 (M.strHash w) &&& t.mask)
      (DictSet.toU64 (M.strHash w))).findSome? g = some (texts.contains w) := by
    cases hc : texts.contains w with
    | true =>
      obtain ⟨j0, hj0⟩ := hg.mem w (by simpa using hc)
      obtain ⟨pre, suf, hw, hpre⟩ := hg.chain j0 _ _ hj0
      simp only [STab.fuel]
      rw [hw]
      apply findSome?_prefix g true pre j0 suf
      · intro y hy
        have hne := hpre y hy
        simp only [g]
        cases hy' : t.at y with
        | none => exact absurd hy' hne
        | some e => obtain ⟨k, h⟩ := e; simp only; split <;> simp
      · simp [g, hj0, hL.asStr]
    | false =>
      rw [hvis]
      apply findSome?_of_all
      · intro y _
        simp only [g]
        cases hy' : t.at y with
        | none => right; rfl
        | some e =>
          obtain ⟨k, h⟩ := e
          obtain ⟨w', hw', rfl, rfl⟩ := hg.ents y k h hy'
          left
          have : w' ≠ w := by intro he; subst he; simp [hw'] at hc
          simp [hL.asStr, this]
      · obtain ⟨j, hj, hn⟩ := exists_none_of_occ_lt t.slots (by rw [hg.cnt]; exact hg.room)
        refine ⟨j, setVisits_all n _ j (by omega), ?_⟩
        simp [g, STab.at, List.getD_eq_getElem?_getD, hn]
  rw [hres]

theorem hashIn_str (hL : StrLaw E M idP) (what : String) (t : List Char) (s : σ) :
    hashIn (hops E M) what (E.ofStr t) s = .ok (M.strHash t) s := by
  rw [hashIn, catchR_tryCatch]
  simp only [hops]
  rw [hL.hash]
  rfl

theorem setKeyHash_str (hL : StrLaw E M idP) (t : List Char) (s : σ) :
    setKeyHash (hops E M) (E.ofStr t) s = .ok (M.strHash t) s := by
  rw [setKeyHash, catchR_tryCatch]
  simp only [hops]
  rw [hL.hash]
  rfl

theorem setCmpLocked_str (hL : StrLaw E M idP) (w w' : List Char) (s : σ) :
    setCmpLocked (hops E M) (E.ofStr w) (M.strHash w) (some (E.ofStr w', M.strHash w')) s =
      .ok (if w' = w then .found else .noMatch) s := by
  simp only [setCmpLocked, hops, HOps.uniEq, hL.asStr]
  by_cases hh : M.strHash w' = M.strHash w
  · simp only [hh, ↓reduceIte, iteApp]
    by_cases hs : E.same (E.ofStr w') (E.ofStr w) = true
    · have := hL.same _ _ hs; subst this; simp [hs, pure_apply]
    · by_cases hw : w' = w
      · subst hw; simp [hs, pure_apply]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hw, bindR, hL.eq, thenR, decide_false]
        rfl
  · have hw : w' ≠ w := by intro he; subst he; exact hh rfl
    simp [hh, hw, pure_apply]

theorem setCmpFrozen_str (hL : StrLaw E M idP) (w w' : List Char) (s : σ) :
    setCmpFrozen (hops E M) (E.ofStr w) (M.strHash w) (some (E.ofStr w', M.strHash w')) s =
      .ok (if w' = w then .found else .noMatch) s := by
  simp only [setCmpFrozen, hops]
  by_cases hs : E.same (E.ofStr w') (E.ofStr w) = true
  · have := hL.same _ _ hs; subst this; simp [hs, pure_apply]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, iteApp]
    by_cases hh : M.strHash w' = M.strHash w
    · simp only [hh, ↓reduceIte, bindR, hL.eq, thenR]
      by_cases hw : w' = w <;> simp [hw] <;> rfl
    · have hw : w' ≠ w := by intro he; subst he; exact hh rfl
      simp [hh, hw, pure_apply]

theorem setContains_str (hL : StrLaw E M idP) (t : STab O) (texts : List (List Char)) (hg : SGood E M t texts)
    (w : List Char) (s : σ) : setContains (hops E M) t (E.ofStr w) s = .ok (texts.contains w) s := by
  simp only [setContains, bindR, setKeyHash_str hL, thenR]
  exact setDoLookup_str hL t texts hg w _ (fun s => rfl) (fun w' s => setCmpLocked_str hL w w' s) s

theorem frozenContains_str (hL : StrLaw E M idP) (t : STab O) (texts : List (List Char)) (hg : SGood E M t texts)
    (w : List Char) (s : σ) : frozenContains (hops E M) t (E.ofStr w) s = .ok (texts.contains w) s := by
  simp only [frozenContains, bindR, setKeyHash_str hL, thenR]
  exact setDoLookup_str hL t texts hg w _ (fun s => rfl) (fun w' s => setCmpFrozen_str hL w w' s) s

/-- `set_table_resize` of a table of exact `str`s gives a table of the same `str`s. -/
theorem resize_good (t1 : STab O) (texts : List (List Char)) (n : Nat) (hm : t1.mask = 2 ^ n - 1)
    (hl : t1.slots.length = 2 ^ n) (hc : Chain t1.slots t1.mask) (ho : occ t1.slots = t1.fill)
    (hents : ∀ j k h, t1.at j = some (k, h) → ∃ w ∈ texts, k = E.ofStr w ∧ h = M.strHash w)
    (hmem : ∀ w ∈ texts, ∃ j, t1.at j = some (E.ofStr w, M.strHash w)) (minused : Nat) (hmin : t1.fill ≤ minused)
    (hns : ¬ (setGrow (minused + 1) 8 minused = 8 ∧ t1.mask = 7)) :
    ∃ t2, setTableResize t1 minused = some t2 ∧ SGood E M t2 texts := by
  obtain ⟨k, hk⟩ := setGrow_pow (minused + 1) 8 minused
  have hgt : minused < setGrow (minused + 1) 8 minused := by
    apply setGrow_gt
    have := @Nat.lt_two_pow_self (minused + 1)
    omega
  have hpow : setGrow (minused + 1) 8 minused = 2 ^ (k + 3) := by
    rw [hk, Nat.pow_add]; simp [Nat.mul_comm]
  have hL : (t1.slots.filterMap id).length = t1.fill := by rw [filterMap_id_length, ho]
  obtain ⟨sl', h1, h2, h3, h4, h5, h6⟩ := insertClean_fold (k + 3) (t1.slots.filterMap id) []
    (List.replicate (2 ^ (k + 3)) none) (by simp) (chain_empty _) (occ_replicate _) (by
      intro j e hj; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hj; split at hj <;> cases hj)
    (by simp) (by simp only [List.length_nil, hL, Nat.zero_add]; omega)
  refine ⟨{ t1 with mask := 2 ^ (k + 3) - 1, slots := sl' }, ?_, ?_⟩
  · unfold setTableResize
    simp only [DictSet.PySet_MINSIZE] at hns ⊢
    simp only [hns, ↓reduceIte]
    rw [hpow, h1]
    rfl
  · refine ⟨⟨k + 3, rfl, h2⟩, by rw [h4]; simpa using hL, by show t1.fill < sl'.length; rw [h2]; omega, h3, ?_, ?_⟩
    · intro j k' h hj
      have := h5 j (k', h) hj
      simp only [List.nil_append] at this
      obtain ⟨j', hj'⟩ := (mem_filterMap_id _ _).mp this
      exact hents j' k' h hj'
    · intro w hw
      obtain ⟨j, hj⟩ := hmem w hw
      exact h6 _ (by simpa using (mem_filterMap_id _ _).mpr ⟨j, hj⟩)

/-- `set_add_entry` of a key no compare matches: the key at the first empty slot of its walk, then the resize. -/
theorem setInsertNew_good (t : STab O) (texts : List (List Char)) (hg : SGood E M t texts) (w : List Char) :
    ∃ t', setInsertNew t (E.ofStr w) (M.strHash w) = some t' ∧ SGood E M t' (texts ++ [w]) := by
  obtain ⟨n, hm, hl⟩ := hg.pow
  obtain ⟨p, pre, suf, hw, hv, hpre, hp, hpl⟩ :=
    first_null t.slots n hl (by rw [hg.cnt]; exact hg.room) (M.strHash w)
  have hwalk : setCleanWalk t.slots t.mask t.fuel (DictSet.toU64 (M.strHash w) &&& t.mask)
      (DictSet.toU64 (M.strHash w)) = some p := by simp only [STab.fuel, hm]; exact hw
  have hp' : t.slots[p]? = some none := by
    rw [List.getD_eq_getElem?_getD] at hp
    cases h : t.slots[p]? with
    | none => simp [List.getElem?_eq_none_iff] at h; omega
    | some a => rw [h] at hp; simp at hp; simp [hp]
  let t1 : STab O := { t with fill := t.fill + 1, slots := t.slots.set p (some (E.ofStr w, M.strHash w)) }
  have hc1 : Chain t1.slots t1.mask := by
    have := chain_insert t.slots t.mask hg.chain (E.ofStr w) (M.strHash w) pre suf p (by rw [hm]; exact hv) hpre hp hpl
    exact this
  have ho1 : occ t1.slots = t1.fill := by simp only [t1]; rw [occ_set_none _ _ p hp', hg.cnt]
  have hl1 : t1.slots.length = 2 ^ n := by simp [t1, hl]
  have hents1 : ∀ j k h, t1.at j = some (k, h) → ∃ w' ∈ texts ++ [w], k = E.ofStr w' ∧ h = M.strHash w' := by
    intro j k h hj
    simp only [t1, STab.at] at hj
    rw [getD_set _ p j _ hpl] at hj
    split at hj
    · cases hj; exact ⟨w, by simp, rfl, rfl⟩
    · obtain ⟨w', hw', h1, h2⟩ := hg.ents j k h hj
      exact ⟨w', by simp [hw'], h1, h2⟩
  have hmem1 : ∀ w' ∈ texts ++ [w], ∃ j, t1.at j = some (E.ofStr w', M.strHash w') := by
    intro w' hw'
    simp only [List.mem_append, List.mem_singleton] at hw'
    rcases hw' with hw' | rfl
    · obtain ⟨j, hj⟩ := hg.mem w' hw'
      refine ⟨j, ?_⟩
      simp only [t1, STab.at]
      rw [getD_set _ p j _ hpl]
      split
      · subst j; have h0 : t.at p = none := hp; rw [h0] at hj; cases hj
      · exact hj
    · exact ⟨p, by simp only [t1, STab.at]; rw [getD_set _ p p _ hpl]; simp⟩
  unfold setInsertNew
  rw [hwalk]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i hlt
    refine ⟨t1, rfl, ⟨n, hm, hl1⟩, ho1, ?_, hc1, hents1, hmem1⟩
    simp only [t1] at hlt ⊢
    rw [hl1]; omega
  · rename_i hge
    apply resize_good t1 (texts ++ [w]) n hm hl1 hc1 ho1 hents1 hmem1
    · simp only [t1]; split <;> omega
    · intro ⟨hs, h7⟩
      simp only [t1] at h7 hge hs
      have h2 : (if t.fill + 1 > 50000 then (t.fill + 1) * 2 else (t.fill + 1) * 4) <
          setGrow ((if t.fill + 1 > 50000 then (t.fill + 1) * 2 else (t.fill + 1) * 4) + 1) 8
            (if t.fill + 1 > 50000 then (t.fill + 1) * 2 else (t.fill + 1) * 4) := by
        apply setGrow_gt
        have := @Nat.lt_two_pow_self ((if t.fill + 1 > 50000 then (t.fill + 1) * 2 else (t.fill + 1) * 4) + 1)
        omega
      rw [hs] at h2
      rw [h7] at hge
      split at h2 <;> omega

/-- `set_add_entry` of an exact `str` not in a set of exact `str`s is `setInsertNew`. -/
theorem setAddEntry_absent (hL : StrLaw E M idP) (t : STab O) (texts : List (List Char)) (hg : SGood E M t texts)
    (w : List Char) (hw : texts.contains w = false) (s : σ) :
    setAddEntry (hops E M) t (E.ofStr w) (M.strHash w) s =
      match setInsertNew t (E.ofStr w) (M.strHash w) with
      | some t' => .ok t' s
      | none => .error .modelFuel s := by
  let g : Nat → Option SAdd := fun j => (slotNull t.slots j).map SAdd.unused
  have hstep : ∀ j s, setAddStep (hops E M) t (E.ofStr w) (M.strHash w) j s = .ok (g j) s := by
    intro j s
    simp only [g, slotNull]
    unfold setAddStep
    cases ha : t.at j with
    | none => simp [STab.at] at ha; simp [ha, pure_apply]
    | some e =>
      obtain ⟨k, h⟩ := e
      obtain ⟨w', hw', rfl, rfl⟩ := hg.ents j k h ha
      have hne : w' ≠ w := by intro he; subst he; simp [hw'] at hw
      have ha' : t.slots.getD j none = some (E.ofStr w', M.strHash w') := ha
      simp only [ha', Option.map_none]
      by_cases hh : M.strHash w' = M.strHash w
      · have hs : E.same (E.ofStr w') (E.ofStr w) = false := by
          cases h2 : E.same (E.ofStr w') (E.ofStr w)
          · rfl
          · exact absurd (hL.same _ _ h2) hne
        simp only [hh, ↓reduceIte, iteApp, hops, hs, Bool.false_eq_true, HOps.uniEq, hL.asStr, beq_iff_eq, hne,
          bindR, hL.eq, thenR, decide_false]
        rfl
      · simp [hh, pure_apply]
  unfold setAddEntry
  rw [bindR, setProbe_pure _ g hstep, findSome?_map, ← setCleanWalk_eq]
  unfold setInsertNew
  cases setCleanWalk t.slots t.mask t.fuel (DictSet.toU64 (M.strHash w) &&& t.mask) (DictSet.toU64 (M.strHash w)) with
  | none => rfl
  | some p =>
    simp only [Option.map_some, thenR, Option.bind_eq_bind, Option.bind_some]
    by_cases hc : (t.fill + 1) * 5 < t.mask * 3
    · simp only [hc, ↓reduceIte]; rfl
    · have key : ∀ r : Option (STab O), (match r with
          | some t2 => pure t2
          | none => throw PyExc.modelFuel : PyS σ (STab O)) s =
          (match r with
          | some t' => EStateM.Result.ok t' s
          | none => EStateM.Result.error PyExc.modelFuel s) := by intro r; cases r <;> rfl
      simp only [hc, ↓reduceIte]
      by_cases h5 : t.fill + 1 > 50000 <;> (try simp only [h5, ↓reduceIte]) <;> exact key _

theorem tabSetAdd_absent (hL : StrLaw E M idP) (t : STab O) (texts : List (List Char)) (hg : SGood E M t texts)
    (w : List Char) (hw : texts.contains w = false) (s : σ) :
    ∃ t', tabSetAdd (hops E M) t (E.ofStr w) s = .ok t' s ∧ SGood E M t' (texts ++ [w]) := by
  obtain ⟨t', h1, h2⟩ := setInsertNew_good t texts hg w
  refine ⟨t', ?_, h2⟩
  simp only [tabSetAdd, bindR, hashIn_str hL, thenR]
  rw [setAddEntry_absent hL t texts hg w hw s, h1]

/-- `frozenset(kwlist)`: a set of the keywords' texts. -/
theorem kwTab_good (E : DcEnv σ O) (M : MkEnv σ O) :
    ∃ kt, kwTab E M = some kt ∧ SGood E M kt (kwList.map String.toList) := by
  have key : ∀ (l : List String) (t : STab O) (done : List (List Char)), SGood E M t done →
      ∃ t', l.foldl (fun acc w => acc.bind fun t => setInsertNew t (E.ofStr w.toList) (M.strHash w.toList)) (some t) =
        some t' ∧ SGood E M t' (done ++ l.map String.toList) := by
    intro l
    induction l with
    | nil => intro t done h; exact ⟨t, rfl, by simpa using h⟩
    | cons a l ih =>
      intro t done h
      obtain ⟨t1, h1, h2⟩ := setInsertNew_good t done h a.toList
      obtain ⟨t', h3, h4⟩ := ih t1 _ h2
      refine ⟨t', ?_, by simpa using h4⟩
      simp only [List.foldl_cons, Option.bind_some, h1]
      exact h3
  obtain ⟨kt, h1, h2⟩ := key kwList {} [] sgood_empty
  exact ⟨kt, h1, by simpa using h2⟩

/-! ### A dict of exact `str` keys -/

/-- A dict holding the exact `str`s `names`, in order, each with its cached hash and the value `v`: a unicode table of
`2 ^ log2` index slots, every index slot an entry's, one entry per occupied slot, `dk_usable` the room left. -/
def DGood (E : DcEnv σ O) (M : MkEnv σ O) (d : HDict O) (names : List (List Char)) (v : O) : Prop :=
  match d with
  | none => names = []
  | some t => t.unicode = true ∧ t.idx.length = 2 ^ t.log2 ∧
      t.ents = names.map (fun w => (E.ofStr w, M.strHash w, v)) ∧
      (∀ j ix, t.idx.getD j none = some ix → ix < t.ents.length) ∧ occ t.idx = t.ents.length ∧
      t.usable + t.ents.length = (2 ^ t.log2 * 2) / 3

/-- `insertdict`'s tail for a new key in a good table: the resize when no entry is usable, then the key at the first
empty slot of its walk. -/
theorem dictInsertCombined_good (hL : StrLaw E M idP) (t : DTab O) (names : List (List Char)) (v : O)
    (hd : DGood E M (some t) names v) (w : List Char) :
    ∃ t', dictInsertCombined (hops E M) t (M.strHash w) (E.ofStr w) v = some t' ∧
      DGood E M (some t') (names ++ [w]) v := by
  obtain ⟨hu, hl, he, hix, ho, hus⟩ := hd
  -- the table the new entry goes into: `t` itself, or `t` resized when no entry is usable
  have hstage : ∃ t2, (if t.usable = 0 then dictInsertionResize t true else some t) = some t2 ∧
      t2.unicode = true ∧ t2.idx.length = 2 ^ t2.log2 ∧ t2.ents = t.ents ∧
      (∀ j ix, t2.idx.getD j none = some ix → ix < t2.ents.length) ∧ occ t2.idx = t2.ents.length ∧
      t2.usable + t2.ents.length = (2 ^ t2.log2 * 2) / 3 ∧ 0 < t2.usable := by
    split
    · rename_i h0
      have hge := calcLog2Keysize_ge (t.ents.length * 3)
      generalize hb : calcLog2Keysize (t.ents.length * 3) = b at hge
      obtain ⟨idx', h1, h2, h3, h4⟩ := buildIndices_fold (O := O) b t.ents.length t.ents.zipIdx
        (List.replicate (2 ^ b) none) (by simp) (by rw [occ_replicate, List.length_zipIdx]; omega)
        (by intro j ix hj; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hj; split at hj <;> cases hj)
        (fun x hx => by have := List.snd_lt_of_mem_zipIdx hx; omega)
      let nk : DTab O := dictNewKeys b true
      refine ⟨{ nk with idx := idx', ents := t.ents, usable := nk.usable - t.ents.length },
        ?_, rfl, h2, rfl, h4, ?_, ?_, ?_⟩
      · simp only [dictInsertionResize, dictResize, hb, hu, Bool.and_self]
        unfold dictBuildIndices
        simp only []
        rw [h1]
        rfl
      · rw [h3, occ_replicate, List.length_zipIdx]; simp
      · have hm1 : t.ents.length * 3 ≤ 2 ^ b := Nat.le_trans (Nat.le_max_left _ _) hge
        simp only [nk, dictNewKeys]; omega
      · have hm1 : t.ents.length * 3 ≤ 2 ^ b := Nat.le_trans (Nat.le_max_left _ _) hge
        have hm2 : 8 ≤ 2 ^ b := Nat.le_trans (Nat.le_max_right _ _) hge
        simp only [nk, dictNewKeys]; omega
    · rename_i h0
      exact ⟨t, rfl, hu, hl, rfl, hix, ho, hus, by omega⟩
  obtain ⟨t2, hs, hu2, hl2, he2, hix2, ho2, hus2, hpos⟩ := hstage
  have hroom : occ t2.idx < t2.idx.length := by
    rw [ho2, hl2]
    have := Nat.two_pow_pos t2.log2
    omega
  obtain ⟨p, hp, hpn⟩ := first_empty_dict t2.idx t2.log2 hl2 hroom (M.strHash w)
  have hpl : p < t2.idx.length := by
    cases h : t2.idx[p]? with
    | none => rw [h] at hpn; cases hpn
    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
  let t3 : DTab O := { t2 with idx := t2.idx.set p (some t2.ents.length), ents := t2.ents ++ [(E.ofStr w, M.strHash w, v)], usable := t2.usable - 1 }
  refine ⟨t3, ?_, ?_⟩
  · unfold dictInsertCombined
    simp only [hu, hops, hL.asStr, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    by_cases h0 : t.usable = 0
    · simp only [h0, ↓reduceIte] at hs ⊢
      rw [hs]
      simp only [Option.bind_eq_bind, Option.bind_some, DTab.mask]
      rw [hp]
      simp [t3, hu2]
    · simp only [h0, ↓reduceIte] at hs ⊢
      obtain rfl := Option.some.inj hs
      simp only [Option.bind_eq_bind, Option.bind_some, DTab.mask]
      rw [hp]
      simp [t3, hu2]
  · simp only [t3]
    refine ⟨hu2, by simp [hl2], by rw [he2, he]; simp, ?_, ?_, ?_⟩
    · intro j ix hj
      rw [getD_set _ p j _ hpl] at hj
      split at hj
      · cases hj; simp
      · have := hix2 j ix hj; simp; omega
    · rw [occ_set_none _ _ p hpn, ho2]; simp
    · simp; omega

theorem dictSetItem_absent (hL : StrLaw E M idP) (d : HDict O) (names : List (List Char)) (v : O)
    (hd : DGood E M d names v) (w : List Char) (hw : names.contains w = false) (s : σ) :
    ∃ d', dictSetItem (hops E M) d (E.ofStr w) v s = .ok d' s ∧ DGood E M d' (names ++ [w]) v := by
  simp only [dictSetItem, bindR, hashIn_str hL, thenR]
  cases d with
  | none =>
    have hn : names = [] := hd
    subst hn
    refine ⟨_, rfl, ?_⟩
    have hp : DictSet.toU64 (M.strHash w) &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hp' : (List.replicate (2 ^ 3) (none : Option Nat))[DictSet.toU64 (M.strHash w) &&& 7]? = some none := by
      rw [List.getElem?_replicate, if_pos (by simpa using hp)]
    refine ⟨by simp [dictInsertEmpty, dictNewKeys, hops, hL.asStr], by simp [dictInsertEmpty, dictNewKeys],
      by simp [dictInsertEmpty], ?_, ?_, by simp [dictInsertEmpty, dictNewKeys]⟩
    · intro j ix hj
      simp only [dictInsertEmpty, dictNewKeys] at hj
      rw [getD_set _ _ j _ (by simpa using hp)] at hj
      split at hj
      · cases hj; simp [dictInsertEmpty]
      · rw [getD_replicate_none] at hj; cases hj
    · simp only [dictInsertEmpty, dictNewKeys]
      rw [occ_set_none _ _ _ hp', occ_replicate]
      simp
  | some t =>
    obtain ⟨hu, hl, he, hix, ho, hus⟩ := hd
    have hc : ∀ ix s, ix < t.ents.length → dictCheck (hops E M) t (E.ofStr w) (M.strHash w) ix s = .ok false s := by
      intro ix s hix'
      have hix2 : ix < names.length := by rw [he] at hix'; simpa using hix'
      have hget : t.ents[ix]? = some (E.ofStr names[ix], M.strHash names[ix], v) := by
        rw [he, List.getElem?_map, List.getElem?_eq_getElem hix2]; rfl
      generalize hw' : names[ix] = w' at hget
      have hmem : w' ∈ names := hw' ▸ List.getElem_mem hix2
      have hne : w' ≠ w := by intro h'; subst h'; simp [hmem] at hw
      have hs : E.same (E.ofStr w') (E.ofStr w) = false := by
        cases h2 : E.same (E.ofStr w') (E.ofStr w)
        · rfl
        · exact absurd (hL.same _ _ h2) hne
      simp only [dictCheck, hget, hu, ↓reduceIte, hops, hL.asStr, Option.isSome_some, hs, HOps.uniEq, beq_iff_eq,
        hne, Bool.false_or, Bool.and_false, decide_eq_true_eq]
      have hb : (w' == w) = false := by simpa using hne
      simp only [hb, Bool.and_false]
      rfl
    have hroom : occ t.idx < t.idx.length := by
      rw [ho, hl]
      have := Nat.two_pow_pos t.log2
      omega
    obtain ⟨j, hj, hn⟩ := exists_none_of_occ_lt t.idx hroom
    have hres : dictDoLookup (hops E M) t (E.ofStr w) (M.strHash w) (2 ^ t.log2 + 14)
        (DictSet.toU64 (M.strHash w) &&& t.mask) (DictSet.toU64 (M.strHash w)) s = .ok none s := by
      rw [dictDoLookup_pure (hops E M) t (E.ofStr w) (M.strHash w) (fun _ => false) hc hix,
        findSome?_of_all _ none _ ?_ ?_]
      · intro x _
        cases t.idx.getD x none <;> simp
      · refine ⟨j, dictVisits_all t.log2 _ j (by omega), ?_⟩
        simp [List.getD_eq_getElem?_getD, hn]
    simp only [dictLookup, bindR, hres, thenR]
    obtain ⟨t', h1, h2⟩ := dictInsertCombined_good hL t names v ⟨hu, hl, he, hix, ho, hus⟩ w
    exact ⟨some t', by rw [h1]; rfl, h2⟩

/-! ### The loop -/

/-- The loop's invariant: `seen` and `annotations` hold the texts accepted so far, `defaults` is `{}`. -/
def StrInv (E : DcEnv σ O) (M : MkEnv σ O) (seen : List (List Char)) (acc : MkAcc O) : Prop :=
  SGood E M acc.seen seen ∧ DGood E M acc.anns seen M.anyMarker ∧ acc.dflts = none

theorem strFieldsSpec_ok (idP : List Char → Bool) :
    ∀ (l seen names : List (List Char)), strFieldsSpec idP l seen = .ok names → names = seen ++ l := by
  intro l
  induction l with
  | nil => intro seen names h; simp [strFieldsSpec] at h; simp [h]
  | cons t r ih =>
    intro seen names h
    simp only [strFieldsSpec] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rw [ih _ _ h]; simp

theorem checkName_str (hL : StrLaw E M idP) (seen : List (List Char)) (acc : MkAcc O) (t : List Char) (s : σ)
    (hinv : StrInv E M seen acc) :
    if !idP t then
      checkName E M acc (E.ofStr t) M.anyMarker s =
        .error (.typeError (String.ofList ("Field names must be valid identifiers: ".toList ++ strRepr t))) s
    else if (kwList.map String.toList).contains t then
      checkName E M acc (E.ofStr t) M.anyMarker s =
        .error (.typeError (String.ofList ("Field names must not be keywords: ".toList ++ strRepr t))) s
    else if seen.contains t then
      checkName E M acc (E.ofStr t) M.anyMarker s =
        .error (.typeError (String.ofList ("Field name duplicated: ".toList ++ strRepr t))) s
    else ∃ acc', checkName E M acc (E.ofStr t) M.anyMarker s = .ok acc' s ∧ StrInv E M (seen ++ [t]) acc' := by
  obtain ⟨hs, ha, hd⟩ := hinv
  obtain ⟨kt, hkt, hkg⟩ := kwTab_good E M
  rw [(makeDataclassLoop_proven E M).2.2.2.2.2.1 acc (E.ofStr t) M.anyMarker s]
  simp only [hL.isStr, thenR_ok, ↓reduceIte]
  rw [hL.ident t s, thenR_ok]
  have hkw : isKeywordS E M (E.ofStr t) s = .ok ((kwList.map String.toList).contains t) s := by
    rw [(makeDataclassContainers_proven E M).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (E.ofStr t), hkt]
    exact frozenContains_str hL kt _ hkg t s
  cases hid : idP t
  · simp only [Bool.not_false, ↓reduceIte, hL.repr, thenR_ok, throw_apply]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkw, thenR_ok]
    cases hk : (kwList.map String.toList).contains t
    · simp only [Bool.false_eq_true, ↓reduceIte, setContains_str hL acc.seen seen hs, thenR_ok]
      cases hdup : seen.contains t
      · obtain ⟨st, h1, h2⟩ := tabSetAdd_absent hL acc.seen seen hs t hdup s
        obtain ⟨an, h3, h4⟩ := dictSetItem_absent hL acc.anns seen M.anyMarker ha t hdup s
        simp only [Bool.false_eq_true, ↓reduceIte, h1, thenR_ok, h3]
        exact ⟨_, rfl, h2, h4, hd⟩
      · simp only [↓reduceIte, hL.repr, thenR_ok, throw_apply]
    · simp only [↓reduceIte, hL.repr, thenR_ok, throw_apply]

theorem fieldLoop_str (hL : StrLaw E M idP) {it : O} {cur : σ → List (List Char)} {adv : σ → σ}
    (hI : StrIter E it cur adv) :
    ∀ (l seen : List (List Char)) (acc : MkAcc O) (s : σ) (fuel : Nat), cur s = l → StrInv E M seen acc →
      l.length < fuel →
      match strFieldsSpec idP l seen with
      | .ok names => ∃ acc' s', fieldLoop E M it fuel acc s = .ok acc' s' ∧ StrInv E M names acc'
      | .error e => ∃ s', fieldLoop E M it fuel acc s = .error e s' := by
  intro l
  induction l with
  | nil =>
    intro seen acc s fuel hc hinv hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [strFieldsSpec]
    refine ⟨acc, s, ?_, hinv⟩
    simp only [fieldLoop, bindR, hI.next, hc, thenR, pure_apply]
  | cons t r ih =>
    intro seen acc s fuel hc hinv hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hr : r.length < n := by simp at hf; omega
    have hstep : fieldLoop E M it (n + 1) acc s =
        thenR (checkName E M acc (E.ofStr t) M.anyMarker (adv s)) fun acc' s2 => fieldLoop E M it n acc' s2 := by
      simp only [fieldLoop, bindR, hI.next, hc, thenR, fieldItem, splitItem, hL.isStr, pure_apply, ↓reduceIte]
    have hc' : cur (adv s) = r := hI.adv s t r hc
    have hcn := checkName_str hL seen acc t (adv s) hinv
    rw [hstep]
    simp only [strFieldsSpec]
    cases hid : idP t
    · simp only [hid, Bool.not_false, ↓reduceIte] at hcn ⊢
      rw [hcn]; exact ⟨adv s, rfl⟩
    · cases hk : (kwList.map String.toList).contains t
      · cases hdup : seen.contains t
        · simp only [hid, hk, hdup, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcn ⊢
          obtain ⟨acc', h1, h2⟩ := hcn
          rw [h1, thenR_ok]
          exact ih (seen ++ [t]) acc' (adv s) n hc' h2 hr
        · simp only [hid, hk, hdup, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcn ⊢
          rw [hcn]; exact ⟨adv s, rfl⟩
      · simp only [hid, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcn ⊢
        rw [hcn]; exact ⟨adv s, rfl⟩

theorem makeStrFields_proven : @MakeStrFields σ O := by
  intro E M idP hL it cur adv hI s fuel hf
  have h := fieldLoop_str hL hI (cur s) [] {} s fuel rfl ⟨sgood_empty, rfl, rfl⟩ hf
  cases hsp : strFieldsSpec idP (cur s) [] with
  | error e => rw [hsp] at h; exact h
  | ok names =>
    rw [hsp] at h
    obtain ⟨acc, s', h1, _, h3, h4⟩ := h
    have hn := strFieldsSpec_ok idP (cur s) [] names hsp
    refine ⟨by simpa using hn, acc, s', h1, ?_, h4⟩
    unfold DGood at h3
    cases hA : acc.anns with
    | none => rw [hA] at h3; simp [HDict.items, h3]
    | some t =>
      rw [hA] at h3
      obtain ⟨_, _, he, _⟩ := h3
      simp [HDict.items, he, List.map_map, Function.comp_def]

def MakeStrFieldsAll : Prop := ∀ (σ O : Type), @MakeStrFields σ O
theorem makeStrFieldsAll_proven : MakeStrFieldsAll := fun σ O => @makeStrFields_proven σ O

end

end PyLean.CoreLibs.EnumDC
