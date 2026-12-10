import PyLean.ImportSys.ResMplexProps

/-!
Second-round properties of `remove_duplicates` (`readers.py:17-18`) and
`MultiplexedPath.iterdir` (`readers.py:79-83`), CPython 3.15.2, closing what review found missing
in `RemoveDupRules` and `IterdirRules` (`ResMplexProps.lean`).

`remove_duplicates`: the clauses here unfold the helpers that `RemoveDupRules` only used in its
hypotheses (`removeDupsFrom`, `dictLookup`'s start slot and `perturb`, `odIterNew`, `rawIndex`,
`odResize`'s node loop, `DK.append`, `DK.resize`) and state the deduplication itself: a key that
the dict insertion has just appended is found again by the lookup (the lookup never reports it
absent; it finds that entry, an earlier equal one, or raises), because `find_empty_slot` and
`do_lookup` walk the same probe sequence. So a lookup that always answers "absent" (keeping every
duplicate) fails `RemoveDupFix`.

Scope (stated limit): that a key inserted earlier is still found after later insertions and
resizes also needs the probe sequence to reach an empty slot within `probeFuel` steps (the
full-period property of `i -> 5i + 1 mod 2^n` once `perturb` is `0`), which is not proved here.

`MultiplexedPath.iterdir`: `IterdirFix` adds the raising paths: a path's `iterdir()` or the
`iter()` of its result raising (`StopIteration` there becoming `RuntimeError`), a child iterator
raising mid-way, a later path raising, and a child's `name` raising, each propagating out of
`iterdir()` unchanged; so an `iterdir` that swallows any of them fails.

Re-entrancy: here the `groupby`, its `_grouper`s and the generator over them are Lean data threaded
alongside the state, so a callback that calls `next()` on the very map `iterdir()` returned is
not expressible in this file; `ResMplexReent.lean` models the map with its state inside the
interpreter state (`mpIterNextL`) and states those paths (`IterdirReentRules`: the running
generator's `ValueError('generator already executing')`, the finished generator, the stale
`_grouper`).
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### The lookup finds a key just appended -/

/-- Every index the table holds names one of its entries (the invariant of a `PyDictKeysObject`:
`dk_indices` only stores entry numbers below `dk_nentries`). -/
def DK.WF (dk : DK O) : Prop := ∀ j ix, dk.idx j = some ix → ix < dk.ents.length

/-- The check of a key against itself succeeds without user code: an exact `str` (by identity or
equal hash and text) or, in a general table, by identity. (A non-`str` key in a unicode table
cannot occur after the insertion, which turns the table general first.) -/
def SelfMatch (M : MX S O) (uni : Bool) (k : V O) : Prop :=
  isExactStr k = true ∨ (uni = false ∧ M.isId k k = true)

theorem strEqV_self (t : UStr) : strEqV (O := O) (.str t) (.str t) = true := by
  simp [strEqV]

theorem checkEntry_self (d : D S O) (M : MX S O) (uni : Bool) (k : V O) (h : Int) (s : S)
    (hk : SelfMatch M uni k) : checkEntry d M uni k h k h s = (s, .ok true) := by
  rcases hk with hk | ⟨hu, hi⟩
  · cases k with
    | str t => cases uni <;> simp [checkEntry, isExactStr, strEqV_self, eqNoId]
    | _ => simp [isExactStr] at hk
  · subst hu; simp [checkEntry, hi]

/-- Walking from any point of the probe sequence on which `find_empty_slot` chose slot `j` for
the new entry `m`, the lookup on the table with that entry never answers "absent". -/
theorem lookupProbe_appended (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int)
    (hwf : dk.WF) (hk : SelfMatch M dk.uni k) (j : Nat) :
    ∀ n i p (s : S), findEmptyF dk.log2 dk.idx n i p = j →
      (lookupProbe d M { dk with ents := dk.ents ++ [(k, h)],
                                 idx := updF dk.idx j (some dk.ents.length) } k h n i p s).2 ≠ .ok none := by
  intro n
  induction n with
  | zero => intro i p s _; simp [lookupProbe]
  | succ n ih =>
    intro i p s hj
    have hself : ∀ (s : S), (lookupProbe d M { dk with ents := dk.ents ++ [(k, h)],
                                                       idx := updF dk.idx j (some dk.ents.length) } k h (n + 1) j p s).2 ≠ .ok none := by
      intro s
      simp [lookupProbe, updF, checkEntry_self d M dk.uni k h s hk]
    cases hi : dk.idx i with
    | none =>
      have : j = i := by rw [← hj]; simp [findEmptyF, hi]
      subst this; exact hself s
    | some ix =>
      by_cases hij : i = j
      · subst hij; exact hself s
      · have hix := hwf i ix hi
        have hent : (dk.ents ++ [(k, h)])[ix]? = dk.ents[ix]? := List.getElem?_append_left hix
        obtain ⟨⟨e, eh⟩, he⟩ : ∃ x, dk.ents[ix]? = some x := ⟨dk.ents[ix], List.getElem?_eq_getElem hix⟩
        have hj' : findEmptyF dk.log2 dk.idx n (probeStep dk.log2 i p).1 (probeStep dk.log2 i p).2 = j := by
          rw [← hj]; simp [findEmptyF, hi]
        simp only [lookupProbe, updF, hij, ↓reduceIte, hi, hent, he]
        cases hc : checkEntry d M dk.uni k h e eh s with
        | mk s1 r =>
          cases r with
          | error err => simp [RE.bind_apply, hc]
          | ok b =>
            cases b with
            | true => simp [RE.bind_apply, hc]
            | false =>
              simp only [RE.bind_apply, hc, Bool.false_eq_true, ↓reduceIte]
              exact ih _ _ s1 hj'

/-- `DK.append` (the new entry at `find_empty_slot`'s slot): the lookup of that key on the new
table never answers "absent". -/
theorem dictLookup_append (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int)
    (hwf : dk.WF) (hk : SelfMatch M dk.uni k) (s : S) :
    (dictLookup d M (dk.append k h) k h s).2 ≠ .ok none :=
  lookupProbe_appended d M dk k h hwf hk _ _ _ _ s rfl

theorem buildIdx_wf_aux (l N : Nat) :
    ∀ (xs : List ((V O × Int) × Nat)) (acc : Nat → Option Nat),
      (∀ j ix, acc j = some ix → ix < N) → (∀ x ∈ xs, x.2 < N) →
      ∀ j ix, xs.foldl (fun idx eh => updF idx (findEmpty l idx eh.1.2) (some eh.2)) acc j = some ix → ix < N
  | [], acc, hacc, _ => by simpa using hacc
  | x :: xs, acc, hacc, hx => by
    simp only [List.foldl_cons]
    apply buildIdx_wf_aux l N xs
    · intro j ix hj
      simp only [updF] at hj
      split at hj
      · cases hj; exact hx x (by simp)
      · exact hacc j ix hj
    · intro y hy; exact hx y (by simp [hy])

theorem resize_wf (dk : DK O) (l : Nat) (uni : Bool) : (dk.resize l uni).WF := by
  intro j ix hj
  simp only [DK.resize, buildIdx] at hj
  refine buildIdx_wf_aux l dk.ents.length _ _ (by simp) ?_ j ix hj
  intro x hx
  have := List.mem_zipIdx hx
  omega

theorem dictSetItem_found_again (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int) (s s1 : S)
    (hwf : dk.WF) (hk : isExactStr k = true ∨ M.isId k k = true)
    (hl : dictLookup d M dk k h s = (s1, .ok none)) (hv : dk.ver ≠ 0) (s2 : S) :
    let dk1 := if dk.uni ∧ !isExactStr k then dk.resize (calcLog2 (3 * dk.ents.length)) false else dk
    let dk2 := if dk1.usable ≤ 0 then dk1.resize (calcLog2 (3 * dk1.ents.length)) true else dk1
    dictSetItem d M dk k h s = (s1, .ok (dk2.append k h)) ∧
      (dictLookup d M (dk2.append k h) k h s2).2 ≠ .ok none := by
  intro dk1 dk2
  refine ⟨by simp [dictSetItem, hv, hl, dk1, dk2], ?_⟩
  have hwf1 : dk1.WF := by simp only [dk1]; split; exact resize_wf _ _ _; exact hwf
  have hwf2 : dk2.WF := by simp only [dk2]; split; exact resize_wf _ _ _; exact hwf1
  have hsm : SelfMatch M dk2.uni k := by
    rcases hk with hk | hk
    · exact Or.inl hk
    · cases hs : isExactStr k
      · right; refine ⟨?_, hk⟩
        have hu1 : dk1.uni = false := by
          simp only [dk1]; split
          · simp [DK.resize]
          · rename_i hn; cases hu : dk.uni <;> simp_all
        simp only [dk2]; split <;> simp [DK.resize, hu1]
      · exact Or.inl hs
  exact dictLookup_append d M dk2 k h hwf2 hsm s2

/-- The empty dict's first key (`insert_to_emptydict`) is found by the next lookup. -/
theorem dictSetItem_first_found (d : D S O) (M : MX S O) (dk : DK O) (k : V O) (h : Int) (s : S)
    (hk : isExactStr k = true ∨ M.isId k k = true) (hv : dk.ver = 0) (s2 : S) :
    ∃ dk', dictSetItem d M dk k h s = (s, .ok dk') ∧ (dictLookup d M dk' k h s2).2 = .ok (some 0) := by
  refine ⟨{ ents := [(k, h)], idx := updF (fun _ => none) (sizeT h % 8) (some 0), log2 := 3,
            uni := isExactStr k, ver := 1 }, by simp [dictSetItem, hv], ?_⟩
  have hsm : SelfMatch M (isExactStr k) k := by
    rcases hk with hk | hk
    · exact Or.inl hk
    · cases hs : isExactStr k
      · exact Or.inr ⟨rfl, hk⟩
      · exact Or.inl hs
  simp [dictLookup, probeFuel, lookupProbe, updF, checkEntry_self d M _ k h s2 hsm]

/-- `remove_duplicates`, second round. The helper bodies unfolded:
`removeDupsFrom` is `fromkeys` then the iterator on the first node (1: its exception
propagating, 2: the iterator at the first node's key); `dictLookup` starts the probe at
`hash & mask` with `perturb = (size_t)hash` and `2^n + 16` steps (3); `rawIndex`: the lookup
raising (4), finding entry `i` (5), finding nothing (6: `dk_nentries`); `odResize`'s node loop:
the end (7), a node's lookup raising (8: the old table kept, the error out), a node indexed (9);
`odResize` itself (10); `DK.append` (11) and `DK.resize` (12).
Deduplication: a key the insertion appended is found again by the next lookup of it, from any
state (13: never "absent"); the empty dict's first key is found at entry 0 (14). Both need the
key to match itself without user code: an exact `str`, or identity (`is` is reflexive). -/
def RemoveDupFix : Prop :=
  ∀ (d : D S O) (M : MX S O) (s : S),
  (∀ {γ : Type} fuel (step : γ → R S O (Option (V O × γ))) g0 s1 e,
    fromKeysLoop d M step fuel g0 {} s = (s1, .error e) → removeDupsFrom d M fuel step g0 s = (s1, .error e)) ∧
  (∀ {γ : Type} fuel (step : γ → R S O (Option (V O × γ))) g0 s1 od,
    fromKeysLoop d M step fuel g0 {} s = (s1, .ok od) →
    removeDupsFrom d M fuel step g0 s = (s1, .ok (od, od.nodes.head?.map (·.1)))) ∧
  (∀ (dk : DK O) k h, dictLookup d M dk k h s =
    lookupProbe d M dk k h (2 ^ dk.log2 + 16) ((h % (2 ^ 64 : Int)).toNat % 2 ^ dk.log2)
      ((h % (2 ^ 64 : Int)).toNat) s) ∧
  (∀ (dk : DK O) k h,
    (∀ s1 e, dictLookup d M dk k h s = (s1, .error e) → rawIndex d M dk k h s = (s1, .error e)) ∧
    (∀ s1 i, dictLookup d M dk k h s = (s1, .ok (some i)) → rawIndex d M dk k h s = (s1, .ok i)) ∧
    (∀ s1, dictLookup d M dk k h s = (s1, .ok none) → rawIndex d M dk k h s = (s1, .ok dk.ents.length))) ∧
  (∀ (dk : DK O) j f, resizeLoop d M dk [] j f s = (s, .ok f)) ∧
  (∀ (dk : DK O) k h rest j f,
    (∀ s1 e, rawIndex d M dk k h s = (s1, .error e) → resizeLoop d M dk ((k, h) :: rest) j f s = (s1, .error e)) ∧
    (∀ s1 i, rawIndex d M dk k h s = (s1, .ok i) →
      resizeLoop d M dk ((k, h) :: rest) j f s = resizeLoop d M dk rest (j + 1) (updF f i (some j)) s1)) ∧
  (∀ (od : OD O),
    (∀ s1 e, resizeLoop d M od.dk od.nodes 0 (fun _ => none) s = (s1, .error e) → odResize d M od s = (s1, .error e)) ∧
    (∀ s1 f, resizeLoop d M od.dk od.nodes 0 (fun _ => none) s = (s1, .ok f) →
      odResize d M od s = (s1, .ok { od with fast := f, fastSize := 2 ^ od.dk.log2, sentinel := some od.dk.ver }))) ∧
  (∀ (dk : DK O) k h, dk.append k h = { dk with ents := dk.ents ++ [(k, h)],
                                                 idx := updF dk.idx (findEmpty dk.log2 dk.idx h) (some dk.ents.length) }) ∧
  (∀ (dk : DK O) l uni, dk.resize l uni =
      { dk with log2 := l, uni := uni && dk.uni, ver := dk.ver + 1, idx := buildIdx l dk.ents }) ∧
  (∀ (dk : DK O) k h s1, dk.WF → (isExactStr k = true ∨ M.isId k k = true) → dk.ver ≠ 0 →
    dictLookup d M dk k h s = (s1, .ok none) → ∃ dk', dictSetItem d M dk k h s = (s1, .ok dk') ∧
      ∀ s2, (dictLookup d M dk' k h s2).2 ≠ .ok none) ∧
  (∀ (dk : DK O) k h, (isExactStr k = true ∨ M.isId k k = true) → dk.ver = 0 →
    ∃ dk', dictSetItem d M dk k h s = (s, .ok dk') ∧ ∀ s2, (dictLookup d M dk' k h s2).2 = .ok (some 0))

theorem removeDupFix_proven : RemoveDupFix (S := S) (O := O) := by
  intro d M s
  refine ⟨fun fuel step g0 s1 e h => by simp [removeDupsFrom, h],
    fun fuel step g0 s1 od h => by simp [removeDupsFrom, h, odIterNew],
    fun dk k h => rfl,
    fun dk k h => ⟨fun s1 e hl => by simp [rawIndex, hl], fun s1 i hl => by simp [rawIndex, hl],
      fun s1 hl => by simp [rawIndex, hl]⟩,
    fun dk j f => rfl,
    fun dk k h rest j f => ⟨fun s1 e hr => by simp [resizeLoop, hr], fun s1 i hr => by simp [resizeLoop, hr]⟩,
    fun od => ⟨fun s1 e hr => by simp [odResize, hr], fun s1 f hr => by simp [odResize, hr]⟩,
    fun dk k h => rfl, fun dk l uni => rfl, ?_, ?_⟩
  · intro dk k h s1 hwf hk hv hl
    exact ⟨_, (dictSetItem_found_again d M dk k h s s1 hwf hk hl hv s).1,
      fun s2 => (dictSetItem_found_again d M dk k h s s1 hwf hk hl hv s2).2⟩
  · intro dk k h hk hv
    obtain ⟨dk', h1, _⟩ := dictSetItem_first_found d M dk k h s hk hv s
    exact ⟨dk', h1, fun s2 => by
      obtain ⟨dk'', h1', h2'⟩ := dictSetItem_first_found d M dk k h s hk hv s2
      rw [h1] at h1'; cases h1'; exact h2'⟩

/-! ### `MultiplexedPath.iterdir`: the raising paths -/

/-- `MultiplexedPath.iterdir()` (`readers.py:79-83`), the raising paths `IterdirRules` left open:
gathering the children raising (1: out of `iterdir()` unchanged); a child's `name` (the sort key)
raising (2: unchanged); `iter()` of a path's `iterdir()` result raising `StopIteration` (3:
`RuntimeError('generator raised StopIteration')`, PEP 479); a child iterator raising something
other than `StopIteration` after some children (4: unchanged, the children read so far dropped);
a later path raising after the first one's children (5: unchanged); the first child's `name`
raising stops the key loop (6). -/
def IterdirFix : Prop :=
  ∀ (d : D S O) (M : MX S O) (fuel : Nat) (s : S),
  (∀ paths s1 e, mpChildren d fuel paths s = (s1, .error e) → mpIterdir d M fuel paths s = (s1, .error e)) ∧
  (∀ paths s1 xs s2 e, mpChildren d fuel paths s = (s1, .ok xs) → sortByName d M xs s1 = (s2, .error e) →
    mpIterdir d M fuel paths s = (s2, .error e)) ∧
  (∀ p ps s1 c s2 e, callm d p "iterdir" [] [] s = (s1, .ok c) → d.iter c s1 = (s2, .error e) →
    e.isA "StopIteration" → mpChildren d fuel (p :: ps) s =
      (s2, .error (mkE "RuntimeError" "generator raised StopIteration"))) ∧
  (∀ p ps s1 c s2 it s3 e, callm d p "iterdir" [] [] s = (s1, .ok c) → d.iter c s1 = (s2, .ok it) →
    drainIt d fuel it [] s2 = (s3, .error e) → mpChildren d fuel (p :: ps) s = (s3, .error e)) ∧
  (∀ p ps s1 c s2 it s3 xs s4 e, callm d p "iterdir" [] [] s = (s1, .ok c) → d.iter c s1 = (s2, .ok it) →
    drainIt d fuel it [] s2 = (s3, .ok xs) → mpChildren d fuel ps s3 = (s4, .error e) →
    mpChildren d fuel (p :: ps) s = (s4, .error e)) ∧
  (∀ c cs s1 e, d.getattr c "name" s = (s1, .error e) → sortByName d M (c :: cs) s = (s1, .error e))

theorem iterdirFix_proven : IterdirFix (S := S) (O := O) := by
  intro d M fuel s
  refine ⟨fun paths s1 e h => by simp [mpIterdir, h],
    fun paths s1 xs s2 e h h2 => by simp [mpIterdir, h, h2],
    fun p ps s1 c s2 e h h2 he => by simp [mpChildren, genGuard, catchC, h, h2, he],
    fun p ps s1 c s2 it s3 e h h2 h3 => by
      simp [mpChildren, genGuard, catchC, h, h2, h3],
    fun p ps s1 c s2 it s3 xs s4 e h h2 h3 h4 => by simp [mpChildren, genGuard, catchC, h, h2, h3, h4],
    fun c cs s1 e h => by simp [sortByName, List.mapM, List.mapM.loop, h]⟩

end PyLean.ImportSys.Rsrc
