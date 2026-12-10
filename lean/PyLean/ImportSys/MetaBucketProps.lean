import PyLean.ImportSys.MetaBucket

/-!
Properties of `bucket` and `Distribution._prefer_valid` (`MetaBucket.lean`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `bucket` (`_itertools.py:114-171`), every branch, the cache and generator states at lawful
lenses. `__init__` (`:114-118`): `iter(iterable)` raising propagates with no cache made (1); the
validator's truth raising propagates after the empty cache is stored (2); else the iterator and
the validator kept when true, the default (`none`) when false (3). The validator call
(`bkValid`): the default runs nothing and is true (4); a validator object's call raising
propagates (5), else its result's truth (6). The cache lookup: a missing key is inserted at the
end with an empty deque (7), a present one returns its deque unchanged (8).
`_get_values` (`:133-157`), one run: a non-empty deque for `value` yields its FIRST item and
keeps the rest (9); an empty or missing one (inserted) goes to the source (10); there, the end
or a `StopIteration` is the generator's `return` (11), another exception propagates (12), the
key function raising propagates (13), `item_value == value` raising propagates (14), equal
yields the item with nothing cached (15), different with the validator false drops it (16),
true appends it to the END of its key's deque and goes on (17).
A generator's `next()`: running is `ValueError('generator already executing')`, nothing changed
(18); finished is the end (19); a body exception finishes it, a `StopIteration` turned into
`RuntimeError` (20); the body's `return` finishes it (21); a `yield` leaves it ready (22).
`__getitem__` (`:167-171`): validator false is `iter(())`, no generator (23); true makes a fresh
generator, not run (24). `__contains__` (`:120-131`): the first validator call false is `False`
(25), raising propagates (26); the second (inside `next(self[value])`) false is `False` (27), a
`StopIteration` from it is `False` (28), another exception propagates (29); the generator run
raising propagates (`pep479`) (30), returning is `False` (31), yielding puts the item back at the
FRONT of its deque and is `True` (32).
`__iter__` (`:159-165`): running (33), finished (34); at the first `next()`, `iter(self._it)`
raising finishes it and propagates (35); after the loop, the keys iterator is made on the cache
as it is then (its size and count), and the first key yielded (36); later, the keys iterator's
`next` on the LIVE cache: a size change is `RuntimeError('dictionary changed size during
iteration')` (37), past the end the generator finishes (38), else the next key in insertion
order (39). The cache and the `__iter__` generator are different objects: writing one leaves
the other (a type invariant of the two places). -/
def BucketRules : Prop :=
  ∀ (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (G : Lens S GenSt) (H : Lens S BIt)
    (it : V O) (kf : V O → R S O (V O)) (vf : Option (V O)) (value : V O) (fuel : Nat),
  L.Lawful → G.Lawful → H.Lawful → (∀ (s : S) b, L.get (H.set s b) = L.get s) →
  (∀ (s s1 : S) iterable validator e, d.iter iterable s = (s1, .error e) →
    bkInit d L iterable validator s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) iterable validator it0 e, d.iter iterable s = (s1, .ok it0) →
    d.truth validator (L.set s1 []) = (s2, .error e) → bkInit d L iterable validator s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) iterable validator it0 b, d.iter iterable s = (s1, .ok it0) →
    d.truth validator (L.set s1 []) = (s2, .ok b) →
    bkInit d L iterable validator s = (s2, .ok (it0, if b then some validator else none))) ∧
  (∀ (s : S) x, bkValid d none x s = (s, .ok true)) ∧
  (∀ (s s1 : S) f x e, d.call f [x] [] s = (s1, .error e) → bkValid d (some f) x s = (s1, .error e)) ∧
  (∀ (s s1 : S) f x r, d.call f [x] [] s = (s1, .ok r) → bkValid d (some f) x s = d.truth r s1) ∧
  (∀ (c : BCache O) k, c.find? (fun p => K p.1 k) = none → bcGet K c k = (c ++ [(k, [])], [])) ∧
  (∀ (c : BCache O) k k1 q, c.find? (fun p => K p.1 k) = some (k1, q) → bcGet K c k = (c, q)) ∧
  (∀ (s : S) y r, bcGet K (L.get s) value = (L.get s, y :: r) →
    gvStep d K L it kf vf value fuel s = (L.set s (bcSet K (L.get s) value r), .ok (some y))) ∧
  (∀ (s : S) c1, bcGet K (L.get s) value = (c1, []) →
    gvStep d K L it kf vf value fuel s = gvPull d K L it kf vf value fuel (L.set s c1)) ∧
  (∀ (s s1 : S) n, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    gvPull d K L it kf vf value (n + 1) s = (s1, .ok none)) ∧
  (∀ (s s1 : S) n e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
    gvPull d K L it kf vf value (n + 1) s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) n item e, d.next it s = (s1, .ok (some item)) → kf item s1 = (s2, .error e) →
    gvPull d K L it kf vf value (n + 1) s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) n item iv e, d.next it s = (s1, .ok (some item)) → kf item s1 = (s2, .ok iv) →
    eqTest d iv value s2 = (s3, .error e) → gvPull d K L it kf vf value (n + 1) s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 : S) n item iv, d.next it s = (s1, .ok (some item)) → kf item s1 = (s2, .ok iv) →
    eqTest d iv value s2 = (s3, .ok true) → gvPull d K L it kf vf value (n + 1) s = (s3, .ok (some item))) ∧
  (∀ (s s1 s2 s3 s4 : S) n item iv, d.next it s = (s1, .ok (some item)) → kf item s1 = (s2, .ok iv) →
    eqTest d iv value s2 = (s3, .ok false) → bkValid d vf iv s3 = (s4, .ok false) →
    gvPull d K L it kf vf value (n + 1) s = gvPull d K L it kf vf value n s4) ∧
  (∀ (s s1 s2 s3 s4 : S) n item iv, d.next it s = (s1, .ok (some item)) → kf item s1 = (s2, .ok iv) →
    eqTest d iv value s2 = (s3, .ok false) → bkValid d vf iv s3 = (s4, .ok true) →
    gvPull d K L it kf vf value (n + 1) s = gvPull d K L it kf vf value n
      (L.set s4 (bcSet K (bcGet K (L.get s4) iv).1 iv ((bcGet K (L.get s4) iv).2 ++ [item])))) ∧
  (∀ (s : S) (body : R S O (Option (V O))), G.get s = .running →
    genNextL G body s = (s, .error (mkE "ValueError" "generator already executing"))) ∧
  (∀ (s : S) (body : R S O (Option (V O))), G.get s = .done → genNextL G body s = (s, .ok none)) ∧
  (∀ (s s1 : S) (body : R S O (Option (V O))) e, G.get s = .ready → body (G.set s .running) = (s1, .error e) →
    genNextL G body s = (G.set s1 .done, .error (pep479 e))) ∧
  (∀ (s s1 : S) (body : R S O (Option (V O))), G.get s = .ready → body (G.set s .running) = (s1, .ok none) →
    genNextL G body s = (G.set s1 .done, .ok none)) ∧
  (∀ (s s1 : S) (body : R S O (Option (V O))) x, G.get s = .ready → body (G.set s .running) = (s1, .ok (some x)) →
    genNextL G body s = (G.set s1 .ready, .ok (some x))) ∧
  (∀ (s s1 : S), bkValid d vf value s = (s1, .ok false) → bkGetitem d G vf value s = (s1, .ok false)) ∧
  (∀ (s s1 : S), bkValid d vf value s = (s1, .ok true) → bkGetitem d G vf value s = (G.set s1 .ready, .ok true)) ∧
  (∀ (s s1 : S), bkValid d vf value s = (s1, .ok false) → bkContains d K L it kf vf value fuel s = (s1, .ok false)) ∧
  (∀ (s s1 : S) e, bkValid d vf value s = (s1, .error e) → bkContains d K L it kf vf value fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S), bkValid d vf value s = (s1, .ok true) → bkValid d vf value s1 = (s2, .ok false) →
    bkContains d K L it kf vf value fuel s = (s2, .ok false)) ∧
  (∀ (s s1 s2 : S) e, bkValid d vf value s = (s1, .ok true) → bkValid d vf value s1 = (s2, .error e) →
    e.isA "StopIteration" → bkContains d K L it kf vf value fuel s = (s2, .ok false)) ∧
  (∀ (s s1 s2 : S) e, bkValid d vf value s = (s1, .ok true) → bkValid d vf value s1 = (s2, .error e) →
    e.isA "StopIteration" = false → bkContains d K L it kf vf value fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) e, bkValid d vf value s = (s1, .ok true) → bkValid d vf value s1 = (s2, .ok true) →
    gvStep d K L it kf vf value fuel s2 = (s3, .error e) →
    bkContains d K L it kf vf value fuel s = (s3, .error (pep479 e))) ∧
  (∀ (s s1 s2 s3 : S), bkValid d vf value s = (s1, .ok true) → bkValid d vf value s1 = (s2, .ok true) →
    gvStep d K L it kf vf value fuel s2 = (s3, .ok none) → bkContains d K L it kf vf value fuel s = (s3, .ok false)) ∧
  (∀ (s s1 s2 s3 : S) item, bkValid d vf value s = (s1, .ok true) → bkValid d vf value s1 = (s2, .ok true) →
    gvStep d K L it kf vf value fuel s2 = (s3, .ok (some item)) →
    bkContains d K L it kf vf value fuel s =
      (L.set s3 (bcSet K (bcGet K (L.get s3) value).1 value (item :: (bcGet K (L.get s3) value).2)), .ok true)) ∧
  (∀ (s : S) b, H.get s = b → b.gen = .running →
    bkIterNext d K L H it kf vf fuel s = (s, .error (mkE "ValueError" "generator already executing"))) ∧
  (∀ (s : S) b, H.get s = b → b.gen = .done → bkIterNext d K L H it kf vf fuel s = (s, .ok none)) ∧
  (∀ (s s1 : S) e, H.get s = { gen := .ready, keys := none } →
    d.iter it (H.set s { gen := .running, keys := none }) = (s1, .error e) →
    bkIterNext d K L H it kf vf fuel s = (H.set s1 { gen := .done, keys := none }, .error (pep479 e))) ∧
  (∀ (s s1 s2 : S) it2 key rest, H.get s = { gen := .ready, keys := none } →
    d.iter it (H.set s { gen := .running, keys := none }) = (s1, .ok it2) →
    bkFill d K L kf vf it2 fuel s1 = (s2, .ok ()) → L.get s2 = key :: rest →
    bkIterNext d K L H it kf vf fuel s =
      (H.set s2 { gen := .ready, keys := some { used := rest.length + 1, pos := 1, len := rest.length } },
        .ok (some key.1))) ∧
  (∀ (s : S) k, H.get s = { gen := .ready, keys := some k } → k.used ≠ (L.get s).length →
    bkIterNext d K L H it kf vf fuel s =
      (H.set s { gen := .done, keys := none },
        .error (mkE "RuntimeError" "dictionary changed size during iteration"))) ∧
  (∀ (s : S) k, H.get s = { gen := .ready, keys := some k } → k.used = (L.get s).length →
    (L.get s)[k.pos]? = none → bkIterNext d K L H it kf vf fuel s = (H.set s { gen := .done, keys := none }, .ok none)) ∧
  (∀ (s : S) k key q, H.get s = { gen := .ready, keys := some k } → k.used = (L.get s).length →
    (L.get s)[k.pos]? = some (key, q) → k.len ≠ 0 →
    bkIterNext d K L H it kf vf fuel s =
      (H.set s { gen := .ready, keys := some { k with pos := k.pos + 1, len := k.len - 1 } }, .ok (some key)))

theorem bucketRules_proven : BucketRules (S := S) (O := O) := by
  intro d K L G H it kf vf value fuel hL hG hH LH
  obtain ⟨gs, ss⟩ := hL
  obtain ⟨ggs, gss⟩ := hG
  obtain ⟨hgs, hss⟩ := hH
  refine ⟨fun s s1 iterable validator e h => by simp [bkInit, h],
    fun s s1 s2 iterable validator it0 e h h2 => by simp [bkInit, wrL, h, h2],
    fun s s1 s2 iterable validator it0 b h h2 => by simp [bkInit, wrL, h, h2],
    fun s x => by simp [bkValid],
    fun s s1 f x e h => by simp [bkValid, h],
    fun s s1 f x r h => by simp [bkValid, h],
    fun c k h => by simp [bcGet, h],
    fun c k k1 q h => by simp [bcGet, h],
    fun s y r h => ?_,
    fun s c1 h => ?_,
    fun s s1 n h => ?_,
    fun s s1 n e h he => by simp [gvPull, pyNext, catchC, h, he],
    fun s s1 s2 n item e h h2 => by simp [gvPull, pyNext, catchC, h, h2],
    fun s s1 s2 s3 n item iv e h h2 h3 => by simp [gvPull, pyNext, catchC, h, h2, h3],
    fun s s1 s2 s3 n item iv h h2 h3 => by simp [gvPull, pyNext, catchC, h, h2, h3],
    fun s s1 s2 s3 s4 n item iv h h2 h3 h4 => by simp [gvPull, pyNext, catchC, h, h2, h3, h4],
    fun s s1 s2 s3 s4 n item iv h h2 h3 h4 => by simp [gvPull, pyNext, catchC, rdL, wrL, h, h2, h3, h4],
    fun s body h => by simp [genNextL, rdL, h],
    fun s body h => by simp [genNextL, rdL, h],
    fun s s1 body e h h2 => by simp [genNextL, rdL, wrL, tryRL, h, h2],
    fun s s1 body h h2 => by simp [genNextL, rdL, wrL, tryRL, h, h2],
    fun s s1 body x h h2 => by simp [genNextL, rdL, wrL, tryRL, h, h2],
    fun s s1 h => by simp [bkGetitem, h],
    fun s s1 h => by simp [bkGetitem, wrL, h],
    fun s s1 h => by simp [bkContains, h],
    fun s s1 e h => by simp [bkContains, h],
    fun s s1 s2 h h2 => by simp [bkContains, catchC, h, h2, PE.isA, mkE0, mroOf],
    fun s s1 s2 e h h2 he => by simp [bkContains, catchC, h, h2, he],
    fun s s1 s2 e h h2 he => by simp [bkContains, catchC, h, h2, he],
    fun s s1 s2 s3 e h h2 h3 => ?_,
    fun s s1 s2 s3 h h2 h3 => by simp [bkContains, catchC, tryRL, h, h2, h3, PE.isA, mkE0, mroOf],
    fun s s1 s2 s3 item h h2 h3 => by simp [bkContains, catchC, tryRL, rdL, wrL, h, h2, h3],
    fun s b h hb => by simp [bkIterNext, rdL, h, hb],
    fun s b h hb => by simp [bkIterNext, rdL, h, hb],
    fun s s1 e h h2 => by simp [bkIterNext, rdL, wrL, tryRL, h, h2],
    fun s s1 s2 it2 key rest h h2 h3 h4 => ?_,
    fun s k h hk => ?_,
    fun s k h hk hp => ?_,
    fun s k key q h hk hp hl => ?_⟩
  · simp [gvStep, rdL, wrL, h, gs, ss]
  · simp [gvStep, rdL, wrL, h]
  · rcases h with h | ⟨e, h, he⟩
    · simp [gvPull, pyNext, catchC, h]
    · simp [gvPull, pyNext, catchC, h, he]
  · have hne : (pep479 e).isA "StopIteration" = false := by
      unfold pep479; split
      · simp [mkE, PE.isA, mroOf]
      · simp_all
    simp [bkContains, catchC, tryRL, h, h2, h3, hne]
  · simp [bkIterNext, rdL, wrL, tryRL, h, h2, h3, h4, kitNext, hss, hgs]
  · simp [bkIterNext, rdL, wrL, tryRL, h, kitNext, hk, hss, LH, pep479, PE.isA, mkE, mroOf]
  · simp [bkIterNext, rdL, wrL, tryRL, h, kitNext, hk, hp, hss, LH]
  · simp [bkIterNext, rdL, wrL, tryRL, h, kitNext, hk, hp, hl, hss, LH]

/-- `__contains__` does not consume (`:129`, `appendleft`): with the default validator and a dict
key equality reflexive on `value` (a type invariant of `==` for the key types in scope), when
`value in b` finds an item, the next run of `_get_values(value)` yields that same item first, with
no call to the source, the key function or `==`. An `append` (to the end) instead fails once the
deque already holds an item; not putting it back fails always. -/
def BucketContainsRules : Prop :=
  ∀ (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (it : V O) (kf : V O → R S O (V O))
    (value : V O) (fuel fuel' : Nat) (s s3 : S) item, L.Lawful → K value value = true →
  gvStep d K L it kf none value fuel s = (s3, .ok (some item)) →
  (bkContains d K L it kf none value fuel s).2 = .ok true ∧
  (gvStep d K L it kf none value fuel' (bkContains d K L it kf none value fuel s).1).2 = .ok (some item)

theorem find_bcSet_some (K : V O → V O → Bool) (k : V O) (l : List (V O)) :
    ∀ (c : BCache O) k1 q, c.find? (fun p => K p.1 k) = some (k1, q) →
      (bcSet K c k l).find? (fun p => K p.1 k) = some (k1, l)
  | [], _, _, h => by simp at h
  | (a, qa) :: cs, k1, q, h => by
    by_cases hk : K a k = true
    · simp [List.find?, hk] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [bcSet, List.find?, hk]
    · simp [List.find?, hk] at h
      have := find_bcSet_some K k l cs k1 q h
      simp [bcSet, List.find?, hk] at this ⊢
      exact this

theorem bcGet_set_present (K : V O → V O → Bool) (c : BCache O) (k : V O) (l : List (V O))
    (hk : K k k = true) : (bcGet K (bcSet K (bcGet K c k).1 k l) k).2 = l := by
  unfold bcGet
  cases hf : c.find? (fun p => K p.1 k) with
  | some p =>
    obtain ⟨k1, q⟩ := p
    simp [find_bcSet_some K k l c k1 q hf]
  | none =>
    have h2 : (c ++ [(k, [])]).find? (fun p => K p.1 k) = some (k, []) := by
      rw [List.find?_append, hf]; simp [hk]
    simp [find_bcSet_some K k l (c ++ [(k, [])]) k [] h2]

theorem bcGet_fst_of_cons (K : V O → V O → Bool) (c c' : BCache O) (k x : V O) (r : List (V O))
    (h : bcGet K c k = (c', x :: r)) : c' = c := by
  unfold bcGet at h; split at h <;> simp_all

theorem bucketContainsRules_proven : BucketContainsRules (S := S) (O := O) := by
  intro d K L it kf value fuel fuel' s s3 item hL hk h
  obtain ⟨gs, ss⟩ := hL
  have hc : bkContains d K L it kf none value fuel s =
      (L.set s3 (bcSet K (bcGet K (L.get s3) value).1 value (item :: (bcGet K (L.get s3) value).2)), .ok true) := by
    simp [bkContains, bkValid, catchC, tryRL, rdL, wrL, h]
  rw [hc]
  refine ⟨rfl, ?_⟩
  have hb := bcGet_set_present K (L.get s3) value (item :: (bcGet K (L.get s3) value).2) hk
  simp only [gvStep, RE.bind_apply, rdL, gs]
  generalize hg : bcGet K (bcSet K (bcGet K (L.get s3) value).1 value (item :: (bcGet K (L.get s3) value).2)) value = g at hb
  obtain ⟨g1, g2⟩ := g
  simp only at hb
  subst hb
  have hg1 := bcGet_fst_of_cons K _ _ _ _ _ hg
  subst hg1
  simp [rdL, wrL, gs, ss, hg]

/-- `Distribution._prefer_valid(dists)` (`__init__.py:489-502`) and `has_metadata`. `has_metadata
(dist)`: `dist.metadata` succeeding is `True` (1); a `MetadataNotFound` (or subclass) is `False`
(2); any other exception propagates (3). `_prefer_valid`: `iter(dists)` raising propagates (4);
else the empty cache, the generator for `True` and the one for `False` (both fresh, nothing run)
and the chain on the first, the iterator returned (5). The chain's `next()`: on the `True`
generator, an item is returned (6), its end moves to the `False` generator (7), another exception
propagates, the chain unchanged (8); on the `False` generator likewise (9-11); both consumed is the
end (12). The `True` generator is `_get_values(True)` keyed by `has_metadata` with the default
validator, so a distribution whose `metadata` raises `MetadataNotFound` is cached under `False`
and served only after every distribution with metadata (13: its key `False` is not `== True`, and
the default validator keeps it). -/
def PreferValidRules : Prop :=
  ∀ (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (G1 G2 : Lens S GenSt) (C : Lens S PvChain)
    (it : V O) (fuel : Nat), L.Lawful → G1.Lawful → G2.Lawful → C.Lawful →
  (∀ (s s1 : S) x v, d.getattr x "metadata" s = (s1, .ok v) → hasMetadata d x s = (s1, .ok (.bool true))) ∧
  (∀ (s s1 : S) x e, d.getattr x "metadata" s = (s1, .error e) → e.isA "MetadataNotFound" = true →
    hasMetadata d x s = (s1, .ok (.bool false))) ∧
  (∀ (s s1 : S) x e, d.getattr x "metadata" s = (s1, .error e) → e.isA "MetadataNotFound" = false →
    hasMetadata d x s = (s1, .error e)) ∧
  (∀ (s s1 : S) dists e, d.iter dists s = (s1, .error e) → preferValid L G1 G2 C d dists s = (s1, .error e)) ∧
  (∀ (s s1 : S) dists it0, d.iter dists s = (s1, .ok it0) →
    preferValid L G1 G2 C d dists s = (C.set (G2.set (G1.set (L.set s1 []) .ready) .ready) 0, .ok it0)) ∧
  (∀ (s s1 : S) n x, C.get s = 0 →
    pyNext (gvNext d K L G1 it (hasMetadata d) none (.bool true) fuel) s = (s1, .ok (some x)) →
    pvNext d K L G1 G2 C it fuel (n + 1) s = (s1, .ok (some x))) ∧
  (∀ (s s1 : S) n, C.get s = 0 →
    pyNext (gvNext d K L G1 it (hasMetadata d) none (.bool true) fuel) s = (s1, .ok none) →
    pvNext d K L G1 G2 C it fuel (n + 1) s = pvNext d K L G1 G2 C it fuel n (C.set s1 1)) ∧
  (∀ (s s1 : S) n e, C.get s = 0 →
    pyNext (gvNext d K L G1 it (hasMetadata d) none (.bool true) fuel) s = (s1, .error e) →
    pvNext d K L G1 G2 C it fuel (n + 1) s = (s1, .error e)) ∧
  (∀ (s s1 : S) n x, C.get s = 1 →
    pyNext (gvNext d K L G2 it (hasMetadata d) none (.bool false) fuel) s = (s1, .ok (some x)) →
    pvNext d K L G1 G2 C it fuel (n + 1) s = (s1, .ok (some x))) ∧
  (∀ (s s1 : S) n, C.get s = 1 →
    pyNext (gvNext d K L G2 it (hasMetadata d) none (.bool false) fuel) s = (s1, .ok none) →
    pvNext d K L G1 G2 C it fuel (n + 1) s = pvNext d K L G1 G2 C it fuel n (C.set s1 2)) ∧
  (∀ (s s1 : S) n e, C.get s = 1 →
    pyNext (gvNext d K L G2 it (hasMetadata d) none (.bool false) fuel) s = (s1, .error e) →
    pvNext d K L G1 G2 C it fuel (n + 1) s = (s1, .error e)) ∧
  (∀ (s : S) n, C.get s ≠ 0 → C.get s ≠ 1 → pvNext d K L G1 G2 C it fuel (n + 1) s = (s, .ok none)) ∧
  (∀ (s s1 s2 s3 : S) n item, d.next it s = (s1, .ok (some item)) →
    hasMetadata d item s1 = (s2, .ok (.bool false)) → eqTest d (.bool false) (.bool true) s2 = (s3, .ok false) →
    gvPull d K L it (hasMetadata d) none (.bool true) (n + 1) s =
      gvPull d K L it (hasMetadata d) none (.bool true) n
        (L.set s3 (bcSet K (bcGet K (L.get s3) (.bool false)).1 (.bool false)
          ((bcGet K (L.get s3) (.bool false)).2 ++ [item]))))

theorem preferValidRules_proven : PreferValidRules (S := S) (O := O) := by
  intro d K L G1 G2 C it fuel hL hG1 hG2 hC
  obtain ⟨cgs, css⟩ := hC
  refine ⟨fun s s1 x v h => by simp [hasMetadata, h],
    fun s s1 x e h he => by simp [hasMetadata, h, he],
    fun s s1 x e h he => by simp [hasMetadata, h, he],
    fun s s1 dists e h => by simp [preferValid, h],
    fun s s1 dists it0 h => by simp [preferValid, bkGetitem, bkValid, wrL, h],
    fun s s1 n x hc h => by simp [pvNext, rdL, hc, h],
    fun s s1 n hc h => by simp [pvNext, rdL, wrL, hc, h],
    fun s s1 n e hc h => by simp [pvNext, rdL, hc, h],
    fun s s1 n x hc h => by simp [pvNext, rdL, hc, h],
    fun s s1 n hc h => by simp [pvNext, rdL, wrL, hc, h],
    fun s s1 n e hc h => by simp [pvNext, rdL, hc, h],
    fun s n h0 h1 => ?_,
    fun s s1 s2 s3 n item h h2 h3 => by simp [gvPull, pyNext, catchC, rdL, wrL, bkValid, h, h2, h3]⟩
  simp only [pvNext, RE.bind_apply, rdL]
  (try split) <;> first | contradiction | rfl | simp_all

end PyLean.ImportSys.Meta
