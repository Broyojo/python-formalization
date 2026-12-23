import PyLean.UnicodeObj.ObjectInternProps
import PyLean.UnicodeObj.SrApiProps
import PyLean.UnicodeObj.RepTabProps
import PyLean.UnicodeObj.MethPad

/-!
The rest of interning in Objects/unicodeobject.c (CPython 3.15.2), on the model of
`ObjectIntern.lean` (objects by id, the per-interpreter dict and the static table as state):

* `hashtable_unicode_hash` (:253-257) and `hashtable_unicode_compare` (:259-270), the callbacks of
  `INTERNED_STRINGS`, with the lookup `_Py_hashtable_get` runs through them
  (Python/hashtable.c:139-155 and :254-263), as `intern_common` does at :14360;
* `_PyUnicode_InternedSize` (:222-227) and `_PyUnicode_InternedSize_Immortal` (:230-249), which are
  `sys.getunicodeinternedsize()` and `sys.getunicodeinternedsize(_only_immortal=True)`
  (Python/sysmodule.c:2078-2084);
* `_PyUnicode_InternInPlace` (:14477-14482), the private entry point, which despite its name calls
  `_PyUnicode_InternImmortal`;
* `_PyUnicode_FromId` (:2054-2117), the `_Py_Identifier` cache.

The static table is modelled twice: as the text-keyed `cache` of `IWorld` (what the intern theorems
use) and, for the callbacks, as the bucket array of `_Py_hashtable_t`; `HashtableLookup` shows the
lookup through the callbacks is the text-keyed one. Hashes are `Py_hash_t` values (`Int`); the
cast to `Py_uhash_t` is the bijection `% 2^64`. The hash function `hb` (`Py_HashBuffer`, keyed by
`PYTHONHASHSEED`) is any function that never answers -1.

`_PyUnicode_FromId`'s mutexes only order threads; the model is one call at a time.
`new_size * item_size` (:2097-2099) is undefined behaviour past `PY_SSIZE_T_MAX`; the model folds it
into the realloc oracle, which may refuse any size.
-/

namespace PyLean.UnicodeObj.InternMisc

open PyLean PyLean.UnicodeObj Classical

/-! ## The callbacks of `INTERNED_STRINGS` -/

/-- A `str` object for the hashtable: the record `unicode_hash` and `unicode_eq` read. -/
abbrev HObj := SubRepr.UObj

/-- `unicode_eq(str1, str2)`, Objects/stringlib/eq.h:6-22: the lengths, then `PyUnicode_KIND`
(1 for the ASCII and Latin-1 kinds), then `memcmp` of `len * kind` bytes. -/
def unicodeEq (a b : HObj) : Bool :=
  if b.units.length != a.units.length then false                       -- eq.h:9-12
  else if b.kind.width != a.kind.width then false                       -- eq.h:14-17
  else RepTab.toLE a.kind.width a.units == RepTab.toLE b.kind.width b.units  -- eq.h:19-21

/-- `hashtable_unicode_hash(key)`, :253-257: `unicode_hash`, which may store the hash in the key. -/
def hashtableUnicodeHash (hb : List Nat → Int) (o : HObj) : Int × HObj :=
  SubRepr.unicodeHash hb o

/-- `hashtable_unicode_compare(key1, key2)`, :259-270: `unicode_eq` when both are non-`NULL`,
else pointer equality. Keys are ids into `objs`. -/
def hashtableUnicodeCompare (objs : Nat → HObj) (k1 k2 : Option Nat) : Bool :=
  match k1, k2 with
  | some a, some b => unicodeEq (objs a) (objs b)                       -- :264-266
  | _, _ => k1 == k2                                                    -- :267-269

/-- `(Py_uhash_t)h`. -/
def uhash (h : Int) : Nat := (h % (2 ^ 64 : Int)).toNat

/-- An entry of `INTERNED_STRINGS`: the stored `key_hash` and the key, which is also the value
(`intern_static`, :14240). -/
abbrev HEntry := Int × Nat

/-- The walk of one chain, Python/hashtable.c:144-154. -/
def chainFind (objs : Nat → HObj) (keyHash : Int) (key : Nat) : List HEntry → Option Nat
  | [] => none                                                          -- hashtable.c:145-147
  | (h, k) :: rest =>
    if h == keyHash && hashtableUnicodeCompare objs (some key) (some k) then some k  -- :148-150
    else chainFind objs keyHash key rest                                -- :151

/-- `_Py_hashtable_get(INTERNED_STRINGS, key)`, Python/hashtable.c:254-263 with
`_Py_hashtable_get_entry_generic` (:139-155): hash the key through the callback, take the bucket
`key_hash & (nbuckets - 1)`, walk it. Also the key after `unicode_hash` cached its hash. -/
def hashtableGet (hb : List Nat → Int) (objs : Nat → HObj) (buckets : List (List HEntry))
    (key : Nat) : Option Nat × HObj :=
  let (keyHash, o') := hashtableUnicodeHash hb (objs key)              -- hashtable.c:142
  let index := uhash keyHash &&& (buckets.length - 1)                   -- hashtable.c:143
  (chainFind objs keyHash key (buckets.getD index []), o')              -- hashtable.c:144-154, :257-262

/-- `PyUnicode_KIND` is the canonical kind, as for every `str` the runtime creates. -/
def Canon (o : HObj) : Prop := o.kind.width = (canonicalKind o.units).width

/-- How the table fits together: each entry sits in the bucket of its stored hash, the stored hash
is the hash of its key's data (what `unicode_hash` gave when `intern_static` inserted it), the keys
are valid canonical strings, and no two keys have the same text. -/
structure TInv (hb : List Nat → Int) (objs : Nat → HObj) (buckets : List (List HEntry)) : Prop where
  pos : ∀ i, i < buckets.length → ∀ e ∈ buckets.getD i [], i = uhash e.1 &&& (buckets.length - 1)
  hash : ∀ i, ∀ e ∈ buckets.getD i [], e.1 = hb (RepTab.toLE (objs e.2).kind.width (objs e.2).units)
  inv : ∀ i, ∀ e ∈ buckets.getD i [], (objs e.2).Inv ∧ Canon (objs e.2)
  uniq : ∀ i j, ∀ e ∈ buckets.getD i [], ∀ f ∈ buckets.getD j [],
    (objs e.2).units = (objs f.2).units → e = f
  nonempty : 0 < buckets.length

theorem kind_pow (o : HObj) (h : o.Inv) : ∀ c ∈ o.units, c < 256 ^ o.kind.width := by
  intro c hc
  have := h c hc
  cases hk : o.kind <;> simp only [hk, Kind.maxChar, Kind.width] at this ⊢ <;> omega

theorem canon_width_eq {a b : HObj} (ca : Canon a) (cb : Canon b) (h : a.units = b.units) :
    a.kind.width = b.kind.width := by
  rw [ca, cb, h]

/-- `unicode_eq` is equality of the characters, for valid canonical strings. -/
theorem unicodeEq_iff {a b : HObj} (ia : a.Inv) (ib : b.Inv) (ca : Canon a) (cb : Canon b) :
    unicodeEq a b = true ↔ a.units = b.units := by
  unfold unicodeEq
  constructor
  · intro h
    split at h
    · simp at h
    · split at h
      · simp at h
      · next h1 h2 =>
        have hw : b.kind.width = a.kind.width := by simpa using h2
        have e : RepTab.toLE a.kind.width a.units = RepTab.toLE b.kind.width b.units := by
          simpa using h
        have w1 : 1 ≤ a.kind.width := by cases a.kind <;> simp [Kind.width]
        have := congrArg (RepTab.fromLE a.kind.width) e
        rw [RepTab.fromLE_toLE _ w1 _ (kind_pow a ia), ← hw,
          RepTab.fromLE_toLE _ (hw ▸ w1) _ (kind_pow b ib)] at this
        exact this
  · intro h
    have hw := canon_width_eq ca cb h
    rw [if_neg (by simp [h]), if_neg (by simp [hw]), h, hw]
    simp

theorem chainFind_spec (objs : Nat → HObj) (keyHash : Int) (key : Nat) :
    ∀ (l : List HEntry) (k : Nat), chainFind objs keyHash key l = some k →
      ∃ e ∈ l, e.2 = k ∧ e.1 = keyHash ∧ unicodeEq (objs key) (objs k) = true := by
  intro l
  induction l with
  | nil => intro k h; simp [chainFind] at h
  | cons e rest ih =>
    intro k h
    obtain ⟨h0, k0⟩ := e
    unfold chainFind at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq, hashtableUnicodeCompare] at hc
      exact ⟨(h0, k0), List.mem_cons_self, rfl, hc.1, hc.2⟩
    · obtain ⟨e, he, a, b, c⟩ := ih k h
      exact ⟨e, List.mem_cons_of_mem _ he, a, b, c⟩

theorem chainFind_none (objs : Nat → HObj) (keyHash : Int) (key : Nat) :
    ∀ (l : List HEntry), chainFind objs keyHash key l = none →
      ∀ e ∈ l, ¬ (e.1 = keyHash ∧ unicodeEq (objs key) (objs e.2) = true) := by
  intro l
  induction l with
  | nil => intro _ e he; simp at he
  | cons e0 rest ih =>
    intro h e he
    obtain ⟨h0, k0⟩ := e0
    unfold chainFind at h
    split at h
    · simp at h
    · next hc =>
      rcases List.mem_cons.1 he with rfl | he
      · intro ⟨a, b⟩
        apply hc
        simp only at a b
        simp [hashtableUnicodeCompare, a, b]
      · exact ih h e he

/-- The lookup `intern_common` makes in `INTERNED_STRINGS` (:14360), through the two callbacks,
for every hash function that never answers -1, every table that fits (`TInv`) and every valid
canonical key whose cached hash is -1 or its true hash: it finds the entry whose key has the same
characters as the key, if there is one, and nothing otherwise; whether the key is itself in the table
plays no part (a fresh copy of '__init__' finds the static one), and the key's hash is now cached.
Rejected: comparing pointers (`obj1 == obj2` for non-NULL keys finds nothing for a copy, and
`sys.intern(''.join(['__in', 'it__']))` returns the immortal static object on 3.15.2), a hash of the
pointer (the copy lands in another bucket), a compare that answers 1 (any entry of the bucket), a
compare that ignores the kind or the length (`unicode_eq` of 'a' and 'ab' by `memcmp` of 1 byte). -/
def HashtableLookup : Prop :=
  ∀ (hb : List Nat → Int) (objs : Nat → HObj) (buckets : List (List HEntry)) (key : Nat),
    (∀ b, hb b ≠ -1) → TInv hb objs buckets → (objs key).Inv → Canon (objs key) →
    SubRepr.HashInv hb (objs key) →
    (∀ k, (hashtableGet hb objs buckets key).1 = some k ↔
      ∃ i, ∃ e ∈ buckets.getD i [], e.2 = k ∧ (objs k).units = (objs key).units) ∧
    (hashtableGet hb objs buckets key).2.hash =
      hb (RepTab.toLE (objs key).kind.width (objs key).units)

theorem getD_mem_lt {α : Type} {l : List (List α)} {i : Nat} {e : α} (h : e ∈ l.getD i []) :
    i < l.length := by
  rcases Nat.lt_or_ge i l.length with h' | h'
  · exact h'
  · have e : l[i]? = none := List.getElem?_eq_none h'
    simp [List.getD_eq_getElem?_getD, e] at h

theorem hashtableLookup_proven : HashtableLookup := by
  intro hb objs buckets key hne T ik ck hk
  have hx := (SubRepr.hashExact_proven hb hne (objs key) ik hk).1
  unfold hashtableGet hashtableUnicodeHash
  rw [hx]
  simp only
  refine ⟨fun k => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨e, he, a, _, c⟩ := chainFind_spec objs _ key _ k h
    have hi := T.inv _ e he
    rw [a] at hi
    refine ⟨_, e, he, a, ?_⟩
    exact ((unicodeEq_iff ik hi.1 ck hi.2).1 c).symm
  · obtain ⟨i, e, he, a, b⟩ := h
    have hi := T.inv i e he
    rw [a] at hi
    have hw : (objs k).kind.width = (objs key).kind.width := canon_width_eq hi.2 ck b
    have eh : e.1 = hb (RepTab.toLE (objs key).kind.width (objs key).units) := by
      rw [T.hash i e he, a, hw, b]
    have ilt := getD_mem_lt he
    have pi := T.pos i ilt e he
    rw [eh] at pi
    rw [← pi]
    cases hc : chainFind objs (hb (RepTab.toLE (objs key).kind.width (objs key).units)) key
        (buckets.getD i []) with
    | none =>
      exact absurd ⟨eh, by rw [a]; exact (unicodeEq_iff ik hi.1 ck hi.2).2 b.symm⟩
        (chainFind_none objs _ key _ hc e he)
    | some k' =>
      obtain ⟨f, hf, a', b', c'⟩ := chainFind_spec objs _ key _ k' hc
      have hfi := T.inv i f hf
      rw [a'] at hfi
      have u' := (unicodeEq_iff ik hfi.1 ck hfi.2).1 c'
      have := T.uniq i i e he f hf (by rw [a, a', b, ← u'])
      rw [← a', ← this, a]
  · first | trivial | rfl

/-! ## `_PyUnicode_InternedSize` and `_PyUnicode_InternedSize_Immortal` -/

/-- `keys` is the dict's keys, each once, in insertion order. -/
def DictDom (W : IWorld) (keys : List Str) : Prop :=
  keys.Nodup ∧ ∀ t, (W.dict t).isSome = true ↔ t ∈ keys

/-- `_PyUnicode_InternedSize()`, :222-227: `_Py_hashtable_len(INTERNED_STRINGS)` (`nstatic`) plus
`PyDict_GET_SIZE` of the dict, its number of keys. -/
def internedSize (nstatic : Nat) (keys : List Str) : Nat := nstatic + keys.length

/-- Whether the key `k` of the dict is `SSTATE_INTERNED_IMMORTAL` (the key object is the value). -/
def keyImmortal (W : IWorld) (k : Str) : Bool :=
  match W.dict k with
  | some i => (W.objs i).state == .immortal
  | none => false

/-- The `PyDict_Next` loop, :242-247. -/
def immortalLoop (W : IWorld) : List Str → Nat → Nat
  | [], count => count
  | k :: ks, count => immortalLoop W ks (if keyImmortal W k then count + 1 else count)  -- :244-246

/-- `_PyUnicode_InternedSize_Immortal()`, :230-249. -/
def internedSizeImmortal (nstatic : Nat) (W : IWorld) (keys : List Str) : Nat :=
  nstatic + immortalLoop W keys 0                                       -- :248

theorem immortalLoop_eq (W : IWorld) : ∀ (keys : List Str) (c : Nat),
    immortalLoop W keys c = c + (keys.filter (keyImmortal W)).length := by
  intro keys
  induction keys with
  | nil => intro c; simp [immortalLoop]
  | cons k ks ih =>
    intro c
    simp only [immortalLoop, ih, List.filter_cons]
    split <;> simp <;> omega

/-- Interning that adds a new key: an exact `str` not interned, not a one-character Latin-1 string,
not in the static table, its text not in the dict. -/
def AddsKey (W : IWorld) (s : ObjId) : Prop :=
  (W.objs s).isStr = true ∧ (W.objs s).exact = true ∧ (W.objs s).state = .none ∧
  latin1Of (W.objs s).text = none ∧ W.cache (W.objs s).text = none ∧ W.dict (W.objs s).text = none

/-- Interning that turns a mortal key immortal: the call asks for immortality (or the object is
already immortal) and the dict entry of its text is mortal, reached from the object itself or from
another object of the same text. -/
def Promotes (W : IWorld) (s : ObjId) (imm : Bool) : Prop :=
  (W.objs s).isStr = true ∧ (W.objs s).exact = true ∧
  (((W.objs s).state = .mortal ∧ imm = true) ∨
   ((W.objs s).state = .none ∧ latin1Of (W.objs s).text = none ∧ W.cache (W.objs s).text = none ∧
    (imm = true ∨ (W.objs s).immortal = true) ∧
    ((W.dict (W.objs s).text = none) ∨
     ∃ t, W.dict (W.objs s).text = some t ∧ (W.objs t).state = .mortal)))

/-- `sys.getunicodeinternedsize()` and `sys.getunicodeinternedsize(_only_immortal=True)` around
one interning call (`intern_common`, so `sys.intern`, `PyUnicode_InternInPlace`,
`PyUnicode_InternImmortal`), for every world that fits and every object: the dict's keys afterwards
are the keys before, plus the text at the end when the call adds a key; the total grows by one
exactly then, and the immortal count grows by one exactly when the call makes a key immortal (a new
key interned immortal, or a mortal key promoted), else both stay. Also, for every world, the total
is exactly the static strings (`nstatic`, `_Py_hashtable_len(INTERNED_STRINGS)`, :226) plus the
number of keys of the dict (`PyDict_GET_SIZE`, the length of a duplicate-free list of exactly its
keys), the immortal count is the static strings plus the immortal keys, so the total exceeds it by
exactly the number of mortal keys. Rejected: a total of `2 * nstatic + keys`, of
`nstatic + keys + 1` or of the keys alone (each fails the first conjunct at `nstatic = 1` and an
empty dict), counting every key as immortal (a `sys.intern` of a new string raises both counts on such a
function; on 3.15.2 only the total), counting the immortal keys with a stored counter that
`PyUnicode_InternImmortal`'s promotion does not update, leaving out the static table (the
difference between the counts is then not the number of mortal keys), counting a promotion as a new
key. -/
def InternedSizeSpec : Prop :=
  ∀ (W : IWorld) (keys : List Str) (nstatic : Nat) (s : ObjId) (imm : Bool),
    WOK W → DictDom W keys → s < W.next →
    (internedSize nstatic keys = nstatic + keys.length ∧
      internedSizeImmortal nstatic W keys =
        nstatic + (keys.filter (keyImmortal W)).length ∧
      internedSize nstatic keys =
        internedSizeImmortal nstatic W keys + (keys.filter (fun k => !keyImmortal W k)).length ∧
      internedSizeImmortal nstatic W keys ≤ internedSize nstatic keys) ∧
    let V := (internCommon W s imm).1
    let keys' := if AddsKey W s then keys ++ [(W.objs s).text] else keys
    DictDom V keys' ∧
    internedSize nstatic keys' = internedSize nstatic keys + (if AddsKey W s then 1 else 0) ∧
    internedSizeImmortal nstatic V keys' =
      internedSizeImmortal nstatic W keys + (if Promotes W s imm then 1 else 0)

/-- The filter count changes only at one key. -/
theorem count_change (keys : List Str) (P Q : Str → Bool) (t : Str) (hn : keys.Nodup)
    (ho : ∀ k ∈ keys, k ≠ t → Q k = P k) :
    (keys.filter Q).length + (if t ∈ keys ∧ P t = true then 1 else 0) =
      (keys.filter P).length + (if t ∈ keys ∧ Q t = true then 1 else 0) := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    have hn' := (List.nodup_cons.1 hn)
    have ih' := ih hn'.2 (fun x hx hxt => ho x (List.mem_cons_of_mem _ hx) hxt)
    by_cases hk : k = t
    · subst hk
      have hnot : k ∉ ks := hn'.1
      have e1 : ks.filter Q = ks.filter P := List.filter_congr (fun x hx => ho x
        (List.mem_cons_of_mem _ hx) (fun e => hnot (e ▸ hx)))
      simp only [List.filter_cons, List.mem_cons, true_or, true_and, e1]
      cases P k <;> cases Q k <;> simp <;> omega
    · have e2 : Q k = P k := ho k List.mem_cons_self hk
      simp only [List.filter_cons, List.mem_cons, e2]
      have : (t = k ∨ t ∈ ks) ↔ t ∈ ks := ⟨fun h => h.resolve_left (fun e => hk e.symm), Or.inr⟩
      simp only [this]
      cases P k <;> simp <;> omega

theorem dict_id_text {W : IWorld} (h : WOK W) {k : Str} {i : ObjId} (hd : W.dict k = some i) :
    (W.objs i).text = k := (h.d1 k i hd).1

/-- A world whose dict and objects agree with `W` except at one key and one object. -/
theorem keyImm_same {W V : IWorld} (h : WOK W) {t : Str} {x : ObjId}
    (hdict : ∀ k, k ≠ t → V.dict k = W.dict k) (hobj : ∀ i, i ≠ x → V.objs i = W.objs i)
    (hx : ∀ k, W.dict k = some x → k = t) :
    ∀ k, k ≠ t → keyImmortal V k = keyImmortal W k := by
  intro k hk
  unfold keyImmortal
  rw [hdict k hk]
  cases e : W.dict k with
  | none => rfl
  | some i =>
    have : i ≠ x := fun ex => hk (hx k (ex ▸ e))
    simp only [hobj i this]

theorem count_eq_of (keys : List Str) (P Q : Str → Bool) (t : Str) (hn : keys.Nodup) (ht : t ∈ keys)
    (ho : ∀ k ∈ keys, k ≠ t → Q k = P k) :
    (keys.filter Q).length + (if P t = true then 1 else 0) =
      (keys.filter P).length + (if Q t = true then 1 else 0) := by
  have := count_change keys P Q t hn ho
  simpa [ht] using this

theorem length_split (p : Str → Bool) : ∀ l : List Str,
    l.length = (l.filter p).length + (l.filter (fun k => !p k)).length
  | [] => rfl
  | k :: ks => by
    have := length_split p ks
    cases h : p k <;> simp [List.filter_cons, h] <;> omega

theorem internedSizeSpec_proven : InternedSizeSpec := by
  intro W keys nstatic s imm h hd hlt
  refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
  · unfold internedSizeImmortal
    rw [immortalLoop_eq]
    simp
  · unfold internedSizeImmortal internedSize
    rw [immortalLoop_eq, length_split (keyImmortal W) keys]
    omega
  · unfold internedSizeImmortal internedSize
    rw [immortalLoop_eq]
    have := List.length_filter_le (keyImmortal W) keys
    omega
  simp only
  -- The cases where nothing changes.
  have nochange : internCommon W s imm = (W, s) → ¬ AddsKey W s → ¬ Promotes W s imm →
      DictDom (internCommon W s imm).1 (if AddsKey W s then keys ++ [(W.objs s).text] else keys) ∧
      internedSize nstatic (if AddsKey W s then keys ++ [(W.objs s).text] else keys) =
        internedSize nstatic keys + (if AddsKey W s then 1 else 0) ∧
      internedSizeImmortal nstatic (internCommon W s imm).1
          (if AddsKey W s then keys ++ [(W.objs s).text] else keys) =
        internedSizeImmortal nstatic W keys + (if Promotes W s imm then 1 else 0) := by
    intro e na np
    rw [e]
    simp [na, np, hd]
  unfold internedSizeImmortal internedSize
  rw [immortalLoop_eq, immortalLoop_eq]
  by_cases hk : (W.objs s).isStr = false ∨ (W.objs s).exact = false
  · have na : ¬ AddsKey W s := fun a => by rcases hk with e | e <;> simp [AddsKey, e] at a
    have np : ¬ Promotes W s imm := fun a => by rcases hk with e | e <;> simp [Promotes, e] at a
    have := nochange (intern_skip hk) na np
    unfold internedSizeImmortal internedSize at this
    rw [immortalLoop_eq, immortalLoop_eq] at this
    exact this
  have hs : (W.objs s).isStr = true := by
    cases e : (W.objs s).isStr with
    | true => rfl
    | false => exact absurd (.inl e) hk
  have he : (W.objs s).exact = true := by
    cases e : (W.objs s).exact with
    | true => rfl
    | false => exact absurd (.inr e) hk
  cases hst : (W.objs s).state with
  | static =>
    have := nochange (intern_done hs he (.inl hst)) (by simp [AddsKey, hst]) (by simp [Promotes, hst])
    unfold internedSizeImmortal internedSize at this
    rw [immortalLoop_eq, immortalLoop_eq] at this
    exact this
  | immortal =>
    have := nochange (intern_done hs he (.inr hst)) (by simp [AddsKey, hst]) (by simp [Promotes, hst])
    unfold internedSizeImmortal internedSize at this
    rw [immortalLoop_eq, immortalLoop_eq] at this
    exact this
  | mortal =>
    have na : ¬ AddsKey W s := by simp [AddsKey, hst]
    rw [intern_mortal hs he hst]
    simp only [na, if_false]
    cases imm with
    | false =>
      have np : ¬ Promotes W s false := by simp [Promotes, hst]
      simp [np, hd]
    | true =>
      have pr : Promotes W s true := ⟨hs, he, .inl ⟨hst, rfl⟩⟩
      simp only [pr, if_true, if_true]
      have hds := h.d2 s (.inl hst)
      have ht : (W.objs s).text ∈ keys := (hd.2 _).1 (by rw [hds]; rfl)
      refine ⟨hd, by omega, ?_⟩
      have := count_eq_of keys (keyImmortal W) (keyImmortal (immortalizeInterned W s))
        (W.objs s).text hd.1 ht (fun k _ hk => keyImm_same (V := immortalizeInterned W s) h (fun _ _ => rfl)
          (fun i hi => by rw [immortalize_objs, if_neg hi])
          (fun k hk' => by rw [← dict_id_text h hk']) k hk)
      have p1 : keyImmortal W (W.objs s).text = false := by simp [keyImmortal, hds, hst]
      have p2 : keyImmortal (immortalizeInterned W s) (W.objs s).text = true := by
        simp [keyImmortal, immortalizeInterned, IWorld.setObj, hds]
      rw [p1, p2] at this
      simp at this
      omega
  | none =>
    rw [intern_none hs he hst]
    cases hl : latin1Of (W.objs s).text with
    | some c =>
      have na : ¬ AddsKey W s := by simp [AddsKey, hl]
      have np : ¬ Promotes W s imm := by simp [Promotes, hst, hl]
      simp [na, np, hd]
    | none =>
      simp only [hl]
      cases hc : W.cache (W.objs s).text with
      | some r =>
        have na : ¬ AddsKey W s := by simp [AddsKey, hc]
        have np : ¬ Promotes W s imm := by simp [Promotes, hst, hc]
        simp [na, np, hd]
      | none =>
        simp only [hc]
        cases hdt : W.dict (W.objs s).text with
        | some t =>
          have na : ¬ AddsKey W s := by simp [AddsKey, hdt]
          simp only [na, if_false]
          have ht : (W.objs s).text ∈ keys := (hd.2 _).1 (by rw [hdt]; rfl)
          have tt := dict_id_text h hdt
          have tst := (h.d1 _ t hdt).2.2.2
          by_cases cond : ((imm || (W.objs s).immortal) && ((W.objs t).state == .mortal)) = true
          · have pr : Promotes W s imm := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at cond
              exact ⟨hs, he, .inr ⟨hst, hl, hc, cond.1, .inr ⟨t, hdt, cond.2⟩⟩⟩
            simp only [cond, if_true, pr]
            refine ⟨hd, by omega, ?_⟩
            have := count_eq_of keys (keyImmortal W) (keyImmortal (immortalizeInterned W t))
              (W.objs s).text hd.1 ht (fun k _ hk => keyImm_same (V := immortalizeInterned W t) h (fun _ _ => rfl)
                (fun i hi => by rw [immortalize_objs, if_neg hi])
                (fun k hk' => by rw [← dict_id_text h hk', tt]) k hk)
            have cm : (W.objs t).state = .mortal := by
              simp only [Bool.and_eq_true, beq_iff_eq] at cond
              exact cond.2
            have p1 : keyImmortal W (W.objs s).text = false := by simp [keyImmortal, hdt, cm]
            have p2 : keyImmortal (immortalizeInterned W t) (W.objs s).text = true := by
              simp [keyImmortal, immortalizeInterned, IWorld.setObj, hdt]
            rw [p1, p2] at this
            simp at this
            omega
          · have np : ¬ Promotes W s imm := by
              intro ⟨_, _, p⟩
              rcases p with ⟨e, _⟩ | ⟨_, _, _, hi, hdd⟩
              · rw [hst] at e; cases e
              · rcases hdd with e | ⟨t', e1, e2⟩
                · rw [hdt] at e; cases e
                · rw [hdt] at e1
                  cases e1
                  apply cond
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
                  exact ⟨hi, e2⟩
            simp only [cond, Bool.false_eq_true, if_false, np]
            simp [hd]
        | none =>
          have na : AddsKey W s := ⟨hs, he, hst, hl, hc, hdt⟩
          simp only [na, if_true]
          have hnot : (W.objs s).text ∉ keys := fun hm => by
            have := (hd.2 _).2 hm
            rw [hdt] at this
            cases this
          generalize himm : (imm || (W.objs s).immortal) = imm' at *
          have hpr : Promotes W s imm ↔ imm' = true := by
            constructor
            · intro ⟨_, _, p⟩
              rcases p with ⟨e, _⟩ | ⟨_, _, _, hi, _⟩
              · rw [hst] at e; cases e
              · rw [← himm]; simpa using hi
            · intro hi
              refine ⟨hs, he, .inr ⟨hst, hl, hc, ?_, .inl hdt⟩⟩
              rw [← himm] at hi
              simpa using hi
          -- the new world
          generalize hW1 : ({ W with dict := fun k => if k = (W.objs s).text then some s else W.dict k } :
            IWorld) = W1
          generalize hW2 : W1.setObj s { W.objs s with state := .mortal } = W2
          have d2 : ∀ k, W2.dict k = if k = (W.objs s).text then some s else W.dict k := by
            intro k; rw [← hW2, ← hW1]; rfl
          have o2 : ∀ i, i ≠ s → W2.objs i = W.objs i := by
            intro i hi; rw [← hW2, ← hW1]; simp [IWorld.setObj, hi]
          have o2s : W2.objs s = { W.objs s with state := .mortal } := by
            rw [← hW2]; simp [IWorld.setObj]
          have sfree : ∀ k, W.dict k = some s → False := by
            intro k e
            have := (h.d1 k s e).2.2.2
            rw [hst] at this
            rcases this with e | e <;> cases e
          generalize hV : (if imm' = true then immortalizeInterned W2 s else W2) = V
          have dV : ∀ k, V.dict k = if k = (W.objs s).text then some s else W.dict k := by
            intro k; rw [← hV]; split <;> simp [immortalizeInterned, IWorld.setObj, d2]
          have oV : ∀ i, i ≠ s → V.objs i = W.objs i := by
            intro i hi; rw [← hV]; split
            · rw [immortalize_objs, if_neg hi, o2 i hi]
            · exact o2 i hi
          have oVs : (V.objs s).state = if imm' = true then .immortal else .mortal := by
            rw [← hV]; split
            · simp [immortalize_objs]
            · next hn => simp [o2s, hn]
          refine ⟨⟨?_, ?_⟩, by simp; omega, ?_⟩
          · exact List.nodup_append.2 ⟨hd.1, by simp, by
              intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hnot ha⟩
          · intro k
            rw [dV]
            by_cases e : k = (W.objs s).text
            · simp [e]
            · simp only [e, if_false, List.mem_append, List.mem_singleton, or_false]
              exact hd.2 k
          · have same : ∀ k ∈ keys, keyImmortal V k = keyImmortal W k := by
              intro k hk
              apply keyImm_same h (fun k hk => by rw [dV, if_neg hk]) oV
                (fun k e => absurd e (fun e' => sfree k e'))
              intro e; subst e; exact hnot hk
            rw [List.filter_append, List.length_append, List.filter_congr same]
            have pt : keyImmortal V (W.objs s).text = imm' := by
              simp only [keyImmortal, dV, if_true, oVs]
              cases imm' <;> rfl
            simp only [List.filter_cons, List.filter_nil, pt]
            rw [hpr.trans (by rfl : imm' = true ↔ imm' = true)]
            cases imm' <;> simp <;> omega

/-! ## `_PyUnicode_InternInPlace` -/

/-- `_PyUnicode_InternInPlace(interp, p)`, :14477-14482: it calls `_PyUnicode_InternImmortal`. -/
def internInPlacePriv (W : IWorld) (s : ObjId) : IWorld × ObjId :=
  internImmortal W s                                                    -- :14480

/-- `_PyUnicode_InternInPlace`, for every world that fits and every object: the result is the
canonical interned object of the text (the one `sys.intern` of any equal exact `str` returns) and
it is immortal or static, never mortal; a new string is interned immortal in place, where the public
`PyUnicode_InternInPlace` interns it mortal; a mortal dict entry of the same text is promoted; a
subclass instance or a non-`str` is left alone. Rejected: the mortal intern the name suggests
(`sys._is_immortal` of the result is True on 3.15.2 through ctypes), the identity function (the
object is not interned), always the argument (an equal string interned earlier is returned). -/
def InternInPlacePrivSpec : Prop :=
  (∀ (W : IWorld) (s : ObjId), WOK W → s < W.next →
    (((W.objs s).isStr = false ∨ (W.objs s).exact = false) → internInPlacePriv W s = (W, s)) ∧
    ((W.objs s).isStr = true → (W.objs s).exact = true →
      WOK (internInPlacePriv W s).1 ∧
      canonOf (internInPlacePriv W s).1 (W.objs s).text = some (internInPlacePriv W s).2 ∧
      ((internInPlacePriv W s).1.objs (internInPlacePriv W s).2).text = (W.objs s).text ∧
      (((internInPlacePriv W s).1.objs (internInPlacePriv W s).2).state = .immortal ∨
        ((internInPlacePriv W s).1.objs (internInPlacePriv W s).2).state = .static))) ∧
  (∀ (W : IWorld) (s i : ObjId), WOK W → s < W.next → (W.objs s).isStr = true →
    (W.objs s).exact = true → (W.objs s).state = .none → (W.objs s).immortal = false →
    latin1Of (W.objs s).text = none → W.cache (W.objs s).text = none →
    (W.dict (W.objs s).text = none →
      (internInPlacePriv W s).2 = s ∧ ((internInPlacePriv W s).1.objs s).state = .immortal ∧
      ((internMortal W s).1.objs s).state = .mortal) ∧
    (W.dict (W.objs s).text = some i → (W.objs i).state = .mortal →
      (internInPlacePriv W s).2 = i ∧ ((internInPlacePriv W s).1.objs i).state = .immortal))

theorem internInPlacePrivSpec_proven : InternInPlacePrivSpec := by
  refine ⟨fun W s h hlt => ⟨fun hk => intern_skip hk, fun hs he => ?_⟩, ?_⟩
  · have o := intern_out h true hlt hs he
    refine ⟨o.ok, o.canon, o.text, ?_⟩
    have a := o.interned
    have b := o.strong rfl
    show (((internCommon W s true).1.objs (internCommon W s true).2).state = .immortal ∨
      ((internCommon W s true).1.objs (internCommon W s true).2).state = .static)
    cases e : ((internCommon W s true).1.objs (internCommon W s true).2).state with
    | none => exact absurd e a
    | mortal => exact absurd e b
    | immortal => exact .inl rfl
    | static => exact .inr rfl
  · intro W s i h hlt hs he hn hi hl hc
    have m := internMortality_proven W s i h hlt hs he hn hi hl hc
    exact ⟨fun hd => ⟨(m.1 hd).2.2.2.1, (m.1 hd).2.2.2.2.1, (m.1 hd).2.1⟩,
      fun hd hm => ⟨(m.2 hd hm).2.2.1, (m.2 hd hm).2.2.2.1⟩⟩

/-! ## `_PyUnicode_FromId` -/

/-- The identifier tables: `rt_ids->next_index` (runtime-wide), and this interpreter's
`ids->size` and `ids->array` (`none` is `NULL`; slots at `size` and above do not exist). -/
structure IdTable where
  next : Nat
  size : Nat
  arr : Nat → Option ObjId

/-- A `_Py_Identifier`: the bytes of `string` before its NUL, and `index` (-1 until assigned). -/
structure PyIdent where
  string : Bytes
  index : Int
  deriving Repr, DecidableEq

/-- `ids->array[index]` when `index < ids->size`, :2080-2081. -/
def slotOf (T : IdTable) (i : Nat) : Option ObjId := if i < T.size then T.arr i else none

/-- :2061-2076: a negative index takes `next_index`, which is incremented (the second load under
the runtime mutex sees the same value with one thread). -/
def assignIndex (T : IdTable) (id : PyIdent) : IdTable × PyIdent × Nat :=
  if id.index < 0 then                                                  -- :2062, :2068
    ({ T with next := T.next + 1 }, { id with index := T.next }, T.next)  -- :2071-2073
  else (T, id, id.index.toNat)

/-- :2095-2111: grow the array when `index >= ids->size` (to `max(index * 2, 16)` slots, the new
ones zeroed, `PyMem_Realloc` as `reallocOk`), then store. `none` is the realloc failure. -/
def storeId (T : IdTable) (index : Nat) (obj : ObjId) (reallocOk : Bool) : Option IdTable :=
  if index ≥ T.size then                                                -- :2095
    if !reallocOk then none                                             -- :2100-2104
    else
      let newSize := max (index * 2) 16                                 -- :2097
      some { T with size := newSize,                                    -- :2105-2107
                    arr := fun j => if j = index then some obj          -- :2111
                      else if j < T.size then T.arr j else none }
  else some { T with arr := fun j => if j = index then some obj else T.arr j }  -- :2111

/-- `_PyUnicode_FromId(id)`, :2054-2117: the world, the tables and the identifier afterwards, and
the result (a borrowed reference) or the exception. -/
def fromId (W : IWorld) (T : IdTable) (id : PyIdent) (reallocOk : Bool) :
    IWorld × IdTable × PyIdent × Py ObjId :=
  let (T1, id1, index) := assignIndex T id                              -- :2061-2076
  match slotOf T1 index with                                            -- :2079-2086
  | some obj => (W, T1, id1, .ok obj)
  | none =>
    match utf8Decode id.string .strict with                             -- :2088-2089
    | .error e => (W, T1, id1, .error e)                                -- :2090-2092
    | .ok text =>
      let (W2, s) := newStr W text
      let (W3, obj) := internImmortal W2 s                              -- :2093
      match storeId T1 index obj reallocOk with
      | none => (W3, T1, id1, .error memoryError)                       -- :2100-2104
      | some T2 => (W3, T2, id1, .ok obj)                               -- :2111-2116

/-- `_PyUnicode_FromId(id)`, for every world that fits, every table, every identifier (fresh or
not, any bytes) and both outcomes of `PyMem_Realloc`: a fresh identifier (index -1) takes
`next_index`, which grows by one, and an assigned one keeps its index; a filled slot is returned
with nothing else changed; otherwise invalid UTF-8 raises what the strict decoder raises (the index
stays assigned, no object is made), and valid UTF-8 interns the text immortal: the result is the
canonical object of the text (what `sys.intern` of any equal exact `str` returns afterwards, so two
identifiers with equal strings give the same object), immortal or static, stored in the slot, and a
second call with the same identifier returns it with nothing changed; if the array cannot grow the
call raises `MemoryError` but the text stays interned. Rejected: no interning (two identifiers
'abc' give two objects), mortal interning, no cache (the second call allocates a new object), a new
index on every call, the decode error raised before the index is assigned, the object returned when
the realloc fails. -/
def FromIdSpec : Prop :=
  ∀ (W : IWorld) (T : IdTable) (id : PyIdent) (reallocOk : Bool), WOK W →
    let (W', T', id', r) := fromId W T id reallocOk
    (id.index < 0 → id'.index = T.next ∧ T'.next = T.next + 1) ∧
    (0 ≤ id.index → id' = id ∧ T'.next = T.next) ∧
    (∀ o, slotOf T id'.index.toNat = some o → W' = W ∧ T' = (assignIndex T id).1 ∧ r = .ok o) ∧
    (slotOf T id'.index.toNat = none →
      match utf8Decode id.string .strict with
      | .error e => W' = W ∧ r = .error e
      | .ok t => WOK W' ∧ ∃ o, canonOf W' t = some o ∧ (W'.objs o).text = t ∧
          ((W'.objs o).state = .immortal ∨ (W'.objs o).state = .static) ∧
          ((r = .ok o ∧ slotOf T' id'.index.toNat = some o ∧
              ∀ ok2, fromId W' T' id' ok2 = (W', T', id', .ok o)) ∨
           (r = .error memoryError ∧ reallocOk = false ∧ T' = (assignIndex T id).1)))

theorem assign_facts (T : IdTable) (id : PyIdent) :
    (assignIndex T id).1.size = T.size ∧ (assignIndex T id).1.arr = T.arr ∧
    (assignIndex T id).2.1.index.toNat = (assignIndex T id).2.2 ∧
    0 ≤ (assignIndex T id).2.1.index ∧
    (id.index < 0 → (assignIndex T id).2.1.index = T.next ∧ (assignIndex T id).1.next = T.next + 1) ∧
    (0 ≤ id.index → (assignIndex T id).2.1 = id ∧ (assignIndex T id).1.next = T.next) := by
  unfold assignIndex
  by_cases hi : id.index < 0
  · simp only [hi, if_true]
    refine ⟨trivial, trivial, by simp, by simp, fun _ => ⟨trivial, trivial⟩, fun h => absurd h (by omega)⟩
  · simp only [hi, if_false]
    refine ⟨trivial, trivial, trivial, by omega, fun h => h.elim, fun _ => ⟨trivial, trivial⟩⟩

theorem store_some {T : IdTable} {i o : Nat} {ok : Bool} {T2 : IdTable}
    (h : storeId T i o ok = some T2) : slotOf T2 i = some o ∧ T2.next = T.next := by
  unfold storeId at h
  split at h
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨?_, rfl⟩
      unfold slotOf
      have : i < max (i * 2) 16 := by omega
      simp [this]
  · next hlt =>
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨?_, rfl⟩
    unfold slotOf
    simp only [if_pos (by omega : i < T.size)]
    simp

theorem store_none {T : IdTable} {i o : Nat} {ok : Bool} (h : storeId T i o ok = none) :
    ok = false := by
  unfold storeId at h
  split at h
  · split at h
    · next hn => simpa using hn
    · cases h
  · cases h

theorem slot_assign (T : IdTable) (id : PyIdent) (i : Nat) :
    slotOf (assignIndex T id).1 i = slotOf T i := by
  have f := assign_facts T id
  unfold slotOf
  rw [f.1, f.2.1]

theorem fromIdSpec_proven : FromIdSpec := by
  intro W T id ok h
  have f := assign_facts T id
  have sa := slot_assign T id
  unfold fromId
  generalize ha : assignIndex T id = A at f sa
  obtain ⟨T1, id1, i⟩ := A
  simp only at f sa ⊢
  obtain ⟨fs, fa, fi, fnn, ffresh, fold⟩ := f
  cases hsl : slotOf T1 i with
  | some o =>
    simp only
    rw [fi]
    have hs : slotOf T i = some o := by rw [← sa]; exact hsl
    refine ⟨ffresh, fold, fun o' ho => ?_, fun hn => ?_⟩
    · rw [hs] at ho
      cases ho
      refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl
    · rw [hs] at hn; cases hn
  | none =>
    have hs : slotOf T i = none := by rw [← sa]; exact hsl
    cases hd : utf8Decode id.string .strict with
    | error e =>
      simp only
      rw [fi]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hn; simpa using ffresh hn
      · intro hn; simpa using fold hn
      · intro o' ho; rw [hs] at ho; cases ho
      · intro _; simp
    | ok t =>
      simp only
      have n1 := newStr_out h t
      generalize newStr W t = q at n1 ⊢
      obtain ⟨W2, s⟩ := q
      have o := intern_out n1.ok true n1.lt n1.str n1.exact
      have hi : internImmortal W2 s = internCommon W2 s true := rfl
      rw [hi]
      generalize internCommon W2 s true = q at o
      obtain ⟨W3, ob⟩ := q
      simp only at n1 o
      have st : (W3.objs ob).state = .immortal ∨ (W3.objs ob).state = .static := by
        cases e : (W3.objs ob).state with
        | none => exact absurd e o.interned
        | mortal => exact absurd e (o.strong rfl)
        | immortal => exact .inl rfl
        | static => exact .inr rfl
      have cn : canonOf W3 t = some ob := by rw [← n1.text]; exact o.canon
      have tx : (W3.objs ob).text = t := o.text.trans n1.text
      cases hst : storeId T1 i ob ok with
      | none =>
        simp only
        rw [fi]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hn; simpa using ffresh hn
        · intro hn; simpa using fold hn
        · intro o' ho; rw [hs] at ho; cases ho
        · intro _
          exact ⟨o.ok, ob, cn, tx, st, .inr ⟨by first | trivial | rfl,
            by first | trivial | exact store_none hst, by first | trivial | rw [ha]⟩⟩
      | some T2 =>
        have s2 := store_some hst
        simp only
        rw [fi]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hn; exact ⟨(ffresh hn).1, s2.2.trans (ffresh hn).2⟩
        · intro hn; exact ⟨(fold hn).1, s2.2.trans (fold hn).2⟩
        · intro o' ho; rw [hs] at ho; cases ho
        intro _
        refine ⟨o.ok, ob, cn, tx, st, .inl ⟨rfl, s2.1, fun ok2 => ?_⟩⟩
        have hb' : assignIndex T2 id1 = (T2, id1, i) := by
          unfold assignIndex
          rw [if_neg (by omega)]
          rw [fi]
        rw [hb']
        simp only [s2.1]

end PyLean.UnicodeObj.InternMisc
