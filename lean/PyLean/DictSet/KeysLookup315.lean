import PyLean.DictSet.Split

/-!
Looking up an exact `str` in a keys object, and the keys versions the specializer caches (CPython
3.15.2, `Objects/dictobject.c`, GIL build): `unicodekeys_lookup_unicode` (:1175-1179),
`check_keys_unicode` (:1215-1219), `hash_unicode_key` (:1221-1231), `unicodekeys_lookup_split`
(:1239-1260), `_PyDictKeys_StringLookup` (:1268-1276), `_PyDictKeys_StringLookupAndVersion`
(:1278-1291), `_PyDictKeys_StringLookupSplit` (:1296-1310), `get_next_dict_keys_version`
(:8102-8122), `_PyDictKeys_GetVersionForCurrentState` (:8126-8137),
`_PyDict_GetKeysVersionForCurrentState` (:8139-8148) and `_PyDict_ClearKeysVersionLockHeld`
(:5106-5113).

These are what `Python/specialize.c` and the `LOAD_ATTR`/`STORE_ATTR` instructions use to find an
attribute's index in shared or unicode keys without running Python code, and to tag a keys object
with a version the specialized instruction later compares. The interpreter's
`dict_state.next_keys_version` (a `uint32_t`, `Include/internal/pycore_dict_state.h:15`, starting
at 2, :23) is the state `nxt` of the version functions.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- `DKIX_ERROR` (`pycore_dict.h`) as a return value: `-3`. The string lookups return it with no
exception set, for "not applicable". -/
def dkixError : Int := -3

/-! ## Keys versions -/

/-- `get_next_dict_keys_version` (:8102-8122, the GIL branch :8115-8119): 0 once the counter is 0
(versions exhausted); otherwise the counter's value, and the counter goes up by one as a
`uint32_t` (so `0xFFFFFFFF` wraps to 0, after which every answer is 0). -/
def getNextDictKeysVersion : M Nat Nat := fun nxt =>
  if nxt = 0 then (.ok 0, nxt) else (.ok nxt, (nxt + 1) % 2 ^ 32)

/-- `_PyDictKeys_GetVersionForCurrentState` (:8126-8137): a keys object that has a version keeps it
and nothing changes; otherwise it gets `get_next_dict_keys_version()` (possibly 0) stored in
`dk_version`. The answer and the keys object as it is afterwards. -/
def dictKeysGetVersionForCurrentState {W : Type} (dk : Keys K W) : M Nat (Nat × Keys K W) :=
  fun nxt =>
  if dk.version ≠ 0 then (.ok (dk.version, dk), nxt)
  else
    match getNextDictKeysVersion nxt with
    | (.ok v, nxt') => (.ok (v, { dk with version := v }), nxt')
    | (.error e, nxt') => (.error e, nxt')

/-- `_PyDict_GetKeysVersionForCurrentState` (:8139-8148): the keys version of `dict->ma_keys`
(shared keys for a split table); `ensure_shared_on_keys_version_assignment` (:1437-1448) does
nothing in the GIL build. -/
def dictGetKeysVersionForCurrentState (d : PyDict K V) : M Nat (Nat × PyDict K V) := fun nxt =>
  match d.body with
  | .combined k =>
    match dictKeysGetVersionForCurrentState k nxt with
    | (.ok (v, k'), nxt') => (.ok (v, { d with body := .combined k' }), nxt')
    | (.error e, nxt') => (.error e, nxt')
  | .split k vals =>
    match dictKeysGetVersionForCurrentState k nxt with
    | (.ok (v, k'), nxt') => (.ok (v, { d with body := .split k' vals }), nxt')
    | (.error e, nxt') => (.error e, nxt')

/-- `_PyDict_ClearKeysVersionLockHeld` (:5106-5113): `mp->ma_keys->dk_version = 0`. -/
def dictClearKeysVersionLockHeld (d : PyDict K V) : PyDict K V :=
  match d.body with
  | .combined k => { d with body := .combined { k with version := 0 } }
  | .split k vals => { d with body := .split { k with version := 0 } vals }

/-- The version the dict's keys object carries. -/
def bodyVersion (d : PyDict K V) : Nat :=
  match d.body with
  | .combined k => k.version
  | .split k _ => k.version

/-! ## String lookups -/

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `check_keys_unicode` (:1215-1219): `PyUnicode_CheckExact(key) && dk_kind != DICT_KEYS_GENERAL`. -/
def checkKeysUnicode {W : Type} (dk : Keys K W) (key : K) : Bool :=
  P.isStr key && dk.kind != .general

/-- `hash_unicode_key` (:1221-1231) on an exact `str` (asserted): `unicode_get_hash(key)` (:440-444),
the hash cached in the string (`cached`, -1 when none is), and when that is -1
`PyUnicode_Type.tp_hash(key)`, `P.hash key`, which for an exact `str` neither fails nor runs Python
code (asserted, :1228). -/
def hashUnicodeKey (cached : Option Int) (key : K) : Py Int :=
  let hash := cached.getD (-1)
  if hash == -1 then P.hash key else .ok hash

/-- `unicodekeys_lookup_split` (:1239-1260), GIL branch: `unicodekeys_lookup_unicode`. -/
def unicodekeysLookupSplit {W : Type} (dk : Keys K W) (key : K) (hash : Int) : Py Int :=
  unicodekeysLookupUnicode P dk key hash

/-- `_PyDictKeys_StringLookup` (:1268-1276): `DKIX_ERROR` when `check_keys_unicode` fails; else
`unicodekeys_lookup_unicode` under `hash_unicode_key`. -/
def dictKeysStringLookup315 {W : Type} (dk : Keys K W) (cached : Option Int) (key : K) : Py Int :=
  if !checkKeysUnicode P dk key then .ok dkixError
  else
    match hashUnicodeKey P cached key with
    | .error e => .error e
    | .ok hash => unicodekeysLookupUnicode P dk key hash

/-- `_PyDictKeys_StringLookupAndVersion` (:1278-1291): `DKIX_ERROR` when the check fails, before
`*version` is written; else the lookup, then `*version =
_PyDictKeys_GetVersionForCurrentState(interp, dk)`. The answer is `(ix, version)` with the keys
object as it is afterwards; `none` is "`*version` not written". -/
def dictKeysStringLookupAndVersion315 {W : Type} (dk : Keys K W) (cached : Option Int) (key : K) :
    M Nat (Int × Option Nat × Keys K W) := fun nxt =>
  if !checkKeysUnicode P dk key then (.ok (dkixError, none, dk), nxt)
  else
    match hashUnicodeKey P cached key with
    | .error e => (.error e, nxt)
    | .ok hash =>
      match unicodekeysLookupUnicode P dk key hash with
      | .error e => (.error e, nxt)
      | .ok ix =>
        match dictKeysGetVersionForCurrentState dk nxt with
        | (.ok (v, dk'), nxt') => (.ok (ix, some v, dk'), nxt')
        | (.error e, nxt') => (.error e, nxt')

/-- `_PyDictKeys_StringLookupSplit` (:1296-1310) on split keys and an exact `str` (both asserted):
the cached hash, else `tp_hash`, whose failure is cleared (`PyErr_Clear`) and answered
`DKIX_ERROR`; then `unicodekeys_lookup_split`. -/
def dictKeysStringLookupSplit315 {W : Type} (dk : Keys K W) (cached : Option Int) (key : K) :
    Py Int :=
  let hash := cached.getD (-1)
  if hash == -1 then
    match P.hash key with
    | .error _ => .ok dkixError
    | .ok hash => unicodekeysLookupSplit P dk key hash
  else unicodekeysLookupSplit P dk key hash

end

/-! ## Lemmas -/

section
variable [DecidableEq K] {P : Proto K (PyDict K V)} {hf : K → Int} {eqv : K → K → Bool}

theorem lookupUnicode_found' {W : Type} (H : Honest P hf eqv) (k : Keys K W)
    (c : Core hf eqv P.isStr k) (hk : k.kind ≠ .general) (key : K) (hs : P.isStr key = true)
    (ix : Nat) (e : Ent K W) (he : k.entry ix = some e) (heq : eqv e.key key = true) :
    unicodekeysLookupUnicode P k key (hf key) = .ok (ix : Int) := by
  have h := search_found (P := P) (σ := Unit) k c H (fun _ i => k.getIndex i)
    (fun ix => pure (if compareUnicodeUnicode P ((k.entry ix).map fun e => (e.key, e.hash)) key (hf key)
      then 1 else 0)) () key (fun _ => rfl)
    (fun t e' h' => by
      simp only [h', Option.map_some]
      rw [cmpU H e'.key e'.hash (c.hashes t e' h') key hs (c.strs t e' hk h')]
      rfl) ix e he heq
  simp only [unicodekeysLookupUnicode, h]

theorem lookupUnicode_missing' {W : Type} (H : Honest P hf eqv) (k : Keys K W)
    (c : Core hf eqv P.isStr k) (hk : k.kind ≠ .general) (key : K) (hs : P.isStr key = true)
    (hno : ∀ ix e, k.entry ix = some e → eqv e.key key = false) :
    unicodekeysLookupUnicode P k key (hf key) = .ok DKIX_EMPTY := by
  have h := search_missing (P := P) (σ := Unit) k c (fun _ i => k.getIndex i)
    (fun ix => pure (if compareUnicodeUnicode P ((k.entry ix).map fun e => (e.key, e.hash)) key (hf key)
      then 1 else 0)) () key (fun _ => rfl)
    (fun t e' h' => by
      simp only [h', Option.map_some]
      rw [cmpU H e'.key e'.hash (c.hashes t e' h') key hs (c.strs t e' hk h')]
      rfl) hno
  simp only [unicodekeysLookupUnicode, h]

end

/-! ## The properties -/

/-- The string lookups, for every key protocol and keys object. `_PyDictKeys_StringLookup` and
`_PyDictKeys_StringLookupAndVersion` answer `DKIX_ERROR` (-3, no exception) for a key that is not an
exact `str` or a general (non-unicode) keys object, and then the version is not written and the
counter is untouched. For an honest protocol, keys holding only well-placed entries (`Core`, which
shared keys of a split table satisfy) of a unicode or split kind, and an exact `str` key: the
lookup answers the index of the entry whose key equals it, or `DKIX_EMPTY` when there is none,
whether the string has its hash cached (`cached`, which is then the string's hash and never -1) or
not; so
do `unicodekeys_lookup_unicode` and `unicodekeys_lookup_split` under the key's hash, and
`_PyDictKeys_StringLookupSplit`, which answers `DKIX_ERROR` when there is no cached hash and hashing
fails (the error cleared).
`_PyDictKeys_StringLookupAndVersion` gives the same index together with the keys version that
`_PyDictKeys_GetVersionForCurrentState` gives. Source: the comment at :1262-1267 ("Returns
DKIX_ERROR if key is not a string, or if the dict keys is not all strings. If the keys is present
then return the index of key. If the key is not present then return DKIX_EMPTY."). -/
def StringLookupSpec : Prop :=
  ∀ (K V W : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (dk : Keys K W) (cached : Option Int)
    (key : K) (nxt : Nat),
    (checkKeysUnicode P dk key = false →
      dictKeysStringLookup315 P dk cached key = .ok dkixError ∧
      dictKeysStringLookupAndVersion315 P dk cached key nxt = (.ok (dkixError, none, dk), nxt)) ∧
    (P.isStr key = false ∨ dk.kind = .general → checkKeysUnicode P dk key = false) ∧
    (P.isStr key = true → dk.kind ≠ .general → checkKeysUnicode P dk key = true) ∧
    (∀ e, cached = none → P.hash key = .error e →
      dictKeysStringLookupSplit315 P dk cached key = .ok dkixError) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), Honest P hf eqv → Core hf eqv P.isStr dk →
      dk.kind ≠ .general → P.isStr key = true → (∀ h, cached = some h → h = hf key ∧ h ≠ -1) →
      (∀ ix e, dk.entry ix = some e → eqv e.key key = true →
        unicodekeysLookupUnicode P dk key (hf key) = .ok (ix : Int) ∧
        unicodekeysLookupSplit P dk key (hf key) = .ok (ix : Int) ∧
        dictKeysStringLookup315 P dk cached key = .ok (ix : Int) ∧
        dictKeysStringLookupSplit315 P dk cached key = .ok (ix : Int) ∧
        dictKeysStringLookupAndVersion315 P dk cached key nxt =
          match dictKeysGetVersionForCurrentState dk nxt with
          | (.ok (v, dk'), nxt') => (.ok ((ix : Int), some v, dk'), nxt')
          | (.error e, nxt') => (.error e, nxt')) ∧
      ((∀ ix e, dk.entry ix = some e → eqv e.key key = false) →
        unicodekeysLookupUnicode P dk key (hf key) = .ok DKIX_EMPTY ∧
        unicodekeysLookupSplit P dk key (hf key) = .ok DKIX_EMPTY ∧
        dictKeysStringLookup315 P dk cached key = .ok DKIX_EMPTY ∧
        dictKeysStringLookupSplit315 P dk cached key = .ok DKIX_EMPTY ∧
        dictKeysStringLookupAndVersion315 P dk cached key nxt =
          match dictKeysGetVersionForCurrentState dk nxt with
          | (.ok (v, dk'), nxt') => (.ok (DKIX_EMPTY, some v, dk'), nxt')
          | (.error e, nxt') => (.error e, nxt')))

theorem stringLookupSpec_proven : StringLookupSpec := by
  intro K V W _ P dk cached key nxt
  refine ⟨fun hc => ⟨?_, ?_⟩, fun h => ?_, fun hs hk => ?_, fun e hn he => ?_,
    fun hf eqv H c hk hs hcache => ?_⟩
  · simp [dictKeysStringLookup315, hc]
  · simp [dictKeysStringLookupAndVersion315, hc]
  · rcases h with h | h <;> simp [checkKeysUnicode, h]
  · simp [checkKeysUnicode, hs, hk]
  · simp [dictKeysStringLookupSplit315, hn, he]
  · have hh : hashUnicodeKey P cached key = .ok (hf key) := by
      cases cached with
      | none => simp [hashUnicodeKey, H.hash_ok]
      | some h =>
        obtain ⟨rfl, hne⟩ := hcache h rfl
        simp [hashUnicodeKey, hne]
    have hsp : ∀ r, unicodekeysLookupSplit P dk key (hf key) = r →
        dictKeysStringLookupSplit315 P dk cached key = r := by
      intro r hr
      cases cached with
      | none => simp [dictKeysStringLookupSplit315, H.hash_ok, hr]
      | some h =>
        obtain ⟨rfl, hne⟩ := hcache h rfl
        simp [dictKeysStringLookupSplit315, hne, hr]
    refine ⟨fun ix e he heq => ?_, fun hno => ?_⟩
    · have hc : checkKeysUnicode P dk key = true := by simp [checkKeysUnicode, hs, hk]
      have hl := lookupUnicode_found' H dk c hk key hs ix e he heq
      refine ⟨hl, hl, ?_, hsp _ hl, ?_⟩
      · simp [dictKeysStringLookup315, hc, hh, hl]
      · simp only [dictKeysStringLookupAndVersion315, hc, Bool.not_true, Bool.false_eq_true, ite_false,
          hh, hl]
    · have hc : checkKeysUnicode P dk key = true := by simp [checkKeysUnicode, hs, hk]
      have hl := lookupUnicode_missing' H dk c hk key hs hno
      refine ⟨hl, hl, ?_, hsp _ hl, ?_⟩
      · simp [dictKeysStringLookup315, hc, hh, hl]
      · simp only [dictKeysStringLookupAndVersion315, hc, Bool.not_true, Bool.false_eq_true, ite_false,
          hh, hl]

/-- The keys versions, for every counter and keys object. A keys object that has a version keeps it,
changing nothing; one without gets the counter's value, which is stored in it, and the counter
goes up by one as a `uint32_t`; a counter at 0 (exhausted) gives 0 and stays 0. So asking twice
answers the same and the second time changes nothing; two keys objects without a version, asked in
turn, get different nonzero versions while the counter is below `2**32 - 1`; and a counter that
reaches `2**32 - 1` hands that out and is exhausted. `_PyDict_GetKeysVersionForCurrentState` is
that on the dict's keys object (shared keys for a split table), the dict otherwise unchanged;
`_PyDict_ClearKeysVersionLockHeld` sets it to 0 and changes nothing else (the dict's other fields,
its keys' entries and indices, a split table's values are as they were), after which the next request takes a new version
from the counter. Source: the comments at `Include/internal/pycore_dict.h` ("Returns the version
number, or zero if it was not possible to get a version number") and the specializer's use of a
version as a cache tag (`Python/specialize.c`). -/
def KeysVersionSpec : Prop :=
  ∀ (K V W : Type) (dk : Keys K W) (nxt : Nat),
    (dk.version ≠ 0 → dictKeysGetVersionForCurrentState dk nxt = (.ok (dk.version, dk), nxt)) ∧
    (dk.version = 0 → nxt ≠ 0 →
      dictKeysGetVersionForCurrentState dk nxt = (.ok (nxt, { dk with version := nxt }), (nxt + 1) % 2 ^ 32)) ∧
    (dk.version = 0 → dictKeysGetVersionForCurrentState dk 0 = (.ok (0, dk), 0)) ∧
    (∀ v dk' nxt', dictKeysGetVersionForCurrentState dk nxt = (.ok (v, dk'), nxt') →
      dk'.version = v ∧ dictKeysGetVersionForCurrentState dk' nxt' = (.ok (v, dk'), nxt') ∨
      v = 0 ∧ nxt = 0 ∧ nxt' = 0) ∧
    (∀ (dk2 : Keys K W), dk.version = 0 → dk2.version = 0 → 0 < nxt → nxt + 1 < 2 ^ 32 →
      ∃ v1 v2 dk1' dk2' n1 n2, dictKeysGetVersionForCurrentState dk nxt = (.ok (v1, dk1'), n1) ∧
        dictKeysGetVersionForCurrentState dk2 n1 = (.ok (v2, dk2'), n2) ∧
        v1 ≠ 0 ∧ v2 ≠ 0 ∧ v1 ≠ v2) ∧
    (dk.version = 0 → dictKeysGetVersionForCurrentState dk (2 ^ 32 - 1) =
      (.ok (2 ^ 32 - 1, { dk with version := 2 ^ 32 - 1 }), 0)) ∧
    (∀ d : PyDict K V,
      bodyVersion (dictClearKeysVersionLockHeld d) = 0 ∧
      { dictClearKeysVersionLockHeld d with body := d.body } = d ∧
      (∀ k, d.body = .combined k →
        (dictClearKeysVersionLockHeld d).body = .combined { k with version := 0 }) ∧
      (∀ k vals, d.body = .split k vals →
        (dictClearKeysVersionLockHeld d).body = .split { k with version := 0 } vals) ∧
      (∀ k, d.body = .combined k →
        dictGetKeysVersionForCurrentState d nxt =
          match dictKeysGetVersionForCurrentState k nxt with
          | (.ok (v, k'), nxt') => (.ok (v, { d with body := .combined k' }), nxt')
          | (.error e, nxt') => (.error e, nxt')) ∧
      (∀ k vals, d.body = .split k vals →
        dictGetKeysVersionForCurrentState d nxt =
          match dictKeysGetVersionForCurrentState k nxt with
          | (.ok (v, k'), nxt') => (.ok (v, { d with body := .split k' vals }), nxt')
          | (.error e, nxt') => (.error e, nxt')) ∧
      (nxt ≠ 0 → ∃ d', dictGetKeysVersionForCurrentState (dictClearKeysVersionLockHeld d) nxt =
        (.ok (nxt, d'), (nxt + 1) % 2 ^ 32) ∧ bodyVersion d' = nxt))

theorem keysVersionSpec_proven : KeysVersionSpec := by
  intro K V W dk nxt
  refine ⟨fun h => by simp [dictKeysGetVersionForCurrentState, h],
    fun h hn => by simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, h, hn],
    fun h => by
      have hd : ({ dk with version := 0 } : Keys K W) = dk := by cases dk; simp_all
      simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, h, hd],
    fun v dk' nxt' hr => ?_, fun dk2 h1 h2 hp hlt => ?_, fun h => ?_, fun d => ⟨?_, ?_, fun k hb => ?_,
      fun k vals hb => ?_, fun k hb => ?_, fun k vals hb => ?_, fun hn => ?_⟩⟩
  · by_cases h : dk.version = 0
    · by_cases hn : nxt = 0
      · right
        subst hn
        simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, h] at hr
        exact ⟨hr.1.1.symm, rfl, hr.2.symm⟩
      · left
        simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, h, hn] at hr
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hr
        exact ⟨rfl, by simp [dictKeysGetVersionForCurrentState, hn]⟩
    · left
      simp [dictKeysGetVersionForCurrentState, h] at hr
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hr
      exact ⟨rfl, by simp [dictKeysGetVersionForCurrentState, h]⟩
  · have hn : nxt ≠ 0 := by omega
    have hm : (nxt + 1) % 2 ^ 32 = nxt + 1 := Nat.mod_eq_of_lt hlt
    have hn1 : (nxt + 1) % 2 ^ 32 ≠ 0 := by omega
    have hm' : (nxt + 1) % 4294967296 = nxt + 1 := by omega
    have hn2 : nxt + 1 ≠ 0 := by omega
    refine ⟨nxt, nxt + 1, { dk with version := nxt }, { dk2 with version := nxt + 1 }, nxt + 1,
      (nxt + 1 + 1) % 2 ^ 32, ?_, ?_, hn, hn2, by omega⟩
    · simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, h1, hn, hm, hm']
    · simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, h2, hn2]
  · simp [dictKeysGetVersionForCurrentState, getNextDictKeysVersion, h]
  · unfold dictClearKeysVersionLockHeld bodyVersion
    cases d.body <;> simp
  · obtain ⟨i, u, b, n, p, no, f, h, dk⟩ := d
    cases b <;> rfl
  · simp [dictClearKeysVersionLockHeld, hb]
  · simp [dictClearKeysVersionLockHeld, hb]
  · simp [dictGetKeysVersionForCurrentState, hb]
  · simp [dictGetKeysVersionForCurrentState, hb]
  · unfold dictClearKeysVersionLockHeld
    cases hb : d.body with
    | combined k =>
      refine ⟨{ d with body := .combined { k with version := nxt } }, ?_, rfl⟩
      simp [dictGetKeysVersionForCurrentState, dictKeysGetVersionForCurrentState,
        getNextDictKeysVersion, hn]
    | split k vals =>
      refine ⟨{ d with body := .split { k with version := nxt } vals }, ?_, rfl⟩
      simp [dictGetKeysVersionForCurrentState, dictKeysGetVersionForCurrentState,
        getNextDictKeysVersion, hn]

/-- `insert_split_key` (:1911-1940) with `split_keys_entry_added` (:265-269), for every key protocol,
shared keys, exact `str` key and hash (GIL build). The lookup `unicodekeys_lookup_unicode` runs no
Python code. When it finds the key, or the shared keys have no room left (`dk_usable <= 0`), the
answer is its index (or `DKIX_EMPTY`) and the keys are untouched. When it misses and there is room,
the key is appended: at the empty slot `find_empty_slot` gives, the index table gets `dk_nentries`
(`dictkeys_set_index`);
the new entry at that index holds the key and its hash; `split_keys_entry_added` takes one from
`dk_usable` and adds one to `dk_nentries`; `dk_version` is reset to 0 (so a specialization tagged
with the old version no longer matches); and the answer is the new entry's index. A failing
`find_empty_slot` (the model's fuel; a well-formed table always has an empty slot) is the result. -/
def InsertSplitKeySpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (k : Keys K Unit) (key : K) (hash : Int),
    (∀ e, unicodekeysLookupUnicode P k key hash = .error e → insertSplitKey P k key hash = .error e) ∧
    (∀ ix, unicodekeysLookupUnicode P k key hash = .ok ix → (ix ≠ DKIX_EMPTY ∨ k.usable ≤ 0) →
      insertSplitKey P k key hash = .ok (ix, k)) ∧
    (unicodekeysLookupUnicode P k key hash = .ok DKIX_EMPTY → 0 < k.usable →
      (∀ e, findEmptySlot k hash = .error e → insertSplitKey P k key hash = .error e) ∧
      (∀ hashpos, findEmptySlot k hash = .ok hashpos →
        ∃ k', insertSplitKey P k key hash = .ok ((k.nentries : Int), k') ∧
          k'.usable = k.usable - 1 ∧ k'.nentries = k.nentries + 1 ∧
          k'.entry k.nentries = some ⟨key, hash, ()⟩ ∧
          (∀ j, j < k.nentries → k'.entry j = k.entry j) ∧
          k'.indices = k.indices.set hashpos (k.nentries : Int) ∧ k'.version = 0 ∧
          k'.log2Size = k.log2Size ∧ k'.kind = k.kind))

theorem insertSplitKeySpec_proven : InsertSplitKeySpec := by
  intro K V _ P k key hash
  refine ⟨fun e he => by simp [insertSplitKey, he], fun ix hl hc => ?_, fun hl hu => ⟨fun e he => ?_,
    fun hashpos hp => ?_⟩⟩
  · have : (ix == DKIX_EMPTY && decide (k.usable > 0)) = false := by
      rcases hc with h | h
      · simp [h]
      · simp; omega
    simp [insertSplitKey, hl, this]
  · have : (DKIX_EMPTY == DKIX_EMPTY && decide (k.usable > 0)) = true := by simp [hu]
    simp [insertSplitKey, hl, this, appendEntry, he, hu]
  · have : (DKIX_EMPTY == DKIX_EMPTY && decide (k.usable > 0)) = true := by simp [hu]
    refine ⟨{ (k.setIndex hashpos k.nentries) with
      entries := k.entries ++ [some ⟨key, hash, ()⟩], usable := k.usable - 1, version := 0 }, ?_,
      rfl, ?_, ?_, fun j hj => ?_, rfl, rfl, rfl, rfl⟩
    · simp [insertSplitKey, hl, this, appendEntry, hp, hu]
    · simp [Keys.nentries, Keys.setIndex]
    · simp [Keys.entry, Keys.nentries, Keys.setIndex]
    · simp only [Keys.entry, Keys.setIndex, Keys.nentries] at hj ⊢
      rw [List.getElem?_append_left hj]

/-! ## The index array's width switch -/

/-- The integer width `dictkeys_get_index` and `dictkeys_set_index` pick (:521-535, :548-566), in
their branch order: `int8_t` below `2**8` slots, `int16_t` below `2**16`, `int64_t` from `2**32`
(64-bit build, `SIZEOF_VOID_P > 4`), `int32_t` otherwise. -/
def indexWidth (log2size : Nat) : Nat :=
  if log2size < 8 then 8
  else if log2size < 16 then 16
  else if log2size ≥ 32 then 64
  else 32

/-- `(int<w>_t)value`: the two's-complement truncation of `STORE_INDEX`, and the sign extension
of a `LOAD_INDEX` read back into `Py_ssize_t`. -/
def wrapSigned (w : Nat) (x : Int) : Int :=
  let m := x % (2 ^ w : Int)
  if m < 2 ^ (w - 1) then m else m - 2 ^ w

/-- `dictkeys_set_index(keys, i, ix)` (:542-567): `STORE_INDEX(keys, w, i, ix)` at the width the
switch picks, which truncates `ix` to that width. The asserts `ix >= DKIX_DUMMY`,
`dk_version == 0` and `ix <= INTw_MAX` are the callers' preconditions. -/
def dictkeysSetIndex {W : Type} (k : Keys K W) (i : Nat) (ix : Int) : Keys K W :=
  k.setIndex i (wrapSigned (indexWidth k.log2Size) ix)

/-- `dictkeys_get_index(keys, i)` (:517-539): `LOAD_INDEX(keys, w, i)` at the width the switch picks,
sign-extended. -/
def dictkeysGetIndex {W : Type} (k : Keys K W) (i : Nat) : Int :=
  wrapSigned (indexWidth k.log2Size) (k.getIndex i)

theorem wrapSigned_id (w : Nat) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) (x : Int)
    (h1 : -(2 ^ (w - 1) : Int) ≤ x) (h2 : x < 2 ^ (w - 1)) : wrapSigned w x = x := by
  rcases hw with rfl | rfl | rfl | rfl <;> simp only [wrapSigned] <;> simp at h1 h2 ⊢ <;>
    split <;> omega

/-- The width switch of the index array, for every keys object of fewer than `2**64` slots. Writing
an index with `dictkeys_set_index` and reading it back with `dictkeys_get_index` gives the same index
for every value an index slot can hold, `DKIX_DUMMY` (-2), `DKIX_EMPTY` (-1) and every entry index
below `USABLE_FRACTION(DK_SIZE)` (the most entries a table holds): no index is silently truncated,
which a narrower width at any size would do (an `int8_t` table of `2**8` slots holds entry 170). So the
model's plain `Keys.setIndex` and `Keys.getIndex`, which store the index as it is, agree with C on
these values. And the width read is the width allocated: `DK_SIZE` slots of that width are exactly
the `2**dk_log2_index_bytes` bytes `new_keys_object` (:803-816) allocates, so no read or write goes
past `dk_indices`. Source: the asserts at :551, :555, :564 and the layout comment at :20-37. -/
def IndexSwitchSpec : Prop :=
  ∀ (K W : Type) (k : Keys K W) (i : Nat) (ix : Int), k.log2Size < 64 → i < k.indices.length →
    DKIX_DUMMY ≤ ix → ix < usableFraction (2 ^ k.log2Size) →
    dictkeysGetIndex (dictkeysSetIndex k i ix) i = ix ∧ dictkeysSetIndex k i ix = k.setIndex i ix ∧
    (∀ log2 : Nat, log2 < 64 → indexWidth log2 * 2 ^ log2 = 8 * 2 ^ log2IndexBytes log2)

theorem indexSwitchSpec_proven : IndexSwitchSpec := by
  intro K W k i ix h64 hi hlo hhi
  have hfit : wrapSigned (indexWidth k.log2Size) ix = ix := by
    have hu : usableFraction (2 ^ k.log2Size) * 3 ≤ 2 ^ k.log2Size * 2 := by
      simp only [usableFraction, Nat.shiftLeft_eq, Nat.pow_one]; omega
    have hlo' : (-2 : Int) ≤ ix := hlo
    unfold indexWidth
    split
    · have : 2 ^ k.log2Size ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      exact wrapSigned_id 8 (by simp) ix (by simp; omega) (by simp only [Nat.reducePow] at this; simp only [Nat.reduceSub, Int.reducePow]; omega)
    · split
      · have : 2 ^ k.log2Size ≤ 2 ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
        exact wrapSigned_id 16 (by simp) ix (by simp; omega) (by simp only [Nat.reducePow] at this; simp only [Nat.reduceSub, Int.reducePow]; omega)
      · split
        · have : 2 ^ k.log2Size ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
          exact wrapSigned_id 64 (by simp) ix (by simp; omega) (by simp only [Nat.reducePow] at this; simp only [Nat.reduceSub, Int.reducePow]; omega)
        · have : 2 ^ k.log2Size ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
          exact wrapSigned_id 32 (by simp) ix (by simp; omega) (by simp only [Nat.reducePow] at this; simp only [Nat.reduceSub, Int.reducePow]; omega)
  have hset : dictkeysSetIndex k i ix = k.setIndex i ix := by
    simp only [dictkeysSetIndex, hfit]
  refine ⟨?_, hset, fun log2 h => ?_⟩
  · rw [hset]
    have hg : (k.setIndex i ix).getIndex i = ix := by
      simp [Keys.getIndex, Keys.setIndex, List.getD_eq_getElem?_getD, List.getElem?_set, hi]
    simp only [dictkeysGetIndex, hg]
    exact hfit
  · unfold indexWidth log2IndexBytes
    split
    · omega
    · split
      · rw [Nat.pow_succ]; omega
      · split
        · rw [Nat.pow_add]; simp only [Nat.reducePow]; omega
        · rw [Nat.pow_add]; simp only [Nat.reducePow]; omega

/-! ## The values array of a split table -/

/-- What `PyMem_Malloc(n)` hands back when it succeeds: a block nobody has written yet. Of the
fields `new_values` reads later, only the `valid` byte and the slot pointers are not set by the body
(`struct _dictvalues`, `Include/internal/pycore_dict.h:257-263`), so the block is the `valid` byte
and the slot pointers as they happen to be. -/
structure RawValuesBlock (V : Type) where
  valid : Bool
  slots : Nat → Option V

/-- `new_values(size)` (:878-891). `malloc n` is `PyMem_Malloc(n)`: `none` is NULL. The body asks
for `n = values_size_from_count(size)` (:880-881), answers NULL when the allocation fails (:882-884;
the callers raise `MemoryError`), and otherwise writes `embedded = 0`, `size = 0` (no insertion
order yet) and `capacity = (uint8_t)size` (:885-888). It does not write the slots or `valid`: they
are whatever the block held (`new_dict_with_shared_keys`, :980-982, sets the slots to NULL, and
`valid` is set by the callers). -/
def newValues315 (malloc : Nat → Option (RawValuesBlock V)) (size : Nat) : Option (Values V) :=
  let n := valuesSizeFromCount size
  match malloc n with
  | none => none
  | some raw =>
    some { values := (List.range (size % 256)).map raw.slots, order := [], embedded := false,
           valid := raw.valid }

/-- `new_values` and `values_size_from_count`, for every allocator and capacity. The allocation
asked for is exactly `values_size_from_count(size)`: when `PyMem_Malloc` fails for that size the
answer is NULL, and when it gives a block the answer is that block, with capacity `size` (for the
`size < 256` the assert at :887 requires), no insertion order and not embedded; the slots and the
`valid` byte are left as the block held them (this body initialises neither). For a capacity
`1 <= count <= 120` (the asserts at :869-871; shared keys hold at most `SHARED_KEYS_MAX_SIZE` = 30),
the size requested is the header and `count` pointers, `(count + 1) * sizeof(PyObject *)`, followed
by a suffix rounded up to a multiple of `sizeof(PyObject *)` that holds the `count` one-byte
insertion-order entries: at least `count` bytes, fewer than `count + 8`, and under 128. So the block
asked for holds the header, all `size` slots and the insertion order. -/
def NewValuesSpec : Prop :=
  ∀ (V : Type) (malloc : Nat → Option (RawValuesBlock V)) (size : Nat),
    (malloc (valuesSizeFromCount size) = none → newValues315 malloc size = none) ∧
    (∀ raw, malloc (valuesSizeFromCount size) = some raw → size < 256 →
      ∃ v : Values V, newValues315 malloc size = some v ∧ v.capacity = size ∧
        v.order = [] ∧ v.embedded = false ∧ v.valid = raw.valid ∧ ∀ j < size, v.get j = raw.slots j) ∧
    (1 ≤ size → size ≤ 120 → ∃ suffix, valuesSizeFromCount size = (size + 1) * 8 + suffix ∧
      suffix % 8 = 0 ∧ size ≤ suffix ∧ suffix < size + 8 ∧ suffix < 128)

theorem newValuesSpec_proven : NewValuesSpec := by
  intro V malloc size
  refine ⟨fun h => by simp [newValues315, h], fun raw h hs => ?_, fun h1 h2 => ?_⟩
  · have hm : size % 256 = size := Nat.mod_eq_of_lt hs
    refine ⟨{ values := (List.range (size % 256)).map raw.slots, order := [], embedded := false,
              valid := raw.valid }, by simp only [newValues315, h], ?_, rfl, rfl, rfl, fun j hj => ?_⟩
    · simp [Values.capacity, hm]
    · simp [Values.get, hm, hj]
  · refine ⟨(size + 7) / 8 * 8, rfl, by omega, by omega, by omega, by omega⟩

end PyLean.DictSet
