import PyLean.ImportSys.ResMplex
import PyLean.ImportSys.ResBind

/-!
Properties of the iterating bodies of `readers.py` and `_itertools.py` (CPython 3.15.2), for every
dispatcher `d`, external `X` and `MX`, and every state. Each docstring lists the branches, `try`s
and raises of the body and the clause that fixes each.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### `only` -/

/-- How `first_value = next(it, default)` came out: an item, or the end (`none`, or a raised
`StopIteration`) giving `default`. -/
def FirstIs {T : Type} (nx : R T O (Option (V O))) (dflt : V O) (s s1 : T) (f : V O) : Prop :=
  nx s = (s1, .ok (some f)) ∨
  ((nx s = (s1, .ok none) ∨ ∃ e : PE O, nx s = (s1, .error e) ∧ e.isA "StopIteration") ∧ f = dflt)

/-- `only(iterable, default=None, too_long=None)`, `_itertools.py:2-38`. Branches: `iter()`
raising (1); `iter()` then the body (2). The body over any `next` `nx`: the first `next` raising
something other than `StopIteration` (3); the first value (an item, or `default` at the end) and
then the second `next` ending (4: the first value is returned), raising (5), or giving a second
item: `repr` of the first raising (6), of the second (7), then `raise too_long or
ValueError(msg)`: `too_long` `None` (8: `ValueError` with the message naming both reprs),
otherwise its truth raising (9), false (10: the same `ValueError`), true (11: what `raise
too_long` raises; 12: its conversion raising). The call binds `(iterable, default=None,
too_long=None)` (13-17, CPython's messages). -/
def OnlyRules : Prop :=
  ∀ (d : D S O) (M : MX S O),
  (∀ x df tl s s1 e, d.iter x s = (s1, .error e) → only d M x df tl s = (s1, .error e)) ∧
  (∀ x df tl s s1 it, d.iter x s = (s1, .ok it) →
    only d M x df tl s = onlyBody (d.next it) d.repr d.truth M.raiseObj df tl s1) ∧
  ∀ {T : Type} (nx : R T O (Option (V O))) (repr : V O → R T O UStr) (truth : V O → R T O Bool)
    (ro : V O → R T O (PE O)) (df tl : V O) (s : T),
  (∀ s1 e, nx s = (s1, .error e) → e.isA "StopIteration" = false →
    onlyBody nx repr truth ro df tl s = (s1, .error e)) ∧
  (∀ s1 f, FirstIs nx df s s1 f →
    (∀ s2, (nx s1 = (s2, .ok none) ∨ ∃ e : PE O, nx s1 = (s2, .error e) ∧ e.isA "StopIteration") →
      onlyBody nx repr truth ro df tl s = (s2, .ok f)) ∧
    (∀ s2 e, nx s1 = (s2, .error e) → e.isA "StopIteration" = false →
      onlyBody nx repr truth ro df tl s = (s2, .error e)) ∧
    (∀ s2 w, nx s1 = (s2, .ok (some w)) →
      (∀ s3 e, repr f s2 = (s3, .error e) → onlyBody nx repr truth ro df tl s = (s3, .error e)) ∧
      (∀ s3 a s4 e, repr f s2 = (s3, .ok a) → repr w s3 = (s4, .error e) →
        onlyBody nx repr truth ro df tl s = (s4, .error e)) ∧
      (∀ s3 a s4 b, repr f s2 = (s3, .ok a) → repr w s3 = (s4, .ok b) →
        (tl = .none → onlyBody nx repr truth ro df tl s =
          (s4, .error (mkEA "ValueError" [.str (onlyMsg a b)]))) ∧
        (tl ≠ .none → ∀ s5 e, truth tl s4 = (s5, .error e) →
          onlyBody nx repr truth ro df tl s = (s5, .error e)) ∧
        (tl ≠ .none → ∀ s5, truth tl s4 = (s5, .ok false) →
          onlyBody nx repr truth ro df tl s = (s5, .error (mkEA "ValueError" [.str (onlyMsg a b)]))) ∧
        (tl ≠ .none → ∀ s5 s6 e, truth tl s4 = (s5, .ok true) → ro tl s5 = (s6, .ok e) →
          onlyBody nx repr truth ro df tl s = (s6, .error e)) ∧
        (tl ≠ .none → ∀ s5 s6 e, truth tl s4 = (s5, .ok true) → ro tl s5 = (s6, .error e) →
          onlyBody nx repr truth ro df tl s = (s6, .error e))))) ∧
  onlyMsg (u "1") (u "2") = u "Expected exactly one item in iterable, but got 1, 2, and perhaps more."

/-- The part of `onlyBody` after `first_value` is known. -/
def onlyTail {T : Type} (nx : R T O (Option (V O))) (repr : V O → R T O UStr)
    (truth : V O → R T O Bool) (ro : V O → R T O (PE O)) (tl f : V O) : R T O (V O) := do
  match ← pyNext nx with
  | none => pure f
  | some second => do
    let a ← repr f
    let b ← repr second
    let t ← match tl with
      | .none => pure false
      | v => truth v
    if t then do
      let e ← ro tl
      RE.raise e
    else RE.raise (mkEA "ValueError" [.str (onlyMsg a b)])

theorem onlyBody_first {T : Type} {nx : R T O (Option (V O))} {repr : V O → R T O UStr}
    {truth : V O → R T O Bool} {ro : V O → R T O (PE O)} {df tl f : V O} {s s1 : T}
    (hf : FirstIs nx df s s1 f) :
    onlyBody nx repr truth ro df tl s = onlyTail nx repr truth ro tl f s1 := by
  rcases hf with h | ⟨h | ⟨e0, h, he0⟩, rfl⟩
  · simp only [onlyBody, onlyTail, pyNext, catchC, RE.bind_apply, RE.catchIf_apply, h]; rfl
  · simp only [onlyBody, onlyTail, pyNext, catchC, RE.bind_apply, RE.catchIf_apply, h]; rfl
  · simp only [onlyBody, onlyTail, pyNext, catchC, RE.bind_apply, RE.catchIf_apply, h, he0,
      ↓reduceIte]; rfl

theorem onlyRules_proven : OnlyRules (S := S) (O := O) := by
  intro d M
  refine ⟨fun x df tl s s1 e h => by simp [only, h], fun x df tl s s1 it h => by simp [only, h], ?_⟩
  intro T nx repr truth ro df tl s
  refine ⟨fun s1 e h he => by simp [onlyBody, pyNext, catchC, h, he], fun s1 f hf => ?_, by decide⟩
  simp only [onlyBody_first hf]
  refine ⟨fun s2 h2 => ?_, fun s2 e h2 he => ?_, fun s2 w h2 => ⟨fun s3 e h3 => ?_,
    fun s3 a s4 e h3 h4 => ?_, fun s3 a s4 b h3 h4 => ⟨fun ht => ?_, fun ht s5 e h5 => ?_,
    fun ht s5 h5 => ?_, fun ht s5 s6 e h5 h6 => ?_, fun ht s5 s6 e h5 h6 => ?_⟩⟩⟩
  · rcases h2 with h2 | ⟨e2, h2, he2⟩
    · simp [onlyTail, pyNext, catchC, h2]
    · simp [onlyTail, pyNext, catchC, h2, he2]
  · simp [onlyTail, pyNext, catchC, h2, he]
  · simp [onlyTail, pyNext, catchC, h2, h3]
  · simp [onlyTail, pyNext, catchC, h2, h3, h4]
  · subst ht; simp [onlyTail, pyNext, catchC, h2, h3, h4]
  all_goals
    cases tl with
    | none => exact absurd rfl ht
    | _ => simp_all [onlyTail, pyNext, catchC]

/-- `onlyCall`'s binding of `def only(iterable, default=None, too_long=None)`. -/
def OnlyBindRules : Prop :=
  ∀ (d : D S O) (M : MX S O) (x df tl y : V O) (s : S),
  onlyCall d M [x] [] s = only d M x .none .none s ∧
  onlyCall d M [x, df] [] s = only d M x df .none s ∧
  onlyCall d M [x, df, tl] [] s = only d M x df tl s ∧
  onlyCall d M [x] [("too_long", tl)] s = only d M x .none tl s ∧
  onlyCall d M [x] [("default", df)] s = only d M x df .none s ∧
  onlyCall d M [] [] s = (s, .error (mkE "TypeError" "only() missing 1 required positional argument: 'iterable'")) ∧
  onlyCall d M [x] [("iterable", y)] s = (s, .error (mkE "TypeError" "only() got multiple values for argument 'iterable'")) ∧
  onlyCall d M [x, df, tl, y] [] s = (s, .error (mkE "TypeError" "only() takes from 1 to 3 positional arguments but 4 were given"))

theorem onlyBindRules_proven : OnlyBindRules (S := S) (O := O) := by
  intro d M x df tl y s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [onlyCall, callBound, bindArgs, kwLoop, sigOnly, posOf, missingE, fmtNames, multipleE,
      tooManyE, mkE] <;> rfl

/-! ### `MultiplexedPath.joinpath` -/

/-- `MultiplexedPath.joinpath(*descendants)`, `readers.py:97-103`. Branches: `super().joinpath`
returns (1: its value); raises a `TraversalError` (or subclass): the first path's `joinpath`
called with the same descendants (2: its outcome, the lookup before the call), no path (3:
`IndexError`); raises anything else (4). -/
def MplexJoinRules : Prop :=
  ∀ (d : D S O) (parts : PartsFn S O) (fuel : Nat) (self : V O) (paths ds : List (V O)) (s : S),
  (∀ s1 v, travJoinpath d parts fuel self ds s = (s1, .ok v) →
    mplexJoinpath d parts fuel self paths ds s = (s1, .ok v)) ∧
  (∀ s1 e p ps, travJoinpath d parts fuel self ds s = (s1, .error e) → e.isA "TraversalError" →
    mplexJoinpath d parts fuel self (p :: ps) ds s = callm d p "joinpath" ds [] s1) ∧
  (∀ s1 e, travJoinpath d parts fuel self ds s = (s1, .error e) → e.isA "TraversalError" →
    mplexJoinpath d parts fuel self [] ds s = (s1, .error (mkE "IndexError" "list index out of range"))) ∧
  (∀ s1 e, travJoinpath d parts fuel self ds s = (s1, .error e) → e.isA "TraversalError" = false →
    mplexJoinpath d parts fuel self paths ds s = (s1, .error e))

theorem mplexJoinRules_proven : MplexJoinRules (S := S) (O := O) := by
  intro d parts fuel self paths ds s
  refine ⟨fun s1 v h => ?_, fun s1 e p ps h he => ?_, fun s1 e h he => ?_, fun s1 e h he => ?_⟩
  · simp [mplexJoinpath, catchC, h]
  all_goals simp [mplexJoinpath, catchC, h, he]

/-! ### `NamespaceReader.__init__` -/

/-- `NamespaceReader(namespace_path)`, `readers.py:137-140`. Branches: `str()` raising (1); no
`'NamespacePath'` in it (2: `ValueError('Invalid path')`, nothing iterated); `iter()` raising (3);
then the truthy resolutions collected (4: `MultiplexedPath` of them, its outcome; the instance
holds it). The filter (`filter(bool, map(self._resolve, ...))`'s `next`): the end (5), `next`
raising (6), an exact `str` item resolved by `_resolve`'s model (7), its resolution false (8:
the next item), true (9). The tuple: a `StopIteration` from any step ends it (10), another
exception propagates (11). The check on `_NamespacePath`'s repr (12). -/
def NsInitRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (M : MX S O) (fuel : Nat) (np : V O) (s : S),
  (∀ s1 e, X.strOf np s = (s1, .error e) → nsReaderInit d X M fuel np s = (s1, .error e)) ∧
  (∀ s1 t, X.strOf np s = (s1, .ok t) → isInfixU (u "NamespacePath") t = false →
    nsReaderInit d X M fuel np s = (s1, .error (mkE "ValueError" "Invalid path"))) ∧
  (∀ s1 t s2 e, X.strOf np s = (s1, .ok t) → isInfixU (u "NamespacePath") t = true →
    d.iter np s1 = (s2, .error e) → nsReaderInit d X M fuel np s = (s2, .error e)) ∧
  (∀ s1 t s2 it, X.strOf np s = (s1, .ok t) → isInfixU (u "NamespacePath") t = true →
    d.iter np s1 = (s2, .ok it) →
    nsReaderInit d X M fuel np s = (do
      let items ← nsCollect d X M it fuel []
      let mp ← mplexInit d X M fuel items
      pure (V.nsReader mp)) s2) ∧
  (∀ it n, (∀ s1, d.next it s = (s1, .ok none) → nsFilterNext d X M it (n + 1) s = (s1, .ok none)) ∧
    (∀ s1 e, d.next it s = (s1, .error e) → nsFilterNext d X M it (n + 1) s = (s1, .error e)) ∧
    (∀ s1 t, d.next it s = (s1, .ok (some (.str t))) →
      nsFilterNext d X M it (n + 1) s = (do
        let r ← nsResolve d X t
        if ← d.truth r then pure (some r) else nsFilterNext d X M it n) s1) ∧
    (∀ s1 item s2 r s3, d.next it s = (s1, .ok (some item)) → resolveItem d X M item s1 = (s2, .ok r) →
      d.truth r s2 = (s3, .ok false) → nsFilterNext d X M it (n + 1) s = nsFilterNext d X M it n s3) ∧
    (∀ s1 item s2 r s3, d.next it s = (s1, .ok (some item)) → resolveItem d X M item s1 = (s2, .ok r) →
      d.truth r s2 = (s3, .ok true) → nsFilterNext d X M it (n + 1) s = (s3, .ok (some r)))) ∧
  (∀ it n acc, (∀ s1 e, nsFilterNext d X M it (n + 1) s = (s1, .error e) → e.isA "StopIteration" →
      nsCollect d X M it (n + 1) acc s = (s1, .ok acc)) ∧
    (∀ s1 e, nsFilterNext d X M it (n + 1) s = (s1, .error e) → e.isA "StopIteration" = false →
      nsCollect d X M it (n + 1) acc s = (s1, .error e)) ∧
    (∀ s1 v, nsFilterNext d X M it (n + 1) s = (s1, .ok (some v)) →
      nsCollect d X M it (n + 1) acc s = nsCollect d X M it n (acc ++ [v]) s1)) ∧
  isInfixU (u "NamespacePath") (u "_NamespacePath(['/x'])") = true ∧
  isInfixU (u "NamespacePath") (u "['/x']") = false

theorem nsInitRules_proven : NsInitRules (S := S) (O := O) := by
  intro d X M fuel np s
  refine ⟨fun s1 e h => ?_, fun s1 t h ht => ?_, fun s1 t s2 e h ht h2 => ?_,
    fun s1 t s2 it h ht h2 => ?_, fun it n => ⟨fun s1 h => ?_, fun s1 e h => ?_, fun s1 t h => ?_,
      fun s1 item s2 r s3 h h2 h3 => ?_, fun s1 item s2 r s3 h h2 h3 => ?_⟩,
    fun it n acc => ⟨fun s1 e h he => ?_, fun s1 e h he => ?_, fun s1 v h => ?_⟩, by decide, by decide⟩
  · simp [nsReaderInit, h]
  · simp [nsReaderInit, h, ht]
  · simp [nsReaderInit, h, ht, h2]
  · simp only [nsReaderInit, RE.bind_apply, h, ht, h2, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
  · simp [nsFilterNext, h]
  · simp [nsFilterNext, h]
  · simp [nsFilterNext, h, resolveItem]
  · simp [nsFilterNext, h, h2, h3]
  · simp [nsFilterNext, h, h2, h3]
  · simp [nsCollect, pyNext, catchC, h, he]
  · simp [nsCollect, pyNext, catchC, h, he]
  · simp [nsCollect, pyNext, catchC, h]

/-! ### `remove_duplicates`: `OrderedDict.fromkeys` and its iterator -/

/-- `remove_duplicates(items)` (`readers.py:17-18`) and the C code under it. Branches, each with
its clause:
`remove_duplicates`: `iter(items)` raising (1); else `fromkeys` over its `next` (2).
The source's `next` (`PyIter_NextItem`): an end or a `StopIteration` is the end (3), another
exception propagates (4), an item (5).
`fromkeys`' loop: the end returns the dict (6); the source raising (7); an item set (8).
`od[key] = None`: `__hash__` raising (9); the dict insertion raising (10); then the node: added
(11), or its failure undone by a lookup that raises (12), finds nothing (13: `KeyError(key)`), or
finds the entry (14: the first exception).
The dict insertion: the empty dict takes the key without a lookup (15); a lookup raising (16), a
key found (17: nothing changes), a new key appended at its first empty slot after the unicode-to-
general conversion and growth (18).
The lookup's probe: an empty slot (19: not found); an occupied slot whose check raises (20), holds
(21: that entry), fails (22: the next slot of the probe sequence, `perturb >>= 5`,
`i = (5i + perturb + 1) mod size`). The check: an exact `str` key in a unicode table is identity
or equal hash and text, without user code (23); another key in a unicode table compares only on
an equal hash (24, 25); in a general table identity first (26), then an equal hash and `==` (27),
a different hash is no match (28).
The node: `fast_nodes` already holding one at the key's index (29: nothing added), else appended
(30). The index: a changed keys object re-indexes every node first (31).
The iterator: no current key is the end (32); `__hash__` raising (33); no node at the index (34:
`KeyError(key)`); the key, with the next node's key as the new current one (35). Last, a probe
step and `(size_t)-2` computed (36). -/
def RemoveDupRules : Prop :=
  ∀ (d : D S O) (M : MX S O) (s : S),
  (∀ fuel items s1 e, d.iter items s = (s1, .error e) → removeDuplicates d M fuel items s = (s1, .error e)) ∧
  (∀ fuel items s1 it, d.iter items s = (s1, .ok it) →
    removeDuplicates d M fuel items s = removeDupsFrom d M fuel (iterStep d it) () s1) ∧
  (∀ it s1, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    iterStep d it () s = (s1, .ok none)) ∧
  (∀ it s1 e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false → iterStep d it () s = (s1, .error e)) ∧
  (∀ it s1 k, d.next it s = (s1, .ok (some k)) → iterStep d it () s = (s1, .ok (some (k, ())))) ∧
  (∀ {γ : Type} (step : γ → R S O (Option (V O × γ))) (n : Nat) (g : γ) (od : OD O),
    (∀ s1, step g s = (s1, .ok none) → fromKeysLoop d M step (n + 1) g od s = (s1, .ok od)) ∧
    (∀ s1 e, step g s = (s1, .error e) → fromKeysLoop d M step (n + 1) g od s = (s1, .error e)) ∧
    (∀ s1 k g1, step g s = (s1, .ok (some (k, g1))) →
      fromKeysLoop d M step (n + 1) g od s = (do
        let od1 ← odSetItem d M od k
        fromKeysLoop d M step n g1 od1) s1)) ∧
  (∀ od k,
    (∀ s1 e, M.hash k s = (s1, .error e) → odSetItem d M od k s = (s1, .error e)) ∧
    (∀ s1 h s2 e, M.hash k s = (s1, .ok h) → dictSetItem d M od.dk k h s1 = (s2, .error e) →
      odSetItem d M od k s = (s2, .error e)) ∧
    (∀ s1 h s2 dk s3 od2, M.hash k s = (s1, .ok h) → dictSetItem d M od.dk k h s1 = (s2, .ok dk) →
      odAddNewNode d M { od with dk := dk } k h s2 = (s3, .ok od2) → odSetItem d M od k s = (s3, .ok od2)) ∧
    (∀ s1 h s2 dk s3 e, M.hash k s = (s1, .ok h) → dictSetItem d M od.dk k h s1 = (s2, .ok dk) →
      odAddNewNode d M { od with dk := dk } k h s2 = (s3, .error e) →
      (∀ s4 e2, dictLookup d M dk k h s3 = (s4, .error e2) → odSetItem d M od k s = (s4, .error e2)) ∧
      (∀ s4, dictLookup d M dk k h s3 = (s4, .ok none) →
        odSetItem d M od k s = (s4, .error (mkEA "KeyError" [k]))) ∧
      (∀ s4 i, dictLookup d M dk k h s3 = (s4, .ok (some i)) → odSetItem d M od k s = (s4, .error e)))) ∧
  (∀ (dk : DK O) k h,
    (dk.ver = 0 → dictSetItem d M dk k h s =
      (s, .ok { ents := [(k, h)], idx := updF (fun _ => none) (sizeT h % 8) (some 0), log2 := 3,
                uni := isExactStr k, ver := 1 })) ∧
    (dk.ver ≠ 0 → ∀ s1 e, dictLookup d M dk k h s = (s1, .error e) → dictSetItem d M dk k h s = (s1, .error e)) ∧
    (dk.ver ≠ 0 → ∀ s1 i, dictLookup d M dk k h s = (s1, .ok (some i)) → dictSetItem d M dk k h s = (s1, .ok dk)) ∧
    (dk.ver ≠ 0 → ∀ s1, dictLookup d M dk k h s = (s1, .ok none) →
      dictSetItem d M dk k h s = (s1, .ok (
        let dk1 := if dk.uni ∧ !isExactStr k then dk.resize (calcLog2 (3 * dk.ents.length)) false else dk
        let dk2 := if dk1.usable ≤ 0 then dk1.resize (calcLog2 (3 * dk1.ents.length)) true else dk1
        dk2.append k h)))) ∧
  (∀ (dk : DK O) k h n i p,
    (dk.idx i = none → lookupProbe d M dk k h (n + 1) i p s = (s, .ok none)) ∧
    (∀ ix e eh, dk.idx i = some ix → dk.ents[ix]? = some (e, eh) →
      (∀ s1 err, checkEntry d M dk.uni k h e eh s = (s1, .error err) →
        lookupProbe d M dk k h (n + 1) i p s = (s1, .error err)) ∧
      (∀ s1, checkEntry d M dk.uni k h e eh s = (s1, .ok true) →
        lookupProbe d M dk k h (n + 1) i p s = (s1, .ok (some ix))) ∧
      (∀ s1, checkEntry d M dk.uni k h e eh s = (s1, .ok false) →
        lookupProbe d M dk k h (n + 1) i p s =
          lookupProbe d M dk k h n ((5 * i + p / 32 + 1) % 2 ^ dk.log2) (p / 32) s1))) ∧
  (∀ h e eh t, checkEntry d M true (.str t) h e eh s = (s, .ok (M.isId e (.str t) || (eh == h && strEqV e (.str t))))) ∧
  (∀ k h e eh, isExactStr k = false → eh ≠ h → checkEntry d M true k h e eh s = (s, .ok false)) ∧
  (∀ k h e, isExactStr k = false → checkEntry d M true k h e h s = eqNoId d e k s) ∧
  (∀ k h e eh, M.isId e k = true → checkEntry d M false k h e eh s = (s, .ok true)) ∧
  (∀ k h e, M.isId e k = false → checkEntry d M false k h e h s = eqNoId d e k s) ∧
  (∀ k h e eh, M.isId e k = false → eh ≠ h → checkEntry d M false k h e eh s = (s, .ok false)) ∧
  (∀ od k h s1 i od1, odGetIndex d M od k h s = (s1, .ok (i, od1)) →
    (∀ j, od1.fast i = some j → odAddNewNode d M od k h s = (s1, .ok od1)) ∧
    (od1.fast i = none → odAddNewNode d M od k h s =
      (s1, .ok { od1 with nodes := od1.nodes ++ [(k, h)], fast := updF od1.fast i (some od1.nodes.length) }))) ∧
  (∀ (od : OD O) k h, (od.sentinel ≠ some od.dk.ver ∨ od.fastSize ≠ 2 ^ od.dk.log2) →
    odGetIndex d M od k h s = (do
      let od1 ← odResize d M od
      let i ← rawIndex d M od1.dk k h
      pure (i, od1)) s) ∧
  (∀ od, odIterNext d M (od, none) s = (s, .ok none)) ∧
  (∀ (od : OD O) cur, od.nodes ≠ [] →
    (∀ s1 e, M.hash cur s = (s1, .error e) → odIterNext d M (od, some cur) s = (s1, .error e)) ∧
    (∀ s1 h s2 i od1, M.hash cur s = (s1, .ok h) → odGetIndex d M od cur h s1 = (s2, .ok (i, od1)) →
      (od1.fast i = none → odIterNext d M (od, some cur) s = (s2, .error (mkEA "KeyError" [cur]))) ∧
      (∀ j, od1.fast i = some j → odIterNext d M (od, some cur) s =
        (s2, .ok (some (cur, (od1, (od1.nodes[j + 1]?).map (·.1)))))))) ∧
  probeStep 3 6 (2 ^ 64 - 2) = (6, 576460752303423487) ∧ sizeT (-2) = 2 ^ 64 - 2

theorem removeDupRules_proven : RemoveDupRules (S := S) (O := O) := by
  intro d M s
  refine ⟨fun fuel items s1 e h => by simp [removeDuplicates, h],
    fun fuel items s1 it h => by simp [removeDuplicates, h], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro it s1 h
    rcases h with h | ⟨e, h, he⟩
    · simp [iterStep, pyNext, catchC, h]
    · simp [iterStep, pyNext, catchC, h, he]
  · intro it s1 e h he; simp [iterStep, pyNext, catchC, h, he]
  · intro it s1 k h; simp [iterStep, pyNext, catchC, h]
  · intro γ step n g od
    exact ⟨fun s1 h => by simp [fromKeysLoop, h], fun s1 e h => by simp [fromKeysLoop, h],
      fun s1 k g1 h => by simp [fromKeysLoop, h]⟩
  · intro od k
    refine ⟨fun s1 e h => ?_, fun s1 h s2 e h1 h2 => ?_, fun s1 h s2 dk s3 od2 h1 h2 h3 => ?_,
      fun s1 h s2 dk s3 e h1 h2 h3 => ⟨fun s4 e2 h4 => ?_, fun s4 h4 => ?_, fun s4 i h4 => ?_⟩⟩
    · simp [odSetItem, h]
    · simp [odSetItem, h1, h2]
    · simp [odSetItem, h1, h2, h3]
    all_goals simp [odSetItem, h1, h2, h3, h4]
  · intro dk k h
    refine ⟨fun h0 => by simp [dictSetItem, h0], fun h0 s1 e hl => by simp [dictSetItem, h0, hl],
      fun h0 s1 i hl => by simp [dictSetItem, h0, hl], fun h0 s1 hl => ?_⟩
    simp only [dictSetItem, h0, ↓reduceIte, RE.bind_apply, hl]
    rfl
  · intro dk k h n i p
    refine ⟨fun hi => by simp [lookupProbe, hi], fun ix e eh hi he => ⟨fun s1 err hc => ?_,
      fun s1 hc => ?_, fun s1 hc => ?_⟩⟩
    · simp [lookupProbe, hi, he, hc]
    · simp [lookupProbe, hi, he, hc]
    · simp [lookupProbe, hi, he, hc, probeStep]
  · intro h e eh t; simp [checkEntry, isExactStr]
  · intro k h e eh hk hne; simp [checkEntry, hk, hne]
  · intro k h e hk; simp [checkEntry, hk]
  · intro k h e eh hi; simp [checkEntry, hi]
  · intro k h e hi; simp [checkEntry, hi]
  · intro k h e eh hi hne; simp [checkEntry, hi, hne]
  · intro od k h s1 i od1 hg
    exact ⟨fun j hj => by simp [odAddNewNode, hg, hj], fun hj => by simp [odAddNewNode, hg, hj]⟩
  · intro od k h hc
    simp only [odGetIndex, RE.bind_apply, hc, ↓reduceIte]
  · intro od; simp [odIterNext]
  · intro od cur hne
    refine ⟨fun s1 e h => ?_, fun s1 h s2 i od1 h1 h2 => ⟨fun hf => ?_, fun j hf => ?_⟩⟩
    · simp [odIterNext, hne, h]
    · simp [odIterNext, hne, h1, h2, hf]
    · simp [odIterNext, hne, h1, h2, hf]

/-! ### `MultiplexedPath.__init__` -/

/-- `MultiplexedPath(*paths)`, `readers.py:71-77`. Branches: `remove_duplicates(paths)` raising
(1, a `__hash__` or `__eq__` of a path); the `list(map(_ensure_traversable, ...))` raising (2);
no path left (3: `FileNotFoundError`, nothing called on a path); `all(... is_dir())` raising (4),
true (5: the instance over the converted, de-duplicated paths), false (6: `NotADirectoryError`).
The `map` loop: the iterator's end (7) or a `StopIteration` from it (8) ends the list; another
exception propagates (9); `_ensure_traversable` raising `StopIteration` also ends the list (10:
`list_extend` sees the end of `map`), another exception propagates (11); a converted path is
appended in order (12). `all`: no paths (13: true); `is_dir()` raising `StopIteration` (14:
`RuntimeError`, PEP 479), raising another exception (15); its truth raising (16), true (17: the
next path), false (18: false, later paths not called). -/
def MplexInitRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (M : MX S O) (fuel : Nat) (s : S),
  (∀ paths s1 e, removeDupsFrom d M fuel tupleStep paths s = (s1, .error e) →
    mplexInit d X M fuel paths s = (s1, .error e)) ∧
  (∀ paths s1 it s2 e, removeDupsFrom d M fuel tupleStep paths s = (s1, .ok it) →
    mapEnsureLoop d X M fuel it [] s1 = (s2, .error e) → mplexInit d X M fuel paths s = (s2, .error e)) ∧
  (∀ paths s1 it s2, removeDupsFrom d M fuel tupleStep paths s = (s1, .ok it) →
    mapEnsureLoop d X M fuel it [] s1 = (s2, .ok []) →
    mplexInit d X M fuel paths s = (s2, .error (mkE "FileNotFoundError" mplexEmptyMsg))) ∧
  (∀ paths s1 it s2 p ps, removeDupsFrom d M fuel tupleStep paths s = (s1, .ok it) →
    mapEnsureLoop d X M fuel it [] s1 = (s2, .ok (p :: ps)) →
    (∀ s3 e, allIsDir d (p :: ps) s2 = (s3, .error e) → mplexInit d X M fuel paths s = (s3, .error e)) ∧
    (∀ s3, allIsDir d (p :: ps) s2 = (s3, .ok true) → mplexInit d X M fuel paths s = (s3, .ok (.mplex (p :: ps)))) ∧
    (∀ s3, allIsDir d (p :: ps) s2 = (s3, .ok false) →
      mplexInit d X M fuel paths s = (s3, .error (mkE "NotADirectoryError" mplexNotDirMsg)))) ∧
  (∀ n it acc,
    (∀ s1, odIterNext d M it s = (s1, .ok none) → mapEnsureLoop d X M (n + 1) it acc s = (s1, .ok acc)) ∧
    (∀ s1 e, odIterNext d M it s = (s1, .error e) → e.isA "StopIteration" →
      mapEnsureLoop d X M (n + 1) it acc s = (s1, .ok acc)) ∧
    (∀ s1 e, odIterNext d M it s = (s1, .error e) → e.isA "StopIteration" = false →
      mapEnsureLoop d X M (n + 1) it acc s = (s1, .error e)) ∧
    (∀ s1 k it1, odIterNext d M it s = (s1, .ok (some (k, it1))) →
      (∀ s2 e, ensureTraversable d X k s1 = (s2, .error e) → e.isA "StopIteration" →
        mapEnsureLoop d X M (n + 1) it acc s = (s2, .ok acc)) ∧
      (∀ s2 e, ensureTraversable d X k s1 = (s2, .error e) → e.isA "StopIteration" = false →
        mapEnsureLoop d X M (n + 1) it acc s = (s2, .error e)) ∧
      (∀ s2 v, ensureTraversable d X k s1 = (s2, .ok v) →
        mapEnsureLoop d X M (n + 1) it acc s = mapEnsureLoop d X M n it1 (acc ++ [v]) s2))) ∧
  allIsDir d [] s = (s, .ok true) ∧
  (∀ p ps,
    (∀ s1 e, callm d p "is_dir" [] [] s = (s1, .error e) → e.isA "StopIteration" →
      allIsDir d (p :: ps) s = (s1, .error (mkE "RuntimeError" "generator raised StopIteration"))) ∧
    (∀ s1 e, callm d p "is_dir" [] [] s = (s1, .error e) → e.isA "StopIteration" = false →
      allIsDir d (p :: ps) s = (s1, .error e)) ∧
    (∀ s1 r, callm d p "is_dir" [] [] s = (s1, .ok r) →
      (∀ s2 e, d.truth r s1 = (s2, .error e) → allIsDir d (p :: ps) s = (s2, .error e)) ∧
      (∀ s2, d.truth r s1 = (s2, .ok true) → allIsDir d (p :: ps) s = allIsDir d ps s2) ∧
      (∀ s2, d.truth r s1 = (s2, .ok false) → allIsDir d (p :: ps) s = (s2, .ok false)))) ∧
  mplexEmptyMsg = "MultiplexedPath must contain at least one path" ∧
  mplexNotDirMsg = "MultiplexedPath only supports directories"

theorem mplexInitRules_proven : MplexInitRules (S := S) (O := O) := by
  intro d X M fuel s
  refine ⟨fun paths s1 e h => by simp [mplexInit, h],
    fun paths s1 it s2 e h h2 => by simp [mplexInit, h, h2],
    fun paths s1 it s2 h h2 => by simp [mplexInit, h, h2],
    fun paths s1 it s2 p ps h h2 => ⟨fun s3 e h3 => by simp [mplexInit, h, h2, h3],
      fun s3 h3 => by simp [mplexInit, h, h2, h3], fun s3 h3 => by simp [mplexInit, h, h2, h3]⟩,
    fun n it acc => ⟨fun s1 h => ?_, fun s1 e h he => ?_, fun s1 e h he => ?_,
      fun s1 k it1 h => ⟨fun s2 e h2 he => ?_, fun s2 e h2 he => ?_, fun s2 v h2 => ?_⟩⟩,
    by simp [allIsDir], fun p ps => ⟨fun s1 e h he => ?_, fun s1 e h he => ?_,
      fun s1 r h => ⟨fun s2 e h2 => ?_, fun s2 h2 => ?_, fun s2 h2 => ?_⟩⟩, rfl, rfl⟩
  · simp [mapEnsureLoop, pyNext, catchC, h]
  · simp [mapEnsureLoop, pyNext, catchC, h, he]
  · simp [mapEnsureLoop, pyNext, catchC, h, he]
  · simp [mapEnsureLoop, pyNext, catchC, h, h2, he]
  · simp [mapEnsureLoop, pyNext, catchC, h, h2, he]
  · simp [mapEnsureLoop, pyNext, catchC, h, h2]
  · simp [allIsDir, genGuard, catchC, h, he]
  · simp [allIsDir, genGuard, catchC, h, he]
  · simp [allIsDir, genGuard, catchC, h, h2]
  · simp [allIsDir, genGuard, catchC, h, h2]
  · simp [allIsDir, genGuard, catchC, h, h2]

/-! ### `itertools.tee` and `MultiplexedPath._follow` -/

/-- `MultiplexedPath._follow(children)`, `readers.py:105-122`, over the `_grouper`'s `next`.
Branches (the three `tee` iterators share one buffer, starting empty): `only(one_dir)` returning
(1: that child); raising anything but `ValueError` (2: propagates); raising `ValueError` (two
children, or a `ValueError` subclass from a child's `repr`), then `cls(*subdirs)` re-reading the
children from the start: returning (3: the `MultiplexedPath` of them), raising anything but
`NotADirectoryError` (4: propagates), raising `NotADirectoryError`, then `next(one_file)` from the
start: a child (5: returned), the end (6: `StopIteration()`), raising (7). The `tee` iterator
`j`: a value already read by another iterator (8: returned without reading, position advanced);
else the source: its end or `StopIteration` (9: the end, nothing stored), another exception
(10), a value (11: stored and returned). `tuple(subdirs)`: the end (12), an exception (13:
propagates), a value (14: appended). -/
def FollowRules : Prop :=
  ∀ {σ : Type} (d : D S O) (X : Ext S O) (M : MX S O) (fuel : Nat) (pull : R (S × σ) O (Option (V O)))
    (p : S × σ),
  let A : R ((S × σ) × Tee O) O (V O) := onlyBody (teeNext pull 1) (fun v => lift2 (d.repr v))
    (fun v => lift2 (d.truth v)) (fun v => lift2 (M.raiseObj v)) .none .none
  let B : R ((S × σ) × Tee O) O (V O) := do
    let items ← teeDrain pull 0 fuel []
    lift2 (mplexInit d X M fuel items)
  (∀ q t v, A (p, {}) = ((q, t), .ok v) → follow d X M fuel pull p = (q, .ok v)) ∧
  (∀ q t e, A (p, {}) = ((q, t), .error e) → e.isA "ValueError" = false →
    follow d X M fuel pull p = (q, .error e)) ∧
  (∀ q t e, A (p, {}) = ((q, t), .error e) → e.isA "ValueError" →
    (∀ q2 t2 v, B (q, t) = ((q2, t2), .ok v) → follow d X M fuel pull p = (q2, .ok v)) ∧
    (∀ q2 t2 e2, B (q, t) = ((q2, t2), .error e2) → e2.isA "NotADirectoryError" = false →
      follow d X M fuel pull p = (q2, .error e2)) ∧
    (∀ q2 t2 e2, B (q, t) = ((q2, t2), .error e2) → e2.isA "NotADirectoryError" →
      (∀ q3 t3 v, teeNext pull 2 (q2, t2) = ((q3, t3), .ok (some v)) → follow d X M fuel pull p = (q3, .ok v)) ∧
      (∀ q3 t3, teeNext pull 2 (q2, t2) = ((q3, t3), .ok none) →
        follow d X M fuel pull p = (q3, .error (mkE0 "StopIteration"))) ∧
      (∀ q3 t3 e3, teeNext pull 2 (q2, t2) = ((q3, t3), .error e3) →
        follow d X M fuel pull p = (q3, .error e3)))) ∧
  (∀ (t : Tee O) j q,
    (∀ v, t.buf[t.idx j]? = some v → teeNext pull j (q, t) = ((q, t.setIdx j (t.idx j + 1)), .ok (some v))) ∧
    (t.buf[t.idx j]? = none →
      (∀ q1, (pull q = (q1, .ok none) ∨ ∃ e : PE O, pull q = (q1, .error e) ∧ e.isA "StopIteration") →
        teeNext pull j (q, t) = ((q1, t), .ok none)) ∧
      (∀ q1 e, pull q = (q1, .error e) → e.isA "StopIteration" = false →
        teeNext pull j (q, t) = ((q1, t), .error e)) ∧
      (∀ q1 v, pull q = (q1, .ok (some v)) →
        teeNext pull j (q, t) = ((q1, { t with buf := t.buf ++ [v] }.setIdx j (t.idx j + 1)), .ok (some v))))) ∧
  (∀ j n acc (x : (S × σ) × Tee O),
    (∀ y, teeNext pull j x = (y, .ok none) → teeDrain pull j (n + 1) acc x = (y, .ok acc)) ∧
    (∀ y e, teeNext pull j x = (y, .error e) → e.isA "StopIteration" = false →
      teeDrain pull j (n + 1) acc x = (y, .error e)) ∧
    (∀ y v, teeNext pull j x = (y, .ok (some v)) → teeDrain pull j (n + 1) acc x = teeDrain pull j n (acc ++ [v]) y))

theorem followRules_proven : FollowRules (S := S) (O := O) := by
  intro σ d X M fuel pull p A B
  refine ⟨fun q t v h => ?_, fun q t e h he => ?_, fun q t e h he => ⟨fun q2 t2 v h2 => ?_,
    fun q2 t2 e2 h2 he2 => ?_, fun q2 t2 e2 h2 he2 => ⟨fun q3 t3 v h3 => ?_, fun q3 t3 h3 => ?_,
      fun q3 t3 e3 h3 => ?_⟩⟩, fun t j q => ⟨fun v hb => ?_, fun hb => ⟨fun q1 hp => ?_,
      fun q1 e hp he => ?_, fun q1 v hp => ?_⟩⟩, fun j n acc x => ⟨fun y h => ?_, fun y e h he => ?_,
      fun y v h => ?_⟩⟩
  · simp only [follow, runTee, catchC, RE.catchIf_apply]; simp only [A] at h; simp [h]
  · simp only [follow, runTee, catchC, RE.catchIf_apply]; simp only [A] at h; simp [h, he]
  · simp only [follow, runTee, catchC, RE.catchIf_apply]; simp only [A] at h; simp only [B, RE.bind_apply] at h2
    simp [h, he, h2]
  · simp only [follow, runTee, catchC, RE.catchIf_apply]; simp only [A] at h; simp only [B, RE.bind_apply] at h2
    simp [h, he, h2, he2]
  · simp only [follow, runTee, catchC, RE.catchIf_apply]; simp only [A] at h; simp only [B, RE.bind_apply] at h2
    simp [h, he, h2, he2, h3]
  · simp only [follow, runTee, catchC, RE.catchIf_apply]; simp only [A] at h; simp only [B, RE.bind_apply] at h2
    simp [h, he, h2, he2, h3]
  · simp only [follow, runTee, catchC, RE.catchIf_apply]; simp only [A] at h; simp only [B, RE.bind_apply] at h2
    simp [h, he, h2, he2, h3]
  · simp [teeNext, hb]
  · rcases hp with hp | ⟨e, hp, he⟩
    · simp [teeNext, hb, pyNext, catchC, hp]
    · simp [teeNext, hb, pyNext, catchC, hp, he]
  · simp [teeNext, hb, pyNext, catchC, hp, he]
  · simp [teeNext, hb, pyNext, catchC, hp]
  · simp [teeDrain, pyNext, catchC, h]
  · simp [teeDrain, pyNext, catchC, h, he]
  · simp [teeDrain, pyNext, catchC, h]

/-! ### `MultiplexedPath.iterdir` -/

/-- `MultiplexedPath.iterdir()`, `readers.py:79-83`, and the `map`/`groupby` it returns.
Branches: the children generator per path: `path.iterdir()` or `iter()` of it raising
(`StopIteration` there is `RuntimeError`, 1-2), the items until the end, or a `StopIteration`
(3), another exception (4), an item (5); all paths' children concatenated in path order (6).
`sorted(key=by_name)`: a `child.name` raising (7); fewer than two children (8: unchanged, no
compare); all names exact `str` (9: the stable code-point sort, no user code); otherwise
`list.sort`'s comparisons (10). The sort keeps every child (11: a permutation).
`groupby_step`: no item left (12); `item.name` raising (13: the item consumed); the item and key
made current (14). `groupby.__next__`'s loop: no current value and no step (15: end), a step
(16); a current value with no target (17: a new group of its key); its key compared to the
target: raising (18), equal (19: the next item), different (20: a new group).
`_grouper.__next__`: a later group made current (21: this one ends); a step needed and none
(22); the current key compared with the group's: raising (23), equal (24: the value, consumed),
different (25: the end). The `map`'s `next`: the `groupby` ending (26, a `StopIteration` too),
raising (27), a group followed (28: `_follow` over that group's `_grouper`). -/
def IterdirRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (M : MX S O) (fuel : Nat) (s : S),
  (∀ paths s1 xs s2 ys, mpChildren d fuel paths s = (s1, .ok xs) → sortByName d M xs s1 = (s2, .ok ys) →
    mpIterdir d M fuel paths s = (s2, .ok { rest := ys })) ∧
  mpChildren d fuel [] s = (s, .ok []) ∧
  (∀ p ps,
    (∀ s1 e, callm d p "iterdir" [] [] s = (s1, .error e) → e.isA "StopIteration" →
      mpChildren d fuel (p :: ps) s = (s1, .error (mkE "RuntimeError" "generator raised StopIteration"))) ∧
    (∀ s1 e, callm d p "iterdir" [] [] s = (s1, .error e) → e.isA "StopIteration" = false →
      mpChildren d fuel (p :: ps) s = (s1, .error e)) ∧
    (∀ s1 c s2 e, callm d p "iterdir" [] [] s = (s1, .ok c) → d.iter c s1 = (s2, .error e) →
      e.isA "StopIteration" = false → mpChildren d fuel (p :: ps) s = (s2, .error e)) ∧
    (∀ s1 c s2 it s3 xs, callm d p "iterdir" [] [] s = (s1, .ok c) → d.iter c s1 = (s2, .ok it) →
      drainIt d fuel it [] s2 = (s3, .ok xs) →
      mpChildren d fuel (p :: ps) s = (do let rest ← mpChildren d fuel ps; pure (xs ++ rest)) s3)) ∧
  (∀ n it acc,
    (∀ s1, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
      drainIt d (n + 1) it acc s = (s1, .ok acc)) ∧
    (∀ s1 e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
      drainIt d (n + 1) it acc s = (s1, .error e)) ∧
    (∀ s1 x, d.next it s = (s1, .ok (some x)) → drainIt d (n + 1) it acc s = drainIt d n it (acc ++ [x]) s1)) ∧
  (∀ items s1 e, items.mapM (fun c => d.getattr c "name") s = (s1, .error e) →
    sortByName d M items s = (s1, .error e)) ∧
  (∀ items s1 keys, items.mapM (fun c => d.getattr c "name") s = (s1, .ok keys) →
    (items.length < 2 → sortByName d M items s = (s1, .ok items)) ∧
    (¬ items.length < 2 → keys.all isExactStr → sortByName d M items s = (s1, .ok ((sortStr (keys.zip items)).map (·.2)))) ∧
    (¬ items.length < 2 → keys.all isExactStr = false → sortByName d M items s = M.sortRest (keys.zip items) s1)) ∧
  (∀ ps : List (V O × V O), (sortStr ps).Perm ps) ∧
  (∀ (g : GB O),
    (g.rest = [] → gbStep d (s, g) = ((s, g), .ok false)) ∧
    (∀ v r, g.rest = v :: r →
      (∀ s1 e, d.getattr v "name" s = (s1, .error e) → gbStep d (s, g) = ((s1, { g with rest := r }), .error e)) ∧
      (∀ s1 k, d.getattr v "name" s = (s1, .ok k) →
        gbStep d (s, g) = ((s1, { g with rest := r, curr := some (v, k) }), .ok true)))) ∧
  (∀ (g : GB O) n,
    (g.curr = none → gbStep d (s, g) = ((s, g), .ok false) → gbNextLoop d M (n + 1) (s, g) = ((s, g), .ok none)) ∧
    (g.curr = none → ∀ x, gbStep d (s, g) = (x, .ok true) → gbNextLoop d M (n + 1) (s, g) = gbNextLoop d M n x) ∧
    (∀ v ck, g.curr = some (v, ck) →
      (g.tgt = none → gbNextLoop d M (n + 1) (s, g) =
        ((s, { g with tgt := some ck, grp := g.ngrp + 1, ngrp := g.ngrp + 1 }), .ok (some (ck, g.ngrp + 1)))) ∧
      (∀ tk, g.tgt = some tk →
        (∀ s1 e, richEqB d M tk ck s = (s1, .error e) → gbNextLoop d M (n + 1) (s, g) = ((s1, g), .error e)) ∧
        (∀ s1, richEqB d M tk ck s = (s1, .ok true) → gbNextLoop d M (n + 1) (s, g) = (do
            if ← gbStep d then gbNextLoop d M n else pure none) (s1, g)) ∧
        (∀ s1, richEqB d M tk ck s = (s1, .ok false) → gbNextLoop d M (n + 1) (s, g) =
          ((s1, { g with tgt := some ck, grp := g.ngrp + 1, ngrp := g.ngrp + 1 }), .ok (some (ck, g.ngrp + 1))))))) ∧
  (∀ (g : GB O) gid tk,
    (g.grp ≠ gid → grouperNext d M gid tk (s, g) = ((s, g), .ok none)) ∧
    (g.grp = gid → g.curr = none → ∀ x, gbStep d (s, g) = (x, .ok false) → grouperNext d M gid tk (s, g) = (x, .ok none)) ∧
    (g.grp = gid → ∀ v ck, g.curr = some (v, ck) →
      (∀ s1 e, richEqB d M tk ck s = (s1, .error e) → grouperNext d M gid tk (s, g) = ((s1, g), .error e)) ∧
      (∀ s1, richEqB d M tk ck s = (s1, .ok true) → grouperNext d M gid tk (s, g) = ((s1, { g with curr := none }), .ok (some v))) ∧
      (∀ s1, richEqB d M tk ck s = (s1, .ok false) → grouperNext d M gid tk (s, g) = ((s1, g), .ok none)))) ∧
  (∀ x,
    (∀ y, (gbNext d M fuel x = (y, .ok none) ∨ ∃ e : PE O, gbNext d M fuel x = (y, .error e) ∧ e.isA "StopIteration") →
      mpIterNext d X M fuel x = (y, .ok none)) ∧
    (∀ y e, gbNext d M fuel x = (y, .error e) → e.isA "StopIteration" = false → mpIterNext d X M fuel x = (y, .error e)) ∧
    (∀ y k gid, gbNext d M fuel x = (y, .ok (some (k, gid))) →
      mpIterNext d X M fuel x = (do let r ← follow d X M fuel (grouperNext d M gid k); pure (some r)) y))

theorem insStr_perm (x : V O × V O) : ∀ l : List (V O × V O), (insStr x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insStr
    split
    · exact List.Perm.refl _
    · exact ((insStr_perm x ys).cons y).trans (List.Perm.swap x y ys)

theorem sortStr_perm (ps : List (V O × V O)) : (sortStr ps).Perm ps := by
  unfold sortStr
  suffices h : ∀ acc : List (V O × V O), (ps.foldl (fun acc x => insStr x acc) acc).Perm (ps.reverse ++ acc) by
    have h0 := h []
    simp only [List.append_nil] at h0
    exact h0.trans (List.reverse_perm ps)
  induction ps with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (ih (insStr x acc)).trans (List.Perm.append_left _ (insStr_perm x acc))

theorem iterdirRules_proven : IterdirRules (S := S) (O := O) := by
  intro d X M fuel s
  refine ⟨fun paths s1 xs s2 ys h h2 => by simp [mpIterdir, h, h2], by simp [mpChildren],
    fun p ps => ⟨fun s1 e h he => ?_, fun s1 e h he => ?_, fun s1 c s2 e h h2 he => ?_,
      fun s1 c s2 it s3 xs h h2 h3 => ?_⟩,
    fun n it acc => ⟨fun s1 h => ?_, fun s1 e h he => ?_, fun s1 x h => ?_⟩,
    fun items s1 e h => by simp [sortByName, h],
    fun items s1 keys h => ⟨fun hl => by simp [sortByName, h, hl],
      fun hl ha => by simp only [sortByName, RE.bind_apply, h, hl, ha, ↓reduceIte]; rfl,
      fun hl ha => by simp only [sortByName, RE.bind_apply, h, hl, ha, ↓reduceIte, Bool.false_eq_true]⟩,
    sortStr_perm, fun g => ⟨fun hr => ?_, fun v r hr => ⟨fun s1 e h => ?_, fun s1 k h => ?_⟩⟩,
    fun g n => ⟨fun hc hs => ?_, fun hc x hs => ?_, fun v ck hc => ⟨fun ht => ?_, fun tk ht =>
      ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 h => ?_⟩⟩⟩,
    fun g gid tk => ⟨fun hg => ?_, fun hg hc x hs => ?_, fun hg v ck hc => ⟨fun s1 e h => ?_,
      fun s1 h => ?_, fun s1 h => ?_⟩⟩,
    fun x => ⟨fun y h => ?_, fun y e h he => ?_, fun y k gid h => ?_⟩⟩
  · simp [mpChildren, genGuard, catchC, h, he]
  · simp [mpChildren, genGuard, catchC, h, he]
  · simp [mpChildren, genGuard, catchC, h, h2, he]
  · simp [mpChildren, genGuard, catchC, h, h2, h3]
  · rcases h with h | ⟨e, h, he⟩
    · simp [drainIt, pyNext, catchC, h]
    · simp [drainIt, pyNext, catchC, h, he]
  · simp [drainIt, pyNext, catchC, h, he]
  · simp [drainIt, pyNext, catchC, h]
  · simp [gbStep, hr]
  · simp [gbStep, hr, h]
  · simp [gbStep, hr, h]
  · simp only [gbNextLoop, RE.bind_apply, RE.getL_apply, hc]; simp [hs]
  · simp only [gbNextLoop, RE.bind_apply, RE.getL_apply, hc]; simp [hs]
  · simp [gbNextLoop, hc, ht]
  · simp [gbNextLoop, hc, ht, h]
  · simp [gbNextLoop, hc, ht, h]
  · simp [gbNextLoop, hc, ht, h]
  · simp [grouperNext, hg]
  · simp only [grouperNext, RE.bind_apply, RE.getL_apply, hg, hc]; simp [hs]
  · simp [grouperNext, hg, hc, h]
  · simp [grouperNext, hg, hc, h]
  · simp [grouperNext, hg, hc, h]
  · rcases h with h | ⟨e, h, he⟩
    · simp [mpIterNext, pyNext, catchC, h]
    · simp [mpIterNext, pyNext, catchC, h, he]
  · simp [mpIterNext, pyNext, catchC, h, he]
  · simp [mpIterNext, pyNext, catchC, h]

end PyLean.ImportSys.Rsrc
