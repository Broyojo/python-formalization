import PyLean.ImportSys.MetaTextProps2
import PyLean.ImportSys.MetaHelpers

/-!
Properties of `importlib.metadata`'s bodies over the dispatcher (CPython 3.15.2): for every
dispatcher `d`, externals `M`, `X` and state. Each docstring lists the branches, `try`s and raises
of the body and the clause that fixes each.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### `Sectioned`, `extras` -/

/-- `Sectioned.read(text, filter_)` (`__init__.py:124-133`), per stripped line (`readLoop`): the
end (1); the filter raising `StopIteration` ends the `filter` and so the loop (2); raising
anything else propagates (3); rejecting the line skips it (4); a kept `[...]` line names the
section and is not yielded (5); another kept line is `Pair(name, line)` (6); `filter_=None`
keeps exactly the non-empty lines (7). `Sectioned.valid` (`:135-137`): the empty line itself (8),
`False` for a comment (9), `True` otherwise (10). `section_pairs` (`:116-122`): lines before the
first section are dropped before parsing (11), and the first `Pair.parse` failure propagates
(12). `findall(r'\w+')` (`extras`, `:235-237`): one word is itself (13), a text without word
characters gives nothing (14), every result is a non-empty word (15). -/
def SectionRules : Prop :=
  (∀ (d : D S O) filt name acc (s : S), readLoop d filt [] name acc s = (s, .ok acc)) ∧
  (∀ (d : D S O) f l ls name acc (s s1 : S) (e : PE O), d.call f [.str (stripS l)] [] s = (s1, .error e) →
    e.isA "StopIteration" = true → readLoop d (some f) (l :: ls) name acc s = (s1, .ok acc)) ∧
  (∀ (d : D S O) f l ls name acc (s s1 : S) (e : PE O), d.call f [.str (stripS l)] [] s = (s1, .error e) →
    e.isA "StopIteration" = false → readLoop d (some f) (l :: ls) name acc s = (s1, .error e)) ∧
  (∀ (d : D S O) f l ls name acc (s s1 s2 : S) r, d.call f [.str (stripS l)] [] s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok false) → readLoop d (some f) (l :: ls) name acc s = readLoop d (some f) ls name acc s2) ∧
  (∀ (d : D S O) f l ls name acc (s s1 s2 : S) r, d.call f [.str (stripS l)] [] s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok true) → (u "[").isPrefixOf (stripS l) → (u "]").isPrefixOf (stripS l).reverse →
    readLoop d (some f) (l :: ls) name acc s = readLoop d (some f) ls (some (readLoop.stripBr (stripS l))) acc s2) ∧
  (∀ (d : D S O) f l ls name acc (s s1 s2 : S) r, d.call f [.str (stripS l)] [] s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok true) → ¬((u "[").isPrefixOf (stripS l) ∧ (u "]").isPrefixOf (stripS l).reverse) →
    readLoop d (some f) (l :: ls) name acc s = readLoop d (some f) ls name (acc ++ [⟨name, stripS l⟩]) s2) ∧
  (∀ (d : D S O) l ls name acc (s : S), stripS l = [] → readLoop d none (l :: ls) name acc s = readLoop d none ls name acc s) ∧
  validV (O := O) [] = .str [] ∧
  (∀ t : UStr, validV (O := O) (35 :: t) = .bool false) ∧
  (∀ c t, c ≠ 35 → validV (O := O) (c :: t) = .bool true) ∧
  (∀ l ls acc, stripS l ≠ [] → (35 :: []).isPrefixOf (stripS l) = false →
    ¬((u "[").isPrefixOf (stripS l) ∧ (u "]").isPrefixOf (stripS l).reverse) →
    readValid (l :: ls) none acc = readValid ls none (acc ++ [⟨none, stripS l⟩])) ∧
  (∀ (n v : UStr) (ps : List (UStr × UStr)) (e : PE O), pairParse v = .error e →
    (((n, v) :: ps).mapM fun (n, v) => do let (a, b) ← pairParse (O := O) v; pure (n, a, b)) = .error e) ∧
  (∀ w : UStr, w ≠ [] → (∀ c ∈ w, isWordCh c = true) → findWords w = [w]) ∧
  (∀ s : UStr, (∀ c ∈ s, isWordCh c = false) → findWords s = []) ∧
  (∀ s w, w ∈ findWords s → w ≠ [] ∧ ∀ c ∈ w, isWordCh c = true)

theorem takeWhile_mem_p (p : Nat → Bool) : ∀ (l : UStr) (c : Nat), c ∈ l.takeWhile p → p c = true
  | [], _, h => by simp at h
  | x :: xs, c, h => by
    unfold List.takeWhile at h
    split at h
    · simp at h; rcases h with h | h
      · subst h; assumption
      · exact takeWhile_mem_p p xs c h
    · simp at h

theorem dropWhile_head (q : Nat → Bool) : ∀ (l : UStr) x xs, l.dropWhile q = x :: xs → q x = false
  | [], _, _, h => by simp at h
  | y :: ys, x, xs, h => by
    unfold List.dropWhile at h
    split at h
    · exact dropWhile_head q ys x xs h
    · simp at h; obtain ⟨rfl, _⟩ := h; assumption

theorem runsOf_mem (p : Nat → Bool) : ∀ n (s w : UStr), w ∈ runsOf p n s → w ≠ [] ∧ ∀ c ∈ w, p c = true
  | 0, _, _, h => by simp [runsOf] at h
  | n + 1, s, w, h => by
    unfold runsOf at h
    simp only at h
    split at h
    · simp at h
    · rename_i hne
      simp only [List.mem_cons] at h
      rcases h with h | h
      · subst h
        refine ⟨?_, fun c hc => takeWhile_mem_p p _ c hc⟩
        cases hx : s.dropWhile (fun c => !p c) with
        | nil => exact absurd hx hne
        | cons x xs =>
          have hpx : p x = true := by simpa using dropWhile_head (fun c => !p c) s x xs hx
          simp [List.takeWhile, hpx]
      · exact runsOf_mem p n _ w h

theorem sectionRules_proven : SectionRules (S := S) (O := O) := by
  refine ⟨fun d filt name acc s => by simp [readLoop], ?_, ?_, ?_, ?_, ?_, ?_, by simp [validV],
    fun t => ?_, fun c t hc => ?_, fun l ls acc h1 h2 h3 => ?_, fun n v ps e h => by simp [h]; rfl,
    fun w hw hc => ?_, fun s hs => ?_, fun s w h => runsOf_mem isWordCh _ s w h⟩
  · intro d f l ls name acc s s1 e h he
    simp [readLoop, pyNext, catchC, keepLine, h, he]
  · intro d f l ls name acc s s1 e h he
    simp [readLoop, pyNext, catchC, keepLine, h, he]
  · intro d f l ls name acc s s1 s2 r h h2
    simp [readLoop, pyNext, catchC, keepLine, h, h2]
  · intro d f l ls name acc s s1 s2 r h h2 h3 h4
    simp [readLoop, pyNext, catchC, keepLine, h, h2, h3, h4]
  · intro d f l ls name acc s s1 s2 r h h2 h3
    simp only [readLoop, pyNext, catchC, keepLine, RE.bind_apply, RE.catchIf_apply, h, h2, RE.pure_apply, h3,
      ↓reduceIte]
  · intro d l ls name acc s h
    simp [readLoop, pyNext, catchC, keepLine, h]
  · simp [validV, u, List.isPrefixOf]
  · simp [validV, u, List.isPrefixOf, Ne.symm hc]
  · have hv : validKeep (stripS l) = true := by simp [validKeep, h1, u] at h2 ⊢; simpa [u] using h2
    rw [readValid.eq_2]
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [if_neg h3]
  · unfold findWords
    obtain ⟨x, xs, rfl⟩ : ∃ x xs, w = x :: xs := by cases w with | nil => exact absurd rfl hw | cons x xs => exact ⟨x, xs, rfl⟩
    have hx := hc x (by simp)
    have h1 : (x :: xs).dropWhile (fun c => !isWordCh c) = x :: xs := by simp [List.dropWhile, hx]
    simp only [List.length_cons, runsOf, h1, reduceCtorEq, ↓reduceIte]
    rw [takeWhile_all_nil _ hc, dropWhile_all_nil _ hc]
    simp [runsOf]
  · unfold findWords
    have : s.dropWhile (fun c => !isWordCh c) = [] := dropWhile_all_nil s (by simpa using hs)
    simp [runsOf, this]

/-! ### `EntryPoint` -/

/-- `EntryPoint` (`__init__.py:144-314`), per body:
`_match`/`__init__`: a `str` value that matches stores the three groups (1), one that does not is
`ValueError(msg, value)` (2), a `str` subclass is matched on its code points the same way (3; the
other values: `MetaFix.EpInitRules`); `module`/`attr`/`extras` read the cached groups (`attr`
`None` when absent, `extras` a new list of its words) (4);
`load`: `import_module` raising propagates (5), else each `getattr` of the dotted attribute's
non-empty parts in turn (6), the first raising propagating (7), no attribute giving the module (8);
`_for` stores `dist` (9); `matches`: a `dist` parameter is `ValueError` before any `getattr` (10);
per parameter `getattr` (a `StopIteration` there is `RuntimeError`) (11), `value == attr` raising
(12: a `StopIteration` ends `map`, so `all` is `True`; anything else propagates), its truth false stops with `False` (13), true goes on (14), all true is `True` (15);
`_key` is `(name, value, group)` (16); `__eq__`/`__lt__`: `other._key` (lookup and call) raising
propagates (17), else the tuple comparison with that result (18, 19); `__setattr__` always raises
`AttributeError('EntryPoint objects are immutable.')` (20); `__repr__`: the three `repr`s in
order, the first raising stopping it (21, 22); `__hash__`: `tuple.__hash__` of the key, an item's
hash raising propagating (23), equal item hashes giving equal hashes (24). -/
def EntryPointRules : Prop :=
  (∀ (M : MM S O) (n g : V O) (s : UStr) m a e (st : S), epParse s = some (m, a, e) →
    epInit M n (.str s) g st = (st, .ok { name := n, value := .str s, group := g, module := m, attr := a, extras := e })) ∧
  (∀ (M : MM S O) (n g : V O) (s : UStr) (st : S), epParse s = none →
    epInit M n (.str s) g st = (st, .error (mkEA "ValueError" [.str (u epMsg), .str s]))) ∧
  (∀ (M : MM S O) (n g : V O) (o : O) (t : UStr) (st : S), M.strSub o = some t →
    epInit M n (.obj o) g st = (st, match epParse t with
      | some (m, a, e) => .ok { name := n, value := .obj o, group := g, module := m, attr := a, extras := e }
      | none => .error (mkEA "ValueError" [.str (u epMsg), .obj o]))) ∧
  (∀ (M : MM S O) (ep : EP O) (s : S),
    epGetattr M ep "module" s = (s, .ok (.str ep.module)) ∧
    epGetattr M ep "attr" s = (s, .ok (match ep.attr with | some a => .str a | none => .none)) ∧
    epGetattr M ep "extras" s = M.mkList ((findWords (ep.extras.getD [])).map .str) s) ∧
  (∀ (d : D S O) (M : MM S O) (ep : EP O) (s s1 : S) e, M.importModule (.str ep.module) s = (s1, .error e) →
    epLoad d M ep s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) (ep : EP O) (s s1 : S) m, M.importModule (.str ep.module) s = (s1, .ok m) →
    epLoad d M ep s = getattrChain d m ((splitDot (ep.attr.getD [])).filter (· ≠ [])) s1) ∧
  (∀ (d : D S O) o p ps (s s1 : S) e, d.getattr o (toStr p) s = (s1, .error e) → getattrChain d o (p :: ps) s = (s1, .error e)) ∧
  (∀ (d : D S O) o (s : S), getattrChain d o [] s = (s, .ok o)) ∧
  (∀ (ep : EP O) dist, (epFor ep dist).dist = dist ∧ epKey (epFor ep dist) = epKey ep) ∧
  (∀ (d : D S O) (M : MM S O) ep params (s : S), params.any (·.1 == "dist") = true →
    epMatches d M ep params s = (s, .error (mkE "ValueError" distMsg))) ∧
  (∀ (d : D S O) get k v ps (s s1 : S) e, get k s = (s1, .error e) →
    matchLoop d get ((k, v) :: ps) s = (s1, .error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (d : D S O) get k v ps (s s1 s2 : S) a e, get k s = (s1, .ok a) → d.eq v a s1 = (s2, .error e) →
    matchLoop d get ((k, v) :: ps) s = if e.isA "StopIteration" then (s2, .ok true) else (s2, .error e)) ∧
  (∀ (d : D S O) get k v ps (s s1 s2 s3 : S) a r, get k s = (s1, .ok a) → d.eq v a s1 = (s2, .ok r) →
    d.truth r s2 = (s3, .ok false) → matchLoop d get ((k, v) :: ps) s = (s3, .ok false)) ∧
  (∀ (d : D S O) get k v ps (s s1 s2 s3 : S) a r, get k s = (s1, .ok a) → d.eq v a s1 = (s2, .ok r) →
    d.truth r s2 = (s3, .ok true) → matchLoop d get ((k, v) :: ps) s = matchLoop d get ps s3) ∧
  (∀ (d : D S O) get (s : S), matchLoop d get [] s = (s, .ok true)) ∧
  (∀ ep : EP O, epKey ep = .tup [ep.name, ep.value, ep.group]) ∧
  (∀ (d : D S O) (M : MM S O) ep other (s s1 : S) e, callm d other "_key" [] [] s = (s1, .error e) →
    epEq d ep other s = (s1, .error e) ∧ epLt d M ep other s = (s1, .error e)) ∧
  (∀ (d : D S O) ep other (s s1 : S) k, callm d other "_key" [] [] s = (s1, .ok k) →
    epEq d ep other s = d.eq (.tup [ep.name, ep.value, ep.group]) k s1) ∧
  (∀ (d : D S O) (M : MM S O) ep other (s s1 : S) k, callm d other "_key" [] [] s = (s1, .ok k) →
    epLt d M ep other s = M.lt (.tup [ep.name, ep.value, ep.group]) k s1) ∧
  (∀ (n v : V O) (s : S), epSetattr n v s = (s, .error (mkE "AttributeError" "EntryPoint objects are immutable."))) ∧
  (∀ (d : D S O) (ep : EP O) (s s1 : S) e, d.repr ep.name s = (s1, .error e) → epRepr d ep s = (s1, .error e)) ∧
  (∀ (d : D S O) (ep : EP O) (s s1 s2 s3 : S) a b c, d.repr ep.name s = (s1, .ok a) → d.repr ep.value s1 = (s2, .ok b) →
    d.repr ep.group s2 = (s3, .ok c) →
    epRepr d ep s = (s3, .ok (u "EntryPoint(name=" ++ a ++ u ", value=" ++ b ++ u ", group=" ++ c ++ u ")"))) ∧
  (∀ (M : MM S O) (ep : EP O) (s s1 : S) e, M.hash ep.name s = (s1, .error e) → epHash M ep s = (s1, .error e)) ∧
  (∀ (M : MM S O) (ep : EP O) (s s1 s2 s3 : S) a b c, M.hash ep.name s = (s1, .ok a) → M.hash ep.value s1 = (s2, .ok b) →
    M.hash ep.group s2 = (s3, .ok c) →
    epHash M ep s = (s3, .ok (let acc := w64 (xxStep (xxStep (xxStep xxP5 a) b) c + (3 ^^^ (xxP5 ^^^ 3527539)))
      toSigned (if acc = 2 ^ 64 - 1 then 1546275796 else acc))))

theorem entryPointRules_proven : EntryPointRules (S := S) (O := O) := by
  refine ⟨fun M n g s m a e st h => by simp [epInit, epMatch, reText, epMatchStr, h],
    fun M n g s st h => by simp [epInit, epMatch, reText, epMatchStr, h],
    fun M n g o t st h => ?_, fun M ep s => ⟨rfl, rfl, by simp [epGetattr, epExtras]⟩,
    fun d M ep s s1 e h => by simp [epLoad, h],
    fun d M ep s s1 m h => by simp [epLoad, h],
    fun d o p ps s s1 e h => by simp [getattrChain, h],
    fun d o s => rfl, fun ep dist => ⟨rfl, rfl⟩,
    fun d M ep params s h => by simp [epMatches, disallowDist, h],
    fun d get k v ps s s1 e h => ?_,
    fun d get k v ps s s1 s2 a e h h2 => by
      by_cases he : e.isA "StopIteration" = true
      · simp [matchLoop, genGuard, catchC, h, h2, he]
      · simp at he; simp [matchLoop, genGuard, catchC, h, h2, he],
    fun d get k v ps s s1 s2 s3 a r h h2 h3 => by simp [matchLoop, genGuard, catchC, h, h2, h3],
    fun d get k v ps s s1 s2 s3 a r h h2 h3 => by simp [matchLoop, genGuard, catchC, h, h2, h3],
    fun d get s => rfl, fun ep => rfl,
    fun d M ep other s s1 e h => ⟨by simp [epEq, h], by simp [epLt, h]⟩,
    fun d ep other s s1 k h => by simp [epEq, epKey, h],
    fun d M ep other s s1 k h => by simp [epLt, epKey, h],
    fun n v s => rfl,
    fun d ep s s1 e h => by simp [epRepr, h],
    fun d ep s s1 s2 s3 a b c h h2 h3 => by simp [epRepr, h, h2, h3],
    fun M ep s s1 e h => by simp [epHash, tupleHash, hashLanes, h],
    fun M ep s s1 s2 s3 a b c h h2 h3 => by simp [epHash, tupleHash, hashLanes, h, h2, h3]⟩
  · cases hp : epParse t with
    | none => simp [epInit, epMatch, reText, epMatchStr, h, hp]
    | some r => obtain ⟨m, a, e⟩ := r; simp [epInit, epMatch, reText, epMatchStr, h, hp]
  · by_cases he : e.isA "StopIteration" = true
    · simp [matchLoop, genGuard, catchC, h, he]
    · simp at he; simp [matchLoop, genGuard, catchC, h, he]

/-! ### `EntryPoints`, `PackageNotFoundError` -/

/-- `EntryPoints` (`__init__.py:317-370`) over any elements:
`select`: per element `ep.matches(**params)` raising (`StopIteration` becoming `RuntimeError`)
(1), its truth keeping or dropping the element in order (2, 3); `__getitem__`: the first
selected element (4), none selected is `KeyError(name)` (5), `select` raising propagates (6);
`names`/`groups`: an element's attribute raising propagates as it is (7), else added to the set
in order (8); `__repr__`: `EntryPoints(())`, `EntryPoints((r,))`, `EntryPoints((r1, r2, ...))`
(9, 10, 11), a `repr` raising propagating (12); `_from_text_for`: a false text has no entry
points (13), each section line parsed then constructed then bound to `dist` (14), the first
failure of either propagating (15, 16).
`PackageNotFoundError` (`:59-68`): `name` unpacks the one argument (17) or raises the unpacking
`ValueError` (18, 19); `__str__` formats it (20). -/
def EntryPointsRules : Prop :=
  (∀ (d : D S O) ep rest params (s s1 : S) e, callm d ep "matches" [] params s = (s1, .error e) →
    epsSelect d (ep :: rest) params s = (s1, .error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (d : D S O) ep rest params (s s1 s2 : S) r, callm d ep "matches" [] params s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok true) →
    epsSelect d (ep :: rest) params s = (do let tl ← epsSelect d rest params; pure (ep :: tl)) s2) ∧
  (∀ (d : D S O) ep rest params (s s1 s2 : S) r, callm d ep "matches" [] params s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok false) → epsSelect d (ep :: rest) params s = epsSelect d rest params s2) ∧
  (∀ (d : D S O) eps name (s s1 : S) x xs, epsSelect d eps [("name", name)] s = (s1, .ok (x :: xs)) →
    epsGetitem d eps name s = (s1, .ok x)) ∧
  (∀ (d : D S O) eps name (s s1 : S), epsSelect d eps [("name", name)] s = (s1, .ok []) →
    epsGetitem d eps name s = (s1, .error (mkEA "KeyError" [name]))) ∧
  (∀ (d : D S O) eps name (s s1 : S) e, epsSelect d eps [("name", name)] s = (s1, .error e) →
    e.isA "StopIteration" = false → epsGetitem d eps name s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) attr ep eps acc (s s1 : S) e, d.getattr ep attr s = (s1, .error e) →
    epsAttrSet d M attr (ep :: eps) acc s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) attr ep eps acc (s s1 : S) x, d.getattr ep attr s = (s1, .ok x) →
    epsAttrSet d M attr (ep :: eps) acc s = (do let a1 ← M.setAdd acc x; epsAttrSet d M attr eps a1) s1) ∧
  (∀ (d : D S O) cn (s : S), epsRepr d cn [] s = (s, .ok (cn ++ u "(())"))) ∧
  (∀ (d : D S O) cn x (s s1 : S) r, d.repr x s = (s1, .ok r) → epsRepr d cn [x] s = (s1, .ok (cn ++ u "(" ++ (u "(" ++ r ++ u ",)") ++ u ")"))) ∧
  (∀ (d : D S O) cn x y (s s1 s2 : S) r1 r2, d.repr x s = (s1, .ok r1) → d.repr y s1 = (s2, .ok r2) →
    epsRepr d cn [x, y] s = (s2, .ok (cn ++ u "(" ++ (u "(" ++ (r1 ++ u ", " ++ r2) ++ u ")") ++ u ")"))) ∧
  (∀ (d : D S O) cn x xs (s s1 : S) e, d.repr x s = (s1, .error e) → epsRepr d cn (x :: xs) s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) text dist (s s1 : S), d.truth text s = (s1, .ok false) →
    epsFromTextFor d M text dist s = (s1, .ok [])) ∧
  (∀ (dist : V O) n v ps a b ep, pairParse (O := O) v = .ok (a, b) → epInitStr (.str a) b (.str n) = .ok ep →
    epsFromPairs dist ((n, v) :: ps) = (do let rest ← epsFromPairs dist ps; pure (epFor ep dist :: rest))) ∧
  (∀ (dist : V O) n v ps e, pairParse v = .error e → epsFromPairs dist ((n, v) :: ps) = .error e) ∧
  (∀ (dist : V O) n v ps a b e, pairParse (O := O) v = .ok (a, b) → epInitStr (.str a) b (.str n) = .error e →
    epsFromPairs dist ((n, v) :: ps) = .error e) ∧
  (∀ (x : V O) (s : S), pnfName [x] s = (s, .ok x)) ∧
  (∀ (s : S), pnfName (O := O) [] s = (s, .error (mkE "ValueError" "not enough values to unpack (expected 1, got 0)"))) ∧
  (∀ (x y : V O) zs (s : S), pnfName (x :: y :: zs) s =
    (s, .error (mkE "ValueError" ("too many values to unpack (expected 1, got " ++ toString (zs.length + 2) ++ ")")))) ∧
  (∀ (d : D S O) (x : V O) (s s1 : S) t, d.fmt x s = (s1, .ok t) →
    pnfStr d [x] s = (s1, .ok (u "No package metadata was found for " ++ t)))

theorem entryPointsRules_proven : EntryPointsRules (S := S) (O := O) := by
  refine ⟨fun d ep rest params s s1 e h => ?_,
    fun d ep rest params s s1 s2 r h h2 => by simp [epsSelect, genGuard, catchC, h, h2],
    fun d ep rest params s s1 s2 r h h2 => by
      simp [epsSelect, genGuard, catchC, h, h2]
      generalize epsSelect d rest params s2 = x; rcases x with ⟨_, _ | _⟩ <;> rfl,
    fun d eps name s s1 x xs h => by simp [epsGetitem, catchC, h],
    fun d eps name s s1 h => by simp [epsGetitem, catchC, h, mkE0, mroOf, PE.isA],
    fun d eps name s s1 e h he => by simp [epsGetitem, catchC, h, he],
    fun d M attr ep eps acc s s1 e h => by simp [epsAttrSet, h],
    fun d M attr ep eps acc s s1 x h => by simp [epsAttrSet, h],
    fun d cn s => by simp [epsRepr, tupleRepr, reprAll]; rfl,
    fun d cn x s s1 r h => by simp [epsRepr, tupleRepr, reprAll, h],
    fun d cn x y s s1 s2 r1 r2 h h2 => by simp [epsRepr, tupleRepr, reprAll, h, h2, List.intercalate],
    fun d cn x xs s s1 e h => by simp [epsRepr, tupleRepr, reprAll, h],
    fun d M text dist s s1 h => by simp [epsFromTextFor, textLines, h, namedLines, readValid, epsFromPairs],
    fun dist n v ps a b ep h h2 => by simp only [epsFromPairs, h, bind, Except.bind, h2],
    fun dist n v ps e h => by simp only [epsFromPairs, h, bind, Except.bind],
    fun dist n v ps a b e h h2 => by simp only [epsFromPairs, h, bind, Except.bind, h2],
    fun x s => rfl, fun s => rfl, fun x y zs s => by simp [pnfName],
    fun d x s s1 t h => by simp [pnfStr, pnfName, h]⟩
  by_cases he : e.isA "StopIteration" = true
  · simp [epsSelect, genGuard, catchC, h, he]
  · simp at he; simp [epsSelect, genGuard, catchC, h, he]

end PyLean.ImportSys.Meta
