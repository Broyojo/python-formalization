import PyLean.ImportSys.MetaMsgProps
import PyLean.ImportSys.MetaDist2Props2

/-!
Failure paths of the last `importlib.metadata` rows (CPython 3.15.2): `Message.__init__`
(`_adapters.py:83-84`), `Message.__iter__` (`:87-88`), `FoldedCase.split` (`_text.py:97-99`),
`Distribution.files` (`__init__.py:583-624`), `_read_files_egginfo_installed` (`:633-659`),
`packages_distributions` (`:1147-1161`) and `_top_level_inferred` (`:1200-1206`). Each property
gives every call of the body that can raise a clause (the list is in its docstring), so a model
that catches, skips or converts an exception fails it. Also the refutation
`files_no_binding_leak_refuted`: a blank line in RECORD makes `files` raise `make_file`'s
argument-binding `TypeError`.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### `Message.__init__`, `Message.__iter__` -/

/-- The name a header pair carries: the first item of a 2-tuple. -/
def pairKey : V O → V O
  | .tup (k :: _) => k
  | v => v

def IsPair (x : V O) : Prop := ∃ k v, x = .tup [k, v]

theorem msgIterLoop_pairs (X : MX5 S O) : ∀ (xs acc : List (V O)) (s : S), (∀ x ∈ xs, IsPair x) →
    msgIterLoop X xs acc s = (s, .ok (acc ++ xs.map pairKey))
  | [], acc, s, _ => by simp [msgIterLoop]
  | x :: r, acc, s, h => by
    obtain ⟨k, v, rfl⟩ := h x (by simp)
    have ih := msgIterLoop_pairs X r (acc ++ [k]) s (fun y hy => h y (by simp [hy]))
    simp [msgIterLoop, unpack2, genGuard, catchC, ih, pairKey]

theorem dictSet_lookup (k : String) (v : V O) : ∀ dd : List (String × V O), (dictSet dd k v).lookup k = some v
  | [] => by simp [dictSet, List.lookup]
  | (a, b) :: r => by
    have ih := dictSet_lookup k v r
    by_cases hk : a = k
    · subst hk; simp [dictSet, List.lookup]
    · have hk' : (k == a) = false := by simp; exact fun h => hk h.symm
      have hk'' : (a == k) = false := by simp; exact hk
      unfold dictSet at ih ⊢
      by_cases hr : r.any (·.1 == k) = true
      · simp only [List.any_cons, hk'', Bool.false_or, hr, if_true] at ih ⊢
        simp only [List.map_cons, hk'', Bool.false_eq_true, if_false, List.lookup, hk']
        exact ih
      · simp only [Bool.not_eq_true] at hr
        simp only [List.any_cons, hk'', Bool.false_or, hr, Bool.false_eq_true, if_false] at ih ⊢
        simp only [List.cons_append, List.lookup, hk']
        exact ih

theorem repairLoop_pairs (d : D S O) (T : Ext S O) (X : MX5 S O) (it : V O) :
    ∀ (n : Nat) (acc : List (V O)) (s s' : S) (r : List (V O)),
    (∀ x ∈ acc, IsPair x) → repairLoop d T X it n acc s = (s', .ok r) → ∀ x ∈ r, IsPair x
  | 0, acc, s, s', r, _, h => by simp [repairLoop] at h
  | n + 1, acc, s, s', r, ha, h => by
    cases h1 : pyNext (d.next it) s with
    | mk s1 r1 =>
      cases r1 with
      | error e => simp [repairLoop, h1] at h
      | ok o =>
        cases o with
        | none =>
          simp [repairLoop, h1] at h
          obtain ⟨-, rfl⟩ := h
          exact ha
        | some item =>
          cases h2 : unpack2 X item s1 with
          | mk s2 r2 =>
            cases r2 with
            | error e => simp [repairLoop, h1, h2] at h
            | ok kv =>
              obtain ⟨k, v⟩ := kv
              cases h3 : redent d T X v s2 with
              | mk s3 r3 =>
                cases r3 with
                | error e => simp [repairLoop, h1, h2, h3] at h
                | ok rv =>
                  simp [repairLoop, h1, h2, h3] at h
                  refine repairLoop_pairs d T X it n (acc ++ [.tup [k, rv]]) s3 s' r ?_ h
                  intro x hx
                  simp at hx
                  rcases hx with hx | hx
                  · exact ha x hx
                  · exact ⟨k, rv, hx⟩

theorem msgRepair_pairs (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O)))
    (self : V O) (fuel : Nat) (s s' : S) (hs : List (V O)) (h : msgRepair d T X MD self fuel s = (s', .ok hs)) :
    ∀ x ∈ hs, IsPair x := by
  unfold msgRepair at h
  simp only [rdL, RE.bind_apply] at h
  cases hl : ((MD self).get s).lookup "_headers" with
  | none => simp [hl] at h
  | some hv =>
    simp only [hl, RE.pure_apply] at h
    cases h1 : d.iter hv s with
    | mk s1 r1 =>
      cases r1 with
      | error e => simp [h1] at h
      | ok it =>
        cases h2 : repairLoop d T X it fuel [] s1 with
        | mk s2 r2 =>
          cases r2 with
          | error e => simp [h1, h2] at h
          | ok pairs =>
            have hp := repairLoop_pairs d T X it fuel [] s1 s2 pairs (by simp) h2
            cases h3 : d.getattr self "_payload" s2 with
            | mk s3 r3 =>
              cases r3 with
              | error e => simp [h1, h2, h3] at h
              | ok pay =>
                cases h4 : d.truth pay s3 with
                | mk s4 r4 =>
                  cases r4 with
                  | error e => simp [h1, h2, h3, h4] at h
                  | ok b =>
                    cases b with
                    | false =>
                      simp [h1, h2, h3, h4] at h
                      obtain ⟨-, rfl⟩ := h
                      exact hp
                    | true =>
                      cases h5 : callm d self "get_payload" [] [] s4 with
                      | mk s5 r5 =>
                        cases r5 with
                        | error e => simp [h1, h2, h3, h4, h5] at h
                        | ok gp =>
                          cases h6 : callm d self "set_payload" [.str []] [] s5 with
                          | mk s6 r6 =>
                            cases r6 with
                            | error e => simp [h1, h2, h3, h4, h5, h6] at h
                            | ok _ =>
                              simp [h1, h2, h3, h4, h5, h6] at h
                              obtain ⟨-, rfl⟩ := h
                              intro x hx
                              simp at hx
                              rcases hx with hx | hx
                              · exact hp x hx
                              · exact ⟨_, _, hx⟩

/-- `Message.__init__` (`_adapters.py:83-84`): its one raising call is `self._repair_headers()`,
whose exception propagates with `_headers` not written (1); `Message(orig)` then propagates it out
of the constructor (2). An `__init__` that catches the repair error and stores `[]` fails 1. -/
def MessageInitRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (fuel : Nat),
  (∀ (s s1 : S) self e, msgRepair d T X MD self fuel s = (s1, .error e) →
    msgInit d T X MD self fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 s3 : S) cls orig res dv e, X.alloc cls s = (s1, .ok res) → X.vars orig s1 = (s2, .ok dv) →
    msgRepair d T X MD res fuel ((MD res).set s2 (dictUpdate ((MD res).get s2) dv)) = (s3, .error e) →
    msgCall d T X MD cls orig fuel s = (s3, .error e))

theorem messageInitRules_proven : MessageInitRules (S := S) (O := O) := by
  intro d T X MD fuel
  exact ⟨fun s s1 self e h => by simp [msgInit, h],
    fun s s1 s2 s3 cls orig res dv e h h2 h3 => by simp [msgCall, msgNew, msgInit, rdL, wrL, h, h2, h3]⟩

/-- `Message.__iter__` (`_adapters.py:87-88`, `email.message.Message.__iter__` at
`Lib/email/message.py:470-472`), drained, every branch and every raising call: the
`self._headers` read, `iter()` of a stored object that is not a list built here, its `next()`, and
each item's unpacking. No `_headers` is `AttributeError` (1). A list of `(name, value)` pairs
yields the names in order, running nothing (2). Unpacking an item: a tuple of another length is
its `ValueError` after the earlier names (3); another object's unpacking raising propagates, a
`StopIteration` as `RuntimeError` (4). A stored object that is not a list: `iter()` raising
propagates (5, `RuntimeError` for a `StopIteration`); its `next()`: the end or a `StopIteration`
ends (6), another exception propagates (7), a pair yields its name (8). End to end (9): after
`Message(orig)` succeeds, iterating it yields the names of the repaired headers stored as
`_headers` (the original names in order, then `'Description'` when the payload was true:
`MessageRules` 14, 18), every one a pair: this is what `Message.json`'s `map(FoldedCase, self)`
reads. An `__iter__` yielding values (or the pairs) fails 2 and 9; one skipping a bad item fails 3. -/
def MessageIterRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (X : MX5 S O) (MD : V O → Lens S (List (String × V O))) (fuel : Nat),
  (∀ (s : S) self, ((MD self).get s).lookup "_headers" = none →
    msgIterDrain d X MD self fuel s = (s, .error (mkE "AttributeError" "'Message' object has no attribute '_headers'"))) ∧
  (∀ (s : S) self xs, ((MD self).get s).lookup "_headers" = some (.tup xs) → (∀ x ∈ xs, IsPair x) →
    msgIterDrain d X MD self fuel s = (s, .ok (xs.map pairKey))) ∧
  (∀ (s : S) self pre ys post, ((MD self).get s).lookup "_headers" = some (.tup (pre ++ .tup ys :: post)) →
    (∀ x ∈ pre, IsPair x) → ys.length ≠ 2 →
    msgIterDrain d X MD self fuel s = (s, .error (if ys.length < 2
      then mkE "ValueError" s!"not enough values to unpack (expected 2, got {ys.length})"
      else mkE "ValueError" s!"too many values to unpack (expected 2, got {ys.length})"))) ∧
  (∀ (s s1 : S) self pre item post e, ((MD self).get s).lookup "_headers" = some (.tup (pre ++ item :: post)) →
    (∀ x ∈ pre, IsPair x) → (∀ ys, item ≠ .tup ys) → X.unpack2 item s = (s1, .error e) →
    msgIterDrain d X MD self fuel s = (s1, .error (if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (s s1 : S) self h e, ((MD self).get s).lookup "_headers" = some h → (∀ xs, h ≠ .tup xs) →
    d.iter h s = (s1, .error e) →
    msgIterDrain d X MD self fuel s = (s1, .error (if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (s s1 : S) it n acc, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    msgIterObj d X it (n + 1) acc s = (s1, .ok acc)) ∧
  (∀ (s s1 : S) it n acc e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
    msgIterObj d X it (n + 1) acc s = (s1, .error e)) ∧
  (∀ (s s1 : S) it n acc k v, d.next it s = (s1, .ok (some (.tup [k, v]))) →
    msgIterObj d X it (n + 1) acc s = msgIterObj d X it n (acc ++ [k]) s1) ∧
  (∀ (s s1 s2 s3 : S) cls orig res dv hs (fuel' : Nat), (∀ o, (MD o).Lawful) →
    X.alloc cls s = (s1, .ok res) → X.vars orig s1 = (s2, .ok dv) →
    msgRepair d T X MD res fuel ((MD res).set s2 (dictUpdate ((MD res).get s2) dv)) = (s3, .ok hs) →
    ∃ s4, msgCall d T X MD cls orig fuel s = (s4, .ok res) ∧ (∀ x ∈ hs, IsPair x) ∧
      ((MD res).get s4).lookup "_headers" = some (.tup hs) ∧
      msgIterDrain d X MD res fuel' s4 = (s4, .ok (hs.map pairKey)))

theorem msgIterLoop_pre (X : MX5 S O) : ∀ (pre r acc : List (V O)) (s : S), (∀ x ∈ pre, IsPair x) →
    msgIterLoop X (pre ++ r) acc s = msgIterLoop X r (acc ++ pre.map pairKey) s
  | [], r, acc, s, _ => by simp
  | x :: p, r, acc, s, h => by
    obtain ⟨k, v, rfl⟩ := h x (by simp)
    have ih := msgIterLoop_pre X p r (acc ++ [k]) s (fun y hy => h y (by simp [hy]))
    simp [msgIterLoop, unpack2, genGuard, catchC, ih, pairKey]

theorem messageIterRules_proven : MessageIterRules (S := S) (O := O) := by
  intro d T X MD fuel
  refine ⟨fun s self h => by simp [msgIterDrain, rdL, h],
    fun s self xs h hp => by simp [msgIterDrain, rdL, h, msgIterLoop_pairs X xs [] s hp],
    fun s self pre ys post h hp hy => ?_,
    fun s s1 self pre item post e h hp hi he => ?_,
    fun s s1 self hv e h hn he => ?_,
    fun s s1 it n acc h => ?_,
    fun s s1 it n acc e h he => by simp [msgIterObj, pyNext, catchC, h, he],
    fun s s1 it n acc k v h => by simp [msgIterObj, pyNext, catchC, h, unpack2, genGuard],
    fun s s1 s2 s3 cls orig res dv hs fuel' hMD h h2 h3 => ?_⟩
  · simp only [msgIterDrain, rdL, RE.bind_apply, h]
    rw [msgIterLoop_pre X pre _ [] s hp]
    rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · simp [msgIterLoop, unpack2, genGuard, catchC, mroOf, PE.isA, mkE]
    · simp [msgIterLoop, unpack2, genGuard, catchC, mroOf, PE.isA, mkE]
    · simp at hy
    · have h3 : ¬ (r.length + 1 + 1 + 1 < 2) := by omega
      simp [msgIterLoop, unpack2, genGuard, catchC, mroOf, PE.isA, mkE, h3]
  · simp only [msgIterDrain, rdL, RE.bind_apply, h]
    rw [msgIterLoop_pre X pre _ [] s hp]
    cases item with
    | tup ys => exact absurd rfl (hi ys)
    | _ =>
      by_cases hs : e.isA "StopIteration" = true
      · simp [msgIterLoop, unpack2, genGuard, catchC, he, hs]
      · simp [msgIterLoop, unpack2, genGuard, catchC, he, hs]
  · cases hv with
    | tup xs => exact absurd rfl (hn xs)
    | _ =>
      by_cases hs : e.isA "StopIteration" = true
      · simp [msgIterDrain, rdL, h, genGuard, catchC, he, hs]
      · simp [msgIterDrain, rdL, h, genGuard, catchC, he, hs]
  · rcases h with h | ⟨e, h, he⟩
    · simp [msgIterObj, pyNext, catchC, h]
    · simp [msgIterObj, pyNext, catchC, h, he]
  · have hp := msgRepair_pairs d T X MD res fuel _ s3 hs h3
    have hc := messageCallRules_proven d T X MD fuel s s1 s2 s3 cls orig res dv hs hMD h h2 h3
    obtain ⟨gs, -⟩ := hMD res
    refine ⟨_, hc, hp, ?_, ?_⟩
    · rw [gs]; exact dictSet_lookup _ _ _
    · have hl : ((MD res).get ((MD res).set s3 (dictSet ((MD res).get s3) "_headers" (.tup hs)))).lookup "_headers" =
          some (.tup hs) := by rw [gs]; exact dictSet_lookup _ _ _
      simp [msgIterDrain, rdL, hl, msgIterLoop_pairs X hs [] _ hp]

/-! ### `FoldedCase.split` -/

/-- `sep.join(parts)` for `str`s (`PyUnicode_Join`): the first part, then `sep` and each next
part. -/
def joinS (p : UStr) : List UStr → UStr
  | [] => []
  | x :: r => x ++ r.flatMap (p ++ ·)

theorem joinS_split (p a b : UStr) : ∀ acc : List UStr,
    joinS p (acc ++ [a] ++ [b]) = joinS p (acc ++ [a ++ (p ++ b)])
  | [] => by simp [joinS]
  | x :: r => by simp [joinS, List.flatMap_append]

theorem ciAt_prefix (ci : Nat → Nat → Bool) : ∀ (p t : UStr), (∀ c ∈ p, ∀ x, ci c x = (c == x)) →
    ciAt ci p t = true → t = p ++ t.drop p.length
  | [], t, _, _ => by simp
  | c :: p', [], _, h => by simp [ciAt] at h
  | c :: p', x :: t', hp, h => by
    have hc : ci c x = true := by
      simp [ciAt] at h; exact h.2.1
    have hr : ciAt ci p' t' = true := by
      simp [ciAt] at h ⊢; exact ⟨h.1, h.2.2⟩
    have hcx : c = x := by
      have := hp c (by simp) x; rw [this] at hc; simpa using hc
    have ih := ciAt_prefix ci p' t' (fun c' hc' x' => hp c' (by simp [hc']) x') hr
    subst hcx
    simp only [List.cons_append, List.length_cons, List.drop_succ_cons]
    rw [← ih]

theorem litSearch_some (ci : Nat → Nat → Bool) (pat s : UStr) (start : Nat) (adv : Bool) (i : Nat)
    (h : litSearch ci pat s start adv = some i) : start ≤ i ∧ ciAt ci pat (s.drop i) = true := by
  unfold litSearch at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  rw [Bool.and_eq_true] at hp
  simp only [List.mem_map, List.mem_range] at hm
  obtain ⟨j, -, rfl⟩ := hm
  exact ⟨by omega, hp.2⟩

theorem reSplitLoop_join (ci : Nat → Nat → Bool) (p s : UStr) (mx : Int)
    (hci : ∀ c ∈ p, ∀ x, ci c x = (c == x)) :
    ∀ (f n last : Nat) (adv : Bool) (acc : List UStr),
    joinS p (reSplitLoop ci p s mx f n last adv acc) = joinS p (acc ++ [s.drop last])
  | 0, n, last, adv, acc => by simp [reSplitLoop]
  | f + 1, n, last, adv, acc => by
    simp only [reSplitLoop]
    split
    · rfl
    · split
      · rfl
      · rename_i i hs
        rw [reSplitLoop_join ci p s mx hci f (n + 1) (i + p.length) p.isEmpty _]
        obtain ⟨hle, hc⟩ := litSearch_some ci p s last adv i hs
        have hpre := ciAt_prefix ci p (s.drop i) hci hc
        have e1 : (s.drop i).drop p.length = s.drop (i + p.length) := by
          rw [List.drop_drop]; all_goals (congr 1; omega)
        have e3 : (s.drop last).drop (i - last) = s.drop i := by
          rw [List.drop_drop]; all_goals (congr 1; omega)
        have key : (s.drop last).take (i - last) ++ (p ++ s.drop (i + p.length)) = s.drop last := by
          rw [← e1, ← hpre, ← e3, List.take_append_drop]
        rw [joinS_split, key]

/-- `FoldedCase.split` (`_text.py:97-99`), the search loop (the reasons `FcSplitRules` leaves
open). Its raising calls are `re.escape` (`TypeError` for a non-`str`, non-bytes-like splitter),
the `maxsplit` conversion and the bytes pattern's `TypeError`: `FcSplitRules` 1-4. The loop of
`pattern.split`: while `maxsplit` allows, a match at `i` (searching from the end of the last
match, `last`) appends the text between and the next search resumes at `i + len(pattern)`, the
end of the match (1). The round trip (2): for a splitter made of characters that `IGNORECASE`
matches only exactly (uncased characters such as `:`, `-`, `.`, digits, whitespace), joining the
parts with the splitter gives the text back, for every text and `maxsplit`: so after every match
the search resumes exactly at its end, no character dropped or repeated. Examples by `decide`,
checked on 3.15.2 (3): `FoldedCase('aXYbxyc').split('xy')` is `['a', 'b', 'c']` (a multi-character
splitter matched case-insensitively), `FoldedCase('aaaa').split('aa')` is `['', '', '']`,
`FoldedCase('aaa').split('aa')` is `['', 'a']`. A loop resuming at `i + 1` fails 1, 2 (`'a::b'`
gives `['a', ':b']`) and 3. -/
def FcSplitLoopRules : Prop :=
  ∀ (ci : Nat → Nat → Bool) (p s : UStr) (mx : Int),
  (∀ f (n : Nat) last adv acc i, (mx = 0 ∨ (n : Int) < mx) → litSearch ci p s last adv = some i →
    reSplitLoop ci p s mx (f + 1) n last adv acc =
      reSplitLoop ci p s mx f (n + 1) (i + p.length) p.isEmpty (acc ++ [(s.drop last).take (i - last)])) ∧
  ((∀ c ∈ p, ∀ x, ci c x = (c == x)) → joinS p (reSplit ci p s mx) = s) ∧
  (reSplit asciiCI [120, 121] [97, 88, 89, 98, 120, 121, 99] 0 = [[97], [98], [99]] ∧
   reSplit asciiCI [97, 97] [97, 97, 97, 97] 0 = [[], [], []] ∧
   reSplit asciiCI [97, 97] [97, 97, 97] 0 = [[], [97]])

theorem fcSplitLoopRules_proven : FcSplitLoopRules := by
  intro ci p s mx
  refine ⟨fun f n last adv acc i hm hs => ?_, fun hci => ?_, by decide⟩
  · have hm' : ¬ (mx ≠ 0 ∧ ¬ ((n : Int) < mx)) := by
      rcases hm with hm | hm
      · simp [hm]
      · simp [hm]
    simp only [reSplitLoop]
    rw [if_neg hm']
    simp only [hs]
  · unfold reSplit
    rw [reSplitLoop_join ci p s mx hci]
    simp [joinS]

/-! ### `Distribution.files`, `_read_files_egginfo_installed` -/

def ggE (e : PE O) : PE O :=
  if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e

/-- `Distribution.files` (`__init__.py:583-624`), its failure paths. Every call that can raise,
in order: `_read_files_distinfo()` (1), the truth of its result (2),
`_read_files_egginfo_installed()` (3), `_read_files_egginfo_sources()` (4), `import csv` (5),
`iter()` of a false non-`str` source (6), the drain (7); per file: `csv.reader`'s next, i.e.
pulling a line (8) or the parser (9); `make_file(*row)`'s binding (`FilesRules` 17-18) and body
(10); `path.locate()` (11), `.exists()` (12), its truth (13); `csv.reader`'s error leaves the
filter step (14). `make_file` itself: `PackagePath(name)` (15), `FileHash(hash)` (16),
`result.hash = ...` (17), `int(size_str)` (18, also after a hash, 19), `result.size = ...` (20),
`result.dist = self` (21). End to end (22): a RECORD row whose size field is not an integer makes
the filter step raise `int()`'s `ValueError`; `FilesRules` 21 carries it out of `list()` and
clause 7 out of `files` (no partial list). A `make_file` mapping that `ValueError` to
`size = None`, or a `files` skipping rows whose `make_file` raises, fails 18 and 22. -/
def FilesErrRules : Prop :=
  ∀ {σ : Type} (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O) (fuel : Nat),
  (∀ (s s1 : S) e, readFilesDistinfo d M self s = (s1, .error e) → distFiles d M T X C self fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) a e, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .error e) →
    distFiles d M T X C self fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) a e, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .error e) → distFiles d M T X C self fuel s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) a e, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .error e) →
    distFiles d M T X C self fuel s = (s4, .error e)) ∧
  (∀ (s s1 s2 : S) ls e, readFilesDistinfo d M self s = (s1, .ok (.inr ls)) → ls ≠ [] → X.impCsv s1 = (s2, .error e) →
    distFiles d M T X C self fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) a v e, readFilesDistinfo d M self s = (s1, .ok a) → srcTruth d a s1 = (s2, .ok false) →
    egginfoInstalled d M self s2 = (s3, .ok none) → readFilesSources d M self s3 = (s4, .ok (.inl v)) →
    v ≠ .none → (∀ t, v ≠ .str t) → X.impCsv s4 = (s5, .ok ()) → d.iter v s5 = (s6, .error e) →
    distFiles d M T X C self fuel s = (s6, .error e)) ∧
  (∀ (s s1 s2 s3 : S) ls e, readFilesDistinfo d M self s = (s1, .ok (.inr ls)) → ls ≠ [] → X.impCsv s1 = (s2, .ok ()) →
    filesDrain d M T X C self fuel fuel (.lines ls) C.start [] s2 = (s3, .error e) →
    distFiles d M T X C self fuel s = (s3, .error e)) ∧
  (∀ {n : Nat} (s s1 : S) src (cs : σ) e, srcPull d T src s = (s1, .error e) →
    csvRow d M T C (n + 1) src cs s = (s1, .error e)) ∧
  (∀ {n : Nat} (s s1 : S) src src' (cs : σ) x l e, srcPull d T src s = (s1, .ok (some (x, src'))) →
    strCodes M x = some l → C.feed cs l = .error e → csvRow d M T C (n + 1) src cs s = (s1, .error e)) ∧
  (∀ {n : Nat} (s s1 s2 : S) src src' (cs cs' : σ) fields e,
    csvRow d M T C fuel src cs s = (s1, .ok (some fields, src', cs')) →
    callBound sigMakeFile (fields.map V.str) [] (fun b =>
      makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none)) s1 = (s2, .error e) →
    filesStep d M T X C self fuel (n + 1) src cs s = (s2, .error e)) ∧
  (∀ {n : Nat} (s s1 s2 s3 : S) src src' (cs cs' : σ) fields r e,
    csvRow d M T C fuel src cs s = (s1, .ok (some fields, src', cs')) →
    callBound sigMakeFile (fields.map V.str) [] (fun b =>
      makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none)) s1 = (s2, .ok r) →
    ppLocate d r s2 = (s3, .error e) → filesStep d M T X C self fuel (n + 1) src cs s = (s3, .error e)) ∧
  (∀ {n : Nat} (s s1 s2 s3 s4 : S) src src' (cs cs' : σ) fields r loc e,
    csvRow d M T C fuel src cs s = (s1, .ok (some fields, src', cs')) →
    callBound sigMakeFile (fields.map V.str) [] (fun b =>
      makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none)) s1 = (s2, .ok r) →
    ppLocate d r s2 = (s3, .ok loc) → callm d loc "exists" [] [] s3 = (s4, .error e) →
    filesStep d M T X C self fuel (n + 1) src cs s = (s4, .error e)) ∧
  (∀ {n : Nat} (s s1 s2 s3 s4 s5 : S) src src' (cs cs' : σ) fields r loc ex e,
    csvRow d M T C fuel src cs s = (s1, .ok (some fields, src', cs')) →
    callBound sigMakeFile (fields.map V.str) [] (fun b =>
      makeFile d X self (b.pos.getD 0 .none) (b.pos.getD 1 .none) (b.pos.getD 2 .none)) s1 = (s2, .ok r) →
    ppLocate d r s2 = (s3, .ok loc) → callm d loc "exists" [] [] s3 = (s4, .ok ex) → d.truth ex s4 = (s5, .error e) →
    filesStep d M T X C self fuel (n + 1) src cs s = (s5, .error e)) ∧
  (∀ {n : Nat} (s s1 : S) src (cs : σ) e, csvRow d M T C fuel src cs s = (s1, .error e) →
    filesStep d M T X C self fuel (n + 1) src cs s = (s1, .error e)) ∧
  (∀ (s s1 : S) name h sz e, X.mkPP (.str name) s = (s1, .error e) →
    makeFile d X self (.str name) (.str h) (.str sz) s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) name h sz r e, X.mkPP (.str name) s = (s1, .ok r) → h ≠ [] →
    X.mkFH (fileHash h).1 (fileHash h).2 s1 = (s2, .error e) → makeFile d X self (.str name) (.str h) (.str sz) s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) name sz r e, X.mkPP (.str name) s = (s1, .ok r) → X.setattr r "hash" .none s1 = (s2, .error e) →
    makeFile d X self (.str name) (.str []) (.str sz) s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) name sz r e, X.mkPP (.str name) s = (s1, .ok r) → X.setattr r "hash" .none s1 = (s2, .ok ()) →
    sz ≠ [] → X.intOf (.str sz) s2 = (s3, .error e) → makeFile d X self (.str name) (.str []) (.str sz) s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) name h sz r fh e, X.mkPP (.str name) s = (s1, .ok r) → h ≠ [] →
    X.mkFH (fileHash h).1 (fileHash h).2 s1 = (s2, .ok fh) → X.setattr r "hash" fh s2 = (s3, .ok ()) →
    sz ≠ [] → X.intOf (.str sz) s3 = (s4, .error e) → makeFile d X self (.str name) (.str h) (.str sz) s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 : S) name r e, X.mkPP (.str name) s = (s1, .ok r) → X.setattr r "hash" .none s1 = (s2, .ok ()) →
    X.setattr r "size" .none s2 = (s3, .error e) → makeFile d X self (.str name) (.str []) (.str []) s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) name r e, X.mkPP (.str name) s = (s1, .ok r) → X.setattr r "hash" .none s1 = (s2, .ok ()) →
    X.setattr r "size" .none s2 = (s3, .ok ()) → X.setattr r "dist" self s3 = (s4, .error e) →
    makeFile d X self (.str name) (.str []) (.str []) s = (s4, .error e)) ∧
  (∀ {n : Nat} (s s1 s2 s3 s4 : S) src src' (cs cs' : σ) name sz r e,
    csvRow d M T C fuel src cs s = (s1, .ok (some [name, [], sz], src', cs')) →
    X.mkPP (.str name) s1 = (s2, .ok r) → X.setattr r "hash" .none s2 = (s3, .ok ()) → sz ≠ [] →
    X.intOf (.str sz) s3 = (s4, .error e) → filesStep d M T X C self fuel (n + 1) src cs s = (s4, .error e))

theorem filesErrRules_proven : FilesErrRules (S := S) (O := O) := by
  intro σ d M T X C self fuel
  refine ⟨fun s s1 e h => by simp [distFiles, h],
    fun s s1 s2 a e h h2 => by simp [distFiles, h, h2],
    fun s s1 s2 s3 a e h h2 h3 => by simp [distFiles, h, h2, h3],
    fun s s1 s2 s3 s4 a e h h2 h3 h4 => by simp [distFiles, h, h2, h3, h4],
    fun s s1 s2 ls e h hl h2 => by simp [distFiles, srcTruth, h, hl, ofSum, h2],
    fun s s1 s2 s3 s4 s5 s6 a v e h h2 h3 h4 hn hs h5 h6 => ?_,
    fun s s1 s2 s3 ls e h hl h2 h3 => by simp [distFiles, srcTruth, h, hl, ofSum, h2, h3],
    fun s s1 src cs e h => by simp [csvRow, h],
    fun s s1 src src' cs x l e h h2 h3 => by simp [csvRow, h, h2, h3],
    fun s s1 s2 src src' cs cs' fields e h h2 => by simp at h2; simp [filesStep, h, h2],
    fun s s1 s2 s3 src src' cs cs' fields r e h h2 h3 => by simp at h2; simp [filesStep, h, h2, h3],
    fun s s1 s2 s3 s4 src src' cs cs' fields r loc e h h2 h3 h4 => by simp at h2; simp [filesStep, h, h2, h3, h4],
    fun s s1 s2 s3 s4 s5 src src' cs cs' fields r loc ex e h h2 h3 h4 h5 => by
      simp at h2; simp [filesStep, h, h2, h3, h4, h5],
    fun s s1 src cs e h => by simp [filesStep, h],
    fun s s1 name h sz e h1 => by simp [makeFile, h1],
    fun s s1 s2 name h sz r e h1 hh h2 => by simp [makeFile, truthV, h1, hh, h2],
    fun s s1 s2 name sz r e h1 h2 => by simp [makeFile, truthV, h1, h2],
    fun s s1 s2 s3 name sz r e h1 h2 hs h3 => by simp [makeFile, truthV, h1, h2, hs, h3],
    fun s s1 s2 s3 s4 name h sz r fh e h1 hh h2 h3 hs h4 => by simp [makeFile, truthV, h1, hh, h2, h3, hs, h4],
    fun s s1 s2 s3 name r e h1 h2 h3 => by simp [makeFile, truthV, h1, h2, h3],
    fun s s1 s2 s3 s4 name r e h1 h2 h3 h4 => by simp [makeFile, truthV, h1, h2, h3, h4],
    fun s s1 s2 s3 s4 src src' cs cs' name sz r e h h1 h2 hs h3 => by
      simp [filesStep, h, callBound, bindArgs, sigMakeFile, kwLoop, posOf, makeFile, truthV, h1, h2, hs, h3]⟩
  · cases v with
    | none => exact absurd rfl hn
    | str t => exact absurd rfl (hs t)
    | _ => simp [distFiles, h, h2, h3, h4, ofSum, h5, h6]

/-- `_read_files_egginfo_installed` (`__init__.py:633-659`), the generator's item
(`(subdir / name).resolve().relative_to(self.locate_file('').resolve(), walk_up=True)
.as_posix()`): every call that can raise, in order, gives its exception out of the generator (a
`StopIteration` as `RuntimeError`, PEP 479): `subdir / name` (1), `.resolve()` (2), the
`relative_to` lookup (3), `self.locate_file('')` (4), its `.resolve()` (5), the `relative_to(...,
walk_up=True)` call (6: its `ValueError` for paths with different anchors, e.g. another drive),
`.as_posix()` (7). `FilesRules` 7 then carries it into `csv.reader`, and `FilesErrRules` 8 and 14
into `files`. An item that swallows `relative_to`'s `ValueError` (yielding the absolute path)
fails 6. -/
def EggPathErrRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (self sub : V O) (n : UStr),
  (∀ (s s1 : S) e, T.binop "/" sub (.str n) s = (s1, .error e) → eggPath d T self sub n s = (s1, .error (ggE e))) ∧
  (∀ (s s1 s2 : S) p1 e, T.binop "/" sub (.str n) s = (s1, .ok p1) → callm d p1 "resolve" [] [] s1 = (s2, .error e) →
    eggPath d T self sub n s = (s2, .error (ggE e))) ∧
  (∀ (s s1 s2 s3 : S) p1 p2 e, T.binop "/" sub (.str n) s = (s1, .ok p1) → callm d p1 "resolve" [] [] s1 = (s2, .ok p2) →
    d.getattr p2 "relative_to" s2 = (s3, .error e) → eggPath d T self sub n s = (s3, .error (ggE e))) ∧
  (∀ (s s1 s2 s3 s4 : S) p1 p2 rt e, T.binop "/" sub (.str n) s = (s1, .ok p1) → callm d p1 "resolve" [] [] s1 = (s2, .ok p2) →
    d.getattr p2 "relative_to" s2 = (s3, .ok rt) → callm d self "locate_file" [.str []] [] s3 = (s4, .error e) →
    eggPath d T self sub n s = (s4, .error (ggE e))) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) p1 p2 rt lf e, T.binop "/" sub (.str n) s = (s1, .ok p1) →
    callm d p1 "resolve" [] [] s1 = (s2, .ok p2) → d.getattr p2 "relative_to" s2 = (s3, .ok rt) →
    callm d self "locate_file" [.str []] [] s3 = (s4, .ok lf) → callm d lf "resolve" [] [] s4 = (s5, .error e) →
    eggPath d T self sub n s = (s5, .error (ggE e))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) p1 p2 rt lf lr e, T.binop "/" sub (.str n) s = (s1, .ok p1) →
    callm d p1 "resolve" [] [] s1 = (s2, .ok p2) → d.getattr p2 "relative_to" s2 = (s3, .ok rt) →
    callm d self "locate_file" [.str []] [] s3 = (s4, .ok lf) → callm d lf "resolve" [] [] s4 = (s5, .ok lr) →
    d.call rt [lr] [("walk_up", .bool true)] s5 = (s6, .error e) → eggPath d T self sub n s = (s6, .error (ggE e))) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 s7 : S) p1 p2 rt lf lr p3 e, T.binop "/" sub (.str n) s = (s1, .ok p1) →
    callm d p1 "resolve" [] [] s1 = (s2, .ok p2) → d.getattr p2 "relative_to" s2 = (s3, .ok rt) →
    callm d self "locate_file" [.str []] [] s3 = (s4, .ok lf) → callm d lf "resolve" [] [] s4 = (s5, .ok lr) →
    d.call rt [lr] [("walk_up", .bool true)] s5 = (s6, .ok p3) → callm d p3 "as_posix" [] [] s6 = (s7, .error e) →
    eggPath d T self sub n s = (s7, .error (ggE e)))

theorem eggPathErrRules_proven : EggPathErrRules (S := S) (O := O) := by
  intro d T self sub n
  refine ⟨fun s s1 e h => ?_, fun s s1 s2 p1 e h h2 => ?_, fun s s1 s2 s3 p1 p2 e h h2 h3 => ?_,
    fun s s1 s2 s3 s4 p1 p2 rt e h h2 h3 h4 => ?_, fun s s1 s2 s3 s4 s5 p1 p2 rt lf e h h2 h3 h4 h5 => ?_,
    fun s s1 s2 s3 s4 s5 s6 p1 p2 rt lf lr e h h2 h3 h4 h5 h6 => ?_,
    fun s s1 s2 s3 s4 s5 s6 s7 p1 p2 rt lf lr p3 e h h2 h3 h4 h5 h6 h7 => ?_⟩
  · by_cases he : e.isA "StopIteration" = true <;> simp [eggPath, genGuard, catchC, ggE, he, h]
  · by_cases he : e.isA "StopIteration" = true <;> simp [eggPath, genGuard, catchC, ggE, he, h, h2]
  · by_cases he : e.isA "StopIteration" = true <;> simp [eggPath, genGuard, catchC, ggE, he, h, h2, h3]
  · by_cases he : e.isA "StopIteration" = true <;> simp [eggPath, genGuard, catchC, ggE, he, h, h2, h3, h4]
  · by_cases he : e.isA "StopIteration" = true <;> simp [eggPath, genGuard, catchC, ggE, he, h, h2, h3, h4, h5]
  · by_cases he : e.isA "StopIteration" = true <;>
      simp [eggPath, genGuard, catchC, ggE, he, h, h2, h3, h4, h5, h6]
  · by_cases he : e.isA "StopIteration" = true <;>
      simp [eggPath, genGuard, catchC, ggE, he, h, h2, h3, h4, h5, h6, h7]

/-! ### `packages_distributions`, `_top_level_inferred` -/

/-- `packages_distributions()` (`:1147-1161`) and `_top_level_inferred(dist)` (`:1200-1206`), their
failure paths and the single-item branch. `packages_distributions`'s raising calls, in order: the
global `distributions` (1), its call (2), `iter()` (3); per distribution `next()` (4: only
`StopIteration` ends the loop, `PkgDistRules` 14; any other exception propagates),
`_top_level_declared(dist)` (5), `_top_level_inferred(dist)` (6), and per package
`dist.metadata` (`PkgDistRules` 13) and `['Name']` (7). `_top_level_inferred`'s: `dist.files`
(`PkgDistRules` 1), `always_iterable` (`isinstance`, `iter()`: 8), and per file `next()`
(`PkgDistRules` 5), `PackagePath` reading (9) and `_get_toplevel_name` (10: e.g. the `ValueError`
of `top, *rest = name.parts` for an empty path) propagating unless a `StopIteration`, which
ends the set's filling (11); the filling's error leaves `_top_level_inferred` (12). A `files`
that is a `str`/`bytes` or not iterable is one item (`always_iterable`): its name (13), its
`_get_toplevel_name` raising propagates (14), a `StopIteration` gives no name (15). A loop that
ends on any exception fails 4; a filling that skips an item whose name raises fails 10. -/
def PkgErrRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (fuel : Nat),
  (∀ (s s1 : S) e, X.glob "distributions" s = (s1, .error e) → packagesDistributions d M T X imp sfx fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) df e, X.glob "distributions" s = (s1, .ok df) → d.call df [] [] s1 = (s2, .error e) →
    packagesDistributions d M T X imp sfx fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) df ds e, X.glob "distributions" s = (s1, .ok df) → d.call df [] [] s1 = (s2, .ok ds) →
    d.iter ds s2 = (s3, .error e) → packagesDistributions d M T X imp sfx fuel s = (s3, .error e)) ∧
  (∀ (s s1 : S) it n acc e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
    pkgLoop d M T X imp sfx it fuel (n + 1) acc s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) it n acc dist e, d.next it s = (s1, .ok (some dist)) → topLevelDeclared d M dist s1 = (s2, .error e) →
    pkgLoop d M T X imp sfx it fuel (n + 1) acc s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) it n acc dist e, d.next it s = (s1, .ok (some dist)) → topLevelDeclared d M dist s1 = (s2, .ok []) →
    topLevelInferred d X imp sfx dist fuel s2 = (s3, .error e) → pkgLoop d M T X imp sfx it fuel (n + 1) acc s = (s3, .error e)) ∧
  (∀ (s s1 s2 : S) dist pkg r acc md e, d.getattr dist "metadata" s = (s1, .ok md) →
    T.getitem md (.str (u "Name")) s1 = (s2, .error e) → pdAppend d T dist (pkg :: r) acc s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) dist files e, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .error e) →
    topLevelInferred d X imp sfx dist fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 : S) it n acc x e, d.next it s = (s1, .ok (some x)) → X.ppOf x s1 = (s2, .error e) →
    e.isA "StopIteration" = false → tliFill d X imp sfx it (n + 1) acc s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) it n acc x p e, d.next it s = (s1, .ok (some x)) → X.ppOf x s1 = (s2, .ok p) →
    getToplevelName imp sfx p s2 = (s3, .error e) → e.isA "StopIteration" = false →
    tliFill d X imp sfx it (n + 1) acc s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 : S) it n acc x p e, d.next it s = (s1, .ok (some x)) → X.ppOf x s1 = (s2, .ok p) →
    getToplevelName imp sfx p s2 = (s3, .error e) → e.isA "StopIteration" = true →
    tliFill d X imp sfx it (n + 1) acc s = (s3, .ok acc)) ∧
  (∀ (s s1 s2 s3 : S) dist files it e, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.of it)) →
    tliFill d X imp sfx it fuel [] s2 = (s3, .error e) → topLevelInferred d X imp sfx dist fuel s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) dist files v p nm, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.single v)) →
    X.ppOf v s2 = (s3, .ok p) → getToplevelName imp sfx p s3 = (s4, .ok nm) →
    topLevelInferred d X imp sfx dist fuel s = (s4, .ok ((X.setOrder [nm]).filter (fun n => !n.contains 46)))) ∧
  (∀ (s s1 s2 s3 s4 : S) dist files v p e, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.single v)) →
    X.ppOf v s2 = (s3, .ok p) → getToplevelName imp sfx p s3 = (s4, .error e) → e.isA "StopIteration" = false →
    topLevelInferred d X imp sfx dist fuel s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) dist files v p e, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.single v)) →
    X.ppOf v s2 = (s3, .ok p) → getToplevelName imp sfx p s3 = (s4, .error e) → e.isA "StopIteration" = true →
    topLevelInferred d X imp sfx dist fuel s = (s4, .ok ((X.setOrder []).filter (fun n => !n.contains 46))))

theorem pkgErrRules_proven : PkgErrRules (S := S) (O := O) := by
  intro d M T X imp sfx fuel
  refine ⟨fun s s1 e h => by simp [packagesDistributions, h],
    fun s s1 s2 df e h h2 => by simp [packagesDistributions, h, h2],
    fun s s1 s2 s3 df ds e h h2 h3 => by simp [packagesDistributions, h, h2, h3],
    fun s s1 it n acc e h he => by simp [pkgLoop, pyNext, catchC, h, he],
    fun s s1 s2 it n acc dist e h h2 => by simp [pkgLoop, pyNext, catchC, h, h2],
    fun s s1 s2 s3 it n acc dist e h h2 h3 => by simp [pkgLoop, pyNext, catchC, h, h2, h3],
    fun s s1 s2 dist pkg r acc md e h h2 => by simp [pdAppend, h, h2],
    fun s s1 s2 dist files e h h2 => by simp [topLevelInferred, h, h2],
    fun s s1 s2 it n acc x e h h2 he => by simp [tliFill, catchC, h, h2, he],
    fun s s1 s2 s3 it n acc x p e h h2 h3 he => by simp [tliFill, catchC, h, h2, h3, he],
    fun s s1 s2 s3 it n acc x p e h h2 h3 he => by simp [tliFill, catchC, h, h2, h3, he],
    fun s s1 s2 s3 dist files it e h h2 h3 => by simp [topLevelInferred, h, h2, h3],
    fun s s1 s2 s3 s4 dist files v p nm h h2 h3 h4 => by simp [topLevelInferred, catchC, h, h2, h3, h4],
    fun s s1 s2 s3 s4 dist files v p e h h2 h3 h4 he => by simp [topLevelInferred, catchC, h, h2, h3, h4, he],
    fun s s1 s2 s3 s4 dist files v p e h h2 h3 h4 he => by simp [topLevelInferred, catchC, h, h2, h3, h4, he]⟩

/-! ### Refutation: a blank line in RECORD -/

def recD : D Unit Unit where
  getattr v m := pure (.bound v m)
  call f _ _ := match f with
    | .bound _ "read_text" => pure (.str [10])
    | _ => pure .none
  truth v := pure (match v with | .none => false | .str t => t ≠ [] | .bool b => b | _ => true)
  iter v := pure v
  next _ := pure none
  fmt _ := pure []
  eq _ _ := pure .none
  repr _ := pure []
  split _ _ := pure none

def recMM : MM Unit Unit where
  lt _ _ := pure .none
  cmp _ _ _ := pure .none
  setHas _ _ := pure false
  hash _ := pure 0
  setAdd xs _ := pure xs
  importModule _ := pure .none
  epCls _ := pure .none
  assemble _ := pure .none
  linesOther _ := pure []
  mkContext _ := .none
  mkPathDist _ := pure .none
  strSub _ := none
  tpName _ := "object"
  getBuffer _ st := (st, none)
  mkList xs := pure (.tup xs)

def recT : Ext Unit Unit where
  iterKind _ := .other
  importModule _ := pure .none
  textIO _ _ _ := pure .none
  warn _ _ _ := pure ()
  stack := pure []
  getitem _ _ := pure .none
  isStr _ := false
  isPath _ := false
  dispatch _ _ := pure .dflt
  pathOf v := pure v
  zipPath _ _ := pure .none
  strOf _ := pure []
  binop _ _ _ := pure .none
  contains _ _ := pure false
  clsSubStr _ _ := false
  mkstemp _ := pure (.none, .none)
  osWrite _ _ := pure ()
  osClose _ := pure ()
  osRemove := .none
  tempDir := pure .none

def recX : MX6 Unit Unit where
  glob _ := pure .none
  isinst _ _ := pure false
  ppOf _ := RE.raise (mkE "SystemError" "unused")
  setOrder xs := xs
  mkPP v := pure v
  mkFH _ _ := pure .none
  setattr _ _ _ := pure ()
  intOf v := pure v
  impCsv := pure ()
  print _ _ := pure ()
  sysPath := pure .none

/-- `csv.reader` (excel dialect) as far as the counterexample reads it: a blank line is the empty
record `[]` (`Modules/_csv.c`, `Reader_iternext`: `EOL` in `START_RECORD` completes a record with
no fields; `list(csv.reader(['']))` is `[[]]` on 3.15.2). -/
def recC : CsvM Unit Unit where
  start := ()
  feed _ l := if l = [] then .ok ((), some []) else .ok ((), some [l])
  eof _ := none
  notStr _ := mkE "Error" "unused"

/-- Claim: `Distribution.files` never surfaces `make_file`'s own argument-binding `TypeError`
(an internal helper's signature) for a `str` RECORD, given `csv.reader`'s documented reading of a
blank line as the empty record. False: a RECORD of `'\n'` (or any blank line among the records)
gives the row `[]`, and `make_file()` raises `TypeError: Distribution.files.<locals>.make_file()
missing 1 required positional argument: 'name'` (bug `importsys-meta-files-record-blank-line`,
reproduced on 3.15.2 and main). -/
def FilesNoBindingLeak : Prop :=
  ∀ (S O σ : Type) (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (C : CsvM σ O) (self : V O)
    (fuel : Nat) (s s1 : S) (e : PE O),
    C.feed C.start [] = .ok (C.start, some []) →
    distFiles d M T X C self fuel s = (s1, .error e) →
    e ≠ missingE "Distribution.files.<locals>.make_file" "positional" ["name"]

theorem splitlinesS_nl : splitlinesS [10] = [[]] := by
  show StrSearch.splitlines StrSearch.uniLinebreak false [10] = [[]]
  rw [StrSearch.splitlines]
  have hlb : StrSearch.lineBreak StrSearch.uniLinebreak false [10] = ([], []) := by
    simp [StrSearch.lineBreak, StrSearch.uniLinebreak]
  simp only [hlb]
  rw [StrSearch.splitlines]
  simp

theorem files_no_binding_leak_refuted : ¬ FilesNoBindingLeak := by
  intro h
  have hrun : distFiles recD recMM recT recX recC (.none : V Unit) 2 () =
      ((), .error (missingE "Distribution.files.<locals>.make_file" "positional" ["name"])) := by
    simp [distFiles, readFilesDistinfo, readText, callm, recD, splitlinesS_nl, srcTruth, ofSum, recX,
      filesDrain, filesStep, csvRow, srcPull, strCodes, recC, catchC, callBound, bindArgs, sigMakeFile,
      kwLoop, posOf, mroOf, PE.isA, missingE, mkE]
  exact h Unit Unit Unit recD recMM recT recX recC .none 2 () () _ (by simp [recC]) hrun rfl

end PyLean.ImportSys.Meta
