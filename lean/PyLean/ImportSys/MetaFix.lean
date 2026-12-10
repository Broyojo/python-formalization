import PyLean.ImportSys.MetaProps2

/-!
Second-round properties of `importlib.metadata`'s `EntryPoint`, `EntryPoints`, `Sectioned` and
`PackageNotFoundError` (CPython 3.15.2, `Lib/importlib/metadata/__init__.py`), closing what review
found missing in `EntryPointRules`, `EntryPointsRules` and `SectionRules`. Each property is about
the function the row names, its body unfolded, with a clause per branch and per call that can
raise. Every docstring lists, for its body, the calls that can raise and the clause that pins
what happens to each exception.
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### Character-class facts -/

theorem sp_notWC (c : Nat) (h : isSp c = true) : isWC c = false := by
  cases hw : isWC c
  · rfl
  · have := isWC_not_sp c hw; rw [this] at h; cases h

theorem head_notWC_sp (w r : UStr) (hw : ∀ c ∈ w, isSp c = true) (hr : r.head?.map isWC ≠ some true) :
    (w ++ r).head?.map isWC ≠ some true := by
  cases w with
  | nil => simpa using hr
  | cons c cs => simp [sp_notWC c (hw c (by simp))]

theorem head_notSp_WC (a r : UStr) (ha : a ≠ []) (hw : ∀ c ∈ a, isWC c = true) :
    (a ++ r).head?.map isSp ≠ some true := by
  cases a with
  | nil => exact absurd rfl ha
  | cons c cs => simp [isWC_not_sp c (hw c (by simp))]

/-! ### `EntryPoint.__init__` and `_match` -/

/-- `EntryPoint.__init__` (`__init__.py:214-216`) and `_match` (`:239-249`) on every value, by the
branches of `re`'s `getstring`/`state_init` and of `_match`:
an exact `str` that matches stores the three groups, no state change (1); one that does not is
`ValueError(msg, value)` (2); a `str` subclass is matched on its code points, the object itself
stored and in the `ValueError` (3, 4); an object that exports no buffer is `TypeError("expected
string or bytes-like object, got '<tp_name>'")` (5); a bytes-like object is `TypeError('cannot use
a string pattern on a bytes-like object')` (6); a `NULL` buffer is `ValueError('Buffer is NULL')`
(7); `None` and the other non-`str` values are the first `TypeError` with their type's name (8).
The calls that can raise: `getstring` (clauses 5-8, the state `__buffer__` left kept), the match
failing (2, 4). Pattern cases review found unstated: whitespace around `:` and after the
attribute (9), an attribute followed by extras (10). -/
def EpInitRules : Prop :=
  (∀ (M : MM S O) (n g : V O) (s : UStr) m a e (st : S), epParse s = some (m, a, e) →
    epInit M n (.str s) g st = (st, .ok { name := n, value := .str s, group := g, module := m, attr := a, extras := e })) ∧
  (∀ (M : MM S O) (n g : V O) (s : UStr) (st : S), epParse s = none →
    epInit M n (.str s) g st = (st, .error (mkEA "ValueError" [.str (u epMsg), .str s]))) ∧
  (∀ (M : MM S O) (n g : V O) (o : O) (t : UStr) m a e (st : S), M.strSub o = some t → epParse t = some (m, a, e) →
    epInit M n (.obj o) g st = (st, .ok { name := n, value := .obj o, group := g, module := m, attr := a, extras := e })) ∧
  (∀ (M : MM S O) (n g : V O) (o : O) (t : UStr) (st : S), M.strSub o = some t → epParse t = none →
    epInit M n (.obj o) g st = (st, .error (mkEA "ValueError" [.str (u epMsg), .obj o]))) ∧
  (∀ (M : MM S O) (n g : V O) (o : O) (st st1 : S), M.strSub o = none → M.getBuffer o st = (st1, none) →
    epInit M n (.obj o) g st = (st1, .error (mkE "TypeError" ("expected string or bytes-like object, got '" ++ M.tpName o ++ "'")))) ∧
  (∀ (M : MM S O) (n g : V O) (o : O) (st st1 : S), M.strSub o = none → M.getBuffer o st = (st1, some false) →
    epInit M n (.obj o) g st = (st1, .error (mkE "TypeError" "cannot use a string pattern on a bytes-like object"))) ∧
  (∀ (M : MM S O) (n g : V O) (o : O) (st st1 : S), M.strSub o = none → M.getBuffer o st = (st1, some true) →
    epInit M n (.obj o) g st = (st1, .error (mkE "ValueError" "Buffer is NULL"))) ∧
  (∀ (M : MM S O) (n v g : V O) (st : S), (∀ t, v ≠ .str t) → (∀ o, v ≠ .obj o) →
    epInit M n v g st = (st, .error (mkE "TypeError" ("expected string or bytes-like object, got '" ++ v.tname ++ "'")))) ∧
  (∀ m a w1 w2 w3 : UStr, m ≠ [] → a ≠ [] → (∀ c ∈ m, isWC c = true) → (∀ c ∈ a, isWC c = true) →
    (∀ c ∈ w1, isSp c = true) → (∀ c ∈ w2, isSp c = true) → (∀ c ∈ w3, isSp c = true) →
    epParse (m ++ w1 ++ 58 :: w2 ++ a ++ w3) = some (m, some a, none)) ∧
  (∀ m a w x w' : UStr, m ≠ [] → a ≠ [] → (∀ c ∈ m, isWC c = true) → (∀ c ∈ a, isWC c = true) →
    (∀ c ∈ w, isSp c = true) → 10 ∉ x → (∀ c ∈ w', isSp c = true) →
    epParse (m ++ 58 :: a ++ w ++ 91 :: x ++ 93 :: w') = some (m, some a, some (91 :: x ++ [93])))

theorem epInitRules_proven : EpInitRules (S := S) (O := O) := by
  refine ⟨fun M n g s m a e st h => by simp [epInit, epMatch, reText, epMatchStr, h],
    fun M n g s st h => by simp [epInit, epMatch, reText, epMatchStr, h],
    fun M n g o t m a e st h h2 => by simp [epInit, epMatch, reText, epMatchStr, h, h2],
    fun M n g o t st h h2 => by simp [epInit, epMatch, reText, epMatchStr, h, h2],
    fun M n g o st st1 h h2 => by
      have hb : bufText M o st = (st1, .error (mkE "TypeError" ("expected string or bytes-like object, got '" ++ M.tpName o ++ "'"))) := by
        simp [bufText, h2]
      simp [epInit, epMatch, reText, h, hb],
    fun M n g o st st1 h h2 => by
      have hb : bufText M o st = (st1, .error (mkE "TypeError" "cannot use a string pattern on a bytes-like object")) := by
        simp [bufText, h2]
      simp [epInit, epMatch, reText, h, hb],
    fun M n g o st st1 h h2 => by
      have hb : bufText M o st = (st1, .error (mkE "ValueError" "Buffer is NULL")) := by simp [bufText, h2]
      simp [epInit, epMatch, reText, h, hb],
    fun M n v g st h1 h2 => ?_, fun m a w1 w2 w3 hm ha hwm hwa h1 h2 h3 => ?_,
    fun m a w x w' hm ha hwm hwa hw hx hw' => ?_⟩
  · cases v with
    | str t => exact absurd rfl (h1 t)
    | obj o => exact absurd rfl (h2 o)
    | _ => rfl
  · have hR : (w1 ++ 58 :: (w2 ++ (a ++ w3))).head?.map isWC ≠ some true :=
      head_notWC_sp w1 _ h1 (by simp [isWC_58])
    have e1 := epParse_unfold m hm hwm _ hR
    have e2 : (w1 ++ 58 :: (w2 ++ (a ++ w3))).dropWhile isSp = 58 :: (w2 ++ (a ++ w3)) :=
      dropWhile_all w1 _ h1 (by simp [isSp_58])
    have e3 : (w2 ++ (a ++ w3)).dropWhile isSp = a ++ w3 := dropWhile_all w2 _ h2 (head_notSp_WC a w3 ha hwa)
    have hw3 : w3.head?.map isWC ≠ some true := by simpa using head_notWC_sp w3 [] h3 (by simp)
    have e4 : (a ++ w3).takeWhile isWC = a := takeWhile_all a w3 hwa hw3
    have e5 : (a ++ w3).dropWhile isWC = w3 := dropWhile_all a w3 hwa hw3
    have e6 : w3.dropWhile isSp = [] := dropWhile_all_nil w3 h3
    have ea : (a = []) = False := by simp [ha]
    simp only [List.append_assoc, List.cons_append]
    unfold epParse; simp only [e1, hm, ↓reduceIte, e2, e3, e4, e5, e6, ea, extrasEnd, dollarOk]
    simp
  · have hR : (58 :: (a ++ (w ++ 91 :: (x ++ 93 :: w')))).head?.map isWC ≠ some true := by simp [isWC_58]
    have e1 := epParse_unfold m hm hwm _ hR
    have e2 : (58 :: (a ++ (w ++ 91 :: (x ++ 93 :: w')))).dropWhile isSp = 58 :: (a ++ (w ++ 91 :: (x ++ 93 :: w'))) := by
      simp [List.dropWhile, isSp_58]
    have e3 : (a ++ (w ++ 91 :: (x ++ 93 :: w'))).dropWhile isSp = a ++ (w ++ 91 :: (x ++ 93 :: w')) := by
      have := dropWhile_all (p := isSp) [] (a ++ (w ++ 91 :: (x ++ 93 :: w'))) (by simp)
        (head_notSp_WC a _ ha hwa)
      simpa using this
    have hW : (w ++ 91 :: (x ++ 93 :: w')).head?.map isWC ≠ some true := head_notWC_sp w _ hw (by simp [isWC_91])
    have e4 : (a ++ (w ++ 91 :: (x ++ 93 :: w'))).takeWhile isWC = a := takeWhile_all a _ hwa hW
    have e5 : (a ++ (w ++ 91 :: (x ++ 93 :: w'))).dropWhile isWC = w ++ 91 :: (x ++ 93 :: w') := dropWhile_all a _ hwa hW
    have e6 : (w ++ 91 :: (x ++ 93 :: w')).dropWhile isSp = 91 :: (x ++ 93 :: w') :=
      dropWhile_all w _ hw (by simp [isSp_91])
    have hlc : lastClose (x ++ 93 :: w') = some x.length := by
      unfold lastClose; rw [lastCloseAux_close x w' 0 none hx hw']; simp
    have ea : (a = []) = False := by simp [ha]
    simp only [List.append_assoc, List.cons_append]
    unfold epParse; simp only [e1, hm, ↓reduceIte, e2, e3, e4, e5, e6, ea, extrasEnd, hlc]
    rw [List.take_append]; simp [List.take_of_length_le (Nat.le_succ x.length)]

/-! ### `findall(r'\w+')`, `str.split()` -/

theorem runsOf_fuel (p : Nat → Bool) : ∀ n (s : UStr), s.length < n → runsOf p (n + 1) s = runsOf p n s
  | 0, _, h => by simp at h
  | n + 1, s, h => by
    conv => lhs; rw [runsOf]
    conv => rhs; rw [runsOf]
    by_cases hne : s.dropWhile (fun c => !p c) = []
    · simp [hne]
    · rw [if_neg hne, if_neg hne]
      congr 1
      obtain ⟨x, xs, hx⟩ : ∃ x xs, s.dropWhile (fun c => !p c) = x :: xs := by
        cases h1 : s.dropWhile (fun c => !p c) with
        | nil => exact absurd h1 hne
        | cons x xs => exact ⟨x, xs, rfl⟩
      have hpx : p x = true := by simpa using dropWhile_head (fun c => !p c) s x xs hx
      have hl1 : (s.dropWhile (fun c => !p c)).length ≤ s.length := (List.dropWhile_suffix _).length_le
      have hl2 : ((x :: xs).dropWhile p).length ≤ xs.length := by
        simp only [List.dropWhile, hpx]; exact (List.dropWhile_suffix _).length_le
      rw [hx] at hl1 ⊢
      apply runsOf_fuel p n
      simp at hl1; omega

theorem runsOf_enough (p : Nat → Bool) (s : UStr) : ∀ k, runsOf p (s.length + 1 + k) s = runsOf p (s.length + 1) s
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, runsOf_fuel p _ s (by omega), runsOf_enough p s k]

theorem runsOf_skip (p : Nat → Bool) (c : Nat) (r : UStr) (n : Nat) (hc : p c = false) :
    runsOf p (n + 1) (c :: r) = runsOf p (n + 1) r := by
  simp [runsOf, List.dropWhile, hc]

theorem runsOf_word (p : Nat → Bool) (w : UStr) (c : Nat) (r : UStr) (n : Nat) (hw : w ≠ [])
    (hp : ∀ x ∈ w, p x = true) (hc : p c = false) :
    runsOf p (n + 1) (w ++ c :: r) = w :: runsOf p n (c :: r) := by
  obtain ⟨y, ys, rfl⟩ : ∃ y ys, w = y :: ys := by cases w with | nil => exact absurd rfl hw | cons y ys => exact ⟨y, ys, rfl⟩
  have hy : p y = true := hp y (by simp)
  have hd : ((y :: ys) ++ c :: r).dropWhile (fun x => !p x) = (y :: ys) ++ c :: r := by
    simp [List.dropWhile, hy]
  have hhead : (c :: r).head?.map p ≠ some true := by simp [hc]
  rw [runsOf]; rw [hd]
  have hne : ((y :: ys) ++ c :: r) ≠ [] := by simp
  rw [if_neg hne, takeWhile_all _ _ hp hhead, dropWhile_all _ _ hp hhead]

/-- `runsOf p` with its fuel at least the length: the maximal `p`-runs, fully determined by
`[]`, a skipped code point and a run followed by a code point outside `p` (1-3). -/
theorem runs_rules (p : Nat → Bool) :
    runsOf p ([] : UStr).length.succ [] = [] ∧
    (∀ c r, p c = false → runsOf p (c :: r).length.succ (c :: r) = runsOf p r.length.succ r) ∧
    (∀ w c r, w ≠ [] → (∀ x ∈ w, p x = true) → p c = false →
      runsOf p (w ++ c :: r).length.succ (w ++ c :: r) = w :: runsOf p r.length.succ r) := by
  refine ⟨rfl, fun c r hc => ?_, fun w c r hw hp hc => ?_⟩
  · rw [runsOf_skip p c r _ hc]
    have := runsOf_enough p r 1; simp only [List.length_cons, Nat.succ_eq_add_one] at this ⊢
    rw [show r.length + 1 + 1 = r.length + 1 + 1 from rfl, this]
  · have hl : (w ++ c :: r).length.succ = ((w ++ c :: r).length) + 1 := rfl
    rw [hl]
    have : (w ++ c :: r).length = (w.length + r.length) + 1 := by simp; omega
    rw [this, runsOf_word p w c r _ hw hp hc, runsOf_skip p c r _ hc]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, w.length + r.length = r.length + k + 1 := by
      cases w with | nil => exact absurd rfl hw | cons _ ys => exact ⟨ys.length, by simp; omega⟩
    rw [hk, show r.length + k + 1 + 1 = r.length + 1 + (k + 1) by omega, runsOf_enough]

/-! ### `EntryPoint.module`, `attr`, `extras`, `_key` -/

/-- The properties of a constructed `EntryPoint` against the pattern match of its value
(`module`, `:227-229`; `attr`, `:231-233`; `extras`, `:235-237`; `_key`, `:295-296`): for a value
`s` whose match has groups `(m, a, e)`, `module` is `m` (1), `attr` is `a` or `None` (2), `extras`
is a new list of the words of `e` (`''` when absent) (3), and `_key()` is the constructor's
`(name, value, group)` in that order (4). `findall(r'\w+')` itself: no text gives no word (5), a
leading non-word code point is skipped (6), a word up to a non-word code point is the next item
(7); with (5-7) every result is fixed. The same `module`/`attr` for the value `'m : a'`
(whitespace around `:`, clause 9 of `EpInitRules`) is `'m'`/`'a'` (8). Nothing in these bodies
raises once `__init__` returned (the cached `_match` is read; `mkList` only allocates). -/
def EpAccessRules : Prop :=
  (∀ (M : MM S O) (n g : V O) (s : UStr) m a e (st : S), epParse s = some (m, a, e) →
    (do let ep ← epInit M n (.str s) g; epGetattr M ep "module") st = (st, .ok (.str m))) ∧
  (∀ (M : MM S O) (n g : V O) (s : UStr) m a e (st : S), epParse s = some (m, a, e) →
    (do let ep ← epInit M n (.str s) g; epGetattr M ep "attr") st =
      (st, .ok (match a with | some x => .str x | none => .none))) ∧
  (∀ (M : MM S O) (n g : V O) (s : UStr) m a e (st : S), epParse s = some (m, a, e) →
    (do let ep ← epInit M n (.str s) g; epGetattr M ep "extras") st = M.mkList ((findWords (e.getD [])).map .str) st) ∧
  (∀ (M : MM S O) (n g : V O) (s : UStr) m a e (st : S), epParse s = some (m, a, e) →
    (do let ep ← epInit M n (.str s) g; pure (epKey ep)) st = (st, .ok (.tup [n, .str s, g]))) ∧
  findWords [] = [] ∧
  (∀ c r, isWordCh c = false → findWords (c :: r) = findWords r) ∧
  (∀ w c r, w ≠ [] → (∀ x ∈ w, isWordCh x = true) → isWordCh c = false → findWords (w ++ c :: r) = w :: findWords r) ∧
  (∀ (M : MM S O) (n g : V O) (m a w1 w2 : UStr) (st : S), m ≠ [] → a ≠ [] → (∀ c ∈ m, isWC c = true) →
    (∀ c ∈ a, isWC c = true) → (∀ c ∈ w1, isSp c = true) → (∀ c ∈ w2, isSp c = true) →
    (do let ep ← epInit M n (.str (m ++ w1 ++ 58 :: w2 ++ a)) g
        let x ← epGetattr M ep "module"; let y ← epGetattr M ep "attr"; pure (x, y)) st = (st, .ok (.str m, .str a)))

theorem epAccessRules_proven : EpAccessRules (S := S) (O := O) := by
  have R := runs_rules isWordCh
  refine ⟨fun M n g s m a e st h => by simp [epInit, epMatch, reText, epMatchStr, h, epGetattr],
    fun M n g s m a e st h => by cases a <;> simp [epInit, epMatch, reText, epMatchStr, h, epGetattr],
    fun M n g s m a e st h => by simp [epInit, epMatch, reText, epMatchStr, h, epGetattr, epExtras],
    fun M n g s m a e st h => by simp [epInit, epMatch, reText, epMatchStr, h, epKey],
    R.1, fun c r hc => R.2.1 c r hc, fun w c r hw hp hc => R.2.2 w c r hw hp hc,
    fun M n g m a w1 w2 st hm ha hwm hwa h1 h2 => ?_⟩
  have hp := (epInitRules_proven (S := S) (O := O)).2.2.2.2.2.2.2.2.1 m a w1 w2 [] hm ha hwm hwa h1 h2 (by simp)
  simp only [List.append_nil, List.append_assoc, List.cons_append] at hp
  simp [epInit, epMatch, reText, epMatchStr, hp, epGetattr]

/-! ### `EntryPoint.load` -/

theorem splitDot_nodot : ∀ a : UStr, 46 ∉ a → splitDot a = [a]
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c ≠ 46 := fun e => h (by simp [e])
    simp [splitDot, hc, splitDot_nodot cs (fun e => h (by simp [e]))]

theorem splitDot_dot : ∀ (a b : UStr), 46 ∉ a → splitDot (a ++ 46 :: b) = a :: splitDot b
  | [], b, _ => by simp [splitDot]
  | c :: cs, b, h => by
    have hc : c ≠ 46 := fun e => h (by simp [e])
    simp [splitDot, hc, splitDot_dot cs b (fun e => h (by simp [e]))]

/-- `EntryPoint.load()` (`__init__.py:218-225`): `import_module(self.module)` raising propagates
(1); else `functools.reduce(getattr, filter(None, (self.attr or '').split('.')), module)`: a
`getattr` step that succeeds goes on from its result (2), one that raises stops with that
exception (3), the end is the object reached (4); `str.split('.')` of a dot-free text is itself
(5), a text with a first dot splits there (6). Together, for `attr = 'a.b'` (both non-empty,
dot-free) `load` is `getattr(getattr(module, 'a'), 'b')` (7), and for no attribute the module
itself (8). The calls that can raise: `import_module` (1), each `getattr` (3). -/
def EpLoadRules : Prop :=
  (∀ (d : D S O) (M : MM S O) (ep : EP O) (s s1 : S) e, M.importModule (.str ep.module) s = (s1, .error e) →
    epLoad d M ep s = (s1, .error e)) ∧
  (∀ (d : D S O) o p ps (s s1 : S) o1, d.getattr o (toStr p) s = (s1, .ok o1) →
    getattrChain d o (p :: ps) s = getattrChain d o1 ps s1) ∧
  (∀ (d : D S O) o p ps (s s1 : S) e, d.getattr o (toStr p) s = (s1, .error e) → getattrChain d o (p :: ps) s = (s1, .error e)) ∧
  (∀ (d : D S O) o (s : S), getattrChain d o [] s = (s, .ok o)) ∧
  (∀ a : UStr, 46 ∉ a → splitDot a = [a]) ∧
  (∀ a b : UStr, 46 ∉ a → splitDot (a ++ 46 :: b) = a :: splitDot b) ∧
  (∀ (d : D S O) (M : MM S O) (ep : EP O) (a b : UStr) (s : S), ep.attr = some (a ++ 46 :: b) → a ≠ [] → b ≠ [] →
    46 ∉ a → 46 ∉ b →
    epLoad d M ep s = (do let m ← M.importModule (.str ep.module); let o ← d.getattr m (toStr a); d.getattr o (toStr b)) s) ∧
  (∀ (d : D S O) (M : MM S O) (ep : EP O) (s : S), ep.attr = none →
    epLoad d M ep s = M.importModule (.str ep.module) s)

theorem epLoadRules_proven : EpLoadRules (S := S) (O := O) := by
  refine ⟨fun d M ep s s1 e h => by simp [epLoad, h],
    fun d o p ps s s1 o1 h => by simp [getattrChain, h],
    fun d o p ps s s1 e h => by simp [getattrChain, h],
    fun d o s => rfl, splitDot_nodot, splitDot_dot,
    fun d M ep a b s h ha hb h1 h2 => ?_, fun d M ep s h => ?_⟩
  · have hs : (splitDot ((ep.attr).getD [])).filter (· ≠ []) = [a, b] := by
      rw [h]; simp [splitDot_dot a b h1, splitDot_nodot b h2, ha, hb]
    simp only [epLoad, hs, RE.bind_apply]
    rcases M.importModule (.str ep.module) s with ⟨s1, _ | m⟩
    · rfl
    · simp only [getattrChain, RE.bind_apply]
      rcases d.getattr m (toStr a) s1 with ⟨s2, _ | o⟩
      · rfl
      · simp only; rcases d.getattr o (toStr b) s2 with ⟨s3, _ | r⟩ <;> rfl
  · have hs : (splitDot ((ep.attr).getD [])).filter (· ≠ []) = [] := by rw [h]; simp [splitDot]
    simp only [epLoad, hs, RE.bind_apply, getattrChain]
    rcases M.importModule (.str ep.module) s with ⟨s1, _ | m⟩ <;> rfl

/-! ### `_for`, `matches`, `_disallow_dist`, `__repr__`, `__hash__` -/

/-- `EntryPoint._for(dist)` (`:251-253`) sets the instance dictionary's `dist` and changes nothing
else: the record after it is the record before with only `dist` replaced (1), so `module`,
`attr`, `extras` and `_key` are unchanged and `ep.dist` reads the new value (2). (The model's
record is the object: `vars(self).update` mutates it in place and `_for` returns `self`; the
whole-record equality says the returned object is that same instance dictionary.)
`_disallow_dist(params)` (`:280-293`): without a `dist` key it does nothing (3), with one it
raises before any `getattr` (`EntryPointRules` 10). `matches(**params)` (`:255-277`) without
`dist` is the loop over the parameters with `getattr(self, param)` being this class's lookup (4);
the loop's calls that can raise: `getattr` (`EntryPointRules` 11), `value == attr` (12), the truth
test of that result (5: propagates as it is, not taken as false); an empty `params` is `True`
(6). -/
def EpMatchRules : Prop :=
  (∀ (ep : EP O) (dist : V O), (epFor ep dist).dist = dist ∧ (epFor ep dist).name = ep.name ∧
      (epFor ep dist).value = ep.value ∧ (epFor ep dist).group = ep.group ∧ (epFor ep dist).module = ep.module ∧
      (epFor ep dist).attr = ep.attr ∧ (epFor ep dist).extras = ep.extras) ∧
  (∀ (M : MM S O) (ep : EP O) dist (s : S), epGetattr M (epFor ep dist) "dist" s = (s, .ok dist)) ∧
  (∀ (params : List (String × V O)) (s : S), params.any (·.1 == "dist") = false → disallowDist params s = (s, .ok ())) ∧
  (∀ (d : D S O) (M : MM S O) ep params (s : S), params.any (·.1 == "dist") = false →
    epMatches d M ep params s = matchLoop d (epGetattr M ep) params s) ∧
  (∀ (d : D S O) get k v ps (s s1 s2 s3 : S) a r e, get k s = (s1, .ok a) → d.eq v a s1 = (s2, .ok r) →
    d.truth r s2 = (s3, .error e) → matchLoop d get ((k, v) :: ps) s = (s3, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) ep (s : S), epMatches d M ep [] s = (s, .ok true))

theorem epMatchRules_proven : EpMatchRules (S := S) (O := O) := by
  refine ⟨fun ep dist => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun M ep dist s => rfl,
    fun params s h => by simp [disallowDist, h],
    fun d M ep params s h => by simp [epMatches, disallowDist, h],
    fun d get k v ps s s1 s2 s3 a r e h h2 h3 => by simp [matchLoop, genGuard, catchC, h, h2, h3],
    fun d M ep s => by simp [epMatches, disallowDist, matchLoop]⟩

/-- `EntryPoint.__repr__` (`:307-311`): `repr(name)`, `repr(value)`, `repr(group)` in that order,
each raising propagating with the state it left (1-3); all three succeeding give the text
(`EntryPointRules` 22). `__hash__` (`:313-314`): `hash(name)`, `hash(value)`, `hash(group)` in
order (`tuple_hash`), each raising propagating (4-6); all succeeding: `EntryPointRules` 24. -/
def EpReprHashRules : Prop :=
  (∀ (d : D S O) (ep : EP O) (s s1 : S) e, d.repr ep.name s = (s1, .error e) → epRepr d ep s = (s1, .error e)) ∧
  (∀ (d : D S O) (ep : EP O) (s s1 s2 : S) a e, d.repr ep.name s = (s1, .ok a) → d.repr ep.value s1 = (s2, .error e) →
    epRepr d ep s = (s2, .error e)) ∧
  (∀ (d : D S O) (ep : EP O) (s s1 s2 s3 : S) a b e, d.repr ep.name s = (s1, .ok a) → d.repr ep.value s1 = (s2, .ok b) →
    d.repr ep.group s2 = (s3, .error e) → epRepr d ep s = (s3, .error e)) ∧
  (∀ (M : MM S O) (ep : EP O) (s s1 : S) e, M.hash ep.name s = (s1, .error e) → epHash M ep s = (s1, .error e)) ∧
  (∀ (M : MM S O) (ep : EP O) (s s1 s2 : S) a e, M.hash ep.name s = (s1, .ok a) → M.hash ep.value s1 = (s2, .error e) →
    epHash M ep s = (s2, .error e)) ∧
  (∀ (M : MM S O) (ep : EP O) (s s1 s2 s3 : S) a b e, M.hash ep.name s = (s1, .ok a) → M.hash ep.value s1 = (s2, .ok b) →
    M.hash ep.group s2 = (s3, .error e) → epHash M ep s = (s3, .error e))

theorem epReprHashRules_proven : EpReprHashRules (S := S) (O := O) := by
  refine ⟨fun d ep s s1 e h => by simp [epRepr, h],
    fun d ep s s1 s2 a e h h2 => by simp [epRepr, h, h2],
    fun d ep s s1 s2 s3 a b e h h2 h3 => by simp [epRepr, h, h2, h3],
    fun M ep s s1 e h => by simp [epHash, tupleHash, hashLanes, h],
    fun M ep s s1 s2 a e h h2 => by simp [epHash, tupleHash, hashLanes, h, h2],
    fun M ep s s1 s2 s3 a b e h h2 h3 => by simp [epHash, tupleHash, hashLanes, h, h2, h3]⟩

/-! ### `PackageNotFoundError.__str__` -/

/-- `PackageNotFoundError.__str__` (`:62-63`): `self.name` (the unpacking of `self.args`) raising
propagates: no argument (1) or more than one (2) is the unpacking `ValueError`; the one argument's
`format(name, '')` raising propagates (3); succeeding gives the message (`EntryPointsRules` 20). -/
def PnfStrRules : Prop :=
  (∀ (d : D S O) (s : S), pnfStr d [] s = (s, .error (mkE "ValueError" "not enough values to unpack (expected 1, got 0)"))) ∧
  (∀ (d : D S O) (x y : V O) zs (s : S), pnfStr d (x :: y :: zs) s =
    (s, .error (mkE "ValueError" ("too many values to unpack (expected 1, got " ++ toString (zs.length + 2) ++ ")")))) ∧
  (∀ (d : D S O) (x : V O) (s s1 : S) e, d.fmt x s = (s1, .error e) → pnfStr d [x] s = (s1, .error e))

theorem pnfStrRules_proven : PnfStrRules (S := S) (O := O) := by
  refine ⟨fun d s => rfl, fun d x y zs s => by simp [pnfStr, pnfName],
    fun d x s s1 e h => by simp [pnfStr, pnfName, h]⟩

/-! ### `EntryPoints` -/

/-- `EntryPoints` (`:317-370`):
`__repr__`: `tuple_repr` reprs every element in order: an element's `repr` succeeding goes on
(1), raising stops with that exception (2, at any position); the text is `cn((r,))` for one
element and `cn((r1, r2, ...))` joined by `', '` for two or more (3), `cn` being
`self.__class__.__name__` (an `EntryPoints` subclass's own name).
`select`: the truth test of `ep.matches(**params)` raising propagates (`StopIteration` as
`RuntimeError`) (4); `matches` raising: `EntryPointsRules` 1.
`names`/`groups`: `{ep.name for ep in self}`/`{ep.group ...}`: the `name` (5)/`group` (6) of each
element is read in order and added (its `getattr` or the set insertion raising propagates: 7, 8);
the end is the set built (9).
`_from_text_for(text, dist)` and `_from_text(text)`: a true `str` text is split into lines and its
named-section lines turned into entry points bound to `dist` (10), `Sectioned.read`'s filter:
a blank or `#` line is skipped (11), a `[n]` line names the section (12), another line is kept
under the current section (13), the lines before the first section dropped by `section_pairs`
(14). The calls that can raise: the text's truth (15), `Pair.parse` and `EntryPoint`
(`EntryPointsRules` 15-16). -/
def EpsRules2 : Prop :=
  (∀ (d : D S O) x xs (s s1 : S) r, d.repr x s = (s1, .ok r) →
    reprAll d (x :: xs) s = (do let rs ← reprAll d xs; pure (r :: rs)) s1) ∧
  (∀ (d : D S O) x xs (s s1 : S) e, d.repr x s = (s1, .error e) → reprAll d (x :: xs) s = (s1, .error e)) ∧
  (∀ (d : D S O) cn xs (s s1 : S) r1 r2 rs, reprAll d xs s = (s1, .ok (r1 :: r2 :: rs)) →
    epsRepr d cn xs s = (s1, .ok (cn ++ u "(" ++ (u "(" ++ (u ", ").intercalate (r1 :: r2 :: rs) ++ u ")") ++ u ")"))) ∧
  (∀ (d : D S O) ep rest params (s s1 s2 : S) r e, callm d ep "matches" [] params s = (s1, .ok r) →
    d.truth r s1 = (s2, .error e) →
    epsSelect d (ep :: rest) params s = (s2, .error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (d : D S O) (M : MM S O) ep eps (s s1 : S) x, d.getattr ep "name" s = (s1, .ok x) →
    epsNames d M (ep :: eps) s = (do let a1 ← M.setAdd [] x; epsAttrSet d M "name" eps a1) s1) ∧
  (∀ (d : D S O) (M : MM S O) ep eps (s s1 : S) x, d.getattr ep "group" s = (s1, .ok x) →
    epsGroups d M (ep :: eps) s = (do let a1 ← M.setAdd [] x; epsAttrSet d M "group" eps a1) s1) ∧
  (∀ (d : D S O) (M : MM S O) attr ep eps acc (s s1 : S) e, d.getattr ep attr s = (s1, .error e) →
    epsAttrSet d M attr (ep :: eps) acc s = (s1, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) attr ep eps acc (s s1 s2 : S) x e, d.getattr ep attr s = (s1, .ok x) →
    M.setAdd acc x s1 = (s2, .error e) → epsAttrSet d M attr (ep :: eps) acc s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) attr acc (s : S), epsAttrSet d M attr [] acc s = (s, .ok acc)) ∧
  (∀ (d : D S O) (M : MM S O) (t : UStr) dist (s s1 : S), d.truth (.str t) s = (s1, .ok true) →
    epsFromTextFor d M (.str t) dist s = (s1, match epsFromPairs dist (namedLines (splitlinesS t)) with
      | .ok eps => .ok eps | .error e => .error e)) ∧
  (∀ l ls name acc, validKeep (stripS l) = false → readValid (l :: ls) name acc = readValid ls name acc) ∧
  (∀ l ls name acc, validKeep (stripS l) = true → (u "[").isPrefixOf (stripS l) → (u "]").isPrefixOf (stripS l).reverse →
    readValid (l :: ls) name acc = readValid ls (some (readLoop.stripBr (stripS l))) acc) ∧
  (∀ l ls name acc, validKeep (stripS l) = true → ¬((u "[").isPrefixOf (stripS l) ∧ (u "]").isPrefixOf (stripS l).reverse) →
    readValid (l :: ls) name acc = readValid ls name (acc ++ [⟨name, stripS l⟩])) ∧
  (∀ lines, namedLines lines = (readValid lines none []).filterMap fun p => p.name.map (·, p.value)) ∧
  (∀ (d : D S O) (M : MM S O) text dist (s s1 : S) e, d.truth text s = (s1, .error e) →
    epsFromTextFor d M text dist s = (s1, .error e))

theorem epsRules2_proven : EpsRules2 (S := S) (O := O) := by
  refine ⟨fun d x xs s s1 r h => by simp [reprAll, h],
    fun d x xs s s1 e h => by simp [reprAll, h],
    fun d cn xs s s1 r1 r2 rs h => by simp [epsRepr, tupleRepr, h],
    fun d ep rest params s s1 s2 r e h h2 => ?_,
    fun d M ep eps s s1 x h => by simp [epsNames, epsAttrSet, h],
    fun d M ep eps s s1 x h => by simp [epsGroups, epsAttrSet, h],
    fun d M attr ep eps acc s s1 e h => by simp [epsAttrSet, h],
    fun d M attr ep eps acc s s1 s2 x e h h2 => by simp [epsAttrSet, h, h2],
    fun d M attr acc s => rfl,
    fun d M t dist s s1 h => ?_,
    fun l ls name acc h => by rw [readValid.eq_2]; simp [h],
    fun l ls name acc h h2 h3 => by rw [readValid.eq_2]; simp [h, h2, h3],
    fun l ls name acc h h2 => by rw [readValid.eq_2]; simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [if_neg h2],
    fun lines => rfl,
    fun d M text dist s s1 e h => by simp [epsFromTextFor, textLines, h]⟩
  · by_cases he : e.isA "StopIteration" = true
    · simp [epsSelect, genGuard, catchC, h, h2, he]
    · simp at he; simp [epsSelect, genGuard, catchC, h, h2, he]
  · simp only [epsFromTextFor, textLines, RE.bind_apply, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, RE.pure_apply]
    cases epsFromPairs dist (namedLines (splitlinesS t)) <;> rfl

/-! ### `Sectioned.read`, `section_pairs` -/

/-- `Sectioned.read(text, filter_)` (`:124-133`), the cases review found unstated: with
`filter_=None` (the default, `filter`'s own truth test of the stripped `str`, no user code) a
non-empty `[...]` line names the section (1) and another non-empty line is `Pair(name, line)`
(2), empty ones skipped (`SectionRules` 7); with a callable filter the truth test of its result
raising `StopIteration` ends the loop (it is `filter`'s `__next__` raising it) (3) and raising
anything else propagates (4). `section_pairs(text)` (`:116-122`) is `read(text, filter_=valid)`'s
pairs with a section name, each value `Pair.parse`d in order (5), on the rules of `readValid`
(`EpsRules2` 11-13); for a text of one header `[g]` and one line `k = v`, it is `[(g, k, v)]`
(6, with `g`, `k`, `v` free of the characters that change the line's shape). -/
def SectionRules2 : Prop :=
  (∀ (d : D S O) l ls name acc (s : S), stripS l ≠ [] → (u "[").isPrefixOf (stripS l) → (u "]").isPrefixOf (stripS l).reverse →
    readLoop d none (l :: ls) name acc s = readLoop d none ls (some (readLoop.stripBr (stripS l))) acc s) ∧
  (∀ (d : D S O) l ls name acc (s : S), stripS l ≠ [] → ¬((u "[").isPrefixOf (stripS l) ∧ (u "]").isPrefixOf (stripS l).reverse) →
    readLoop d none (l :: ls) name acc s = readLoop d none ls name (acc ++ [⟨name, stripS l⟩]) s) ∧
  (∀ (d : D S O) f l ls name acc (s s1 s2 : S) r e, d.call f [.str (stripS l)] [] s = (s1, .ok r) →
    d.truth r s1 = (s2, .error e) → e.isA "StopIteration" = true → readLoop d (some f) (l :: ls) name acc s = (s2, .ok acc)) ∧
  (∀ (d : D S O) f l ls name acc (s s1 s2 : S) r e, d.call f [.str (stripS l)] [] s = (s1, .ok r) →
    d.truth r s1 = (s2, .error e) → e.isA "StopIteration" = false → readLoop d (some f) (l :: ls) name acc s = (s2, .error e)) ∧
  (∀ t : UStr, sectionPairs (O := O) t = ((readValid (splitlinesS t) none []).filterMap fun p => p.name.map (·, p.value)).mapM
    fun (n, v) => do let (a, b) ← pairParse (O := O) v; pure (n, a, b)) ∧
  (∀ (g k v : UStr) l1 l2, stripS l1 = u "[" ++ g ++ u "]" → stripS l2 = k ++ 61 :: v → 61 ∉ k → k ≠ [] →
    k.head? ≠ some 35 → (u "[").isPrefixOf k = false →
    readLoop.stripBr (u "[" ++ g ++ u "]") = g →
    ((readValid [l1, l2] none []).filterMap fun p => p.name.map (·, p.value)).mapM
      (fun (n, v) => do let (a, b) ← pairParse (O := O) v; pure (n, a, b)) = .ok [(g, stripS k, stripS v)])

theorem sectionRules2_proven : SectionRules2 (S := S) (O := O) := by
  refine ⟨fun d l ls name acc s h h2 h3 => ?_, fun d l ls name acc s h h2 => ?_,
    fun d f l ls name acc s s1 s2 r e h h2 he => by simp [readLoop, pyNext, catchC, keepLine, h, h2, he],
    fun d f l ls name acc s s1 s2 r e h h2 he => by simp [readLoop, pyNext, catchC, keepLine, h, h2, he],
    fun t => rfl, fun g k v l1 l2 h1 h2 hk hk0 hk1 hk2 hb => ?_⟩
  · simp [readLoop, pyNext, catchC, keepLine, h, h2, h3]
  · simp only [readLoop, pyNext, catchC, keepLine, RE.bind_apply, RE.catchIf_apply, RE.pure_apply]
    simp only [h, ne_eq, not_false_eq_true, decide_true]; rw [if_neg h2]
  · have hv1 : validKeep (stripS l1) = true := by rw [h1]; simp [validKeep, u, List.isPrefixOf]
    have hp1 : (u "[").isPrefixOf (stripS l1) = true := by rw [h1]; simp [u, List.isPrefixOf]
    have hp2 : (u "]").isPrefixOf (stripS l1).reverse = true := by rw [h1]; simp [u, List.isPrefixOf]
    obtain ⟨c, cs, rfl⟩ : ∃ c cs, k = c :: cs := by cases k with | nil => exact absurd rfl hk0 | cons c cs => exact ⟨c, cs, rfl⟩
    have hc35 : c ≠ 35 := by simpa using hk1
    have hv2 : validKeep (stripS l2) = true := by
      rw [h2]; simp [validKeep, u, List.isPrefixOf, Ne.symm hc35]
    have hn2 : ¬((u "[").isPrefixOf (stripS l2) ∧ (u "]").isPrefixOf (stripS l2).reverse) := by
      rw [h2]; intro ⟨ha, _⟩; simp [u, List.isPrefixOf] at ha hk2; exact hk2 ha
    rw [readValid.eq_2]; simp only [hv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp1, hp2, and_self]
    rw [readValid.eq_2]; simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [if_neg hn2]
    rw [h1, hb, h2]
    have hpp := (fileHashPairRules_proven.2.2.2.1 (O := O) (c :: cs) v hk)
    simp only [List.cons_append] at hpp
    simp [readValid, hpp]; rfl

end PyLean.ImportSys.Meta
