import PyLean.ImportSys.MetaFix2

/-!
Third-round properties of `importlib.metadata` (CPython 3.15.2), closing what the second review
(`coverage/review/Lib__importlib__metadata__*.tsv`, commit c73e25a9) found hollow: Python's
evaluation order in `from_name` and `find_distributions`, `all()` ending on a `StopIteration`
from `__eq__` in `EntryPoint.matches`, the second truth test in `ExceptionTrap.__exit__`,
`functools.wraps` in `ExceptionTrap.raises`/`passes`, object identity in `EntryPoint._for`,
the `$` anchor of `EntryPoint.pattern` after trailing text, `suppress` splitting an exception
group in `PathDistribution.read_text`, dotted stems in `_name_from_stem`, a final word in
`_top_level_declared`, PEP 479 in `unique_everseen`, and the absent substring in
`FoldedCase.index`. Each statement was run on 3.15.2 (`scratch/smoke.py` during the work).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-! ### Evaluation order: `from_name`, `find_distributions` -/

/-- `from_name` (`__init__.py:466`) and `find_distributions` (`:996`): the callee's attribute is
looked up before the arguments are evaluated. `cls._prefer_valid` raising leaves before
`discover` is looked up or called, with the state the lookup left (1); `cls._search_paths`
raising leaves before `context.name` is read (2). With the lookups succeeding, `discover` runs
on the state the `_prefer_valid` lookup left (3), and `context.name` on the state the
`_search_paths` lookup left (4). The bodies' other raising calls: `DiscoverRules2` 0-4,
`PathDistRules2` 7-10. -/
def EvalOrderRules : Prop :=
  (∀ (d : D S O) cls name (s s0 : S) e, d.getattr cls "_prefer_valid" s = (s0, .error e) →
    fromNameBody d cls name s = (s0, .error e)) ∧
  (∀ (d : D S O) cls ctx (s s0 : S) e, d.getattr cls "_search_paths" s = (s0, .error e) →
    mpfFind d cls ctx s = (s0, .error e)) ∧
  (∀ (d : D S O) cls name (s s0 : S) f, d.getattr cls "_prefer_valid" s = (s0, .ok f) →
    fromNameBody d cls name s = (do
      let ds ← callm d cls "discover" [] [("name", name)]
      let pv ← d.call f [ds] []
      let it ← d.iter pv
      match ← d.next it with
      | some x => pure x
      | none => RE.raise (mkE0 "StopIteration")) s0) ∧
  (∀ (d : D S O) cls ctx (s s0 : S) g, d.getattr cls "_search_paths" s = (s0, .ok g) →
    mpfFind d cls ctx s = (do
      let n ← d.getattr ctx "name"
      let p ← d.getattr ctx "path"
      let found ← d.call g [n, p] []
      let it ← d.iter found
      pure (⟨it⟩ : PDMap O)) s0)

theorem evalOrderRules_proven : EvalOrderRules (S := S) (O := O) :=
  ⟨fun d cls name s s0 e h => by simp [fromNameBody, h],
   fun d cls ctx s s0 e h => by simp [mpfFind, h],
   fun d cls name s s0 f h => by simp only [fromNameBody, RE.bind_apply, h]; rfl,
   fun d cls ctx s s0 g h => by simp [mpfFind, h]⟩

/-! ### `EntryPoint.matches`: `all()` and `StopIteration` -/

/-- `EntryPoint.matches(**params)` (`:255-277`) without `dist`, the first parameter `(k, v)`:
`getattr(self, k)` (the generator; a `StopIteration` is `RuntimeError`, `EntryPointRules` 11)
then `operator.eq(v, attr)` called by `map_next`. Its raising `StopIteration` (or a subclass)
ends `map`, and `builtin_all` (`Python/bltinmodule.c:399-420`) clears it and returns `True`,
whatever the later parameters are (1); any other exception propagates (2); the truth test of the
result raising `StopIteration` propagates as it is (`:402-407`), not as `True` (3). -/
def MatchesStopRules : Prop :=
  (∀ (d : D S O) (M : MM S O) ep k v ps (s s1 s2 : S) a e, ((k, v) :: ps).any (·.1 == "dist") = false →
    epGetattr M ep k s = (s1, .ok a) → d.eq v a s1 = (s2, .error e) → e.isA "StopIteration" = true →
    epMatches d M ep ((k, v) :: ps) s = (s2, .ok true)) ∧
  (∀ (d : D S O) (M : MM S O) ep k v ps (s s1 s2 : S) a e, ((k, v) :: ps).any (·.1 == "dist") = false →
    epGetattr M ep k s = (s1, .ok a) → d.eq v a s1 = (s2, .error e) → e.isA "StopIteration" = false →
    epMatches d M ep ((k, v) :: ps) s = (s2, .error e)) ∧
  (∀ (d : D S O) (M : MM S O) ep k v ps (s s1 s2 s3 : S) a r e, ((k, v) :: ps).any (·.1 == "dist") = false →
    epGetattr M ep k s = (s1, .ok a) → d.eq v a s1 = (s2, .ok r) → d.truth r s2 = (s3, .error e) →
    e.isA "StopIteration" = true → epMatches d M ep ((k, v) :: ps) s = (s3, .error e))

theorem matchesStopRules_proven : MatchesStopRules (S := S) (O := O) := by
  refine ⟨fun d M ep k v ps s s1 s2 a e hd h h2 he => ?_, fun d M ep k v ps s s1 s2 a e hd h h2 he => ?_,
    fun d M ep k v ps s s1 s2 s3 a r e hd h h2 h3 _ => ?_⟩
  · simp [epMatches, disallowDist, hd, matchLoop, genGuard, catchC, h, h2, he]
  · simp [epMatches, disallowDist, hd, matchLoop, genGuard, catchC, h, h2, he]
  · simp [epMatches, disallowDist, hd, matchLoop, genGuard, catchC, h, h2, h3]

/-! ### `ExceptionTrap.__exit__`: the second truth test -/

/-- `ExceptionTrap.__exit__(*exc_info)` (`_context.py:62-67`) with a false `type`: `matches` is
`type` itself and `if matches:` calls its `__bool__` a second time. That second test true
stores `exc_info` and returns `type` (1); false keeps `exc_info` and returns `type` (2); raising
propagates with the state it left (3). With a true `type`, `matches` is the `bool` from
`issubclass` and the second test runs no user code (`HelperRules` 18). -/
def EtExitRules : Prop :=
  (∀ (d : D S O) issub excs ty rest cur (s s1 s2 : S), d.truth ty s = (s1, .ok false) → d.truth ty s1 = (s2, .ok true) →
    etExit d issub excs (ty :: rest) cur s = (s2, .ok (ty, ty :: rest))) ∧
  (∀ (d : D S O) issub excs ty rest cur (s s1 s2 : S), d.truth ty s = (s1, .ok false) → d.truth ty s1 = (s2, .ok false) →
    etExit d issub excs (ty :: rest) cur s = (s2, .ok (ty, cur))) ∧
  (∀ (d : D S O) issub excs ty rest cur (s s1 s2 : S) e, d.truth ty s = (s1, .ok false) → d.truth ty s1 = (s2, .error e) →
    etExit d issub excs (ty :: rest) cur s = (s2, .error e))

theorem etExitRules_proven : EtExitRules (S := S) (O := O) :=
  ⟨fun d issub excs ty rest cur s s1 s2 h h2 => by simp [etExit, h, h2],
   fun d issub excs ty rest cur s s1 s2 h h2 => by simp [etExit, h, h2],
   fun d issub excs ty rest cur s s1 s2 e h h2 => by simp [etExit, h, h2]⟩

/-! ### `ExceptionTrap.raises`/`passes`: `functools.wraps` -/

/-- `raises(func)` and `passes(func)` at decoration time (`_context.py:72-118`), through
`functools.wraps(func)`/`update_wrapper` (`Lib/functools.py:35-63`). The six names are assigned
in `WRAPPER_ASSIGNMENTS` order (1). Per name: `getattr(func, name)` raising `AttributeError` skips
it, the wrapper unchanged (2); raising anything else propagates (3); a value is stored by the
setter (4). The setters: `__module__`/`__doc__` take anything (5); `__name__`/`__qualname__` a
`str` (6) else `TypeError` (7); `__annotate__` `None` or a callable (8) else `TypeError` (9);
`__type_params__` a `tuple` (10) else `TypeError` (11). After the six: `func.__dict__` raising
`AttributeError` leaves the dict as it is, then `__wrapped__` is set (12); another exception
propagates (13); the update raising propagates (14); the store of `__wrapped__` comes after the
update (15). Whole: a `func` whose six attributes and `__dict__` read without effect and are of
the right types gives the wrapper carrying them, `__wrapped__ = func` stored last; `raises`
records `bool`, `passes` `operator.not_` (16). -/
def WrapsRules : Prop :=
  wrapperAssignments = ["__module__", "__name__", "__qualname__", "__doc__", "__annotate__", "__type_params__"] ∧
  (∀ (d : D S O) (F : FnX S O) wrapped a as w (s s1 : S) e, d.getattr wrapped a s = (s1, .error e) →
    e.isA "AttributeError" = true → wrapAssign d F wrapped (a :: as) w s = wrapAssign d F wrapped as w s1) ∧
  (∀ (d : D S O) (F : FnX S O) wrapped a as w (s s1 : S) e, d.getattr wrapped a s = (s1, .error e) →
    e.isA "AttributeError" = false → wrapAssign d F wrapped (a :: as) w s = (s1, .error e)) ∧
  (∀ (d : D S O) (F : FnX S O) wrapped a as w (s s1 : S) v, d.getattr wrapped a s = (s1, .ok v) →
    wrapAssign d F wrapped (a :: as) w s = (do let w1 ← fnSetattr F w a v; wrapAssign d F wrapped as w1) s1) ∧
  (∀ (F : FnX S O) w v (s : S), fnSetattr F w "__module__" v s = (s, .ok { w with module := v }) ∧
    fnSetattr F w "__doc__" v s = (s, .ok { w with doc := v })) ∧
  (∀ (F : FnX S O) w v (s : S), F.isStr v = true → fnSetattr F w "__name__" v s = (s, .ok { w with name := v }) ∧
    fnSetattr F w "__qualname__" v s = (s, .ok { w with qualname := v })) ∧
  (∀ (F : FnX S O) w v (s : S), F.isStr v = false →
    fnSetattr F w "__name__" v s = (s, .error (mkE "TypeError" "__name__ must be set to a string object")) ∧
    fnSetattr F w "__qualname__" v s = (s, .error (mkE "TypeError" "__qualname__ must be set to a string object"))) ∧
  (∀ (F : FnX S O) w v (s : S), (isNoneV v || F.callable v) = true →
    fnSetattr F w "__annotate__" v s = (s, .ok { w with annotate := v })) ∧
  (∀ (F : FnX S O) w v (s : S), (isNoneV v || F.callable v) = false →
    fnSetattr F w "__annotate__" v s = (s, .error (mkE "TypeError" "__annotate__ must be callable or None"))) ∧
  (∀ (F : FnX S O) w v (s : S), F.isTuple v = true → fnSetattr F w "__type_params__" v s = (s, .ok { w with typeParams := v })) ∧
  (∀ (F : FnX S O) w v (s : S), F.isTuple v = false →
    fnSetattr F w "__type_params__" v s = (s, .error (mkE "TypeError" "__type_params__ must be set to a tuple"))) ∧
  (∀ (d : D S O) (F : FnX S O) w wrapped (s s1 s2 : S) w1 e, wrapAssign d F wrapped wrapperAssignments w s = (s1, .ok w1) →
    d.getattr wrapped "__dict__" s1 = (s2, .error e) → e.isA "AttributeError" = true →
    updateWrapper d F w wrapped s = (do let it ← F.setitem w1.dict (.str (u "__wrapped__")) wrapped; pure { w1 with dict := it }) s2) ∧
  (∀ (d : D S O) (F : FnX S O) w wrapped (s s1 s2 : S) w1 e, wrapAssign d F wrapped wrapperAssignments w s = (s1, .ok w1) →
    d.getattr wrapped "__dict__" s1 = (s2, .error e) → e.isA "AttributeError" = false →
    updateWrapper d F w wrapped s = (s2, .error e)) ∧
  (∀ (d : D S O) (F : FnX S O) w wrapped (s s1 s2 s3 : S) w1 src e, wrapAssign d F wrapped wrapperAssignments w s = (s1, .ok w1) →
    d.getattr wrapped "__dict__" s1 = (s2, .ok src) → F.update w1.dict src s2 = (s3, .error e) →
    updateWrapper d F w wrapped s = (s3, .error e)) ∧
  (∀ (d : D S O) (F : FnX S O) w wrapped (s s1 s2 s3 : S) w1 src items, wrapAssign d F wrapped wrapperAssignments w s = (s1, .ok w1) →
    d.getattr wrapped "__dict__" s1 = (s2, .ok src) → F.update w1.dict src s2 = (s3, .ok items) →
    updateWrapper d F w wrapped s = (do let it ← F.setitem items (.str (u "__wrapped__")) wrapped; pure { w1 with dict := it }) s3) ∧
  (∀ (d : D S O) (F : FnX S O) func (val : String → V O) src items items2 (s : S),
    (∀ a ∈ wrapperAssignments, d.getattr func a s = (s, .ok (val a))) →
    F.isStr (val "__name__") = true → F.isStr (val "__qualname__") = true →
    (isNoneV (val "__annotate__") || F.callable (val "__annotate__")) = true → F.isTuple (val "__type_params__") = true →
    d.getattr func "__dict__" s = (s, .ok src) → F.update [] src s = (s, .ok items) →
    F.setitem items (.str (u "__wrapped__")) func s = (s, .ok items2) →
    let w : WrapFn O := ⟨val "__module__", val "__name__", val "__qualname__", val "__doc__",
      val "__annotate__", val "__type_params__", items2⟩
    etRaisesDec d F func s = (s, .ok (w, false)) ∧ etPassesDec d F func s = (s, .ok (w, true)))

theorem wrapsRules_proven : WrapsRules (S := S) (O := O) := by
  refine ⟨rfl, fun d F wrapped a as w s s1 e h he => by simp [wrapAssign, catchC, h, he],
    fun d F wrapped a as w s s1 e h he => by simp [wrapAssign, catchC, h, he],
    fun d F wrapped a as w s s1 v h => by simp [wrapAssign, catchC, h],
    fun F w v s => ⟨rfl, rfl⟩,
    fun F w v s h => by simp [fnSetattr, h],
    fun F w v s h => by simp [fnSetattr, h],
    fun F w v s h => by simp [fnSetattr, h],
    fun F w v s h => by simp [fnSetattr, h],
    fun F w v s h => by simp [fnSetattr, h],
    fun F w v s h => by simp [fnSetattr, h],
    fun d F w wrapped s s1 s2 w1 e h h2 he => by simp [updateWrapper, catchC, h, h2, he],
    fun d F w wrapped s s1 s2 w1 e h h2 he => by simp [updateWrapper, catchC, h, h2, he],
    fun d F w wrapped s s1 s2 s3 w1 src e h h2 h3 => by simp [updateWrapper, catchC, h, h2, h3],
    fun d F w wrapped s s1 s2 s3 w1 src items h h2 h3 => by simp [updateWrapper, catchC, h, h2, h3],
    fun d F func val src items items2 s hv hn hq ha ht hd hu hs => ?_⟩
  · have g : ∀ a ∈ wrapperAssignments, d.getattr func a s = (s, .ok (val a)) := hv
    simp only [wrapperAssignments, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := g
    have ha' : isNoneV (val "__annotate__") = true ∨ F.callable (val "__annotate__") = true := by simpa using ha
    refine ⟨?_, ?_⟩ <;>
    simp [etRaisesDec, etPassesDec, etDecorate, updateWrapper, wrapperAssignments, wrapAssign, catchC,
      g1, g2, g3, g4, g5, g6, fnSetattr, hn, hq, ht, hd, hu, hs, ha', wrapperInit]

/-! ### `EntryPoint._for`: identity -/

/-- `EntryPoint._for(dist)` (`:251-253`) on `EntryPoint` objects by identity: it returns the very
object it was called on (1), that object's instance dictionary now holds `dist` and keeps
`name`/`value`/`group` and the cached `_match` (2), so any other reference to it sees `dist`
through `getattr` (3); every other object is unchanged (4). A `_for` returning a fresh copy (a
new id, or the old object unchanged) fails 1 or 2. -/
def EpForRules : Prop :=
  (∀ (h : Nat → Option (EP O)) self dist, (epForH h self dist).2 = self) ∧
  (∀ (h : Nat → Option (EP O)) self ep dist, h self = some ep →
    (epForH h self dist).1 self = some { ep with dist := dist }) ∧
  (∀ (M : MM S O) (h : Nat → Option (EP O)) self ep dist (st : S), h self = some ep →
    ∃ ep', (epForH h self dist).1 (epForH h self dist).2 = some ep' ∧ epGetattr M ep' "dist" st = (st, .ok dist) ∧
      epGetattr M ep' "name" st = (st, .ok ep.name) ∧ epGetattr M ep' "value" st = (st, .ok ep.value)) ∧
  (∀ (h : Nat → Option (EP O)) self dist i, i ≠ self → (epForH h self dist).1 i = h i)

theorem epForRules_proven : EpForRules (S := S) (O := O) :=
  ⟨fun h self dist => rfl,
   fun h self ep dist hs => by simp [epForH, hs, epFor],
   fun M h self ep dist st hs => ⟨{ ep with dist := dist }, by simp [epForH, hs, epFor], rfl, rfl, rfl⟩,
   fun h self dist i hi => by simp [epForH, hi]⟩

/-! ### `EntryPoint.pattern`: the `$` anchor after trailing text -/

theorem mf3_isSp_notWC (c : Nat) (h : isSp c = true) : isWC c = false := by
  unfold isSp UnicodeObj.isSpace at h
  split at h
  · simp [UnicodeObj.asciiWhitespace] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp [UnicodeObj.isWhitespaceDb, UnicodeObj.Tables.whitespace] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mf3_takeWhile_app (p : Nat → Bool) : ∀ (m t : UStr), (∀ x ∈ m, p x = true) →
    (∀ c r, t = c :: r → p c = false) → (m ++ t).takeWhile p = m
  | [], [], _, _ => rfl
  | [], c :: r, _, ht => by simp [List.takeWhile, ht c r rfl]
  | x :: xs, t, hm, ht => by
    have hx : p x = true := hm x (by simp)
    simp [List.takeWhile, hx, mf3_takeWhile_app p xs t (fun y hy => hm y (by simp [hy])) ht]

theorem mf3_dropWhile_app (p : Nat → Bool) : ∀ (m t : UStr), (∀ x ∈ m, p x = true) → (m ++ t).dropWhile p = t.dropWhile p
  | [], t, _ => rfl
  | x :: xs, t, hm => by
    have hx : p x = true := hm x (by simp)
    simp [List.dropWhile, hx, mf3_dropWhile_app p xs t (fun y hy => hm y (by simp [hy]))]

theorem mf3_dropWhile_stop (p : Nat → Bool) (c : Nat) (r : UStr) (hc : p c = false) : (c :: r).dropWhile p = c :: r := by
  simp [List.dropWhile, hc]

/-- `EntryPoint.pattern.match(value)` (`__init__.py:187-191`) on a value with text after
whitespace that `$` cannot meet: `module` then whitespace then a code point that is neither
whitespace, `:` nor `[` (`'m x'`, `'m ]'`) does not match (1); `module:attr`, whitespace, then a
code point that is neither whitespace nor `[` (`'m:a x'`, `'m:a :'`) does not match (2); a
module followed by whitespace only matches with no attribute or extras (`'m  '`, `'m \n'`) (3);
the instances `'m x'`, `'m:a x'`, `'m\tx'`, `'m:a [x] y'` are no match and `'m  '` is `('m', None,
None)` (4). Whitespace is `str.isspace`'s set, `\s` of `re` on `str` (`isSp`); a whitespace code
point is never a word code point (`mf3_isSp_notWC`, by cases on the 29 of them). -/
def EpParseTrailRules : Prop :=
  (∀ (m ws : UStr) c r, m ≠ [] → (∀ x ∈ m, isWC x = true) → ws ≠ [] → (∀ x ∈ ws, isSp x = true) →
    isSp c = false → c ≠ 58 → c ≠ 91 → epParse (m ++ ws ++ c :: r) = none) ∧
  (∀ (m a ws : UStr) c r, m ≠ [] → (∀ x ∈ m, isWC x = true) → a ≠ [] → (∀ x ∈ a, isWC x = true) →
    ws ≠ [] → (∀ x ∈ ws, isSp x = true) → isSp c = false → c ≠ 91 →
    epParse (m ++ 58 :: a ++ ws ++ c :: r) = none) ∧
  (∀ (m ws : UStr), m ≠ [] → (∀ x ∈ m, isWC x = true) → (∀ x ∈ ws, isSp x = true) →
    epParse (m ++ ws) = some (m, none, none)) ∧
  (epParse (u "m x") = none ∧ epParse (u "m:a x") = none ∧ epParse (u "m\tx") = none ∧
    epParse (u "m:a [x] y") = none ∧ epParse (u "m  ") = some (u "m", none, none))

theorem epParseTrailRules_proven : EpParseTrailRules := by
  refine ⟨fun m ws c r hm hmw hws hsp hc h58 h91 => ?_, fun m a ws c r hm hmw ha haw hws hsp hc h91 => ?_,
    fun m ws hm hmw hsp => ?_, by decide⟩
  · obtain ⟨w0, wr, rfl⟩ : ∃ w0 wr, ws = w0 :: wr := by
      cases ws with | nil => exact absurd rfl hws | cons w0 wr => exact ⟨w0, wr, rfl⟩
    have hw0 : isWC w0 = false := mf3_isSp_notWC w0 (hsp w0 (by simp))
    have h1 : (m ++ (w0 :: wr) ++ c :: r).takeWhile isWC = m := by
      rw [List.append_assoc]; exact mf3_takeWhile_app isWC m _ hmw (fun c' r' he => by
        simp at he; rw [← he.1]; exact hw0)
    have h2 : (m ++ (w0 :: wr) ++ c :: r).dropWhile isWC = (w0 :: wr) ++ c :: r := by
      rw [List.append_assoc, mf3_dropWhile_app isWC m _ hmw]; simp [List.dropWhile, hw0]
    have h3 : ((w0 :: wr) ++ c :: r).dropWhile isSp = c :: r := by
      rw [mf3_dropWhile_app isSp _ _ hsp, mf3_dropWhile_stop isSp c r hc]
    have hc10 : c ≠ 10 := by intro e; subst e; simp [isSp] at hc; revert hc; decide
    unfold epParse
    simp only [h1, h2, h3, hm, ↓reduceIte]
    simp [h58, extrasEnd, h91, dollarOk, hc10]
  · obtain ⟨w0, wr, rfl⟩ : ∃ w0 wr, ws = w0 :: wr := by
      cases ws with | nil => exact absurd rfl hws | cons w0 wr => exact ⟨w0, wr, rfl⟩
    obtain ⟨a0, ar, rfl⟩ : ∃ a0 ar, a = a0 :: ar := by
      cases a with | nil => exact absurd rfl ha | cons a0 ar => exact ⟨a0, ar, rfl⟩
    have hw0 : isWC w0 = false := mf3_isSp_notWC w0 (hsp w0 (by simp))
    have h58w : isWC 58 = false := by decide
    have h58s : isSp 58 = false := by decide
    have ha0 : isWC a0 = true := haw a0 (by simp)
    have ha0s : isSp a0 = false := by
      cases hh : isSp a0
      · rfl
      · have := mf3_isSp_notWC a0 hh; rw [ha0] at this; exact absurd this (by simp)
    have h1 : (m ++ 58 :: (a0 :: ar) ++ (w0 :: wr) ++ c :: r).takeWhile isWC = m := by
      simp only [List.append_assoc, List.cons_append]
      exact mf3_takeWhile_app isWC m _ hmw (fun c' r' he => by simp at he; rw [← he.1]; exact h58w)
    have h2 : (m ++ 58 :: (a0 :: ar) ++ (w0 :: wr) ++ c :: r).dropWhile isWC =
        58 :: ((a0 :: ar) ++ (w0 :: wr) ++ c :: r) := by
      simp only [List.append_assoc, List.cons_append]
      rw [mf3_dropWhile_app isWC m _ hmw]; simp [List.dropWhile, h58w]
    have h3 : (58 :: ((a0 :: ar) ++ (w0 :: wr) ++ c :: r)).dropWhile isSp =
        58 :: ((a0 :: ar) ++ (w0 :: wr) ++ c :: r) := mf3_dropWhile_stop isSp 58 _ h58s
    have h4 : ((a0 :: ar) ++ (w0 :: wr) ++ c :: r).dropWhile isSp = (a0 :: ar) ++ (w0 :: wr) ++ c :: r := by
      simp only [List.cons_append]; exact mf3_dropWhile_stop isSp a0 _ ha0s
    have h5 : ((a0 :: ar) ++ (w0 :: wr) ++ c :: r).takeWhile isWC = a0 :: ar := by
      simp only [List.append_assoc]
      exact mf3_takeWhile_app isWC _ _ haw (fun c' r' he => by simp at he; rw [← he.1]; exact hw0)
    have h6 : ((a0 :: ar) ++ (w0 :: wr) ++ c :: r).dropWhile isWC = (w0 :: wr) ++ c :: r := by
      simp only [List.append_assoc]
      rw [mf3_dropWhile_app isWC _ _ haw]; simp [List.dropWhile, hw0]
    have h7 : ((w0 :: wr) ++ c :: r).dropWhile isSp = c :: r := by
      rw [mf3_dropWhile_app isSp _ _ hsp, mf3_dropWhile_stop isSp c r hc]
    have hc10 : c ≠ 10 := by intro e; subst e; simp [isSp] at hc; revert hc; decide
    unfold epParse
    simp only [h1, h2, h3, hm, ↓reduceIte, h4, h5, h6, h7]
    simp [extrasEnd, h91, dollarOk, hc10]
  · have h1 : (m ++ ws).takeWhile isWC = m := by
      apply mf3_takeWhile_app isWC m ws hmw
      intro c r he; exact mf3_isSp_notWC c (hsp c (by simp [he]))
    have h2 : (m ++ ws).dropWhile isWC = ws := by
      rw [mf3_dropWhile_app isWC m ws hmw]
      cases ws with
      | nil => rfl
      | cons w0 wr => exact mf3_dropWhile_stop isWC w0 wr (mf3_isSp_notWC w0 (hsp w0 (by simp)))
    have h3 : ws.dropWhile isSp = [] := by
      have := mf3_dropWhile_app isSp ws [] hsp; simpa using this
    unfold epParse
    simp [h1, h2, h3, hm, extrasEnd, dollarOk]

/-! ### `PathDistribution.read_text`: `suppress` and exception groups -/

/-- The exception `ExceptionGroup('', [FileNotFoundError()])` raises: its class's MRO. -/
def egOf (args : List (V O)) : PE O :=
  { mro := ["ExceptionGroup", "BaseExceptionGroup", "Exception", "BaseException"], args := args }

/-- `PathDistribution.read_text(filename)` (`:1020-1030`), an exception group raised by
`joinpath` or `read_text`: `suppress.__exit__` (`Lib/contextlib.py:512-534`) splits it by the five
classes (`exc.split`, which may raise): every leaf suppressed (`rest is None`) gives `None` (1,
4); a remainder is raised (2, 5); the split raising propagates (3, 6). The instance
`ExceptionGroup('', [FileNotFoundError()])` read with a split leaving nothing gives `None` (7). -/
def ReadTextGroupRules : Prop :=
  (∀ (d : D S O) path fn (s s1 s2 : S) p e, callm d path "joinpath" [fn] [] s = (s1, .ok p) →
    callm d p "read_text" [] [("encoding", .str (u "utf-8"))] s1 = (s2, .error e) →
    ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"].any e.isA = false →
    e.isA "BaseExceptionGroup" = true → ∀ s3,
    (d.split e ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"] s2 = (s3, .ok none) →
      pdReadText d path fn s = (s3, .ok .none)) ∧
    (∀ r, d.split e ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"] s2 = (s3, .ok (some r)) →
      pdReadText d path fn s = (s3, .error r)) ∧
    (∀ e2, d.split e ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"] s2 = (s3, .error e2) →
      pdReadText d path fn s = (s3, .error e2))) ∧
  (∀ (d : D S O) path fn (s s1 : S) e, callm d path "joinpath" [fn] [] s = (s1, .error e) →
    ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"].any e.isA = false →
    e.isA "BaseExceptionGroup" = true → ∀ s3,
    (d.split e ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"] s1 = (s3, .ok none) →
      pdReadText d path fn s = (s3, .ok .none)) ∧
    (∀ r, d.split e ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"] s1 = (s3, .ok (some r)) →
      pdReadText d path fn s = (s3, .error r)) ∧
    (∀ e2, d.split e ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"] s1 = (s3, .error e2) →
      pdReadText d path fn s = (s3, .error e2))) ∧
  (∀ (d : D S O) path fn (s s1 s2 s3 : S) p args, callm d path "joinpath" [fn] [] s = (s1, .ok p) →
    callm d p "read_text" [] [("encoding", .str (u "utf-8"))] s1 = (s2, .error (egOf args)) →
    d.split (egOf args) ["FileNotFoundError", "IsADirectoryError", "KeyError", "NotADirectoryError", "PermissionError"] s2 = (s3, .ok none) →
    pdReadText d path fn s = (s3, .ok .none))

theorem readTextGroupRules_proven : ReadTextGroupRules (S := S) (O := O) := by
  refine ⟨fun d path fn s s1 s2 p e h h2 hc hg s3 => ⟨fun h3 => ?_, fun r h3 => ?_, fun e2 h3 => ?_⟩,
    fun d path fn s s1 e h hc hg s3 => ⟨fun h3 => ?_, fun r h3 => ?_, fun e2 h3 => ?_⟩,
    fun d path fn s s1 s2 s3 p args h h2 h3 => ?_⟩
  · simp [pdReadText, suppressC, suppressExit, h, h2, hc, hg, h3]
  · simp [pdReadText, suppressC, suppressExit, h, h2, hc, hg, h3]
  · simp [pdReadText, suppressC, suppressExit, h, h2, hc, hg, h3]
  · simp [pdReadText, suppressC, suppressExit, h, hc, hg, h3]
  · simp [pdReadText, suppressC, suppressExit, h, hc, hg, h3]
  · simp [pdReadText, suppressC, suppressExit, h, hc, hg, h3]
  · simp only [egOf] at h2 h3; simp [pdReadText, suppressC, suppressExit, h, h2, h3, PE.isA]

/-! ### `_name_from_stem`: dotted stems -/

theorem mf3_leadDots_false (p : UStr) (dot : Nat) : ∀ n i, (∀ j, i ≤ j → j < dot → p[j]? = some 46) →
    leadDots p dot n i = false
  | 0, _, _ => rfl
  | n + 1, i, h => by
    unfold leadDots
    by_cases hi : i < dot
    · simp only [hi, ↓reduceIte, h i (Nat.le_refl i) hi, ne_eq, not_true_eq_false]
      exact mf3_leadDots_false p dot n (i + 1) (fun j hj hj2 => h j (by omega) hj2)
    · simp [hi]

theorem mf3_splitext_dots (n e : UStr) (hn : ∀ c ∈ n, c = 46) (he46 : 46 ∉ e) (he47 : 47 ∉ e) :
    splitext (n ++ 46 :: e) = (n ++ 46 :: e, []) := by
  have h47 : 47 ∉ n := fun h => by have := hn 47 h; omega
  have hs : rfindCh 47 (n ++ 46 :: e) = -1 := by
    unfold rfindCh; apply rfindAux_absent; simp; exact ⟨h47, he47⟩
  have hd : rfindCh 46 (n ++ 46 :: e) = n.length := by
    unfold rfindCh; rw [rfindAux_last 46 n e 0 _ he46]; simp
  have hlt : (n.length : Int) > -1 := by omega
  unfold splitext
  simp only [hs, hd, hlt, ↓reduceIte]
  have hl : leadDots (n ++ 46 :: e) (n.length : Int).toNat (n ++ 46 :: e).length ((-1 : Int) + 1).toNat = false := by
    apply mf3_leadDots_false
    intro j _ hj
    have hj' : j < n.length := by simpa using hj
    rw [List.getElem?_append_left hj', List.getElem?_eq_getElem hj', hn _ (List.getElem_mem hj')]
  simp only [hl]; rfl

/-- `PathDistribution._name_from_stem(stem)` (`:1050-1064`) on stems starting with dots
(`posixpath.splitext` skips leading dots, `Lib/genericpath.py:182-186`): a slash-free name that
holds a code point other than `.` (dots anywhere) before `.egg-info` gives that name's part
before the first `-` (`'.foo.egg-info'` is `'.foo'`) (1; `.dist-info`: `PathDistRules2` 14); a
stem made of dots only before `.dist-info`/`.egg-info` (`'..dist-info'`, `'.dist-info'`) has no
extension, so `None` (2); the instances (3). -/
def NameFromStemDotRules : Prop :=
  (∀ n : UStr, (∃ c ∈ n, c ≠ 46) → 47 ∉ n → nameFromStem (n ++ u ".egg-info") = some (partitionS n [45]).1) ∧
  (∀ n : UStr, (∀ c ∈ n, c = 46) →
    nameFromStem (n ++ u ".dist-info") = none ∧ nameFromStem (n ++ u ".egg-info") = none) ∧
  (nameFromStem (u ".foo.egg-info") = some (u ".foo") ∧ nameFromStem (u "..dist-info") = none ∧
    nameFromStem (u "...a-b.egg-info") = some (u "...a") ∧ nameFromStem (u ".-x.egg-info") = some (u "."))

theorem nameFromStemDotRules_proven : NameFromStemDotRules := by
  have hg : u ".egg-info" = 46 :: u "egg-info" := rfl
  have hd : u ".dist-info" = 46 :: u "dist-info" := rfl
  have hg1 : 46 ∉ u "egg-info" := by decide
  have hg2 : 47 ∉ u "egg-info" := by decide
  have hd1 : 46 ∉ u "dist-info" := by decide
  have hd2 : 47 ∉ u "dist-info" := by decide
  refine ⟨fun n hc h47 => ?_, fun n hn => ⟨?_, ?_⟩, by decide⟩
  · rw [hg]; unfold nameFromStem; rw [splitext_ext2 n _ hc h47 hg1 hg2]; simp [← hg]; rfl
  · rw [hd]; unfold nameFromStem; rw [mf3_splitext_dots n _ hn hd1 hd2]; simp [← hd]; decide
  · rw [hg]; unfold nameFromStem; rw [mf3_splitext_dots n _ hn hg1 hg2]; simp [← hg]; decide

/-! ### `_top_level_declared`: a final word -/

theorem mf3_runsOf_nil (p : Nat → Bool) : ∀ n, runsOf p n [] = []
  | 0 => rfl
  | _ + 1 => by simp [runsOf]

theorem mf3_runsOf_final (p : Nat → Bool) (w : UStr) (n : Nat) (hw : w ≠ []) (hp : ∀ x ∈ w, p x = true) :
    runsOf p (n + 1) w = [w] := by
  obtain ⟨y, ys, rfl⟩ : ∃ y ys, w = y :: ys := by
    cases w with | nil => exact absurd rfl hw | cons y ys => exact ⟨y, ys, rfl⟩
  have hy : p y = true := hp y (by simp)
  have hd : (y :: ys).dropWhile (fun x => !p x) = y :: ys := by simp [List.dropWhile, hy]
  have ht : (y :: ys).takeWhile p = y :: ys := by
    have := mf3_takeWhile_app p (y :: ys) [] hp (fun c r h => by simp at h); simpa using this
  have hdr : (y :: ys).dropWhile p = [] := by
    have := mf3_dropWhile_app p (y :: ys) [] hp; simpa using this
  rw [runsOf, hd, if_neg (by simp), ht, hdr, mf3_runsOf_nil]

/-- `_top_level_declared(dist)` (`:1164-1165`): `str.split()` of a text whose last word has no
whitespace after it keeps that word (`'foo'` is `['foo']`) (1), so with `PathDistRules2` 17-19
(empty, a leading whitespace code point, a word then whitespace) every text's split is pinned;
`top_level.txt` reading `'foo'` gives `['foo']` (2); `' a\tb\n c'` splits to `['a', 'b', 'c']`
(3). -/
def TopLevelFinalRules : Prop :=
  (∀ w : UStr, w ≠ [] → (∀ x ∈ w, isSp x = false) → splitWs w = [w]) ∧
  (∀ (d : D S O) (M : MM S O) dist (s s1 s2 : S), readText d dist "top_level.txt" s = (s1, .ok (.str (u "foo"))) →
    d.truth (.str (u "foo")) s1 = (s2, .ok true) → topLevelDeclared d M dist s = (s2, .ok [u "foo"])) ∧
  splitWs (u " a\tb\n c") = [u "a", u "b", u "c"]

theorem topLevelFinalRules_proven : TopLevelFinalRules (S := S) (O := O) := by
  refine ⟨fun w hw hp => ?_, fun d M dist s s1 s2 h h2 => ?_, by decide⟩
  · unfold splitWs; exact mf3_runsOf_final _ w _ hw (fun x hx => by simp [hp x hx])
  · have : splitWs (u "foo") = [u "foo"] := by decide
    simp [topLevelDeclared, h, h2, this]

/-! ### `unique_everseen`: `StopIteration` (PEP 479) -/

/-- `unique_everseen(iterable, key)` (`_itertools.py:5-20`), the `StopIteration` paths. Without a
key: `filterfalse`'s `next` raising `StopIteration` (the source, or the `seen.__contains__` test
in `filterfalse_next`) is the `for` loop's end (1); `seen.add(element)` raising `StopIteration`
leaves the body, and at the frame boundary (`ueNext`, `pep479`) it is
`RuntimeError('generator raised StopIteration')` (2). With a key: the source's `next` raising
`StopIteration` is the end (3); `key(element)` (4), `k not in seen` (5) and `seen.add(k)` (6)
raising `StopIteration` leave the body and are `RuntimeError` at the boundary. -/
def UeStopRules : Prop :=
  (∀ (d : D S O) (M : MM S O) it n seen (s s1 : S) e, ffNext d M seen it (n + 1) s = (s1, .error e) →
    e.isA "StopIteration" = true → ueRun d M .none it (n + 1) seen s = (s1, .ok none)) ∧
  (∀ (d : D S O) (M : MM S O) it n seen (s s1 s2 : S) x e, ffNext d M seen it (n + 1) s = (s1, .ok (some x)) →
    M.setAdd seen x s1 = (s2, .error e) → e.isA "StopIteration" = true →
    ueRun d M .none it (n + 1) seen s = (s2, .error e) ∧ pep479 e = mkE "RuntimeError" "generator raised StopIteration") ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 : S) e, k ≠ .none → d.next it s = (s1, .error e) →
    e.isA "StopIteration" = true → ueRun d M k it (n + 1) seen s = (s1, .ok none)) ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 : S) x e, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .error e) → e.isA "StopIteration" = true →
    ueRun d M k it (n + 1) seen s = (s2, .error e) ∧ pep479 e = mkE "RuntimeError" "generator raised StopIteration") ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 s3 : S) x kv e, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .ok kv) → M.setHas seen kv s2 = (s3, .error e) → e.isA "StopIteration" = true →
    ueRun d M k it (n + 1) seen s = (s3, .error e) ∧ pep479 e = mkE "RuntimeError" "generator raised StopIteration") ∧
  (∀ (d : D S O) (M : MM S O) k it n seen (s s1 s2 s3 s4 : S) x kv e, k ≠ .none → d.next it s = (s1, .ok (some x)) →
    d.call k [x] [] s1 = (s2, .ok kv) → M.setHas seen kv s2 = (s3, .ok false) → M.setAdd seen kv s3 = (s4, .error e) →
    e.isA "StopIteration" = true →
    ueRun d M k it (n + 1) seen s = (s4, .error e) ∧ pep479 e = mkE "RuntimeError" "generator raised StopIteration")

theorem ueStopRules_proven : UeStopRules (S := S) (O := O) := by
  refine ⟨fun d M it n seen s s1 e h he => by simp [ueRun, pyNext, catchC, h, he],
    fun d M it n seen s s1 s2 x e h h2 he => by simp [ueRun, pyNext, catchC, h, h2, he, pep479],
    fun d M k it n seen s s1 e hk h he => ?_,
    fun d M k it n seen s s1 s2 x e hk h h2 he => ?_,
    fun d M k it n seen s s1 s2 s3 x kv e hk h h2 h3 he => ?_,
    fun d M k it n seen s s1 s2 s3 s4 x kv e hk h h2 h3 h4 he => ?_⟩
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, he]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2, he, pep479]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2, h3, he, pep479]
  · cases k with
    | none => exact absurd rfl hk
    | _ => simp [ueRun, pyNext, catchC, h, h2, h3, h4, he, pep479]

/-! ### `FoldedCase.index`: absent substring -/

/-- `FoldedCase.index(sub)` (`_text.py:94-95`): `sub.lower()` a `str` subclass whose text does not
occur in `self.lower()` is `ValueError('substring not found')` (`unicode_index`,
`Objects/unicodeobject.c:11758-11771`), not `-1` (1); an exact `str` likewise (2); the instance
`'abc'.index` of a `str` subclass `'zz'` (3). -/
def FcIndexAbsentRules : Prop :=
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S) o t, callm d sub "lower" [] [] s = (s1, .ok (.obj o)) →
    M.strSub o = some t → strFind (lowerS self) t = none →
    fcIndex d M self sub s = (s1, .error (mkE "ValueError" "substring not found"))) ∧
  (∀ (d : D S O) (M : MM S O) self sub (s s1 : S) t, callm d sub "lower" [] [] s = (s1, .ok (.str t)) →
    strFind (lowerS self) t = none → fcIndex d M self sub s = (s1, .error (mkE "ValueError" "substring not found"))) ∧
  (∀ (d : D S O) (M : MM S O) sub (s s1 : S) o, callm d sub "lower" [] [] s = (s1, .ok (.obj o)) →
    M.strSub o = some (u "zz") → fcIndex d M (u "abc") sub s = (s1, .error (mkE "ValueError" "substring not found")))

theorem fcIndexAbsentRules_proven : FcIndexAbsentRules (S := S) (O := O) := by
  refine ⟨fun d M self sub s s1 o t h ho hf => by simp [fcIndex, otherLower, h, strIndexV, ho, hf],
    fun d M self sub s s1 t h hf => by simp [fcIndex, otherLower, h, strIndexV, hf],
    fun d M sub s s1 o h ho => ?_⟩
  have hf : strFind (lowerS (u "abc")) (u "zz") = none := by decide
  simp [fcIndex, otherLower, h, strIndexV, ho, hf]

/-! ### `Distribution._load_json`, `origin`, `at` -/

/-- `_load_json(filename)` (`:732-739`): the deferred `import json` raising propagates before
anything is read (0a), as does reading `json.loads` (0b); `pass_none(json.loads)`'s
`functools.wraps` runs before `read_text`: its exception propagates and nothing is read (0c), e.g.
a `loads` whose `__module__` reads fine and whose `__name__` is the `int` `3` is
`TypeError('__name__ must be set to a string object')` with `read_text` never called (0d); then
`read_text` raising propagates (1); a `None` text is `None` and `loads` is never called (2); any
other text, `''` included, is `loads(text, object_hook=hook)`, its value or exception as they are
(3). `origin` (`:729-730`) looks up and calls `self._load_json('direct_url.json')`: the lookup
raising propagates (4); with `_load_json` the class's own (a bound `loadJson`), `origin` reads
exactly `direct_url.json` (5). `at(path)` (`:505-511`): `pathlib.Path(path)` raising propagates
(6), else a `PathDistribution` of that path, not of `path` itself (7). Smoke on 3.15.2: with
`sys.modules['json']` a module whose `loads` has class attribute `__name__ = 3`, `origin` is
`TypeError __name__ must be set to a string object` and `read_text` was not called (a
`__qualname__` of `5`: the `__qualname__` message); `origin` with `read_text` `None` is `None`
after reading `['direct_url.json']`; `''` `JSONDecodeError`; `at('some/dir')._path` is
`PosixPath('some/dir')`; `at(3)` `TypeError`. -/
def LoadJsonRules : Prop :=
  (∀ (d : D S O) F imp hook self fname (s s0 : S) e, imp s = (s0, .error e) → loadJson d F imp hook self fname s = (s0, .error e)) ∧
  (∀ (d : D S O) F imp hook self fname (s s0 s1 : S) j e, imp s = (s0, .ok j) → d.getattr j "loads" s0 = (s1, .error e) →
    loadJson d F imp hook self fname s = (s1, .error e)) ∧
  (∀ (d : D S O) F imp hook self fname (s s0 s1 s2 : S) j f e, imp s = (s0, .ok j) → d.getattr j "loads" s0 = (s1, .ok f) →
    updateWrapper d F passNoneWrapperInit f s1 = (s2, .error e) → loadJson d F imp hook self fname s = (s2, .error e)) ∧
  (∀ (d : D S O) F imp hook self fname (s s0 s1 s2 s3 : S) j f m, imp s = (s0, .ok j) → d.getattr j "loads" s0 = (s1, .ok f) →
    d.getattr f "__module__" s1 = (s2, .ok m) → d.getattr f "__name__" s2 = (s3, .ok (.int 3)) → F.isStr (.int 3) = false →
    loadJson d F imp hook self fname s = (s3, .error (mkE "TypeError" "__name__ must be set to a string object"))) ∧
  (∀ (d : D S O) F imp hook self fname (s s0 s1 s2 s3 : S) j f w e, imp s = (s0, .ok j) → d.getattr j "loads" s0 = (s1, .ok f) →
    updateWrapper d F passNoneWrapperInit f s1 = (s2, .ok w) →
    callm d self "read_text" [fname] [] s2 = (s3, .error e) → loadJson d F imp hook self fname s = (s3, .error e)) ∧
  (∀ (d : D S O) F imp hook self fname (s s0 s1 s2 s3 : S) j f w, imp s = (s0, .ok j) → d.getattr j "loads" s0 = (s1, .ok f) →
    updateWrapper d F passNoneWrapperInit f s1 = (s2, .ok w) →
    callm d self "read_text" [fname] [] s2 = (s3, .ok .none) → loadJson d F imp hook self fname s = (s3, .ok .none)) ∧
  (∀ (d : D S O) F imp hook self fname (s s0 s1 s2 s3 : S) j f w t, imp s = (s0, .ok j) → d.getattr j "loads" s0 = (s1, .ok f) →
    updateWrapper d F passNoneWrapperInit f s1 = (s2, .ok w) →
    callm d self "read_text" [fname] [] s2 = (s3, .ok t) → t ≠ .none →
    loadJson d F imp hook self fname s = d.call f [t] [("object_hook", hook)] s3) ∧
  (∀ (d : D S O) self (s s1 : S) e, d.getattr self "_load_json" s = (s1, .error e) → distOrigin d self s = (s1, .error e)) ∧
  (∀ (d : D S O) F imp hook self (s s1 : S) f, d.getattr self "_load_json" s = (s1, .ok f) →
    (∀ args kw t, d.call f args kw t = (match args with
      | [fname] => loadJson d F imp hook self fname t
      | _ => (t, .error (mkE "TypeError" "_load_json() takes 2 positional arguments")))) →
    distOrigin d self s = loadJson d F imp hook self (.str (u "direct_url.json")) s1) ∧
  (∀ (X : Ext S O) (M : MM S O) path (s s1 : S) e, X.pathOf path s = (s1, .error e) → distAt X M path s = (s1, .error e)) ∧
  (∀ (X : Ext S O) (M : MM S O) path (s s1 : S) p, X.pathOf path s = (s1, .ok p) → distAt X M path s = M.mkPathDist p s1)

theorem loadJsonRules_proven : LoadJsonRules (S := S) (O := O) := by
  refine ⟨fun d F imp hook self fname s s0 e h => by simp [loadJson, h],
    fun d F imp hook self fname s s0 s1 j e h h1 => by simp [loadJson, h, h1],
    fun d F imp hook self fname s s0 s1 s2 j f e h h1 h2 => by simp [loadJson, h, h1, h2],
    fun d F imp hook self fname s s0 s1 s2 s3 j f m h h1 h2 h3 h4 => ?_,
    fun d F imp hook self fname s s0 s1 s2 s3 j f w e h h1 h2 h3 => by simp [loadJson, h, h1, h2, h3],
    fun d F imp hook self fname s s0 s1 s2 s3 j f w h h1 h2 h3 => by simp [loadJson, h, h1, h2, h3],
    fun d F imp hook self fname s s0 s1 s2 s3 j f w t h h1 h2 h3 ht => ?_,
    fun d self s s1 e h => by simp [distOrigin, callm, h],
    fun d F imp hook self s s1 f h hf => by simp [distOrigin, callm, h, hf],
    fun X M path s s1 e h => by simp [distAt, h],
    fun X M path s s1 p h => by simp [distAt, h]⟩
  · simp [loadJson, h, h1, updateWrapper, wrapperAssignments, wrapAssign, catchC, h2, h3, fnSetattr, h4]
  · cases t with
    | none => exact absurd rfl ht
    | _ => simp [loadJson, h, h1, h2, h3]

end PyLean.ImportSys.Meta
