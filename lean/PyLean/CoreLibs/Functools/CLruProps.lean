import PyLean.CoreLibs.Functools.CLru
import PyLean.CoreLibs.Functools.Props

/-! Properties of `lru_cache_new`, `cache_info` and `lru_cache_call`, on the model of CLru.lean. -/

namespace PyLean.CoreLibs.Functools.CRow

open PyLean PyLean.CoreLibs.Functools

/-- A C wrapper and a Python one describe the same cache: the same branch (and, bounded, the same size), the same
function and `cache_info_type`, C's `typed` is the truth of Python's, and C's `maxsize` is Python's as `cache_info` reads
it, `-1` for `None`. -/
def LruRel {α : Type} (O : LruArgOps α) (intOf : α → Option Int) (o : LruObj α) (p : PyLruObj α) : Prop :=
  (match o.mode, p.mode with
    | .uncached, .uncached => True
    | .infinite, .infinite => True
    | .bounded m, .bounded x => intOf x = some m
    | _, _ => False) ∧
  o.func = p.func ∧ o.cit = p.cit ∧ O.truth p.typed = .ok o.typed ∧
  intOf p.maxsize = (if o.maxsize = -1 then none else some o.maxsize)

/-- `lru_cache(maxsize, typed)(f)` calls `_lru_cache_wrapper(f, maxsize, typed, _CacheInfo)` with `maxsize` `None` or an
`int` that `lru_cache` made non-negative, Lib/functools.py:581-603. C (`lru_cache_new`, Modules/_functoolsmodule.c:1620-1692)
and Python (`_lru_cache_wrapper`, Lib/functools.py:604-622) then build the same cache, or both reject a non-callable function
with the same message, for every `typed` whose truth does not raise and every `maxsize` up to `sys.maxsize`. And C alone:

* converts `typed` with the `p` format before anything else, so a raising `__bool__` raises at decoration, even for a
  function that is not callable (Python tests it at each call);
* makes a negative `int` the uncached wrapper (Python's private `_lru_cache_wrapper` keeps it as a bounded size);
* rejects anything that is not `None` and has no `__index__` with "maxsize should be integer or None", and an `int` outside
  `Py_ssize_t` with "cannot fit ... into an index-sized integer" (corelibs-lru-cache-maxsize-overflow);
* with more than four arguments, says "lru_cache() takes at most 4 arguments". -/
def LruNewTwins : Prop :=
  ∀ (α : Type) (O : LruArgOps α) (E : KEnv Unit) (eq0 : α → Py Bool) (intOf : α → Option Int) (func maxsize typed cit : α),
    ((∀ b, O.truth typed = .ok b →
      ((O.isNone maxsize = true ∧ eq0 maxsize = .ok false ∧ intOf maxsize = none) ∨
        (∃ n : Int, O.isNone maxsize = false ∧ O.index maxsize = some (.ok n) ∧ 0 ≤ n ∧ n ≤ ssizeMax ∧
          eq0 maxsize = .ok (decide (n = 0)) ∧ intOf maxsize = some n)) →
      (O.callable func = false →
        lruNewC O E [func, maxsize, typed, cit] [] = .error (.typeError "the first argument must be callable") ∧
        lruNewPy O eq0 func maxsize typed cit = .error (.typeError "the first argument must be callable")) ∧
      (O.callable func = true → ∃ o p, lruNewC O E [func, maxsize, typed, cit] [] = .ok o ∧
        lruNewPy O eq0 func maxsize typed cit = .ok p ∧ LruRel O intOf o p))) ∧
    (∀ e, O.truth typed = .error e → lruNewC O E [func, maxsize, typed, cit] [] = .error e) ∧
    (∀ b (n : Int), O.truth typed = .ok b → O.callable func = true → O.isNone maxsize = false →
      O.index maxsize = some (.ok n) → n < 0 → ssizeMin ≤ n →
      lruNewC O E [func, maxsize, typed, cit] [] = .ok ⟨.uncached, b, 0, func, cit⟩) ∧
    (∀ b, O.truth typed = .ok b → O.callable func = true → O.isNone maxsize = false → O.index maxsize = none →
      lruNewC O E [func, maxsize, typed, cit] [] = .error (.typeError "maxsize should be integer or None")) ∧
    (∀ b (n : Int), O.truth typed = .ok b → O.callable func = true → O.isNone maxsize = false →
      O.index maxsize = some (.ok n) → ssizeMax < n →
      lruNewC O E [func, maxsize, typed, cit] [] =
        .error (.overflowError s!"cannot fit '{O.tname maxsize}' into an index-sized integer")) ∧
    (∀ x, lruNewC O E [func, maxsize, typed, cit, x] [] =
      .error (.typeError "lru_cache() takes at most 4 arguments (5 given)"))

theorem lruNewTwins_proven : LruNewTwins := by
  intro α O E eq0 intOf func maxsize typed cit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb hm
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · constructor
      · simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, hb, hc, bind, Except.bind, pure, Except.pure,
          Except.map]
      · simp [lruNewPy, hc]
    · rcases hm with ⟨hn, he, hi⟩ | ⟨n, hn, hix, h0, hmax, he, hi⟩
      · refine ⟨⟨.infinite, b, -1, func, cit⟩, ⟨.infinite, typed, maxsize, func, cit⟩, ?_, ?_, ?_⟩
        · simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, hb, hc, hn, bind, Except.bind, pure,
            Except.pure, Except.map]
        · simp [lruNewPy, hc, he, hn, bind, Except.bind, pure, Except.pure]
        · exact ⟨trivial, rfl, rfl, hb, by simp [hi]⟩
      · have hlo : ¬ (n > ssizeMax ∨ n < ssizeMin) := by
          simp only [ssizeMax, ssizeMin] at hmax ⊢; omega
        have hneg : ¬ n < 0 := by omega
        by_cases hz : n = 0
        · subst hz
          refine ⟨⟨.uncached, b, 0, func, cit⟩, ⟨.uncached, typed, maxsize, func, cit⟩, ?_, ?_, ?_⟩
          · simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, hb, hc, hn, hix, bind, Except.bind, pure,
              Except.pure, Except.map, ssizeMax, ssizeMin]
          · simp [lruNewPy, hc, he, bind, Except.bind, pure, Except.pure]
          · exact ⟨trivial, rfl, rfl, hb, by simp [hi]⟩
        · refine ⟨⟨.bounded n, b, n, func, cit⟩, ⟨.bounded maxsize, typed, maxsize, func, cit⟩, ?_, ?_, ?_⟩
          · have hA : ¬ n > ssizeMax := fun h => hlo (Or.inl h)
            have hB : ¬ n < ssizeMin := fun h => hlo (Or.inr h)
            simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, hb, hc, hn, hix, bind, Except.bind,
              pure, Except.pure, Except.map, hA, hB, hneg, hz]
          · simp [lruNewPy, hc, he, hn, hz, bind, Except.bind, pure, Except.pure]
          · refine ⟨hi, rfl, rfl, hb, ?_⟩
            have : n ≠ -1 := by omega
            simp [hi, this]
  · intro e he
    simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, he, bind, Except.bind, pure, Except.pure, Except.map]
  · intro b n hb hc hn hix hneg hmin
    have hlo : ¬ (n > ssizeMax ∨ n < ssizeMin) := by
      simp only [ssizeMax, ssizeMin] at hmin ⊢; omega
    have hA : ¬ n > ssizeMax := fun h => hlo (Or.inl h)
    have hB : ¬ n < ssizeMin := fun h => hlo (Or.inr h)
    simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, hb, hc, hn, hix, bind, Except.bind,
      pure, Except.pure, Except.map, hA, hB, hneg]
  · intro b hb hc hn hix
    simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, hb, hc, hn, hix, bind, Except.bind, pure,
      Except.pure, Except.map]
  · intro b n hb hc hn hix hbig
    simp [lruNewC, parseReq, parseReqLoop, lruKeywords, lruConv, hb, hc, hn, hix, bind, Except.bind, pure,
      Except.pure, Except.map, hbig]
  · intro x
    simp [lruNewC, parseReq, lruKeywords, bind, Except.bind]
    rfl

/-- `cache_info()` reports the same `CacheInfo` in C (Modules/_functoolsmodule.c:1770-1786) and Python
(Lib/functools.py:718-721) for every pair of wrappers that describe the same cache: `maxsize=None` for the unbounded
one, the number otherwise, and the error of `cache_info_type` when it raises. -/
def CacheInfoTwins : Prop :=
  ∀ (α β : Type) (O : LruArgOps α) (intOf : α → Option Int) (o : LruObj α) (p : PyLruObj α) (T : InfoType β)
    (hits misses currsize : Nat), LruRel O intOf o p →
    cacheInfoC o T hits misses currsize = cacheInfoPy p intOf T hits misses currsize

theorem cacheInfoTwins_proven : CacheInfoTwins := by
  intro α β O intOf o p T hits misses currsize ⟨_, _, _, _, hm⟩
  unfold cacheInfoC cacheInfoPy
  rw [hm]
  split <;> rfl

/-- Calling the wrapper, `lru_cache_call` (Modules/_functoolsmodule.c:1745-1751), dispatches to the wrapper `lru_cache_new`
chose and agrees with the Python `wrapper` of the same branch (Lib/functools.py:624-716), for re-entrant user functions
that call the cache or clear it, for every argument and keyword list, `typed` or not (the key is
`lru_cache_make_key` in C and `_make_key` in Python, whose `if typed:` here gives C's flag): the same result and the same
state for the uncached and unbounded wrappers, whose lookups may raise; and for the bounded one, from related states
(`Rel`), the same result and related states, when the store and the deletion do not raise (a raising store is
corelibs-functools-lru-failed-store). -/
def LruCallTwins : Prop :=
  ∀ (α V : Type) [DecidableEq α] (KO : MkKeyOps α) (typeHash : α → Py Unit)
    (f : CacheKey α → Nat → Prog (CacheKey α) V) (F : Faults (CacheKey α)) (none : V) (fuel : Nat) (o : LruObj α)
    (args : List α) (kwds : List (String × α)) (s : LruState (CacheKey α) V) (p : PyLru (CacheKey α) V),
    (∀ a, typeHash a = .ok ()) →
    match o.mode with
    | .bounded m => 0 < m → (∀ k ks, F.insert k ks = Option.none) → (∀ k ks, F.evict k ks = Option.none) →
      Rel m.toNat s p →
      (lruCallPy KO typeHash (.ok o.typed) f F none fuel o.mode args kwds s p).1 =
          (lruCallC KO f F none fuel o args kwds s).1 ∧
        Rel m.toNat (lruCallC KO f F none fuel o args kwds s).2
          (lruCallPy KO typeHash (.ok o.typed) f F none fuel o.mode args kwds s p).2.2
    | _ =>
      (lruCallPy KO typeHash (.ok o.typed) f F none fuel o.mode args kwds s p).1 =
          (lruCallC KO f F none fuel o args kwds s).1 ∧
        (lruCallPy KO typeHash (.ok o.typed) f F none fuel o.mode args kwds s p).2.1 =
          (lruCallC KO f F none fuel o args kwds s).2

theorem makeKeyPyFull_ok {α : Type} (KO : MkKeyOps α) (typeHash : α → Py Unit) (h : ∀ a, typeHash a = .ok ())
    (args : List α) (kwds : List (String × α)) (typed : Bool) :
    makeKeyPyFull KO typeHash (.ok typed) args kwds = .ok (makeKeyC KO args kwds typed) := by
  rw [← makeKeyTwins_proven α KO args kwds typed]
  unfold makeKeyPyFull
  simp only
  split <;> simp_all

theorem lruCallTwins_proven : LruCallTwins := by
  intro α V _ KO typeHash f F none fuel o args kwds s p hh
  have hk := makeKeyPyFull_ok KO typeHash hh args kwds o.typed
  unfold lruCallC lruCallPy
  cases hm : o.mode with
  | uncached => exact ⟨rfl, rfl⟩
  | infinite => simp [hk]
  | bounded m =>
    intro hpos hi he hr
    simp only [hk]
    have hm' : 0 < m.toNat := by omega
    exact (sim ⟨m.toNat, f, F, none⟩ hm' hi he fuel).1 _ s p hr

end PyLean.CoreLibs.Functools.CRow
