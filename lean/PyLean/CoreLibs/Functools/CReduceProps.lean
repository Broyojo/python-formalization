import PyLean.CoreLibs.Functools.CReduce

/-! Properties of `_functools_reduce_impl` against `reduce`, on the model of CReduce.lean. -/

namespace PyLean.CoreLibs.Functools.CRow

open PyLean PyLean.CoreLibs.Functools

/-- The heap invariant of the C loop: the current tuple and every kept one are allocated, and the current tuple is
kept only while it is marked shared. -/
def RHeap.Inv {α : Type} (h : RHeap α) : Prop :=
  h.args < h.next ∧ (∀ i ∈ h.kept, i < h.next) ∧ (h.shared = false → h.args ∉ h.kept)

theorem recycle_inv {α : Type} (h : RHeap α) (hi : h.Inv) :
    (if h.shared = true then ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α)
      else h).kept.map
      (if h.shared = true then ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α)
      else h).heap = h.kept.map h.heap ∧
    (if h.shared = true then ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α)
      else h).args ∉
      (if h.shared = true then ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α)
      else h).kept ∧
    (if h.shared = true then ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α)
      else h).args <
      (if h.shared = true then ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α)
      else h).next ∧
    ∀ i ∈ (if h.shared = true then ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α)
      else h).kept, i < (if h.shared = true then
        ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α) else h).next := by
  obtain ⟨ha, hn, hs⟩ := hi
  cases hsh : h.shared
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · simpa using hs hsh
    · simpa using ha
    · simpa using hn
  · refine ⟨by simp, ?_, ?_, ?_⟩
    · simp only [ite_true]
      intro hm; have := hn _ hm; omega
    · simp
    · simp only [ite_true]
      intro i hm; have := hn _ hm; omega

theorem reduceCLoop_twin {α : Type} (f : RFunc α) (step : Nat → IStep α) : ∀ (fuel pos : Nat) (r : α) (h : RHeap α)
    (kp : List (Option (α × α))), h.Inv → h.kept.map h.heap = kp →
    (reduceCLoop f step fuel pos (some r) h).1 = (reducePyLoop f step fuel pos r kp).1.map some ∧
    (reduceCLoop f step fuel pos (some r) h).2.1 = (reducePyLoop f step fuel pos r kp).2.1 ∧
    (reduceCLoop f step fuel pos (some r) h).2.2.kept.map (reduceCLoop f step fuel pos (some r) h).2.2.heap =
      (reducePyLoop f step fuel pos r kp).2.2
  | 0, pos, r, h, kp, _, hk => by simp [reduceCLoop, reducePyLoop, Except.map, hk]
  | fuel + 1, pos, r, h, kp, hi, hk => by
    obtain ⟨hk1, hfree, hlt, hnext⟩ := recycle_inv h hi
    rw [hk] at hk1
    simp only [reduceCLoop, reducePyLoop]
    generalize (if h.shared = true then
      ({ heap := h.heap, next := h.next + 1, args := h.next, shared := false, kept := h.kept } : RHeap α) else h) = h1
      at hk1 hfree hlt hnext ⊢
    cases hst : step pos with
    | raise e => simp [Except.map, hk1]
    | stop => simp [Except.map, hk1]
    | item x =>
      simp only
      have hw : h1.kept.map (h1.write (r, x)).heap = kp := by
        rw [← hk1]
        simp only [RHeap.write]
        apply List.map_congr_left
        intro i hi
        have : i ≠ h1.args := fun e => hfree (e ▸ hi)
        simp [this]
      have hwa : (h1.write (r, x)).heap h1.args = some (r, x) := by simp [RHeap.write]
      cases hc : f.call r x (pos + 1) with
      | mk res rest =>
        obtain ⟨pos', keep⟩ := rest
        cases res with
        | error e =>
          have hwk : (h1.write (r, x)).kept = h1.kept := rfl
          have hwargs : (h1.write (r, x)).args = h1.args := rfl
          refine ⟨rfl, rfl, ?_⟩
          cases keep
          · simpa [hwk] using hw
          · simp only [ite_true, List.map_append, List.map_cons, List.map_nil]
            rw [hwk, hwargs, hw]; simp [RHeap.write]
        | ok v =>
          let h2 : RHeap α := ⟨(h1.write (r, x)).heap, h1.next, h1.args, keep,
            if keep then h1.kept ++ [h1.args] else h1.kept⟩
          have hinv : h2.Inv := by
            refine ⟨?_, ?_, ?_⟩
            · simpa [h2, RHeap.write] using hlt
            · intro i hi
              simp only [h2, RHeap.write] at hi ⊢
              split at hi
              · simp only [List.mem_append, List.mem_singleton] at hi
                rcases hi with hi | hi
                · exact hnext i hi
                · omega
              · exact hnext i hi
            · intro hsh
              simp only [h2] at hsh
              subst hsh
              simpa [h2, RHeap.write] using hfree
          have hk2 : h2.kept.map h2.heap = if keep then kp ++ [some (r, x)] else kp := by
            simp only [h2]
            cases keep
            · simpa using hw
            · simp only [ite_true, List.map_append, List.map_cons, List.map_nil]
              rw [hw]; simp [RHeap.write]
          exact reduceCLoop_twin f step fuel pos' v h2 _ hinv hk2

theorem finish_twin {α : Type} (f : RFunc α) (step : Nat → IStep α) (fuel pos : Nat) (r : α) (h : RHeap α)
    (hi : h.Inv) (hk : h.kept.map h.heap = []) :
    reduceFinish (reduceCLoop f step fuel pos (some r) h) = reducePyLoop f step fuel pos r [] := by
  obtain ⟨e1, e2, e3⟩ := reduceCLoop_twin f step fuel pos r h [] hi hk
  revert e1 e2 e3
  generalize reduceCLoop f step fuel pos (some r) h = c
  generalize reducePyLoop f step fuel pos r [] = p
  obtain ⟨cr, cpos, ch⟩ := c
  obtain ⟨pr, ppos, pk⟩ := p
  intro e1 e2 e3
  simp only at e1 e2 e3
  subst e2 e3
  cases pr <;> simp only [Except.map] at e1 <;> subst e1 <;> rfl

/-- `functools.reduce` in C, Modules/_functoolsmodule.c:1088-1155, and in Python, Lib/functools.py:237-265:

* for every function, which may raise, take items from the iterator itself and keep its argument tuple, every iterator,
  which may raise at any step, and every `initial` other than the private `functools._initial_missing`, the twins give the
  same result or exception, make the same number of `__next__` calls, and every argument tuple the function kept still
  holds the arguments of its call, in C too, where a tuple nobody kept is reused in place. Assumed: the iterator's
  `__iter__` returns itself (iterator protocol) and `iter(seq)` does not raise a `TypeError` (C rewrites that message,
  corelibs-reduce-iter-typeerror);
* C rewrites a `TypeError` from `iter(seq)` as "reduce() arg 2 must support iteration", and folds from
  `_initial_missing` when it is passed explicitly, like any other initial value. -/
def ReduceCTwins : Prop :=
  ∀ (α : Type) (fuel : Nat) (f : RFunc α) (seq : RSeq α) (init : RInit α),
    (seq.selfIter = none → (∀ e, seq.getIter ≠ some (e, true)) → (∀ s, init ≠ .sentinel s) →
      reduceC fuel f seq init = reducePy fuel f seq init) ∧
    (∀ e, seq.getIter = some (e, true) →
      reduceC fuel f seq init = (.error (.typeError "reduce() arg 2 must support iteration"), 0, [])) ∧
    (∀ s, init = .sentinel s → reduceC fuel f seq init = reduceC fuel f seq (.given s))

theorem reduceCTwins_proven : ReduceCTwins := by
  intro α fuel f seq init
  have h0 : (⟨fun _ => none, 1, 0, false, []⟩ : RHeap α).Inv := ⟨Nat.zero_lt_one, by simp, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hself hty hsen
    unfold reduceC reducePy
    cases hg : seq.getIter with
    | some p =>
      obtain ⟨e, isType⟩ := p
      cases isType
      · rfl
      · exact absurd hg (hty e)
    | none =>
      simp only [hself]
      cases init with
      | sentinel s => exact absurd rfl (hsen s)
      | given a => exact finish_twin f seq.step fuel 0 a _ h0 rfl
      | missing =>
        cases fuel with
        | zero => rfl
        | succ fuel =>
          simp only [reduceCLoop]
          cases hs : seq.step 0 with
          | raise e => rfl
          | stop => rfl
          | item a => exact finish_twin f seq.step fuel 1 a _ h0 rfl
  · intro e he
    simp [reduceC, he]
  · intro s hs
    subst hs
    rfl

/-- `reduce` gives the same result in C and Python for every third argument, `functools._initial_missing` included, which
`inspect.signature(functools.reduce)` shows as the default of `initial`. False: C folds from it when it is passed, so
`reduce(f, [], functools._initial_missing)` returns the sentinel where Python raises the empty-iterable `TypeError`
(corelibs-functools-reduce-initial-missing). -/
def ReduceTwinsSentinel : Prop :=
  ∀ (α : Type) (fuel : Nat) (f : RFunc α) (seq : RSeq α) (init : RInit α),
    seq.selfIter = none → seq.getIter = none → reduceC fuel f seq init = reducePy fuel f seq init

theorem reduceTwinsSentinel_refuted : ¬ReduceTwinsSentinel := by
  intro h
  have := h Nat 1 ⟨fun a _ p => (.ok a, p, false)⟩ ⟨none, fun _ => .stop, none⟩ (.sentinel 7) rfl rfl
  revert this
  decide

end PyLean.CoreLibs.Functools.CRow
