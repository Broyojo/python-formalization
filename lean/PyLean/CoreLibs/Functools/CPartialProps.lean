import PyLean.CoreLibs.Functools.CPartial
import PyLean.CoreLibs.Functools.PartialProps

/-! Properties of `partial_new` and `partial_call` on the dict-level model of CPartial.lean. -/

namespace PyLean.CoreLibs.Functools.CRow

open PyLean PyLean.CoreLibs.Functools

/-- The stored arguments with the slots filled from `n` while it lasts; what is left of `n` is not appended. -/
def fillHead {α : Type} : List (PArg α) → List (PArg α) → List (PArg α)
  | [], _ => []
  | .ph :: rest, x :: n => x :: fillHead rest n
  | .ph :: rest, [] => .ph :: fillHead rest []
  | .val a :: rest, n => .val a :: fillHead rest n

theorem fill_split {α : Type} : ∀ (p n : List (PArg α)), fill p n = fillHead p n ++ n.drop (phCount p)
  | [], n => by simp [fill, fillHead, phCount]
  | .ph :: rest, x :: n => by
    have ih := fill_split rest n
    simp [fill, fillHead, phCount, List.filter_cons, isPh] at ih ⊢
    exact ih
  | .ph :: rest, [] => by
    have ih := fill_split rest []
    simp [fill, fillHead] at ih ⊢
    exact ih
  | .val a :: rest, n => by
    have ih := fill_split rest n
    have hf : fill (PArg.val a :: rest) n = .val a :: fill rest n := by cases n <;> rfl
    rw [hf, ih]
    simp [fillHead, phCount, List.filter_cons, isPh]

theorem drop_cons_of_get {β : Type} : ∀ (l : List β) (j : Nat) (x : β), l[j]? = some x →
    l.drop j = x :: l.drop (j + 1)
  | [], _, _, h => by simp at h
  | y :: l, 0, x, h => by simp at h; simp [h]
  | _ :: l, j + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa using drop_cons_of_get l j x h

theorem drop_nil_of_get {β : Type} (l : List β) (j : Nat) (h : l[j]? = none) : l.drop j = [] := by
  apply List.drop_eq_nil_of_le
  simpa using h

/-- The loop of `partial_new` is `fillHead` on what is left of the new arguments, and takes `min` of the stored slots and
those arguments. -/
theorem newHead_spec {α : Type} (new : List (PArg α)) : ∀ (pa : List (PArg α)) (j : Nat) (c : Int),
    newHead new pa j c =
      (fillHead pa (new.drop j), j + min (phCount pa) (new.length - j),
        c - (min (phCount pa) (new.length - j) : Nat))
  | [], j, c => by simp [newHead, fillHead, phCount]
  | .ph :: rest, j, c => by
    have hpc : phCount (PArg.ph :: rest : List (PArg α)) = phCount rest + 1 := by
      simp [phCount, List.filter_cons, isPh]
    cases hj : new[j]? with
    | none =>
      have hd := drop_nil_of_get new j hj
      have hl : new.length ≤ j := by simpa using hj
      have ih := newHead_spec new rest j c
      simp only [newHead, hj, ih, hd, fillHead, hpc]
      have : new.length - j = 0 := by omega
      simp [this]
    | some x =>
      have hd := drop_cons_of_get new j x hj
      have hl : j < new.length := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        exact this
      have ih := newHead_spec new rest (j + 1) (c - 1)
      simp only [newHead, hj, ih, hd, fillHead, hpc, Prod.mk.injEq, true_and]
      refine ⟨by omega, by omega⟩
  | .val a :: rest, j, c => by
    have hpc : phCount (PArg.val a :: rest : List (PArg α)) = phCount rest := by
      simp [phCount, List.filter_cons, isPh]
    have ih := newHead_spec new rest j c
    have hn : newHead new (PArg.val a :: rest) j c =
        (PArg.val a :: (newHead new rest j c).1, (newHead new rest j c).2) := by
      simp only [newHead]
    rw [hn, ih, hpc]
    cases List.drop j new <;> simp [fillHead]

theorem readTail_spec {β : Type} (src : List β) : ∀ (k j : Nat),
    readTail src j k = if k = 0 ∨ j + k ≤ src.length then some ((src.drop j).take k) else none
  | 0, j => by simp [readTail]
  | k + 1, j => by
    cases hj : src[j]? with
    | none =>
      have hl : src.length ≤ j := by simpa using hj
      simp only [readTail, hj]
      rw [if_neg (by omega)]
    | some x =>
      have hl : j < src.length := (List.getElem?_eq_some_iff.mp hj).1
      have ih := readTail_spec src k (j + 1)
      simp only [readTail, hj, ih, drop_cons_of_get src j x hj]
      by_cases h : k = 0 ∨ j + 1 + k ≤ src.length
      · rw [if_pos h, if_pos (by omega)]; rfl
      · rw [if_neg h, if_neg (by omega)]; rfl

theorem countPhInit_eq {α : Type} : ∀ (args : List (PArg α)), trailingPh args = false →
    countPhInit args = phCount args
  | [], _ => rfl
  | [x], h => by
    cases x with
    | ph => simp [trailingPh] at h
    | val v => simp [countPhInit, phCount, isPh]
  | x :: y :: rest, h => by
    have h' : trailingPh (y :: rest) = false := by
      simpa [trailingPh, List.getLast?_cons_cons] using h
    have ih := countPhInit_eq (y :: rest) h'
    simp only [countPhInit] at ih ⊢
    rw [List.dropLast_cons_cons]
    cases x <;> simp [phCount, List.filter_cons, isPh] at ih ⊢ <;> omega

/-- A property of the world that every `__eq__` keeps is kept by the merge. -/
theorem kFind_keeps {σ β : Type} (E : KEnv σ) (P : σ → Prop) (hE : ∀ k k' s, P s → P (E.eq k k' s).2)
    (key : KKey) : ∀ (d : List (KKey × β)) (i : Nat) (s : σ), P s → P (kFind E key d i s).2
  | [], _, s, h => h
  | (k, v) :: rest, i, s, h => by
    unfold kFind
    split
    · exact h
    · split
      · exact kFind_keeps E P hE key rest (i + 1) s h
      · split
        · split
          · exact h
          · exact kFind_keeps E P hE key rest (i + 1) s h
        · have h2 := hE k key s h
          revert h2
          cases E.eq k key s with
          | mk r s' =>
            intro h2
            cases r with
            | error e => exact h2
            | ok b => cases b with
              | true => exact h2
              | false => exact kFind_keeps E P hE key rest (i + 1) s' h2

theorem kMergeLoop_keeps {σ β : Type} (E : KEnv σ) (P : σ → Prop) (hE : ∀ k k' s, P s → P (E.eq k k' s).2) :
    ∀ (src d : List (KKey × β)) (s : σ), P s → P (kMergeLoop E d src s).2
  | [], d, s, h => h
  | (k, v) :: rest, d, s, h => by
    unfold kMergeLoop kInsert
    have h2 := kFind_keeps E P hE k d 0 s h
    revert h2
    cases kFind E k d 0 s with
    | mk r s' =>
      intro h2
      cases r with
      | error e => exact h2
      | ok o => cases o with
        | none => exact kMergeLoop_keeps E P hE rest _ s' h2
        | some i => exact kMergeLoop_keeps E P hE rest _ s' h2

theorem kMerge_keeps {σ β : Type} (E : KEnv σ) (P : σ → Prop) (hE : ∀ k k' s, P s → P (E.eq k k' s).2)
    (d src : List (KKey × β)) (s : σ) (h : P s) : P (kMerge E d src s).2 := by
  unfold kMerge
  split
  · exact h
  · split
    · exact h
    · exact kMergeLoop_keeps E P hE src d s h

/-! ### `partial_new` -/

theorem kMerge_nil_left {σ β : Type} (E : KEnv σ) (src : List (KKey × β)) (s : σ) :
    kMerge E [] src s = (.ok src, s) := by
  unfold kMerge
  cases src <;> simp

/-- C's merge of the arguments on a `partial` whose count is right. -/
theorem cNewArgs_wf {α : Type} (pa args : List (PArg α)) (ht : trailingPh args = false) :
    cNewArgs (some pa) (phCount pa : Int) args =
      .ok (if args.isEmpty then (pa, (phCount pa : Int)) else
        let tot := if phCount pa = 0 then pa ++ args else fill pa args
        (tot, (phCount tot : Int))) := by
  unfold cNewArgs
  rw [countPhInit_eq args ht]
  by_cases he : args.isEmpty = true
  · have : args = [] := List.isEmpty_iff.mp he
    subst this
    simp [phCount]
  · simp only [he, Bool.not_false, Bool.false_eq_true, ite_false]
    have hn : args.length ≠ 0 := by
      intro h; exact he (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h))
    by_cases h0 : phCount pa = 0
    · simp [h0, phCount_append]
    · have hp : (phCount pa : Int) > 0 := by omega
      simp only [hp, true_and, ite_true, h0, ite_false, newHead_spec, List.drop_zero, Nat.zero_add,
        Nat.sub_zero, readTail_spec]
      have hcond : ((if (args.length : Int) > (phCount pa : Int) then ((args.length : Int) - phCount pa).toNat else 0) = 0 ∨
          min (phCount pa) args.length +
            (if (args.length : Int) > (phCount pa : Int) then ((args.length : Int) - phCount pa).toNat else 0) ≤
            args.length) := by
        split <;> omega
      rw [if_pos hcond]
      have htail : List.take (if (args.length : Int) > (phCount pa : Int) then ((args.length : Int) - phCount pa).toNat else 0)
          (List.drop (min (phCount pa) args.length) args) = args.drop (phCount pa) := by
        by_cases hl : (args.length : Int) > (phCount pa : Int)
        · rw [if_pos hl]
          have hm : min (phCount pa) args.length = phCount pa := by omega
          rw [hm]
          apply List.take_of_length_le
          simp only [List.length_drop]
          omega
        · rw [if_neg hl]
          have : args.drop (phCount pa) = [] := List.drop_eq_nil_of_le (by omega)
          simp [this]
      simp only [htail, Except.ok.injEq, Prod.mk.injEq]
      refine ⟨(fill_split pa args).symm, ?_⟩
      rw [phCount_fill]
      omega

/-- Python's merge of the arguments on a `partial` whose count is right. -/
theorem pyNewArgs_wf {α : Type} (pa args : List (PArg α)) :
    pyNewArgs pa (phCount pa : Int) args =
      .ok (if args.isEmpty then (pa, (phCount pa : Int)) else
        let tot := if phCount pa = 0 then pa ++ args else fill pa args
        (tot, (phCount tot : Int))) := by
  unfold pyNewArgs
  by_cases he : args.isEmpty = true
  · simp [he]
  · simp only [he, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    by_cases h0 : phCount pa = 0
    · simp [h0, prepareMerger_count]
    · have hne : (phCount pa : Int) ≠ 0 := by omega
      simp only [hne, ne_eq, not_false_eq_true, ite_true, h0, ite_false, prepareMerger_some pa h0]
      have htot : (if (args.length : Int) < (phCount pa : Int) then
          pa ++ args ++ List.replicate ((phCount pa : Int) - args.length).toNat PArg.ph else pa ++ args) =
          pa ++ (args ++ List.replicate (phCount pa - args.length) .ph) := by
        by_cases hl : (args.length : Int) < (phCount pa : Int)
        · rw [if_pos hl]
          have : ((phCount pa : Int) - args.length).toNat = phCount pa - args.length := by omega
          simp [this]
        · rw [if_neg hl]
          have : phCount pa - args.length = 0 := by omega
          simp [this]
      rw [htot, itemget_merger]
      have hle : phCount pa ≤ (args ++ List.replicate (phCount pa - args.length) (.ph : PArg α)).length := by
        simp only [List.length_append, List.length_replicate]
        omega
      simp only [hle, ite_true]
      have hdrop : (if (args.length : Int) > (phCount pa : Int) then
          takeFill pa (args ++ List.replicate (phCount pa - args.length) .ph) ++
            args.drop (phCount pa : Int).toNat
          else takeFill pa (args ++ List.replicate (phCount pa - args.length) .ph)) =
          fill pa args := by
        rw [fill_eq_takeFill pa args]
        have hto : (phCount pa : Int).toNat = phCount pa := by omega
        by_cases hl : (args.length : Int) > (phCount pa : Int)
        · rw [if_pos hl, hto]
        · rw [if_neg hl]
          have : args.drop (phCount pa) = [] := List.drop_eq_nil_of_le (by omega)
          simp [this]
      rw [hdrop, prepareMerger_count]

/-- C's merge of the arguments reads past the end of `new_args` exactly when the stored count is below the new arguments
and below the stored placeholders. -/
theorem cNewArgs_oob {α : Type} (pa args : List (PArg α)) (pp : Int) (hpp : 0 ≤ pp) :
    cNewArgs (some pa) pp args = .error oobReadNew ↔ 0 < pp ∧ pp < args.length ∧ pp < phCount pa := by
  unfold cNewArgs
  simp only
  split
  · rename_i hb
    simp only [newHead_spec, List.drop_zero, Nat.zero_add, Nat.sub_zero, readTail_spec]
    have hb1 := hb.1
    by_cases hl : (args.length : Int) > pp
    · have hto : ((((args.length : Int) - pp).toNat : Nat) : Int) = args.length - pp := Int.toNat_of_nonneg (by omega)
      simp only [hl, ite_true]
      by_cases hc : ((args.length : Int) - pp).toNat = 0 ∨
          min (phCount pa) args.length + ((args.length : Int) - pp).toNat ≤ args.length
      · rw [if_pos hc]
        simp only [reduceCtorEq, false_iff]
        intro ⟨_, h2, h3⟩
        generalize ((args.length : Int) - pp).toNat = t at hc hto
        have hm : min (phCount pa) args.length = if phCount pa ≤ args.length then phCount pa else args.length := Nat.min_def
        split at hm <;> omega
      · rw [if_neg hc]
        simp only [true_iff]
        generalize ((args.length : Int) - pp).toNat = t at hc hto
        have hm : min (phCount pa) args.length = if phCount pa ≤ args.length then phCount pa else args.length := Nat.min_def
        refine ⟨hb1, trivial, ?_⟩
        split at hm <;> omega
    · simp only [hl, ite_false]
      simp only [true_or, ite_true, reduceCtorEq, false_iff]
      intro ⟨_, h2, _⟩
      omega
  · rename_i hb
    simp only [reduceCtorEq, false_iff]
    intro ⟨h1, h2, _⟩
    apply hb
    refine ⟨h1, ?_⟩
    cases args with
    | nil => simp at h2; omega
    | cons _ _ => rfl

/-- C's merge of the arguments for any stored count `pp`, right or stale: with `pp > 0` and new arguments, the stored
slots take `min (phCount pa) n` of them in order, the tail is the next `n - pp` (none when `n ≤ pp`), read with no bound,
and the count is `pp` less the slots filled plus the new placeholders; otherwise the tuples are concatenated. -/
theorem cNewArgs_stale {α : Type} (pa args : List (PArg α)) (pp : Int) (ht : trailingPh args = false) :
    cNewArgs (some pa) pp args =
      if 0 < pp ∧ args ≠ [] then
        (if min (phCount pa) args.length + ((args.length : Int) - pp).toNat ≤ args.length then
          .ok (fillHead pa args ++ (args.drop (min (phCount pa) args.length)).take ((args.length : Int) - pp).toNat,
            pp - (min (phCount pa) args.length : Nat) + (phCount args : Int))
        else .error oobReadNew)
      else .ok (pa ++ args, pp + (phCount args : Int)) := by
  unfold cNewArgs
  rw [countPhInit_eq args ht]
  simp only [newHead_spec, List.drop_zero, Nat.zero_add, Nat.sub_zero, readTail_spec]
  have hex : (if (args.length : Int) > pp then ((args.length : Int) - pp).toNat else 0) =
      ((args.length : Int) - pp).toNat := by
    split <;> omega
  rw [hex]
  by_cases hc : 0 < pp ∧ args ≠ []
  · have hc' : pp > 0 ∧ (!args.isEmpty) = true := by
      refine ⟨hc.1, ?_⟩
      cases args with
      | nil => exact absurd rfl hc.2
      | cons _ _ => rfl
    rw [if_pos hc', if_pos hc]
    have hm : min (phCount pa) args.length ≤ args.length := Nat.min_le_right _ _
    by_cases hb : min (phCount pa) args.length + ((args.length : Int) - pp).toNat ≤ args.length
    · rw [if_pos (Or.inr hb), if_pos hb]
    · rw [if_neg (by omega), if_neg hb]
  · have hc' : ¬ (pp > 0 ∧ (!args.isEmpty) = true) := by
      intro ⟨h1, h2⟩
      apply hc
      refine ⟨h1, ?_⟩
      intro h
      subst h
      simp at h2
    rw [if_neg hc', if_neg hc]

/-- `partial(func, *args, **kw)` in C, Modules/_functoolsmodule.c:161-322, and in Python, Lib/functools.py:313-357:

* the twins build the same object, or raise the same exception with the same message, whenever `func` is not a
  `partial` with an instance `__dict__` (which C keeps whole and Python takes apart), its count is right (the invariant
  every constructor keeps; `__setstate__` with a tuple subclass breaks it, corelibs-partial-setstate-phcount), and no
  key's `__eq__` replaces the wrapped partial's `func` (Python reads `func.func` after the merge). Keys may raise in
  `__eq__`, and nested placeholders, keyword overlap and every rejected call are included;
* a `partial` with an instance `__dict__` is stored as it is, unflattened;
* on a wrapped `partial` with any count `pto_phcount ≥ 0` and no new keywords, C reads past the end of `new_args`
  exactly when `0 < pto_phcount < new_nargs` and the stored tuple holds more than `pto_phcount` placeholders;
* the twin difference when a key's `__eq__` replaces the wrapped partial's `func` (by `__setstate__`): for every `__eq__`,
  C builds what Python builds except that `func` is the one C read before the merge (:218, :230), where Python reads
  `func.func` after it (Lib/functools.py:345-346);
* on a wrapped `partial` with any count, right or stale (a count `__setstate__` took from the raw items of a tuple
  subclass), and no new keywords, what C builds: `new_nargs > 0` and `pto_phcount > 0` fill the first
  `min(placeholders, new_nargs)` slots, append the next `new_nargs - pto_phcount` arguments (dropping the rest) and
  store `pto_phcount` less the slots filled plus the new placeholders, or read out of bounds; otherwise the tuples are
  concatenated and the counts added. So `partial(p, 10)` for stored `(1, 2)` with count 1 has args `(1, 2)` and
  count 1. (Every count a constructor or `__setstate__` stores counts items, so `0 ≤ pp` in the third conjunct is a
  type invariant.) -/
def PartialNewCTwins : Prop :=
  ∀ (α : Type) (E : KEnv (PObj α)) (args : List (PArg α)) (kw : List (KKey × PArg α)),
    partialNewC E none args kw = .error partialNoFuncC ∧
    (∀ func : PFn α,
      (∀ k k' s, (E.eq k k' s).2.fn = s.fn) →
      (∀ sub fn pa pk pp, func = .part sub true fn pa pk pp → False) →
      (∀ sub d fn pa pk pp, func = .part sub d fn pa pk pp → pp = phCount pa) →
      partialNewC E (some func) args kw = partialNewPy E (some func) args kw) ∧
    (∀ sub fn pa pk pp, trailingPh args = false → kw.any (fun p => isPh p.2) = false →
      partialNewC E (some (.part sub true fn pa pk pp)) args kw =
        .ok ⟨.part sub true fn pa pk pp, args, kw, (phCount args : Int)⟩) ∧
    (∀ sub fn pa pk (pp : Int), 0 ≤ pp → trailingPh args = false →
      (partialNewC E (some (.part sub false fn pa pk pp)) args [] = .error oobReadNew ↔
        0 < pp ∧ pp < args.length ∧ pp < phCount pa)) ∧
    (∀ sub fn pa pk,
      partialNewC E (some (.part sub false fn pa pk (phCount pa : Int))) args kw =
        (partialNewPy E (some (.part sub false fn pa pk (phCount pa : Int))) args kw).map
          (fun o => { o with fn := fn })) ∧
    (∀ sub fn pa pk (pp : Int), trailingPh args = false →
      partialNewC E (some (.part sub false fn pa pk pp)) args [] =
        if 0 < pp ∧ args ≠ [] then
          (if min (phCount pa) args.length + ((args.length : Int) - pp).toNat ≤ args.length then
            .ok ⟨fn, fillHead pa args ++ (args.drop (min (phCount pa) args.length)).take ((args.length : Int) - pp).toNat,
              pk, pp - (min (phCount pa) args.length : Nat) + (phCount args : Int)⟩
          else .error oobReadNew)
        else .ok ⟨fn, pa ++ args, pk, pp + (phCount args : Int)⟩)

theorem partialNewCTwins_proven : PartialNewCTwins := by
  intro α E args kw
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro func hE hd hwf
    unfold partialNewC partialNewPy
    by_cases hc : func.callable = false
    · simp [hc]
    have hc' : func.callable = true := by simpa using hc
    simp only [hc', Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases ht : trailingPh args = true
    · simp [ht]
    have ht' : trailingPh args = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ite_false]
    by_cases hk : kw.any (fun p => isPh p.2) = true
    · simp [hk]
    have hk' : kw.any (fun p => isPh p.2) = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false]
    cases func with
    | obj id c v =>
      simp [cNewArgs, countPhInit_eq args ht', prepareMerger_count]
    | part sub d fn pa pk pp =>
      cases d with
      | true => exact (hd sub fn pa pk pp rfl).elim
      | false =>
        have hpp := hwf sub false fn pa pk pp rfl
        subst hpp
        simp only
        rw [cNewArgs_wf pa args ht', pyNewArgs_wf pa args]
        simp only
        have hfn := kMerge_keeps E (fun s => s.fn = fn) (fun k k' s h => (hE k k' s).trans h) pk kw
          (PFn.state (.part sub false fn pa pk (phCount pa : Int))) rfl
        by_cases hpk : pk.isEmpty = true
        · have : pk = [] := List.isEmpty_iff.mp hpk
          subst this
          simp [kMerge_nil_left, PFn.state]
        · simp only [hpk, Bool.false_eq_true, ite_false]
          revert hfn
          cases kMerge E pk kw (PFn.state (.part sub false fn pa pk (phCount pa : Int))) with
          | mk r w =>
            intro hfn
            cases r with
            | error e => rfl
            | ok k =>
              dsimp only at hfn
              simp [hfn]
  · intro sub fn pa pk pp ht hk
    simp [partialNewC, PFn.callable, ht, hk, cNewArgs, countPhInit_eq args ht]
  · intro sub fn pa pk pp hpp ht
    have hr := cNewArgs_oob pa args pp hpp
    simp only [partialNewC, PFn.callable, Bool.not_true, Bool.false_eq_true, ite_false, ht, List.any_nil]
    have hkw : (if pk.isEmpty = true then (Except.ok [] : Py (List (KKey × PArg α)))
        else (kMerge E pk [] (PFn.part sub false fn pa pk pp).state).1) = .ok (if pk.isEmpty then [] else pk) := by
      split <;> simp [kMerge]
    cases hc : cNewArgs (some pa) pp args with
    | error e =>
      rw [hc] at hr
      simp only [Except.error.injEq] at hr ⊢
      exact hr
    | ok r =>
      rw [hc] at hr
      simp only [hkw]
      constructor
      · intro h; cases h
      · intro h; have := hr.mpr h; cases this
  · intro sub fn pa pk
    unfold partialNewC partialNewPy
    simp only [PFn.callable, Bool.not_true, Bool.false_eq_true, ite_false]
    by_cases ht : trailingPh args = true
    · simp [ht, Except.map]
    have ht' : trailingPh args = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ite_false]
    by_cases hk : kw.any (fun p => isPh p.2) = true
    · simp [hk, Except.map]
    have hk' : kw.any (fun p => isPh p.2) = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false]
    rw [cNewArgs_wf pa args ht', pyNewArgs_wf pa args]
    simp only
    by_cases hpk : pk.isEmpty = true
    · have : pk = [] := List.isEmpty_iff.mp hpk
      subst this
      simp [kMerge_nil_left, PFn.state, Except.map]
    · simp only [hpk, Bool.false_eq_true, ite_false]
      cases kMerge E pk kw (PFn.state (.part sub false fn pa pk (phCount pa : Int))) with
      | mk r w => cases r <;> rfl
  · intro sub fn pa pk pp ht
    have hkw : (if pk.isEmpty = true then (Except.ok [] : Py (List (KKey × PArg α)))
        else (kMerge E pk [] (PFn.part sub false fn pa pk pp).state).1) = .ok pk := by
      split
      · rename_i h
        rw [List.isEmpty_iff.mp h]
      · simp [kMerge]
    simp only [partialNewC, PFn.callable, Bool.not_true, Bool.false_eq_true, ite_false, ht, List.any_nil, hkw,
      cNewArgs_stale pa args pp ht]
    by_cases hc : 0 < pp ∧ args ≠ []
    · by_cases hb : min (phCount pa) args.length + ((args.length : Int) - pp).toNat ≤ args.length
      · simp only [if_pos hc, if_pos hb]
      · simp only [if_pos hc, if_neg hb]
    · simp only [if_neg hc]

/-- `partial_new` never reads past the end of its own arguments. False: a `partial` whose count `__setstate__` took from
the raw items of a tuple subclass (corelibs-partial-setstate-phcount), wrapped again, makes the merge loop at :269-272 read
`new_args[j]` past the end. -/
def PartialNewInBounds : Prop :=
  ∀ (α : Type) (E : KEnv (PObj α)) (func : PFn α) (args : List (PArg α)) (kw : List (KKey × PArg α)),
    partialNewC E (some func) args kw ≠ .error oobReadNew

theorem partialNewInBounds_refuted : ¬PartialNewInBounds := by
  intro h
  have := h Nat ⟨fun _ _ s => (.ok false, s)⟩ (.part none false (.obj 0 true true) [.ph, .ph, .val 1] [] 1)
    [.val 5, .val 6] []
  exact this (by decide)

/-! ### `partial_call` -/

theorem callHead_spec {α : Type} (args : List (PArg α)) : ∀ (pa : List (PArg α)) (j : Nat),
    callHead args pa j =
      if phCount pa = 0 ∨ j + phCount pa ≤ args.length then some (fillHead pa (args.drop j), j + phCount pa)
      else none
  | [], j => by simp [callHead, fillHead, phCount]
  | .ph :: rest, j => by
    have hpc : phCount (PArg.ph :: rest : List (PArg α)) = phCount rest + 1 := by
      simp [phCount, List.filter_cons, isPh]
    have ih := callHead_spec args rest (j + 1)
    cases hj : args[j]? with
    | none =>
      have hl : args.length ≤ j := by simpa using hj
      simp only [callHead, hj, hpc]
      rw [if_neg (by omega)]
    | some x =>
      have hl : j < args.length := (List.getElem?_eq_some_iff.mp hj).1
      simp only [callHead, hj, ih, hpc, drop_cons_of_get args j x hj, fillHead]
      by_cases h : phCount rest = 0 ∨ j + 1 + phCount rest ≤ args.length
      · rw [if_pos h, if_pos (by omega)]
        simp only [Option.map_some]
        rw [show j + 1 + phCount rest = j + (phCount rest + 1) by omega]
      · rw [if_neg h, if_neg (by omega)]; rfl
  | .val a :: rest, j => by
    have hpc : phCount (PArg.val a :: rest : List (PArg α)) = phCount rest := by
      simp [phCount, List.filter_cons, isPh]
    have ih := callHead_spec args rest j
    simp only [callHead, ih, hpc]
    split
    · simp only [Option.map_some]
      cases args.drop j <;> rfl
    · rfl

theorem fillHead_takeFill {α : Type} : ∀ (p n : List (PArg α)), phCount p ≤ n.length → fillHead p n = takeFill p n
  | [], _, _ => rfl
  | .ph :: rest, x :: n, h => by
    have ih := fillHead_takeFill rest n (by simp [phCount, List.filter_cons, isPh] at h; simp [phCount]; omega)
    simp [fillHead, takeFill, ih]
  | .ph :: rest, [], h => by simp [phCount, List.filter_cons, isPh] at h
  | .val a :: rest, n, h => by
    have ih := fillHead_takeFill rest n (by simpa [phCount, List.filter_cons, isPh] using h)
    cases n <;> simp [fillHead, takeFill, ih]

/-- Calling a `partial` in C, `partial_call` (Modules/_functoolsmodule.c:591-675), and in Python, `partial.__call__`
(Lib/functools.py:380-393):

* the twins make the same call of the same object, raise the same `TypeError` with the same message when there are fewer
  arguments than placeholders, and leave the object as it was, for every stored pattern of placeholders, stored and call
  keywords that overlap, keys whose `__eq__` raises or answers anything, whenever the count is right (the invariant every
  constructor keeps) and no `__eq__` changes the object;
* the count is read before the keyword merge and the stored arguments after it: with no stored placeholders and stored
  keywords, the call gets the arguments the object holds once the merge is over, and `pto->fn` from then too;
* for any count, right or stale (corelibs-partial-setstate-phcount), when no `__eq__` changes the object: fewer call
  arguments than the count is the missing-arguments `TypeError`; else after the merge a count of `0` concatenates, and
  any other count fills the stored placeholders from the call's arguments in order and appends the next
  `nargs - pto_phcount` of them (dropping the rest), or reads past the end of the call's arguments when the stored
  placeholders plus that tail outnumber them. So stored `(1, 2)` with count 1 called with `(10)` calls `f(1, 2)`. -/
def PartialCallCTwins : Prop :=
  ∀ (α : Type) (E : KEnv (PObj α)) (p : PObj α) (args : List (PArg α)) (kwargs : List (KKey × PArg α)),
    ((∀ k k' s, (E.eq k k' s).2 = s) → p.phcount = phCount p.args →
      partialCallC E p args kwargs = partialCallPy E p args kwargs) ∧
    (p.phcount = 0 → p.kw ≠ [] →
      partialCallC E p args kwargs =
        match kMerge E p.kw kwargs p with
        | (.error e, p') => (.error e, p')
        | (.ok kw, p') => (.ok ⟨p'.fn, p'.args ++ args, kw⟩, p')) ∧
    ((∀ k k' s, (E.eq k k' s).2 = s) →
      partialCallC E p args kwargs =
        ((if (args.length : Int) < p.phcount then .error (.typeError (missingMsgI p.phcount args.length)) else
          match (kMerge E p.kw kwargs p).1 with
          | .error e => .error e
          | .ok kw =>
            if p.phcount = 0 then .ok ⟨p.fn, p.args ++ args, kw⟩
            else if phCount p.args + ((args.length : Int) - p.phcount).toNat ≤ args.length then
              .ok ⟨p.fn, fillHead p.args args ++
                (args.drop (phCount p.args)).take ((args.length : Int) - p.phcount).toNat, kw⟩
            else .error oobRead), p))

theorem partialCallCTwins_proven : PartialCallCTwins := by
  intro α E p args kwargs
  refine ⟨?_, ?_, ?_⟩
  · intro hE hph
    have hkeep := kMerge_keeps E (fun s => s = p) (fun k k' s h => (hE k k' s).trans h) p.kw kwargs p rfl
    have hkw : (if p.kw.isEmpty = true then ((.ok kwargs : Py (List (KKey × PArg α))), p) else kMerge E p.kw kwargs p) =
        kMerge E p.kw kwargs p := by
      split
      · rename_i h
        rw [List.isEmpty_iff.mp h, kMerge_nil_left]
      · rfl
    unfold partialCallC partialCallPy
    simp only [hkw]
    revert hkeep
    cases kMerge E p.kw kwargs p with
    | mk r w =>
      intro hkeep
      simp only at hkeep
      have hk2 := hkeep.symm
      subst hk2
      by_cases h0 : phCount p.args = 0
      · simp [hph, h0]
        split
        · omega
        · cases r <;> rfl
      · have hne : (phCount p.args : Int) ≠ 0 := by omega
        simp only [hph, hne, ne_eq, not_false_eq_true, ite_true, prepareMerger_some _ h0, itemget_merger]
        by_cases hl : args.length < phCount p.args
        · have hl' : (args.length : Int) < (phCount p.args : Int) := by omega
          have hl'' : ¬ phCount p.args ≤ args.length := by omega
          simp [hl', hl'']
        · have hl' : ¬ (args.length : Int) < (phCount p.args : Int) := by omega
          have hle : phCount p.args ≤ args.length := by omega
          simp only [hl', ite_false, hle, ite_true]
          cases r with
          | error e => rfl
          | ok kw =>
            simp only [callHead_spec, Nat.zero_add, hle, or_true, ite_true, List.drop_zero, readTail_spec]
            have hcnt : ((p.args.length + args.length : Int) - (phCount p.args : Int) - p.args.length).toNat =
                args.length - phCount p.args := by omega
            rw [hcnt, if_pos (Or.inr (by omega))]
            have htk : List.take (args.length - phCount p.args) (List.drop (phCount p.args) args) =
                args.drop (phCount p.args) := List.take_of_length_le (by simp)
            have hto : (phCount p.args : Int).toNat = phCount p.args := by omega
            simp only [htk, hto, fillHead_takeFill p.args args hle]
  · intro h0 hk
    have hk' : p.kw.isEmpty = false := by
      cases h : p.kw with
      | nil => exact absurd h hk
      | cons _ _ => rfl
    unfold partialCallC
    simp only [h0, hk', Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false]
    have hn : ¬ ((args.length : Int) < 0) := by omega
    simp only [hn, ite_false]
    cases kMerge E p.kw kwargs p with
    | mk r w => cases r <;> rfl
  · intro hE
    have hkeep := kMerge_keeps E (fun s => s = p) (fun k k' s h => (hE k k' s).trans h) p.kw kwargs p rfl
    have hkw : (if p.kw.isEmpty = true then ((.ok kwargs : Py (List (KKey × PArg α))), p) else kMerge E p.kw kwargs p) =
        kMerge E p.kw kwargs p := by
      split
      · rename_i h
        rw [List.isEmpty_iff.mp h, kMerge_nil_left]
      · rfl
    unfold partialCallC
    simp only [hkw]
    by_cases hn : (args.length : Int) < p.phcount
    · simp only [hn, ite_true]
    · simp only [hn, ite_false]
      revert hkeep
      cases kMerge E p.kw kwargs p with
      | mk r w =>
        intro hkeep
        simp only at hkeep
        have hk2 := hkeep.symm
        subst hk2
        cases r with
        | error e => rfl
        | ok kw =>
          by_cases h0 : p.phcount = 0
          · simp only [h0, ne_eq, not_true_eq_false, ite_false, ite_true]
          · simp only [h0, ne_eq, not_false_eq_true, ite_true, ite_false, callHead_spec, Nat.zero_add,
              List.drop_zero, readTail_spec]
            have hcnt : ((p.args.length + args.length : Int) - p.phcount - p.args.length).toNat =
                ((args.length : Int) - p.phcount).toNat := by omega
            rw [hcnt]
            by_cases hb : phCount p.args + ((args.length : Int) - p.phcount).toNat ≤ args.length
            · rw [if_pos (Or.inr (by omega))]
              simp only
              rw [if_pos (Or.inr hb), if_pos hb]
            · by_cases hP : phCount p.args = 0 ∨ phCount p.args ≤ args.length
              · rw [if_pos hP]
                simp only
                rw [if_neg (by omega), if_neg hb]
              · rw [if_neg hP, if_neg hb]

/-- `partial_call` agrees with `partial.__call__` even when a key's `__eq__` calls `__setstate__` on the object, with a
right count before and after. False: C read the count before the merge and reads the arguments after it, so a count of
`0` meets the new stored `(Placeholder, 1)` and the callee gets the `Placeholder` itself, where Python passes the old
arguments; with a larger new pattern C reads past the end of the call's arguments
(corelibs-functools-partial-call-reentrant-phcount). -/
def PartialCallTwinsReentrant : Prop :=
  ∀ (α : Type) (E : KEnv (PObj α)) (p : PObj α) (args : List (PArg α)) (kwargs : List (KKey × PArg α)),
    p.phcount = phCount p.args → (∀ k k' s, (E.eq k k' s).2.phcount = phCount (E.eq k k' s).2.args) →
    partialCallC E p args kwargs = partialCallPy E p args kwargs

theorem partialCallTwinsReentrant_refuted : ¬PartialCallTwinsReentrant := by
  intro h
  let kA : KKey := ⟨0, "a", true, .str "a"⟩
  let kS : KKey := ⟨1, "a", false, .str "a"⟩
  let st : PObj Nat := ⟨.obj 0 true false, [.ph, .val 1], [], 1⟩
  have := h Nat ⟨fun _ _ _ => (.ok true, st)⟩ ⟨.obj 0 true false, [.val 1], [(kA, .val 0)], 0⟩ [.val 10]
    [(kS, .val 5)] (by decide) (by intros; rfl)
  revert this
  decide

end PyLean.CoreLibs.Functools.CRow
