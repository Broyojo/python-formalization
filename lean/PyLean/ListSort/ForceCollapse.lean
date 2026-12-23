import PyLean.ListSort.Fallible
import PyLean.ListSort.Bound

/-!
`merge_force_collapse` (Objects/listobject.c:2750-2764, CPython 3.15.2) over the C run stack
`ms->pending[0 .. ms->n - 1]`, bottom first, with `merge_at` (:2618-2671) as a step that may fail.

`Model.forceCollapse` keeps the stack top first and lets a failed merge flow through the state
(`mergeAtArrF` skips every merge after the first error). Here the stack is the C array, the indices
are the C indices, `merge_at` updates the stack before it merges (:2641-2644) and the loop returns
at the first failure (:2760-2761). `forceCollapseC_bridge` shows that the two agree on the array, the
merge state and the exception, and on the stack when nothing fails; the sort's difftest therefore
checks this mirror too.
-/

namespace PyLean.ListSort

variable {α : Type}

/-- The stack part of `merge_at(ms, i)`, listobject.c:2641-2644: `pending[i].len = na + nb`; if
`i == ms->n - 3` (signed: never for `ms->n = 2`), `pending[i+1] = pending[i+2]`; `--ms->n`. -/
def mergeAtStack (p : List Slice) (i : Nat) : List Slice :=
  let a := p.getD i default
  let b := p.getD (i + 1) default
  let p1 := p.set i { a with len := a.len + b.len }
  let p2 := if i + 3 = p.length then p1.set (i + 1) (p1.getD (i + 2) default) else p1
  p2.take (p.length - 1)

/-- `merge_at(ms, i)`, listobject.c:2618-2671: reads `ssa`, `na`, `ssb`, `nb` (:2630-2633), updates
the stack (:2641-2644, `mergeAtStack`), then merges the data (:2646-2670), which may fail
(`mf base na nb`: the new state and the exception, if any). -/
def mergeAtC {σ ε : Type} (mf : Nat → Nat → Nat → σ → σ × Option ε) (p : List Slice) (i : Nat) (s : σ) :
    List Slice × σ × Option ε :=
  let a := p.getD i default
  let b := p.getD (i + 1) default
  (mergeAtStack p i, mf a.base a.len b.len s)

/-- `merge_force_collapse(ms)`, listobject.c:2750-2764: `while (ms->n > 1)`, `n = ms->n - 2`; if
`n > 0 && p[n-1].len < p[n+1].len`, `--n`; `merge_at(ms, n)`, returning `-1` at once if it fails;
`0` at the end. The stack, the state and the exception. The fuel is the number of iterations
(`p.length - 1` are needed, `forceCollapseC_fuel`). -/
def forceCollapseC {σ ε : Type} (mf : Nat → Nat → Nat → σ → σ × Option ε) :
    Nat → List Slice → σ → List Slice × σ × Option ε
  | 0, p, s => (p, s, none)
  | fuel + 1, p, s =>
    if p.length > 1 then
      let n := p.length - 2
      let n := if n > 0 ∧ (p.getD (n - 1) default).len < (p.getD (n + 1) default).len then n - 1 else n
      match mergeAtC mf p n s with
      | (p', s', some e) => (p', s', some e)
      | (p', s', none) => forceCollapseC mf fuel p' s'
    else (p, s, none)

/-- The data step of the sort: `merge_at` on the array (`mergeAtArrF`) from a state without error. -/
def mfSort (lt : PLt α) (base na nb : Nat) (st : List α × MS) : (List α × MS) × Option PyExc :=
  match mergeAtArrF lt base na nb (st.1, st.2, none) with
  | (arr, ms, e) => ((arr, ms), e)

/-! ## The stack steps on the top three entries -/

theorem getD_app (L l' : List Slice) (k : Nat) :
    (L ++ l').getD (L.length + k) default = l'.getD k default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem mergeAtStack_top2 (L : List Slice) (u t : Slice) :
    mergeAtStack (L ++ [u, t]) L.length = L ++ [{ u with len := u.len + t.len }] := by
  have ha : (L ++ [u, t]).getD L.length default = u := by have h := getD_app L [u, t] 0; rw [Nat.add_zero] at h; exact h
  have hb : (L ++ [u, t]).getD (L.length + 1) default = t := getD_app L [u, t] 1
  have hl : (L ++ [u, t]).length = L.length + 2 := by simp
  simp only [mergeAtStack, ha, hb, hl]
  rw [if_neg (by omega), List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  simp [List.take_append, List.take_of_length_le (show L.length ≤ L.length + 1 by omega)]

theorem mergeAtStack_mid (L : List Slice) (v u t : Slice) :
    mergeAtStack (L ++ [v, u, t]) L.length = L ++ [{ v with len := v.len + u.len }, t] := by
  have ha : (L ++ [v, u, t]).getD L.length default = v := by have h := getD_app L [v, u, t] 0; rw [Nat.add_zero] at h; exact h
  have hb : (L ++ [v, u, t]).getD (L.length + 1) default = u := getD_app L [v, u, t] 1
  have hl : (L ++ [v, u, t]).length = L.length + 3 := by simp
  simp only [mergeAtStack, ha, hb, hl, ite_true]
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  have hc : (L ++ [v, u, t].set 0 { v with len := v.len + u.len }).getD (L.length + 2) default = t := by
    rw [getD_app]; rfl
  rw [hc, List.set_append_right _ _ (by omega)]
  rw [show L.length + 1 - L.length = 1 by omega]
  simp [List.take_append, List.take_of_length_le (show L.length ≤ L.length + 2 by omega)]

theorem mergeAtStack_top3 (L : List Slice) (v u t : Slice) :
    mergeAtStack (L ++ [v, u, t]) (L.length + 1) = L ++ [v, { u with len := u.len + t.len }] := by
  have ha : (L ++ [v, u, t]).getD (L.length + 1) default = u := getD_app L [v, u, t] 1
  have hb : (L ++ [v, u, t]).getD (L.length + 1 + 1) default = t := getD_app L [v, u, t] 2
  have hl : (L ++ [v, u, t]).length = L.length + 3 := by simp
  simp only [mergeAtStack, ha, hb, hl]
  rw [if_neg (by omega), List.set_append_right _ _ (by omega), show L.length + 1 - L.length = 1 by omega]
  simp [List.take_append, List.take_of_length_le (show L.length ≤ L.length + 2 by omega)]

/-- One iteration on a stack with at least three runs `L ++ [v, u, t]` (`t` on top): `u` and `t` are
merged unless `v` is shorter than `t`, in which case `v` and `u` are, `t` sliding down. -/
theorem forceCollapseC_step3 {σ ε : Type} (mf : Nat → Nat → Nat → σ → σ × Option ε) (fuel : Nat)
    (L : List Slice) (v u t : Slice) (s : σ) :
    forceCollapseC mf (fuel + 1) (L ++ [v, u, t]) s =
      if v.len < t.len then
        match mf v.base v.len u.len s with
        | (s', some e) => (L ++ [{ v with len := v.len + u.len }, t], s', some e)
        | (s', none) => forceCollapseC mf fuel (L ++ [{ v with len := v.len + u.len }, t]) s'
      else
        match mf u.base u.len t.len s with
        | (s', some e) => (L ++ [v, { u with len := u.len + t.len }], s', some e)
        | (s', none) => forceCollapseC mf fuel (L ++ [v, { u with len := u.len + t.len }]) s' := by
  have hl : (L ++ [v, u, t]).length = L.length + 3 := by simp
  have g3 : (L ++ [v, u, t]).getD L.length default = v := by have h := getD_app L [v, u, t] 0; rw [Nat.add_zero] at h; exact h
  have g4 : (L ++ [v, u, t]).getD (L.length + 1) default = u := getD_app L [v, u, t] 1
  have g5 : (L ++ [v, u, t]).getD (L.length + 1 + 1) default = t := getD_app L [v, u, t] 2
  have g1 : (L ++ [v, u, t]).getD (L.length + 3 - 2 - 1) default = v := by
    rw [show L.length + 3 - 2 - 1 = L.length by omega]; exact g3
  have g2 : (L ++ [v, u, t]).getD (L.length + 3 - 2 + 1) default = t := by
    rw [show L.length + 3 - 2 + 1 = L.length + 1 + 1 by omega]; exact g5
  simp only [forceCollapseC, hl, show L.length + 3 > 1 by omega, if_true, g1, g2,
    show L.length + 3 - 2 > 0 by omega, true_and]
  by_cases h : v.len < t.len
  · simp only [h, ite_true, show L.length + 3 - 2 - 1 = L.length by omega, mergeAtC, g3, g4,
      mergeAtStack_mid]
    cases mf v.base v.len u.len s with
    | mk s' e => cases e <;> rfl
  · simp only [h, ite_false, show L.length + 3 - 2 = L.length + 1 by omega, mergeAtC, g4, g5,
      mergeAtStack_top3]
    cases mf u.base u.len t.len s with
    | mk s' e => cases e <;> rfl

/-- One iteration on a stack of two runs: they are merged. -/
theorem forceCollapseC_step2 {σ ε : Type} (mf : Nat → Nat → Nat → σ → σ × Option ε) (fuel : Nat)
    (u t : Slice) (s : σ) :
    forceCollapseC mf (fuel + 1) [u, t] s =
      match mf u.base u.len t.len s with
      | (s', some e) => ([{ u with len := u.len + t.len }], s', some e)
      | (s', none) => forceCollapseC mf fuel [{ u with len := u.len + t.len }] s' := by
  have := mergeAtStack_top2 [] u t
  simp only [List.nil_append, List.length_nil] at this
  simp [forceCollapseC, mergeAtC, this, List.getD_eq_getElem?_getD]
  cases mf u.base u.len t.len s with
  | mk s' e => cases e <;> rfl

theorem forceCollapseC_short {σ ε : Type} (mf : Nat → Nat → Nat → σ → σ × Option ε) (fuel : Nat)
    (p : List Slice) (s : σ) (h : p.length ≤ 1) : forceCollapseC mf fuel p s = (p, s, none) := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [forceCollapseC, show ¬ p.length > 1 by omega]

/-- Every list of length at least three is `L ++ [v, u, t]`. -/
theorem split3 (p : List Slice) (h : 3 ≤ p.length) : ∃ L v u t, p = L ++ [v, u, t] := by
  have hd : (p.drop (p.length - 3)).length = 3 := by simp; omega
  match hm : p.drop (p.length - 3), hd with
  | [v, u, t], _ => exact ⟨p.take (p.length - 3), v, u, t, by rw [← hm, List.take_append_drop]⟩

/-! ## Agreement with `Model.forceCollapse` -/

theorem forceCollapse_errF (lt : PLt α) (stk : List Slice) (arr : List α) (ms : MS) (e : PyExc) :
    (forceCollapse (mergeAtArrF lt) stk (arr, ms, some e)).2 = (arr, ms, some e) :=
  forceCollapse_pres (mergeAtArrF lt) (fun x => x = (arr, ms, some e))
    (fun b na nb s hs => by subst hs; rfl) stk.length stk _ (Nat.le_refl _) rfl

/-- The agreement of `forceCollapseC` (with `fuel` iterations) and `Model.forceCollapse`. -/
def BridgeP (lt : PLt α) (fuel : Nat) (stk : List Slice) (arr : List α) (ms : MS) : Prop :=
  (forceCollapseC (mfSort lt) fuel stk.reverse (arr, ms)).2.1 =
      ((forceCollapse (mergeAtArrF lt) stk (arr, ms, none)).2.1,
        (forceCollapse (mergeAtArrF lt) stk (arr, ms, none)).2.2.1) ∧
    (forceCollapseC (mfSort lt) fuel stk.reverse (arr, ms)).2.2 =
      (forceCollapse (mergeAtArrF lt) stk (arr, ms, none)).2.2.2 ∧
    ((forceCollapseC (mfSort lt) fuel stk.reverse (arr, ms)).2.2 = none →
      (forceCollapseC (mfSort lt) fuel stk.reverse (arr, ms)).1 =
        (forceCollapse (mergeAtArrF lt) stk (arr, ms, none)).1.reverse)

/-- The C-order mirror computes what `Model.forceCollapse` (the sort model's final collapse, with
the stack top first) computes: the same array, merge state and exception; the reversed stack when
nothing fails. -/
theorem forceCollapseC_bridge (lt : PLt α) :
    ∀ (stk : List Slice) (arr : List α) (ms : MS), BridgeP lt stk.length stk arr ms := by
  suffices H : ∀ (m : Nat) (stk : List Slice), stk.length = m → ∀ arr ms, BridgeP lt m stk arr ms from
    fun stk => H _ stk rfl
  intro m
  induction m with
  | zero =>
    intro stk h arr ms
    have : stk = [] := List.eq_nil_of_length_eq_zero h
    subst this
    simp [BridgeP, forceCollapse, forceCollapseC]
  | succ m ih =>
    intro stk h arr ms
    match stk, h with
    | [t], _ => simp [BridgeP, forceCollapse, forceCollapseC]
    | [t, u], _ =>
      unfold BridgeP
      rw [show [t, u].reverse = [u, t] from rfl, forceCollapseC_step2, forceCollapse]
      simp only [mfSort]
      generalize mergeAtArrF lt u.base u.len t.len (arr, ms, none) = M
      obtain ⟨arr', ms', e⟩ := M
      cases e with
      | some e =>
        have := forceCollapse_errF lt [{ base := u.base, len := u.len + t.len, power := u.power }] arr' ms' e
        simp only
        rw [this]
        simp
      | none =>
        simp only
        rw [forceCollapseC_short _ _ _ _ (by simp)]
        simp [forceCollapse]
    | t :: u :: v :: rest, h =>
      have hm : m = rest.length + 2 := by simp at h; omega
      subst hm
      unfold BridgeP
      rw [show (t :: u :: v :: rest).reverse = rest.reverse ++ [v, u, t] by simp, forceCollapseC_step3,
        forceCollapse]
      by_cases hvt : v.len < t.len
      · simp only [hvt, ite_true, mfSort]
        generalize mergeAtArrF lt v.base v.len u.len (arr, ms, none) = M
        obtain ⟨arr', ms', e⟩ := M
        cases e with
        | some e =>
          have := forceCollapse_errF lt (t :: { base := v.base, len := v.len + u.len, power := v.power } :: rest)
            arr' ms' e
          simp only
          rw [this]
          simp
        | none =>
          simp only
          have ihr := ih (t :: { base := v.base, len := v.len + u.len, power := v.power } :: rest)
            (by simp) arr' ms'
          unfold BridgeP at ihr
          rw [show (t :: { base := v.base, len := v.len + u.len, power := v.power } :: rest).reverse =
              rest.reverse ++ [{ v with len := v.len + u.len }, t] by simp] at ihr
          exact ihr
      · simp only [hvt, ite_false, mfSort]
        generalize mergeAtArrF lt u.base u.len t.len (arr, ms, none) = M
        obtain ⟨arr', ms', e⟩ := M
        cases e with
        | some e =>
          have := forceCollapse_errF lt ({ base := u.base, len := u.len + t.len, power := u.power } :: v :: rest)
            arr' ms' e
          simp only
          rw [this]
          simp
        | none =>
          simp only
          have ihr := ih ({ base := u.base, len := u.len + t.len, power := u.power } :: v :: rest)
            (by simp) arr' ms'
          unfold BridgeP at ihr
          rw [show ({ base := u.base, len := u.len + t.len, power := u.power } :: v :: rest).reverse =
              rest.reverse ++ [v, { u with len := u.len + t.len }] by simp] at ihr
          exact ihr

/-! ## The sort with the C-order collapse -/

/-- `list_sort_impl`'s core (`sortCoreF`) with `merge_force_collapse` as `forceCollapseC`
(:3174-3180): the array, the merge state and the exception. -/
def sortCoreFC (lt : PLt α) (xs : List α) : List α × MS × Option PyExc :=
  let N := xs.length
  let st : Sorter α := { arr := xs, ms := {}, stk := [], pushOk := true, mr := mergeInitMr N }
  if N < 2 then (st.arr, st.ms, none)
  else
    match sortLoopF lt N N 0 st with
    | (st, some e) => (st.arr, st.ms, some e)
    | (st, none) =>
      match forceCollapseC (mfSort lt) st.stk.length st.stk.reverse (st.arr, st.ms) with
      | (_, (arr, ms), e) => (arr, ms, e)

theorem sortCoreFC_eq (lt : PLt α) (xs : List α) :
    sortCoreFC lt xs = ((sortCoreF lt xs).1.arr, (sortCoreF lt xs).1.ms, (sortCoreF lt xs).2) := by
  unfold sortCoreFC sortCoreF
  simp only []
  by_cases hN : xs.length < 2
  · simp [hN]
  · simp only [hN, ite_false]
    split
    · rename_i st e heq
      simp only [heq]
    · rename_i st heq
      simp only [heq]
      obtain ⟨h1, h2, -⟩ := forceCollapseC_bridge lt st.stk st.arr st.ms
      generalize forceCollapseC (mfSort lt) st.stk.length st.stk.reverse (st.arr, st.ms) = C at h1 h2
      obtain ⟨p, ⟨arr, ms⟩, e⟩ := C
      generalize forceCollapse (mergeAtArrF lt) st.stk (st.arr, st.ms, none) = F at h1 h2
      obtain ⟨stk, arr', ms', e'⟩ := F
      simp only [Prod.mk.injEq] at h1 h2 ⊢
      rw [h1.1, h1.2, h2]
      simp

/-- `list.sort(reverse=reverse)` as `listSortCntF`, with the C-order collapse. -/
def listSortCntFC (lt : PLt α) (xs : List α) (reverse : Bool) : List α × Nat × Option PyExc :=
  if xs.length < 2 then (xs, 0, none)
  else
    let ys := if reverse then xs.reverse else xs
    match sortCoreFC lt ys with
    | (arr, ms, e) => ((if reverse then arr.reverse else arr), ms.ncmp, e)

theorem listSortCntFC_eq (lt : PLt α) (xs : List α) (reverse : Bool) :
    listSortCntFC lt xs reverse = listSortCntF lt xs reverse := by
  unfold listSortCntFC listSortCntF
  split
  · rfl
  · simp only [sortCoreFC_eq]

/-! ## The result when no merge fails -/

/-- With a merge step that never fails and at least `p.length - 1` iterations of fuel, the loop
leaves one run: the bottom run's base and power, and the total length. -/
theorem forceCollapseC_total {σ ε : Type} (mf : Nat → Nat → Nat → σ → σ × Option ε)
    (hmf : ∀ b na nb s, (mf b na nb s).2 = none) :
    ∀ (fuel : Nat) (p : List Slice) (s : σ), p ≠ [] → p.length ≤ fuel + 1 →
      (forceCollapseC mf fuel p s).1 = [{ p.headD default with len := (p.map Slice.len).sum }] ∧
      (forceCollapseC mf fuel p s).2.2 = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro p s hne hl
    match p, hne with
    | [a], _ => simp [forceCollapseC]
  | succ fuel ih =>
    intro p s hne hl
    by_cases h3 : 3 ≤ p.length
    · obtain ⟨L, v, u, t, rfl⟩ := split3 p h3
      rw [forceCollapseC_step3]
      by_cases hvt : v.len < t.len
      · simp only [hvt, if_true]
        generalize hM : mf v.base v.len u.len s = M
        obtain ⟨s', e⟩ := M
        have he : e = none := by have := hmf v.base v.len u.len s; rw [hM] at this; exact this
        subst he
        simp only
        obtain ⟨h1, h2⟩ := ih (L ++ [{ v with len := v.len + u.len }, t]) s' (by simp) (by simp at hl ⊢; omega)
        refine ⟨?_, h2⟩
        rw [h1]
        cases L with
        | nil => (simp; try omega)
        | cons x L => (simp; try omega)
      · simp only [hvt, if_false]
        generalize hM : mf u.base u.len t.len s = M
        obtain ⟨s', e⟩ := M
        have he : e = none := by have := hmf u.base u.len t.len s; rw [hM] at this; exact this
        subst he
        simp only
        obtain ⟨h1, h2⟩ := ih (L ++ [v, { u with len := u.len + t.len }]) s' (by simp) (by simp at hl ⊢; omega)
        refine ⟨?_, h2⟩
        rw [h1]
        cases L with
        | nil => (simp; try omega)
        | cons x L => (simp; try omega)
    · match p, hne, h3 with
      | [a], _, _ => simp [forceCollapseC]
      | _ :: _ :: _ :: _, _, h3 => exact absurd h3 (by simp)
      | [u, t], _, _ =>
        rw [forceCollapseC_step2]
        generalize hM : mf u.base u.len t.len s = M
        obtain ⟨s', e⟩ := M
        have he : e = none := by have := hmf u.base u.len t.len s; rw [hM] at this; exact this
        subst he
        simp only
        rw [forceCollapseC_short _ _ _ _ (by simp)]
        simp

/-! ## The theorem -/

/-- A merge step that records its arguments, `(base, na, nb)`, and fails on call number `bad`. -/
def logMf (bad : Nat) (b na nb : Nat) (log : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) × Option PyExc :=
  (log ++ [(b, na, nb)], if log.length = bad then some (.valueError "cmp") else none)

/-- A run of length `n` at `base`, with power 0. -/
def run0 (base n : Nat) : Slice := ⟨base, n, 0⟩

/-- `merge_force_collapse(ms)` (Objects/listobject.c:2750-2764), with `merge_at` (:2618-2671) as a
step that may fail (a comparison raising inside a gallop or a merge), for every state type and every
run stack:

* on a stack of at least three runs `... v, u, t` (`t` on top) one iteration merges `v` and `u` when
  `v` is strictly shorter than `t` (`t` sliding down, :2757-2759, :2642-2643) and `u` and `t`
  otherwise; on two runs it merges them; on fewer than two it returns `0` with nothing done;
* a failing merge ends the loop at once (:2760-2761): the stack is the one `merge_at` already
  updated (it records the merged length before merging, :2641-2644), and no later merge is called;
* when no merge fails, it leaves one run: the bottom run's start and power, and the total length;
* the C-order mirror agrees with `Model.forceCollapse`, which `list.sort`'s model (difftested call
  for call against 3.15.2) uses: the same array, merge state and exception, and the same stack when
  nothing fails; so the sort with this collapse (`listSortCntFC`, difftested with comparisons that
  raise on one pair) is the sort model, comparison count included;
* witnesses: run lengths `[1, 5, 2]` merge `(0, 1, 5)` then `(0, 6, 2)` (1 < 2); `[2, 5, 2]` merge
  `(2, 5, 2)` then `(0, 2, 7)` (2 is not < 2); and with the second merge failing on `[1, 1, 1, 1]`
  the loop stops with the stack `[0:2, 2:2]` after two calls.

Hypothesis: `fuel` is at least `p.length - 1` where it matters (the loop needs that many
iterations). -/
def ForceCollapseSpec : Prop :=
  (∀ (σ ε : Type) (mf : Nat → Nat → Nat → σ → σ × Option ε) (fuel : Nat) (L : List Slice) (v u t : Slice)
      (s : σ),
    forceCollapseC mf (fuel + 1) (L ++ [v, u, t]) s =
      if v.len < t.len then
        match mf v.base v.len u.len s with
        | (s', some e) => (L ++ [{ v with len := v.len + u.len }, t], s', some e)
        | (s', none) => forceCollapseC mf fuel (L ++ [{ v with len := v.len + u.len }, t]) s'
      else
        match mf u.base u.len t.len s with
        | (s', some e) => (L ++ [v, { u with len := u.len + t.len }], s', some e)
        | (s', none) => forceCollapseC mf fuel (L ++ [v, { u with len := u.len + t.len }]) s') ∧
  (∀ (σ ε : Type) (mf : Nat → Nat → Nat → σ → σ × Option ε) (fuel : Nat) (u t : Slice) (s : σ),
    forceCollapseC mf (fuel + 1) [u, t] s =
      match mf u.base u.len t.len s with
      | (s', some e) => ([{ u with len := u.len + t.len }], s', some e)
      | (s', none) => forceCollapseC mf fuel [{ u with len := u.len + t.len }] s') ∧
  (∀ (σ ε : Type) (mf : Nat → Nat → Nat → σ → σ × Option ε) (fuel : Nat) (p : List Slice) (s : σ),
    p.length ≤ 1 → forceCollapseC mf fuel p s = (p, s, none)) ∧
  (∀ (σ ε : Type) (mf : Nat → Nat → Nat → σ → σ × Option ε), (∀ b na nb s, (mf b na nb s).2 = none) →
    ∀ (fuel : Nat) (p : List Slice) (s : σ), p ≠ [] → p.length ≤ fuel + 1 →
      (forceCollapseC mf fuel p s).1 = [{ p.headD default with len := (p.map Slice.len).sum }] ∧
      (forceCollapseC mf fuel p s).2.2 = none) ∧
  (∀ (α : Type) (lt : PLt α) (stk : List Slice) (arr : List α) (ms : MS),
    BridgeP lt stk.length stk arr ms) ∧
  (∀ (α : Type) (lt : PLt α) (xs : List α) (reverse : Bool),
    listSortCntFC lt xs reverse = listSortCntF lt xs reverse) ∧
  (forceCollapseC (logMf 9) 5 [run0 0 1, run0 1 5, run0 6 2] [] =
    ([run0 0 8], [(0, 1, 5), (0, 6, 2)], none)) ∧
  (forceCollapseC (logMf 9) 5 [run0 0 2, run0 2 5, run0 7 2] [] =
    ([run0 0 9], [(2, 5, 2), (0, 2, 7)], none)) ∧
  (forceCollapseC (logMf 1) 5 [run0 0 1, run0 1 1, run0 2 1, run0 3 1] [] =
    ([run0 0 2, run0 2 2], [(2, 1, 1), (0, 1, 1)], some (.valueError "cmp")))

theorem forceCollapseSpec_proven : ForceCollapseSpec :=
  ⟨fun _ _ mf fuel L v u t s => forceCollapseC_step3 mf fuel L v u t s,
   fun _ _ mf fuel u t s => forceCollapseC_step2 mf fuel u t s,
   fun _ _ mf fuel p s h => forceCollapseC_short mf fuel p s h,
   fun _ _ mf hmf => forceCollapseC_total mf hmf,
   fun _ lt => forceCollapseC_bridge lt,
   fun _ lt xs r => listSortCntFC_eq lt xs r,
   by decide, by decide, by decide⟩

end PyLean.ListSort
