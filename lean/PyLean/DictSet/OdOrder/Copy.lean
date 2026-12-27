import PyLean.DictSet.OdOrder.Update

/-!
The copy of an `OrderedDict`, and the od that `copy.copy` and `pickle` make from what `__reduce__` gives (Objects/odictobject.c:989-1022,
1241-1303, CPython 3.15.2), in the world of World.lean.
-/

namespace PyLean.DictSet.OdObj.Order

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {κ : Type} [DecidableEq κ] {C : Cfg κ}

/-- One more object, and nothing else. -/
theorem newObj_ok (C : Cfg κ) (s : S κ) : ∃ s', newObj true s = (.ok (.od s.objs), s') ∧ Od C s' s.objs [] ∧ Keeps C s s' s.objs ∧
    (∀ j, j ≠ s.objs → s'.obj j = s.obj j) ∧ s'.obj s.objs = ⟨true, zeroF, ⟨[], s.kids, 0⟩⟩ := by
  refine ⟨_, rfl, ⟨Nat.lt_succ_self _, by simp, [], ?_, rfl, ?_⟩, ⟨fun j m hj D => ?_, fun j m hj D => ?_⟩, fun j hj => upd_ne _ _ hj, upd_same _ _ _⟩
  · simp only [upd_same]
    refine ⟨⟨rfl, rfl, trivial, .nil⟩, by simp, by simp, by simp, ⟨by simp, by simp⟩, fun h => ?_, by simp, fun k h => ?_, Nat.lt_succ_self _⟩
    · exact absurd h.1 (by simp [zeroF])
    · simp [zeroF] at h
  · simp [live]
  · exact od_congr D (upd_ne _ _ hj) (Nat.le_succ _) (Nat.le_refl _) (Nat.le_succ _)
  · exact dct_congr D (by simp [hj]) (by simp [hj]) (Nat.le_succ _)

/-- `PyODict_New()`. -/
theorem newOd_ok (C : Cfg κ) (s : S κ) : ∃ s', newOdP (world C) s = (.ok (.od s.objs), s') ∧ Od C s' s.objs [] ∧ Keeps C s s' s.objs ∧
    ∀ j, j ≠ s.objs → s'.obj j = s.obj j := by
  obtain ⟨s', h1, h2, h3, h4, h5⟩ := newObj_ok C s
  refine ⟨s', ?_, h2, h3, h4⟩
  have w1 : (world C).alloc (world C).odType s = newObj true s := rfl
  have w2 (o : Ob κ) (s : S κ) : (world C).dictEmpty o s = s := rfl
  have w3 (i : Nat) (f) (s : S κ) : ((world C).od (.od i)).setOd f s = After s i { s.obj i with f := f } s.nodes s.kids := rfl
  have w4 (i : Nat) (s : S κ) : ((world C).od (.od i)).od s = (s.obj i).f := rfl
  simp only [newOdP, bind_run, w1, h1, change, w2, w3, w4, pure_run, h5]
  have : After s' s.objs ⟨true, zeroF, ⟨[], s.kids, 0⟩⟩ s'.nodes s'.kids = s' := by rw [← h5, after_self]
  exact congrArg _ this

theorem copy_loop (F : Fine C) {i n fuel : Nat} (hni : n ≠ i) {l : List (Ob κ × Ob κ)} {ns : List Nat} {f : OdF (Ob κ) Nat Nat}
    (L : Lists f ns) (hh : ∀ m ∈ ns, f.hash m = C.h (f.key m)) (hl : l.length < fuel) (hd : Distinct C l) :
    ∀ (t a : List Nat) (l1 l2 : List (Ob κ × Ob κ)) (s : S κ) (k : Nat), ns = a ++ t → l = l1 ++ l2 → t.map f.key = l2.map (·.1) →
      (s.obj i).f = f → Od C s i l → Od C s n l1 → t.length < k →
      ∃ s', whileX (copyPass (world C) fuel true (.od i) (.od n) f.state) k t.head? s = (.ok (), s') ∧ Od C s' n l ∧ Keeps C s s' n
  | t, a, l1, l2, s, 0, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | [], a, l1, l2, s, k + 1, _, h2, h3, _, _, D', _ => by
    have : l2 = [] := by cases l2 with | nil => rfl | cons => simp at h3
    subst this
    exact ⟨s, rfl, by rw [h2, List.append_nil]; exact D', ⟨fun _ _ _ D => D, fun _ _ _ D => D⟩⟩
  | x :: t, a, l1, l2, s, k + 1, h1, h2, h3, hf, D, D', hk => by
    obtain ⟨⟨p, v⟩, l3, rfl⟩ : ∃ q l3, l2 = q :: l3 := by cases l2 with | nil => simp at h3 | cons q l3 => exact ⟨q, l3, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at h3
    have hp : (p, v) ∈ l := by rw [h2]; simp
    have G := (get_ok F D p).1 p v hp (F.refl p)
    have G' : ((world C).od (.od i)).getItemErr p s = (.ok (some v), s) := G
    obtain ⟨o, nb, kb, q1, q2, q3, q4, _⟩ := setKnown_ok (slot := 0) (fuel := fuel) F D' (by rw [h2] at hl; simp at hl; omega) p v
    have q1 : setKnownP ((world C).od (.od n)) fuel p v (C.h p) s = _ := q1
    have O := others F (h2 ▸ hd) (F.refl p)
    rw [put_new fun q hq => O q (by simp [hq])] at q4
    have w4 (i : Nat) (s : S κ) : ((world C).od (.od i)).od s = (s.obj i).f := rfl
    have nx := (beside (h1 ▸ L)).1
    obtain ⟨s', r1, r2, r3⟩ := copy_loop F hni L hh hl hd t (a ++ [x]) (l1 ++ [(p, v)]) l3 (After s n o nb kb) k (by simp [h1]) (by simp [h2]) h3.2
      (by rw [after_ne _ _ _ _ (Ne.symm hni)]; exact hf) (od_other D (Ne.symm hni) q2 q3) q4 (by simpa using hk)
    refine ⟨s', ?_, r2, (keeps_after _ _ _ q2 q3).trans r3⟩
    have hx := hh x (by rw [h1]; simp)
    rw [h3.1] at hx
    simp only [whileX, copyPass, List.head?_cons, bind_run, read, w4, hf, h3.1, hx, ite_true, G', q1, after_ne _ _ _ _ (Ne.symm hni), ne_eq,
      not_true_eq_false, ite_false, nx, pure_run, r1]

/-- `od.copy()` for an od in step with the pairs `l`: a new `OrderedDict`, at an address that no object had, with the same pairs, the same
objects, in the same order; `od == od.copy()` is true. The od and all others have the pairs that they had. -/
def CopyOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (i : Nat) (l : List (Ob κ × Ob κ)) (fuel : Nat),
    Fine C → Od C s i l → l.length < fuel →
    ∃ s', copyP (world C) fuel (.od i) s = (.ok (.od s.objs), s') ∧ Od C s' s.objs l ∧ Od C s' i l ∧ Keeps C s s' s.objs ∧
      richcompareP (world C) fuel (.od i) (.od s.objs) .eq s' = (.ok (.bool true), s')

/-- Two ods with the same pairs are equal. -/
theorem equal_ok (F : Fine C) {s : S κ} {i j : Nat} {l : List (Ob κ × Ob κ)} {fuel : Nat} (D : Od C s i l) (D' : Od C s j l) (hn : l.length < fuel) :
    richcompareP (world C) fuel (.od i) (.od j) .eq s = (.ok (.bool true), s) := by
  have := ((eqOrder_proven κ C s i j l l fuel F D hn).1 D').2.2 (List.Perm.refl _)
  simpa using this

theorem copyOrder_proven : CopyOrder := by
  intro κ _ C s i l fuel F D hn
  have hi : i ≠ s.objs := Nat.ne_of_lt D.lt
  obtain ⟨s1, h1, h2, h3, h4⟩ := newOd_ok C s
  have D1 := h3.1 i l hi D
  obtain ⟨ns, P, hns, _⟩ := D1.nodes
  obtain ⟨s', r1, r2, r3⟩ := copy_loop (fuel := fuel) F (Ne.symm hi) P.lists P.hash hn (D.distinct F) ns [] [] l s1 fuel rfl rfl hns rfl D1 h2 (len_lt hns hn)
  have D2 := r3.1 i l hi D1
  refine ⟨s', ?_, r2, D2, h3.trans r3, equal_ok F D2 r2 hn⟩
  have w1 : (world C).isOdExact (.od i) s = true := D.isOd
  have w2 : (world C).isOdExact (.od i) s1 = true := D1.isOd
  have w4 (i : Nat) (s : S κ) : ((world C).od (.od i)).od s = (s.obj i).f := rfl
  simp only [copyP, copyNewP, bind_run, read, w1, ite_true, h1, w4, w2, P.lists.first, r1, pure_run]

/-- What `copy._reconstruct` does with `(cls, args, state, None, items)` for an empty tuple `args` and a `state` that is `None`
(Lib/copy.py:246-287): `y = cls()`, then `y[key] = value` for each `key, value` of `items`. `pickle` does the same with its opcodes. -/
def rebuild (C : Cfg κ) (fuel : Nat) (t : Ob κ) : M κ (Ob κ) :=
  match t.toList with
  | [cls, _, _, _, items] => do
    let y ← (world C).call0 cls
    addPairsP (world C) fuel y items
    return y
  | _ => raise .fuel

/-- `od.__reduce__()` for an od in step with the pairs `l` is `(OrderedDict, (), None, None, it)`, and what `copy.copy` makes from it is
a new `OrderedDict` with the same pairs in the same order; `==` with the od is true. The od has the pairs that it had. -/
def ReduceOrder : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (C : Cfg κ) (s : S κ) (i : Nat) (l : List (Ob κ × Ob κ)) (fuel : Nat),
    Fine C → Od C s i l → l.length < fuel →
    ∃ s1 it s' n, reduceP (world C) (.od i) s = (.ok (.ofList [.cls true, .nil, .none, .none, it]), s1) ∧
      rebuild C fuel (.ofList [.cls true, .nil, .none, .none, it]) s1 = (.ok (.od n), s') ∧ s.objs ≤ n ∧
      Od C s' n l ∧ Od C s' i l ∧ richcompareP (world C) fuel (.od i) (.od n) .eq s' = (.ok (.bool true), s')

theorem putAll_self (F : Fine C) : ∀ (b a : List (Ob κ × Ob κ)), Distinct C (a ++ b) → putAll C a b = a ++ b
  | [], a, _ => by simp [putAll]
  | (p, v) :: b, a, h => by
    have O := others F h (F.refl p)
    rw [show putAll C a ((p, v) :: b) = putAll C (put C a p v) b from rfl, put_new fun q hq => O q (by simp [hq]),
      putAll_self F b (a ++ [(p, v)]) (by simpa using h)]
    simp

theorem reduceOrder_proven : ReduceOrder := by
  intro κ _ C s i l fuel F D hn
  have hi : i ≠ s.objs := Nat.ne_of_lt D.lt
  obtain ⟨x, s1, g1, g2, g3, g4⟩ := iterNew_ok D ⟨true, true, false⟩
  have D1 := g3.od D
  obtain ⟨s2, h1, h2, h3, h4, _⟩ := newObj_ok C s1
  have hi1 : i ≠ s1.objs := by rw [g3.objs]; exact hi
  have D2 := h3.1 i l hi1 D1
  have its : s2.its = s1.its ∧ s2.nIts = s1.nIts := by
    have : s2 = (newObj (κ := κ) true s1).2 := by rw [h1]
    rw [this]; exact ⟨rfl, rfl⟩
  have src : Src C s2 s1.objs (.it s.nIts) l :=
    ⟨s.nIts, rfl, by rw [its.2, g3.nIts]; omega, .inr ⟨i, l, hi1, D2, g4.keep (by rw [its.1]) (by rw [h4 i hi1]) (by rw [h4 i hi1])⟩⟩
  have it0 : (world C).iter (.it s.nIts) s2 = (.ok (.it s.nIts), s2) := rfl
  obtain ⟨s', q1, q2, q3⟩ := addPairs_ok F h2 it0 h2 src ⟨fun _ _ _ D => D, fun _ _ _ D => D⟩ hn
  rw [putAll_self F l [] (by simpa using D.distinct F)] at q2
  have D3 := q3.1 i l hi1 D2
  refine ⟨s1, .it s.nIts, s', s1.objs, ?_, ?_, by rw [g3.objs]; exact Nat.le_refl _, q2, D3, equal_ok F D3 q2 hn⟩
  · have w1 : (world C).getState (.od i) s = (.ok .none, s) := rfl
    have w2 : (world C).meth0 (.od i) "items" s = (.ok (.view i true), s) := rfl
    have w3 : (world C).iter (.view i true) s = (.ok (.it s.nIts), s1) := by
      show (do match ← itemsIterP (world0 C) (some (.od i)) with
        | some x => ofNew x
        | none => raise .fuel : M κ (Ob κ)) s = _
      simp only [itemsIterP, bind_run, g1, pure_run, g2]
    have w4 : (world C).typeOf (.od i) s1 = .cls true := by
      show Ob.cls (true && (s1.obj i).isOd) = _
      rw [D1.isOd]; rfl
    simp only [reduceP, bind_run, w1, w2, w3, read, w4, pure_run]
    rfl
  · have w5 : (world C).call0 (.cls true) s1 = newObj true s1 := rfl
    simp only [rebuild, toList_ofList, bind_run, w5, h1, q1, pure_run]

end
end PyLean.DictSet.OdObj.Order
