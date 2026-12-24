import PyLean.TypeObj.ExcPropsSplitTotal

/-!
`exception_group_projection`, `Objects/exceptions.c:1536-1578`, over nested groups.

`split_spec` (`ExcPropsSplit`) needs the matcher to be one function `p` of the exception in every
world (`SplitHyp.check`). The instance-ids matcher is not: it answers
`!egCheck w exc && exc in ids` (`:1299-1311`), which reads the current world. It is one function
of the exception in every world that extends the initial world `w0`, for the objects of `w0`'s
tree, because which objects are groups cannot change (`egCheck_stable`). So this file carries
`Ext w0 w` and `Valid w0 f exc` through copies of `kids_spec`, `split_spec` and `split_total`
(`split_spec_from`, `split_total_ids`), with the matcher `idsP w0 ids`.

`derive` and `__notes__` keep the contracts `SubsetHyp` and `SubsetTotalHyp`, the parts of
`SplitHyp` and `SplitTotalHyp` about `exceptiongroup_subset`: a group `derive` returns holds the
exceptions it is given (its documented contract), and `.exceptions` is read-only. A `derive` that
raises, or returns a non-group such as `None` (the `TypeError` of `:1179-1183`), is allowed by
`SubsetHyp`, and the first conjunct of `ProjectionComputesSpec` says that its error is the
projection's result.

Depth. Both recursions make the stack test of `_Py_EnterRecursiveCall` before each recursive call
(`:1377`, `:1524`); in 3.15 it measures the machine stack (`Include/internal/pycore_ceval.h:211-241`),
so trees far deeper than any call count are projected (5000 levels on a default thread), and on a
small stack the test fails with `RecursionError`. The model takes the test as an oracle
`sc : StackCheck` and the statements quantify over every `sc` and every fuel `f` above the depth of
the trees, so every tree is covered: the projection succeeds when the test passes at the depths
reached (`StackHolds`), fails only with the test's `RecursionError` otherwise (`StackFails`), and
`ProjectionStackOverflow` pins where the test is made and its message.
-/

namespace PyLean.TypeObj

/-- The instance-ids matcher seen from world `w0` (`:1299-1311`): a leaf whose identity is in
`ids`. -/
def idsP (w0 : World) (ids : List Val) (v : Val) : Bool :=
  !egCheck w0 v && ids.any (Val.is · v)

/-- The leaves of the groups in `keep`, in order, as `collect_exception_group_leaf_ids` adds them
(`:1553-1562`), for trees less than `f` levels deep. -/
def keepLeaves (w : World) (f : Nat) (keep : List Val) : List Val :=
  keep.flatMap (fun k => (shapeW w f k).leaves)

/-! ## The recursion, relative to the initial world -/

theorem kids_spec_from {p : Val → Bool} (w0 : World) (cr : Bool) (f : Nat)
    (rec : Val → M (Option Val × Option Val))
    (IH : ∀ exc w m r w', Ext w0 w → Valid w0 f exc → rec exc w = .ok (m, r) w' →
      Ext w w' ∧ RO w' f m (specSplit w0 p f exc).1 ∧
        RO w' f r (if cr then (specSplit w0 p f exc).2 else none)) :
    ∀ (es ml rl : List Val) (w : World) (ml' rl' : List Val) (w' : World),
      Ext w0 w → (∀ e ∈ es, Valid w0 f e) → (∀ x ∈ ml, Valid w f x) → (∀ x ∈ rl, Valid w f x) →
      splitKids rec es ml rl w = .ok (ml', rl') w' →
      Ext w w' ∧ (∀ x ∈ ml', Valid w' f x) ∧ (∀ x ∈ rl', Valid w' f x) ∧
      ml'.map (shapeW w' f) = ml.map (shapeW w f) ++
        es.flatMap (fun e => (specSplit w0 p f e).1.toList) ∧
      rl'.map (shapeW w' f) = rl.map (shapeW w f) ++
        es.flatMap (fun e => (if cr then (specSplit w0 p f e).2 else none).toList) := by
  intro es
  induction es with
  | nil =>
    intro ml rl w ml' rl' w' _ _ hm hr h
    simp [splitKids] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst h1 h2 h3
    exact ⟨Ext.refl _, hm, hr, by simp, by simp⟩
  | cons e es ih =>
    intro ml rl w ml' rl' w' h0 he hm hr h
    simp only [splitKids, M.bind_app] at h
    cases hrec : rec e w with
    | err ee w1 => simp [hrec] at h
    | ok res w1 =>
      obtain ⟨m, r⟩ := res
      simp only [hrec] at h
      obtain ⟨hext, hrm, hrr⟩ := IH e w m r w1 h0 (he e List.mem_cons_self) hrec
      obtain ⟨hm1, hms⟩ := hrm.toList
      obtain ⟨hr1, hrs⟩ := hrr.toList
      have hmv : ∀ x ∈ ml ++ m.toList, Valid w1 f x := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Valid.mono hext _ _ (hm x hx)
        · exact hm1 x hx
      have hrv : ∀ x ∈ rl ++ r.toList, Valid w1 f x := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact Valid.mono hext _ _ (hr x hx)
        · exact hr1 x hx
      obtain ⟨hext2, hv1, hv2, hs1, hs2⟩ := ih _ _ w1 ml' rl' w' (h0.trans hext)
        (fun x hx => he x (List.mem_cons_of_mem _ hx)) hmv hrv h
      refine ⟨hext.trans hext2, hv1, hv2, ?_, ?_⟩
      · rw [hs1, List.map_append, hms]
        have h1 : ml.map (shapeW w1 f) = ml.map (shapeW w f) :=
          List.map_congr_left (fun x hx => shapeW_stable hext f x (hm x hx))
        rw [h1]
        simp [List.flatMap_cons, List.append_assoc]
      · rw [hs2, List.map_append, hrs]
        have h1 : rl.map (shapeW w1 f) = rl.map (shapeW w f) :=
          List.map_congr_left (fun x hx => shapeW_stable hext f x (hr x hx))
        rw [h1]
        simp [List.flatMap_cons, List.append_assoc]

/-- `split_spec` with a matcher that is `p` only on the objects of `w0`, in worlds extending
`w0`. -/
theorem split_spec_from {rt : Rt} {mt : MatcherType} {mv : Val} {p : Val → Bool}
    (H : SubsetHyp rt) (w0 : World)
    (C : ∀ exc w b w', Ext w0 w → NodeOK w0 exc →
      splitCheckMatch rt exc mt mv w = .ok b w' → b = p exc ∧ Ext w w')
    (cr : Bool) (sc : StackCheck) :
    ∀ (f d : Nat) (exc : Val) (w : World) (m r : Option Val) (w' : World),
      Ext w0 w → Valid w0 f exc → splitRecursive rt mt mv cr sc f d exc w = .ok (m, r) w' →
      Ext w w' ∧ RO w' f m (specSplit w0 p f exc).1 ∧
        RO w' f r (if cr then (specSplit w0 p f exc).2 else none) := by
  intro f
  induction f with
  | zero =>
    intro d exc w m r w' _ hv _
    exact hv.elim
  | succ f ih =>
    intro d exc w m r w' h0 hv h
    rw [splitRecursive_succ] at h
    simp only [M.bind_app] at h
    cases hc : splitCheckMatch rt exc mt mv w with
    | err e w1 => simp [hc] at h
    | ok b w1 =>
      obtain ⟨hb, hext⟩ := C _ _ _ _ h0 hv.1 hc
      simp only [hc] at h
      have h01 := h0.trans hext
      have hv1 := Valid.mono h01 _ _ hv
      by_cases hp : p exc = true
      · have hbt : b = true := by rw [hb, hp]
        subst hbt
        simp at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        subst h1 h2 h3
        refine ⟨hext, ?_, ?_⟩
        · simp only [specSplit, hp, if_true]
          exact ⟨hv1, shapeW_stable h01 _ _ hv⟩
        · simp only [specSplit, hp, if_true]
          cases cr <;> simp [RO]
      · have hp' : p exc = false := by simpa using hp
        have hbf : b = false := by rw [hb, hp']
        subst hbf
        have hgrp := egCheck_stable h01 hv.1
        simp only [Bool.false_eq_true, if_false, M.bind_app, getW_app] at h
        by_cases hg : egCheck w0 exc = true
        · have hg1 : egCheck w1 exc = true := by rw [hgrp]; exact hg
          simp only [hg1, Bool.not_true, Bool.false_eq_true, if_false, M.bind_app] at h
          have hkw : (excDataOf w1 exc).egExceptions = egKids w0 exc := egKids_stable h01 hv.1
          rw [hkw] at h
          cases hk : splitKids (splitChild rt mt mv cr sc f d) (egKids w0 exc) [] [] w1 with
          | err e w2 => simp [hk] at h
          | ok res w2 =>
            obtain ⟨ml, rl⟩ := res
            simp only [hk] at h
            obtain ⟨hext2, hvm, hvr, hs1, hs2⟩ :=
              kids_spec_from w0 cr f _
                (fun e u m r u' hu0 hve he => ih (d + 1) e u m r u' hu0 hve (splitChild_ok he).2)
                (egKids w0 exc) [] [] w1 ml rl w2 h01 (hv.2 hg) (by simp) (by simp) hk
            simp only [List.map_nil, List.nil_append] at hs1 hs2
            have hs1' : ml.map (shapeW w2 f) =
                ((egKids w0 exc).map (specSplit w0 p f)).flatMap (·.1.toList) := by
              rw [hs1, List.flatMap_map]
            have hspec : specSplit w0 p (f + 1) exc =
                (mkNode (((egKids w0 exc).map (specSplit w0 p f)).flatMap (·.1.toList)),
                 mkNode (((egKids w0 exc).map (specSplit w0 p f)).flatMap (·.2.toList))) := by
              simp [specSplit, hp', hg]
            cases hs : exceptiongroupSubset rt exc ml w2 with
            | err e w3 => simp [hs] at h
            | ok mres w3 =>
              obtain ⟨hext3, hro⟩ := subset_RO H exc ml _ mres f w2 w3 hvm hs1' hs
              simp only [hs] at h
              cases cr with
              | false =>
                simp at h
                obtain ⟨⟨h1, h2⟩, h3⟩ := h
                subst h1 h2 h3
                refine ⟨hext.trans (hext2.trans hext3), ?_, ?_⟩
                · rw [hspec]; exact hro
                · simp [RO]
              | true =>
                simp only [if_true, M.bind_app] at h
                have hs2' : rl.map (shapeW w2 f) =
                    ((egKids w0 exc).map (specSplit w0 p f)).flatMap (·.2.toList) := by
                  rw [hs2, List.flatMap_map]
                  simp
                have hvr3 : ∀ x ∈ rl, Valid w3 f x := fun x hx => Valid.mono hext3 _ _ (hvr x hx)
                have hs2'' : rl.map (shapeW w3 f) =
                    ((egKids w0 exc).map (specSplit w0 p f)).flatMap (·.2.toList) := by
                  rw [← hs2']
                  exact List.map_congr_left (fun x hx => shapeW_stable hext3 f x (hvr x hx))
                cases hr : exceptiongroupSubset rt exc rl w3 with
                | err e w4 => simp [hr] at h
                | ok rres w4 =>
                  obtain ⟨hext4, hro2⟩ := subset_RO H exc rl _ rres f w3 w4 hvr3 hs2'' hr
                  simp [hr] at h
                  obtain ⟨⟨h1, h2⟩, h3⟩ := h
                  subst h1 h2 h3
                  refine ⟨hext.trans (hext2.trans (hext3.trans hext4)), ?_, ?_⟩
                  · rw [hspec]; exact hro.mono hext4
                  · rw [hspec]; simpa using hro2
        · have hg' : egCheck w0 exc = false := by simpa using hg
          have hg1 : egCheck w1 exc = false := by rw [hgrp]; exact hg'
          simp [hg1] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          subst h1 h2 h3
          refine ⟨hext, ?_, ?_⟩
          · simp [specSplit, hp', hg', RO]
          · have hsp : specSplit w0 p (f + 1) exc = (none, some (.leaf exc)) := by
              simp [specSplit, hp', hg']
            rw [hsp]
            cases cr with
            | false => simp [RO]
            | true =>
              refine ⟨hv1, ?_⟩
              simp [shapeW, hg1]

/-! ## The instance-ids matcher -/

/-- `exceptiongroup_split_check_match` with `EXCEPTION_GROUP_MATCH_INSTANCE_IDS`
(`:1299-1311`) runs no code and does not fail. -/
theorem ids_check_eval (rt : Rt) (ids : List Val) (mv exc : Val) (w : World) :
    splitCheckMatch rt exc (.instanceIds ids) mv w =
      .ok (!egCheck w exc && ids.any (Val.is · exc)) w := by
  simp only [splitCheckMatch, M.bind_app, getW_app]
  cases egCheck w exc <;> rfl

theorem ids_check (rt : Rt) (ids : List Val) (mv : Val) (w0 : World) :
    ∀ exc w b w', Ext w0 w → NodeOK w0 exc →
      splitCheckMatch rt exc (.instanceIds ids) mv w = .ok b w' → b = idsP w0 ids exc ∧ Ext w w' := by
  intro exc w b w' h0 hn h
  rw [ids_check_eval] at h
  cases h
  exact ⟨by simp [idsP, egCheck_stable h0 hn], Ext.refl _⟩

theorem kids_outcome_from {I : World → Prop} (w0 : World) (f : Nat)
    (rec : Val → M (Option Val × Option Val)) (Fails : PyErr → Prop)
    (IH : ∀ exc w, I w → Ext w0 w → Valid w0 f exc →
      (∃ m r w', rec exc w = .ok (m, r) w' ∧ I w' ∧ Ext w w') ∨
      (∃ e w', rec exc w = .err e w' ∧ Fails e)) :
    ∀ (es ml rl : List Val) (w : World), I w → Ext w0 w → (∀ e ∈ es, Valid w0 f e) →
      (∃ ml' rl' w', splitKids rec es ml rl w = .ok (ml', rl') w' ∧ I w') ∨
      (∃ e w', splitKids rec es ml rl w = .err e w' ∧ Fails e) := by
  intro es
  induction es with
  | nil => exact fun ml rl w hI _ _ => .inl ⟨ml, rl, w, by simp [splitKids], hI⟩
  | cons e es ih =>
    intro ml rl w hI h0 he
    rcases IH e w hI h0 (he e List.mem_cons_self) with ⟨m, r, w1, hrec, hI1, hx⟩ | ⟨er, w1, hrec, hf⟩
    · rcases ih (ml ++ m.toList) (rl ++ r.toList) w1 hI1 (h0.trans hx)
        (fun y hy => he y (List.mem_cons_of_mem _ hy)) with
        ⟨ml', rl', w', h, hI'⟩ | ⟨er, w', h, hf⟩
      · refine .inl ⟨ml', rl', w', ?_, hI'⟩
        simp only [splitKids, M.bind_app, hrec]
        exact h
      · refine .inr ⟨er, w', ?_, hf⟩
        simp only [splitKids, M.bind_app, hrec]
        exact h
    · refine .inr ⟨er, w1, ?_, hf⟩
      simp [splitKids, M.bind_app, hrec]

/-- The instance-ids recursion returns when `derive` and `__notes__` do (`SubsetTotalHyp`), or
raises the stack test's `RecursionError` at a depth its tree reaches; nothing else. -/
theorem split_outcome_ids {rt : Rt} {I : World → Prop} (H : SubsetHyp rt) (T : SubsetTotalHyp rt I)
    (ids : List Val) (mv : Val) (cr : Bool) (sc : StackCheck) (w0 : World) :
    ∀ (f d : Nat) (exc : Val) (w : World), I w → Ext w0 w → Valid w0 f exc →
      (∃ m r w', splitRecursive rt (.instanceIds ids) mv cr sc f d exc w = .ok (m, r) w' ∧ I w') ∨
      (∃ e w', splitRecursive rt (.instanceIds ids) mv cr sc f d exc w = .err e w' ∧
        StackFails sc splitWhere d f e) := by
  intro f
  induction f with
  | zero => exact fun _ _ _ _ _ hv => hv.elim
  | succ f ih =>
    intro d exc w hI h0 hv
    have hgrp := egCheck_stable h0 hv.1
    by_cases hg : egCheck w exc = true
    · have hg0 : egCheck w0 exc = true := by rw [← hgrp]; exact hg
      have hc : splitCheckMatch rt exc (.instanceIds ids) mv w = .ok false w := by
        rw [ids_check_eval]; simp [hg]
      have hkw : (excDataOf w exc).egExceptions = egKids w0 exc := egKids_stable h0 hv.1
      have IH' : ∀ exc w, I w → Ext w0 w → Valid w0 f exc →
          (∃ m r w', splitChild rt (.instanceIds ids) mv cr sc f d exc w = .ok (m, r) w' ∧
            I w' ∧ Ext w w') ∨
          (∃ e w', splitChild rt (.instanceIds ids) mv cr sc f d exc w = .err e w' ∧
            StackFails sc splitWhere d (f + 1) e) := by
        intro e u hu hu0 hve
        cases hs : sc splitWhere (d + 1) with
        | some kb => exact .inr ⟨_, u, splitChild_some e u hs, StackFails.here hs hve.pos⟩
        | none =>
          rw [splitChild_none e u hs]
          rcases ih (d + 1) e u hu hu0 hve with ⟨m, r, u', hr, hu'⟩ | ⟨er, u', hr, hf⟩
          · exact .inl ⟨m, r, u', hr, hu', (split_spec_from H w0 (ids_check rt ids mv w0) cr sc f
              (d + 1) e u m r u' hu0 hve hr).1⟩
          · exact .inr ⟨er, u', hr, hf.up⟩
      rcases kids_outcome_from w0 f _ _ IH' (egKids w0 exc) [] [] w hI h0 (hv.2 hg0) with
        ⟨ml, rl, w2, hk, hI2⟩ | ⟨er, w2, hk, hf⟩
      · obtain ⟨mres, w3, hs, hI3⟩ := subset_total H T exc ml w2 hI2
        cases cr with
        | false =>
          refine .inl ⟨mres, none, w3, ?_, hI3⟩
          rw [splitRecursive_succ]
          simp [hc, hg, hkw, hk, hs]
        | true =>
          obtain ⟨rres, w4, hr, hI4⟩ := subset_total H T exc rl w3 hI3
          refine .inl ⟨mres, rres, w4, ?_, hI4⟩
          rw [splitRecursive_succ]
          simp [hc, hg, hkw, hk, hs, hr]
      · refine .inr ⟨er, w2, ?_, hf⟩
        rw [splitRecursive_succ]
        simp [hc, hg, hkw, hk]
    · have hg' : egCheck w exc = false := by simpa using hg
      cases ha : ids.any (Val.is · exc) with
      | true =>
        exact .inl ⟨some exc, none, w, by rw [splitRecursive_succ]; simp [ids_check_eval, hg', ha], hI⟩
      | false =>
        exact .inl ⟨none, if cr then some exc else none, w,
          by rw [splitRecursive_succ]; simp [ids_check_eval, hg', ha], hI⟩

/-! ## Collecting the leaf ids -/

/-- One iteration of the loop of `collect_exception_group_leaf_ids`, `:1522-1532`: the stack test
at depth `d + 1`, then the recursive call at that depth. -/
def collectChild (w : World) (sc : StackCheck) (f d : Nat) (e : Val) : M (List Val) := do
  enterRecursiveCall sc (d + 1) collectWhere
  collectLeafIds w sc f (d + 1) e

theorem collectLeafIds_group (w : World) (sc : StackCheck) (f d : Nat) (v : Val)
    (hn : v.is .none = false) (hg : egCheck w v = true) :
    collectLeafIds w sc (f + 1) d v = collectLeafIdsList (collectChild w sc f d) (egKids w v) := by
  simp [collectLeafIds, hn, hg] <;> rfl

theorem collectList_outcome (rec : Val → M (List Val)) (g : Val → List Val) (Fails : PyErr → Prop)
    (w0 : World) :
    ∀ ks : List Val, (∀ k ∈ ks, rec k w0 = .ok (g k) w0 ∨ ∃ e, rec k w0 = .err e w0 ∧ Fails e) →
      collectLeafIdsList rec ks w0 = .ok (ks.flatMap g) w0 ∨
      ∃ e, collectLeafIdsList rec ks w0 = .err e w0 ∧ Fails e
  | [], _ => .inl rfl
  | k :: ks, h => by
    rcases h k List.mem_cons_self with h1 | ⟨e, h1, hf⟩
    · rcases collectList_outcome rec g Fails w0 ks (fun x hx => h x (List.mem_cons_of_mem _ hx)) with
        h2 | ⟨e, h2, hf⟩
      · left
        simp only [collectLeafIdsList, M.bind_app, h1, h2]
        simp
      · right
        refine ⟨e, ?_, hf⟩
        simp only [collectLeafIdsList, M.bind_app, h1, h2]
    · right
      refine ⟨e, ?_, hf⟩
      simp only [collectLeafIdsList, M.bind_app, h1]

theorem collectList_eval (rec : Val → M (List Val)) (g : Val → List Val) (w0 : World) :
    ∀ ks : List Val, (∀ k ∈ ks, rec k w0 = .ok (g k) w0) →
      collectLeafIdsList rec ks w0 = .ok (ks.flatMap g) w0
  | [], _ => rfl
  | k :: ks, h => by
    simp only [collectLeafIdsList, M.bind_app, h k List.mem_cons_self,
      collectList_eval rec g w0 ks (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem leavesL_map (s : Val → Shape) :
    ∀ ks : List Val, Shape.leavesL (ks.map s) = ks.flatMap (fun k => (s k).leaves)
  | [] => by simp [Shape.leavesL]
  | k :: ks => by simp [Shape.leavesL, leavesL_map s ks]

theorem Valid.not_none {w : World} {f : Nat} {v : Val} (hv : Valid w f v) : v.is .none = false := by
  have hn := hv.nodeOK
  cases v with
  | obj a => rfl
  | _ => exact hn.elim

/-- `collect_exception_group_leaf_ids` on a tree within the fuel runs no code: it adds the tree's
leaves in order, or raises the stack test's `RecursionError` at a depth the tree reaches, and
leaves the world as it was. -/
theorem collect_outcome (w : World) (sc : StackCheck) :
    ∀ (f d : Nat) (v : Val) (w0 : World), Valid w f v →
      collectLeafIds w sc f d v w0 = .ok (shapeW w f v).leaves w0 ∨
      ∃ e, collectLeafIds w sc f d v w0 = .err e w0 ∧ StackFails sc collectWhere d f e := by
  intro f
  induction f with
  | zero => intro d v _ hv; exact hv.elim
  | succ f ih =>
    intro d v w0 hv
    have hnone := hv.not_none
    cases hg : egCheck w v with
    | false => left; simp [collectLeafIds, hnone, hg, shapeW, Shape.leaves]
    | true =>
      rw [collectLeafIds_group w sc f d v hnone hg]
      have hsh : (shapeW w (f + 1) v).leaves = (egKids w v).flatMap (fun k => (shapeW w f k).leaves) := by
        simp only [shapeW, hg, if_true, Shape.leaves]
        rw [leavesL_map]
      rw [hsh]
      refine collectList_outcome _ _ _ w0 _ (fun k hk => ?_)
      have hvk := hv.2 hg k hk
      cases hs : sc collectWhere (d + 1) with
      | some kb =>
        right
        refine ⟨_, ?_, StackFails.here hs hvk.pos⟩
        simp only [collectChild, M.bind_app, enter_some w0 hs]
      | none =>
        have he : collectChild w sc f d k w0 = collectLeafIds w sc f (d + 1) k w0 := by
          simp only [collectChild, M.bind_app, enter_none w0 hs]
        rw [he]
        rcases ih (d + 1) k w0 hvk with h | ⟨e, h, hf⟩
        · exact .inl h
        · exact .inr ⟨e, h, hf.up⟩

theorem collect_eval (w : World) (sc : StackCheck) (f d : Nat) (v : Val) (w0 : World)
    (hv : Valid w f v) (hs : StackHolds sc collectWhere d f) :
    collectLeafIds w sc f d v w0 = .ok (shapeW w f v).leaves w0 := by
  rcases collect_outcome w sc f d v w0 hv with h | ⟨_, _, hf⟩
  · exact h
  · exact (hs.not_fails hf).elim

/-- **`collect_exception_group_leaf_ids` adds the leaves, or raises the stack's
`RecursionError`.** For every stack `sc`, fuel `f` and depth `d`, on a tree less than `f` levels
deep (`Valid`; the tree of an exception is finite, so some `f` covers it), with the world `w` read
before the loop (no user code runs, `:1501-1533`):

1. when the stack test passes at the depths the tree reaches (`StackHolds`), the result is the
   tree's leaves, left to right, and the world is unchanged;
2. any result is those leaves, with the world unchanged;
3. any failure is the stack test's `RecursionError("Stack overflow (used kb kB) in
   collect_exception_group_leaf_ids")` at a depth the tree reaches (`StackFails`), with the world
   unchanged: never a model fuel error, never an empty result;
4. on a group with items, when the test at depth `d + 1` fails, the result is that error.

A collector that stops at the top level fails 1; one that returns `[]` on a deep tree, or any
other error, fails 2 or 3; one that ignores the stack, tests depth `d`, or words the error
otherwise fails 1 or 4. -/
def CollectLeafIdsOutcome : Prop :=
  ∀ (w : World) (sc : StackCheck) (f d : Nat) (v : Val) (w0 : World), Valid w f v →
    (StackHolds sc collectWhere d f → collectLeafIds w sc f d v w0 = .ok (shapeW w f v).leaves w0) ∧
    (∀ r w1, collectLeafIds w sc f d v w0 = .ok r w1 → r = (shapeW w f v).leaves ∧ w1 = w0) ∧
    (∀ e w1, collectLeafIds w sc f d v w0 = .err e w1 → w1 = w0 ∧ StackFails sc collectWhere d f e) ∧
    (∀ kb : Int, egCheck w v = true → egKids w v ≠ [] → sc collectWhere (d + 1) = some kb →
      collectLeafIds w sc f d v w0 =
        .err (.exc B.RecursionError s!"Stack overflow (used {kb} kB) in collect_exception_group_leaf_ids" none) w0)

theorem collect_fires (w : World) (sc : StackCheck) (f d : Nat) (v : Val) (w0 : World)
    (hv : Valid w f v) (kb : Int) (hg : egCheck w v = true) (hk : egKids w v ≠ [])
    (hs : sc collectWhere (d + 1) = some kb) :
    collectLeafIds w sc f d v w0 = .err (stackOverflowErr kb collectWhere) w0 := by
  cases f with
  | zero => exact hv.elim
  | succ f =>
    rw [collectLeafIds_group w sc f d v hv.not_none hg]
    cases hks : egKids w v with
    | nil => exact absurd hks hk
    | cons k ks =>
      simp only [collectLeafIdsList, M.bind_app, collectChild, enter_some w0 hs]

theorem collectLeafIdsOutcome_proven : CollectLeafIdsOutcome := by
  intro w sc f d v w0 hv
  refine ⟨collect_eval w sc f d v w0 hv, ?_, ?_, ?_⟩
  · intro r w1 h
    rcases collect_outcome w sc f d v w0 hv with h2 | ⟨e, h2, _⟩
    · rw [h] at h2; cases h2; exact ⟨rfl, rfl⟩
    · rw [h] at h2; cases h2
  · intro e w1 h
    rcases collect_outcome w sc f d v w0 hv with h2 | ⟨e2, h2, hf⟩
    · rw [h] at h2; cases h2
    · rw [h] at h2; cases h2; exact ⟨rfl, hf⟩
  · intro kb hg hk hs
    rw [collect_fires w sc f d v w0 hv kb hg hk hs, stackOverflowErr_collect]

/-- Collecting over `keep` (`:1553-1562`): the leaves of `keep` in order, or the stack's error. -/
theorem keep_outcome (w : World) (sc : StackCheck) (f : Nat) (keep : List Val)
    (hk : ∀ k ∈ keep, Valid w f k) :
    collectLeafIdsList (collectLeafIds w sc f 0) keep w = .ok (keepLeaves w f keep) w ∨
    ∃ e, collectLeafIdsList (collectLeafIds w sc f 0) keep w = .err e w ∧
      StackFails sc collectWhere 0 f e :=
  collectList_outcome _ _ _ w keep (fun k h => collect_outcome w sc f 0 k w (hk k h))

/-! ## The projection -/

/-- **`exception_group_projection` computes the projection, over nested groups of any depth.**
For every stack `sc` and every fuel `f` above the depth of the trees (`Valid`: some `f` covers
every tree), a group `eg` and a list `keep` (`eg` and the items of `keep` are exceptions by the
`assert`s at `:1545, :1557`):

1. the body: when collecting the ids of `keep` gives its leaves in order (`:1553-1562`), the
   result is `exceptiongroup_split_recursive(eg, INSTANCE_IDS, leaf_ids, construct_rest=false)`'s
   match, `None` for NULL (`:1564-1575`), its failure (a `derive` that raises or returns a
   non-group, a failing `__notes__` copy, the stack test) being the result; when collecting fails,
   that failure is the result and nothing else runs (`:1558-1561`);
2. under `SubsetHyp` (`derive`'s contract, `.exceptions` read-only), a result has the shape of
   `specSplit` with the matcher `idsP`: a kept leaf stays, a group is rebuilt by `derive` around
   the projections of its items at every depth, and a group with nothing kept is dropped, so
   nothing kept at all gives `None`;
3. when also `derive` and `__notes__` do not raise (`SubsetTotalHyp`) and the stack test passes at
   the depths both recursions reach (`StackHolds`), the projection returns, and returns that shape;
4. under the same contracts and whatever the stack, a failure is the stack test's
   `RecursionError`, in `collect_exception_group_leaf_ids` or in `exceptiongroup_split_recursive`,
   at a depth the trees reach (`StackFails`): never a model fuel error.

A projection that filters only the top level, that returns `eg`, that returns `None`, or that
fails, contradicts 2 or 3 on a nested group with a kept leaf below the top; one that gives up at a
fixed depth contradicts 3 on a deeper tree; one that raises anything but the stack's error
contradicts 4. -/
def ProjectionComputesSpec : Prop :=
  ∀ (rt : Rt), SubsetHyp rt → ∀ (sc : StackCheck) (f : Nat) (eg : Val) (keep : List Val) (w : World),
    Valid w f eg → (∀ k ∈ keep, Valid w f k) →
    ((collectLeafIdsList (collectLeafIds w sc f 0) keep w = .ok (keepLeaves w f keep) w →
      exceptionGroupProjection rt sc f eg keep w =
        (do
          let (m, _) ← splitRecursive rt (.instanceIds (keepLeaves w f keep)) .none false sc f 0 eg
          pure (m.getD .none)) w) ∧
     (∀ (e : PyErr) (w1 : World), collectLeafIdsList (collectLeafIds w sc f 0) keep w = .err e w1 →
      exceptionGroupProjection rt sc f eg keep w = .err e w1)) ∧
    (∀ (r : Val) (w' : World), exceptionGroupProjection rt sc f eg keep w = .ok r w' →
      ∃ m : Option Val, r = m.getD .none ∧ (∀ x ∈ m.toList, Valid w' f x) ∧
        m.map (shapeW w' f) = (specSplit w (idsP w (keepLeaves w f keep)) f eg).1) ∧
    (∀ I : World → Prop, SubsetTotalHyp rt I → I w →
      StackHolds sc collectWhere 0 f → StackHolds sc splitWhere 0 f →
      ∃ (m : Option Val) (w' : World), exceptionGroupProjection rt sc f eg keep w = .ok (m.getD .none) w' ∧
        m.map (shapeW w' f) = (specSplit w (idsP w (keepLeaves w f keep)) f eg).1) ∧
    (∀ I : World → Prop, SubsetTotalHyp rt I → I w →
      ∀ (e : PyErr) (w' : World), exceptionGroupProjection rt sc f eg keep w = .err e w' →
        StackFails sc collectWhere 0 f e ∨ StackFails sc splitWhere 0 f e)

theorem projection_eval (rt : Rt) (sc : StackCheck) (f : Nat) (eg : Val) (keep : List Val)
    (w : World) (hc : collectLeafIdsList (collectLeafIds w sc f 0) keep w = .ok (keepLeaves w f keep) w) :
    exceptionGroupProjection rt sc f eg keep w =
      (do
        let (m, _) ← splitRecursive rt (.instanceIds (keepLeaves w f keep)) .none false sc f 0 eg
        pure (m.getD .none)) w := by
  simp only [exceptionGroupProjection, M.bind_app, getW_app, hc]

theorem projection_collect_err (rt : Rt) (sc : StackCheck) (f : Nat) (eg : Val) (keep : List Val)
    (w : World) (e : PyErr) (w1 : World)
    (hc : collectLeafIdsList (collectLeafIds w sc f 0) keep w = .err e w1) :
    exceptionGroupProjection rt sc f eg keep w = .err e w1 := by
  simp only [exceptionGroupProjection, M.bind_app, getW_app, hc]

theorem projectionComputesSpec_proven : ProjectionComputesSpec := by
  intro rt H sc f eg keep w hv hk
  refine ⟨⟨projection_eval rt sc f eg keep w, projection_collect_err rt sc f eg keep w⟩, ?_, ?_, ?_⟩
  · intro r w' h
    rcases keep_outcome w sc f keep hk with hc | ⟨e, hc, _⟩
    · rw [projection_eval rt sc f eg keep w hc] at h
      simp only [M.bind_app] at h
      cases hs : splitRecursive rt (.instanceIds (keepLeaves w f keep)) .none false sc f 0 eg w with
      | err e w1 => simp [hs] at h
      | ok res w1 =>
        obtain ⟨m, r0⟩ := res
        simp [hs] at h
        obtain ⟨h1, h2⟩ := h
        subst h1 h2
        obtain ⟨_, hro, _⟩ := split_spec_from H w (ids_check rt _ .none w) false sc f 0 eg w m r0
          w1 (Ext.refl w) hv hs
        exact ⟨m, rfl, (RO.toList hro).1, hro.shape⟩
    · rw [projection_collect_err rt sc f eg keep w e w hc] at h
      cases h
  · intro I T hI hsc hss
    rcases keep_outcome w sc f keep hk with hc | ⟨e, _, hf⟩
    · rcases split_outcome_ids H T (keepLeaves w f keep) .none false sc w f 0 eg w hI (Ext.refl w) hv with
        ⟨m, r0, w1, hs, _⟩ | ⟨e, _, _, hf⟩
      · obtain ⟨_, hro, _⟩ := split_spec_from H w (ids_check rt _ .none w) false sc f 0 eg w m r0
          w1 (Ext.refl w) hv hs
        refine ⟨m, w1, ?_, hro.shape⟩
        rw [projection_eval rt sc f eg keep w hc]
        simp [hs]
      · exact (hss.not_fails hf).elim
    · exact (hsc.not_fails hf).elim
  · intro I T hI e w' h
    rcases keep_outcome w sc f keep hk with hc | ⟨e2, hc, hf⟩
    · rw [projection_eval rt sc f eg keep w hc] at h
      rcases split_outcome_ids H T (keepLeaves w f keep) .none false sc w f 0 eg w hI (Ext.refl w) hv with
        ⟨m, r0, w1, hs, _⟩ | ⟨e2, w1, hs, hf⟩
      · simp [M.bind_app, hs] at h
      · simp [M.bind_app, hs] at h
        obtain ⟨h1, _⟩ := h
        subst h1
        exact .inr hf
    · rw [projection_collect_err rt sc f eg keep w e2 w hc] at h
      cases h
      exact .inl hf

/-- **Where the projection's stack tests are made, and their message.** For every `rt`, stack and
fuel: when the first group of `keep` has items and the stack test at depth 1 of
`collect_exception_group_leaf_ids` fails (`:1524-1526`), the projection raises
`RecursionError("Stack overflow (used kb kB) in collect_exception_group_leaf_ids")` before the
split runs and with the world unchanged; with nothing to collect, when `eg` has items and the test
at depth 1 of `exceptiongroup_split_recursive` fails (`:1377-1379`), it raises the same error
`in exceptiongroup_split_recursive`, before any `derive`. With `ProjectionComputesSpec` (3), where
the tests pass at every depth and the projection succeeds, this rules out a projection that
ignores the stack, tests another depth, or words the error otherwise. -/
def ProjectionStackOverflow : Prop :=
  (∀ (rt : Rt) (sc : StackCheck) (f : Nat) (eg k : Val) (keep : List Val) (w : World) (kb : Int),
    Valid w f k → egCheck w k = true → egKids w k ≠ [] → sc collectWhere 1 = some kb →
    exceptionGroupProjection rt sc f eg (k :: keep) w =
      .err (.exc B.RecursionError s!"Stack overflow (used {kb} kB) in collect_exception_group_leaf_ids" none) w) ∧
  (∀ (rt : Rt) (sc : StackCheck) (f : Nat) (eg : Val) (w : World) (kb : Int),
    egCheck w eg = true → egKids w eg ≠ [] → sc splitWhere 1 = some kb →
    exceptionGroupProjection rt sc (f + 1) eg [] w =
      .err (.exc B.RecursionError s!"Stack overflow (used {kb} kB) in exceptiongroup_split_recursive" none) w)

theorem projectionStackOverflow_proven : ProjectionStackOverflow := by
  refine ⟨?_, ?_⟩
  · intro rt sc f eg k keep w kb hv hg hk hs
    have hc := collect_fires w sc f 0 k w hv kb hg hk hs
    apply projection_collect_err rt sc f eg (k :: keep) w
    simp only [collectLeafIdsList, M.bind_app, hc, stackOverflowErr_collect]
  · intro rt sc f eg w kb hg hk hs
    have hc : collectLeafIdsList (collectLeafIds w sc (f + 1) 0) [] w = .ok [] w := rfl
    simp only [exceptionGroupProjection, M.bind_app, getW_app, hc]
    rw [splitRecursive_succ]
    have hm : splitCheckMatch rt eg (.instanceIds []) .none w = .ok false w := by
      rw [ids_check_eval]; simp [hg]
    cases hks : (excDataOf w eg).egExceptions with
    | nil => exact absurd hks hk
    | cons e es =>
      simp only [M.bind_app, hm, getW_app, hg, Bool.false_eq_true, if_false, Bool.not_true, hks,
        splitKids, splitChild_some e w hs, stackOverflowErr_split]

/-! ## The leaves of the projection -/

theorem leavesL_flatMap_toList (F : Val → Option Shape) :
    ∀ xs : List Val, Shape.leavesL (xs.flatMap (fun e => (F e).toList)) =
      xs.flatMap (fun e => sLeaves (F e))
  | [] => by simp [Shape.leavesL]
  | x :: xs => by
    simp only [List.flatMap_cons, leavesL_append, leavesL_toList, leavesL_flatMap_toList F xs]

theorem filter_flatMap' {α β : Type} (q : β → Bool) (g : α → List β) :
    ∀ xs : List α, (xs.flatMap g).filter q = xs.flatMap (fun x => (g x).filter q)
  | [] => rfl
  | x :: xs => by simp [List.filter_append, filter_flatMap' q g xs]

theorem spec_ids_leaves (w : World) (ids : List Val) :
    ∀ (f : Nat) (v : Val), Valid w f v →
      sLeaves (specSplit w (idsP w ids) f v).1 =
        (shapeW w f v).leaves.filter (fun x => ids.any (Val.is · x)) := by
  intro f
  induction f with
  | zero => intro v hv; exact hv.elim
  | succ f ih =>
    intro v hv
    cases hg : egCheck w v with
    | false =>
      cases ha : ids.any (Val.is · v) with
      | true => simp [specSplit, idsP, hg, ha, shapeW, sLeaves, Shape.leaves]
      | false => simp [specSplit, idsP, hg, ha, shapeW, sLeaves, Shape.leaves]
    | true =>
      have hp : idsP w ids v = false := by simp [idsP, hg]
      simp only [specSplit, hp, hg, Bool.false_eq_true, if_false, Bool.not_true, sLeaves_mkNode,
        shapeW, if_true, Shape.leaves, List.flatMap_map]
      rw [leavesL_flatMap_toList (fun e => (specSplit w (idsP w ids) f e).1), leavesL_map,
        filter_flatMap']
      exact flatMap_congr' _ (fun k hk => ih k (hv.2 hg k hk))

theorem spec_ids_nonempty (w : World) (ids : List Val) :
    ∀ (f : Nat) (v : Val) (s : Shape), (specSplit w (idsP w ids) f v).1 = some s → s.leaves ≠ [] := by
  intro f
  induction f with
  | zero => intro v s h; simp [specSplit] at h
  | succ f ih =>
    intro v s h
    cases hp : idsP w ids v with
    | true =>
      have hg : egCheck w v = false := by
        simp only [idsP, Bool.and_eq_true, Bool.not_eq_true'] at hp; exact hp.1
      simp [specSplit, hp, shapeW, hg] at h
      subst h
      simp [Shape.leaves]
    | false =>
      cases hg : egCheck w v with
      | false => simp [specSplit, hp, hg] at h
      | true =>
        simp only [specSplit, hp, hg, Bool.false_eq_true, if_false, Bool.not_true] at h
        generalize hL : ((egKids w v).map (specSplit w (idsP w ids) f)).flatMap (·.1.toList) = L at h
        cases L with
        | nil => simp [mkNode] at h
        | cons s0 L' =>
          simp only [mkNode, Option.some.injEq] at h
          subst h
          have hmem : s0 ∈ ((egKids w v).map (specSplit w (idsP w ids) f)).flatMap (·.1.toList) := by
            rw [hL]; exact List.mem_cons_self
          obtain ⟨x, hx, hs0⟩ := List.mem_flatMap.1 hmem
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
          have hne := ih k s0 (by simpa using hs0)
          simp only [Shape.leaves, Shape.leavesL]
          intro hc
          exact hne (List.append_eq_nil_iff.1 hc).1

/-- **The projection keeps exactly the re-raised leaves** (`:1536-1541`: "the sub-exception group
of eg which contains all leaf exceptions that are contained in any exception group in keep").
For every stack and fuel, under the hypotheses of `ProjectionComputesSpec` (2), the leaves of the result are the leaves of
`eg`, in their order and at every depth, that are by identity among the leaves of `keep`, and the
result is `None` exactly when there are none. -/
def ProjectionKeepsRaisedLeaves : Prop :=
  ∀ (rt : Rt), SubsetHyp rt → ∀ (sc : StackCheck) (f : Nat) (eg : Val) (keep : List Val) (w : World)
    (r : Val) (w' : World),
    Valid w f eg → (∀ k ∈ keep, Valid w f k) →
    exceptionGroupProjection rt sc f eg keep w = .ok r w' →
    ∃ m : Option Val, r = m.getD .none ∧
      optLeaves w' f m =
        (shapeW w f eg).leaves.filter (fun x => (keepLeaves w f keep).any (Val.is · x)) ∧
      (m = none ↔
        (shapeW w f eg).leaves.filter (fun x => (keepLeaves w f keep).any (Val.is · x)) = [])

theorem projectionKeepsRaisedLeaves_proven : ProjectionKeepsRaisedLeaves := by
  intro rt H sc f eg keep w r w' hv hk h
  obtain ⟨_, h2, _⟩ := projectionComputesSpec_proven rt H sc f eg keep w hv hk
  obtain ⟨m, hr, _, hsh⟩ := h2 r w' h
  have hl := spec_ids_leaves w (keepLeaves w f keep) f eg hv
  refine ⟨m, hr, ?_, ?_⟩
  · simp only [optLeaves, hsh]; exact hl
  · rw [← hl]
    constructor
    · intro hm
      subst hm
      simp only [Option.map_none] at hsh
      rw [← hsh]; rfl
    · intro he
      cases hs : (specSplit w (idsP w (keepLeaves w f keep)) f eg).1 with
      | none =>
        rw [hs] at hsh
        cases m with
        | none => rfl
        | some x => simp at hsh
      | some s =>
        rw [hs] at he
        exact absurd he (spec_ids_nonempty w _ f eg s hs)

/-- The contracts of `ProjectionComputesSpec` can be met together: `witnessRt` of
`ExcPropsSplitTotal` meets them with its world invariant. -/
def ProjectionHypsInhabited : Prop :=
  ∃ (rt : Rt) (I : World → Prop) (w : World), SubsetHyp rt ∧ SubsetTotalHyp rt I ∧ I w

theorem projectionHypsInhabited_proven : ProjectionHypsInhabited := by
  obtain ⟨rt, _, _, I, w, _, H, T, hI, _⟩ := splitHypsInhabited_proven
  exact ⟨rt, I, w, H.toSubset, T.toSubset, hI⟩

end PyLean.TypeObj
