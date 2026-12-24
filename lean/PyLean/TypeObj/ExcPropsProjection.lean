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
`SplitHyp` and `SplitTotalHyp` about `exceptiongroup_subset`: `derive` returns a group of the
exceptions it is given (its documented contract), and `.exceptions` is read-only. A `derive` that
raises, or returns a non-group (the `TypeError` of `:1179-1183`), is allowed by `SubsetHyp`, and
the first conjunct of `ProjectionComputesSpec` says that its error is the projection's result.
-/

namespace PyLean.TypeObj

/-- The instance-ids matcher seen from world `w0` (`:1299-1311`): a leaf whose identity is in
`ids`. -/
def idsP (w0 : World) (ids : List Val) (v : Val) : Bool :=
  !egCheck w0 v && ids.any (Val.is · v)

/-- The leaves of the groups in `keep`, in order, as `collect_exception_group_leaf_ids` adds them
(`:1553-1562`). -/
def keepLeaves (w : World) (keep : List Val) : List Val :=
  keep.flatMap (fun k => (shapeW w excRecFuel k).leaves)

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
    (cr : Bool) :
    ∀ (f : Nat) (exc : Val) (w : World) (m r : Option Val) (w' : World),
      Ext w0 w → Valid w0 f exc → splitRecursive rt mt mv cr f exc w = .ok (m, r) w' →
      Ext w w' ∧ RO w' f m (specSplit w0 p f exc).1 ∧
        RO w' f r (if cr then (specSplit w0 p f exc).2 else none) := by
  intro f
  induction f with
  | zero =>
    intro exc w m r w' _ hv _
    exact hv.elim
  | succ f ih =>
    intro exc w m r w' h0 hv h
    simp only [splitRecursive, M.bind_app] at h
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
          cases hk : splitKids (splitRecursive rt mt mv cr f) (egKids w0 exc) [] [] w1 with
          | err e w2 => simp [hk] at h
          | ok res w2 =>
            obtain ⟨ml, rl⟩ := res
            simp only [hk] at h
            obtain ⟨hext2, hvm, hvr, hs1, hs2⟩ :=
              kids_spec_from w0 cr f _ ih (egKids w0 exc) [] [] w1 ml rl w2 h01 (hv.2 hg)
                (by simp) (by simp) hk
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

theorem kids_total_from {I : World → Prop} (w0 : World) (f : Nat)
    (rec : Val → M (Option Val × Option Val))
    (IH : ∀ exc w, I w → Ext w0 w → Valid w0 f exc →
      ∃ m r w', rec exc w = .ok (m, r) w' ∧ I w' ∧ Ext w w') :
    ∀ (es ml rl : List Val) (w : World), I w → Ext w0 w → (∀ e ∈ es, Valid w0 f e) →
      ∃ ml' rl' w', splitKids rec es ml rl w = .ok (ml', rl') w' ∧ I w' := by
  intro es
  induction es with
  | nil => exact fun ml rl w hI _ _ => ⟨ml, rl, w, by simp [splitKids], hI⟩
  | cons e es ih =>
    intro ml rl w hI h0 he
    obtain ⟨m, r, w1, hrec, hI1, hx⟩ := IH e w hI h0 (he e List.mem_cons_self)
    obtain ⟨ml', rl', w', h, hI'⟩ := ih (ml ++ m.toList) (rl ++ r.toList) w1 hI1 (h0.trans hx)
      (fun y hy => he y (List.mem_cons_of_mem _ hy))
    refine ⟨ml', rl', w', ?_, hI'⟩
    simp only [splitKids, M.bind_app, hrec]
    exact h

/-- The instance-ids recursion returns when `derive` and `__notes__` do (`SubsetTotalHyp`). -/
theorem split_total_ids {rt : Rt} {I : World → Prop} (H : SubsetHyp rt) (T : SubsetTotalHyp rt I)
    (ids : List Val) (mv : Val) (cr : Bool) (w0 : World) :
    ∀ (f : Nat) (exc : Val) (w : World), I w → Ext w0 w → Valid w0 f exc →
      ∃ m r w', splitRecursive rt (.instanceIds ids) mv cr f exc w = .ok (m, r) w' ∧ I w' := by
  intro f
  induction f with
  | zero => exact fun _ _ _ _ hv => hv.elim
  | succ f ih =>
    intro exc w hI h0 hv
    have hgrp := egCheck_stable h0 hv.1
    by_cases hg : egCheck w exc = true
    · have hg0 : egCheck w0 exc = true := by rw [← hgrp]; exact hg
      have hc : splitCheckMatch rt exc (.instanceIds ids) mv w = .ok false w := by
        rw [ids_check_eval]; simp [hg]
      have hkw : (excDataOf w exc).egExceptions = egKids w0 exc := egKids_stable h0 hv.1
      have IH' : ∀ exc w, I w → Ext w0 w → Valid w0 f exc →
          ∃ m r w', splitRecursive rt (.instanceIds ids) mv cr f exc w = .ok (m, r) w' ∧
            I w' ∧ Ext w w' := by
        intro e u hu hu0 hve
        obtain ⟨m, r, u', hr, hu'⟩ := ih e u hu hu0 hve
        exact ⟨m, r, u', hr, hu', (split_spec_from H w0 (ids_check rt ids mv w0) cr f e u m r u'
          hu0 hve hr).1⟩
      obtain ⟨ml, rl, w2, hk, hI2⟩ :=
        kids_total_from w0 f _ IH' (egKids w0 exc) [] [] w hI h0 (hv.2 hg0)
      obtain ⟨mres, w3, hs, hI3⟩ := subset_total H T exc ml w2 hI2
      cases cr with
      | false =>
        refine ⟨mres, none, w3, ?_, hI3⟩
        simp [splitRecursive, hc, hg, hkw, hk, hs]
      | true =>
        obtain ⟨rres, w4, hr, hI4⟩ := subset_total H T exc rl w3 hI3
        refine ⟨mres, rres, w4, ?_, hI4⟩
        simp [splitRecursive, hc, hg, hkw, hk, hs, hr]
    · have hg' : egCheck w exc = false := by simpa using hg
      cases ha : ids.any (Val.is · exc) with
      | true =>
        exact ⟨some exc, none, w, by simp [splitRecursive, ids_check_eval, hg', ha], hI⟩
      | false =>
        exact ⟨none, if cr then some exc else none, w,
          by simp [splitRecursive, ids_check_eval, hg', ha], hI⟩

/-! ## Collecting the leaf ids -/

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

/-- `collect_exception_group_leaf_ids` on a tree within the fuel runs no code and adds its leaves
in order. -/
theorem collect_eval (w : World) :
    ∀ (f : Nat) (v : Val) (w0 : World), Valid w f v →
      collectLeafIds w f v w0 = .ok (shapeW w f v).leaves w0 := by
  intro f
  induction f with
  | zero => intro v _ hv; exact hv.elim
  | succ f ih =>
    intro v w0 hv
    have hnone : v.is .none = false := by
      cases v with
      | obj a => rfl
      | _ => exact hv.1.elim
    cases hg : egCheck w v with
    | false => simp [collectLeafIds, hnone, hg, shapeW, Shape.leaves]
    | true =>
      simp only [collectLeafIds, hnone, hg, Bool.not_true, Bool.false_eq_true, if_false, shapeW,
        if_true, Shape.leaves]
      rw [leavesL_map]
      exact collectList_eval _ _ w0 _ (fun k hk => ih k w0 (hv.2 hg k hk))

/-- **`exception_group_projection` computes the projection, over nested groups.** For a group
`eg` and a list `keep` whose trees fit in the fuel (`Valid`, the stand-in for the recursion limit;
`eg` and the items of `keep` are exceptions by the `assert`s at `:1545, :1557`):

1. the body: collecting the ids runs no code and gives the leaves of `keep` in order
   (`:1553-1562`), and the result is `exceptiongroup_split_recursive(eg, INSTANCE_IDS, leaf_ids,
   construct_rest=false)`'s match, `None` for NULL (`:1564-1575`), its failure (a `derive` that
   raises or returns a non-group, a failing `__notes__` copy) being the result;
2. under `SubsetHyp` (`derive`'s contract, `.exceptions` read-only), a result has the shape of
   `specSplit` with the matcher `idsP`: a kept leaf stays, a group is rebuilt by `derive` around
   the projections of its items at every depth, and a group with nothing kept is dropped, so
   nothing kept at all gives `None`;
3. when also `derive` and `__notes__` do not raise (`SubsetTotalHyp`), the projection returns,
   and returns that shape.

A projection that filters only the top level, that returns `eg`, that returns `None`, or that
fails, contradicts 2 or 3 on a nested group with a kept leaf below the top. -/
def ProjectionComputesSpec : Prop :=
  ∀ (rt : Rt), SubsetHyp rt → ∀ (eg : Val) (keep : List Val) (w : World),
    Valid w excRecFuel eg → (∀ k ∈ keep, Valid w excRecFuel k) →
    (exceptionGroupProjection rt eg keep w =
      (do
        let (m, _) ← splitRecursive rt (.instanceIds (keepLeaves w keep)) .none false excRecFuel eg
        pure (m.getD .none)) w) ∧
    (∀ (r : Val) (w' : World), exceptionGroupProjection rt eg keep w = .ok r w' →
      ∃ m : Option Val, r = m.getD .none ∧ (∀ x ∈ m.toList, Valid w' excRecFuel x) ∧
        m.map (shapeW w' excRecFuel) = (specSplit w (idsP w (keepLeaves w keep)) excRecFuel eg).1) ∧
    (∀ I : World → Prop, SubsetTotalHyp rt I → I w →
      ∃ (m : Option Val) (w' : World), exceptionGroupProjection rt eg keep w = .ok (m.getD .none) w' ∧
        m.map (shapeW w' excRecFuel) = (specSplit w (idsP w (keepLeaves w keep)) excRecFuel eg).1)

theorem projection_eval (rt : Rt) (eg : Val) (keep : List Val) (w : World)
    (hk : ∀ k ∈ keep, Valid w excRecFuel k) :
    exceptionGroupProjection rt eg keep w =
      (do
        let (m, _) ← splitRecursive rt (.instanceIds (keepLeaves w keep)) .none false excRecFuel eg
        pure (m.getD .none)) w := by
  have hc : collectLeafIdsList (collectLeafIds w excRecFuel) keep w = .ok (keepLeaves w keep) w :=
    collectList_eval _ _ w keep (fun k h => collect_eval w excRecFuel k w (hk k h))
  simp only [exceptionGroupProjection, M.bind_app, getW_app, hc]

theorem projectionComputesSpec_proven : ProjectionComputesSpec := by
  intro rt H eg keep w hv hk
  have he := projection_eval rt eg keep w hk
  refine ⟨he, ?_, ?_⟩
  · intro r w' h
    rw [he] at h
    simp only [M.bind_app] at h
    cases hs : splitRecursive rt (.instanceIds (keepLeaves w keep)) .none false excRecFuel eg w with
    | err e w1 => simp [hs] at h
    | ok res w1 =>
      obtain ⟨m, r0⟩ := res
      simp [hs] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      obtain ⟨_, hro, _⟩ := split_spec_from H w (ids_check rt _ .none w) false excRecFuel eg w m r0
        w1 (Ext.refl w) hv hs
      exact ⟨m, rfl, (RO.toList hro).1, hro.shape⟩
  · intro I T hI
    obtain ⟨m, r0, w1, hs, _⟩ :=
      split_total_ids H T (keepLeaves w keep) .none false w excRecFuel eg w hI (Ext.refl w) hv
    obtain ⟨_, hro, _⟩ := split_spec_from H w (ids_check rt _ .none w) false excRecFuel eg w m r0
      w1 (Ext.refl w) hv hs
    refine ⟨m, w1, ?_, hro.shape⟩
    rw [he]
    simp [hs]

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
Under the hypotheses of `ProjectionComputesSpec` (2), the leaves of the result are the leaves of
`eg`, in their order and at every depth, that are by identity among the leaves of `keep`, and the
result is `None` exactly when there are none. -/
def ProjectionKeepsRaisedLeaves : Prop :=
  ∀ (rt : Rt), SubsetHyp rt → ∀ (eg : Val) (keep : List Val) (w : World) (r : Val) (w' : World),
    Valid w excRecFuel eg → (∀ k ∈ keep, Valid w excRecFuel k) →
    exceptionGroupProjection rt eg keep w = .ok r w' →
    ∃ m : Option Val, r = m.getD .none ∧
      optLeaves w' excRecFuel m =
        (shapeW w excRecFuel eg).leaves.filter (fun x => (keepLeaves w keep).any (Val.is · x)) ∧
      (m = none ↔
        (shapeW w excRecFuel eg).leaves.filter (fun x => (keepLeaves w keep).any (Val.is · x)) = [])

theorem projectionKeepsRaisedLeaves_proven : ProjectionKeepsRaisedLeaves := by
  intro rt H eg keep w r w' hv hk h
  obtain ⟨_, h2, _⟩ := projectionComputesSpec_proven rt H eg keep w hv hk
  obtain ⟨m, hr, _, hsh⟩ := h2 r w' h
  have hl := spec_ids_leaves w (keepLeaves w keep) excRecFuel eg hv
  refine ⟨m, hr, ?_, ?_⟩
  · simp only [optLeaves, hsh]; exact hl
  · rw [← hl]
    constructor
    · intro hm
      subst hm
      simp only [Option.map_none] at hsh
      rw [← hsh]; rfl
    · intro he
      cases hs : (specSplit w (idsP w (keepLeaves w keep)) excRecFuel eg).1 with
      | none =>
        rw [hs] at hsh
        cases m with
        | none => rfl
        | some x => simp at hsh
      | some s =>
        rw [hs] at he
        exact absurd he (spec_ids_nonempty w _ excRecFuel eg s hs)

/-- The contracts of `ProjectionComputesSpec` can be met together: `witnessRt` of
`ExcPropsSplitTotal` meets them with its world invariant. -/
def ProjectionHypsInhabited : Prop :=
  ∃ (rt : Rt) (I : World → Prop) (w : World), SubsetHyp rt ∧ SubsetTotalHyp rt I ∧ I w

theorem projectionHypsInhabited_proven : ProjectionHypsInhabited := by
  obtain ⟨rt, _, _, I, w, _, H, T, hI, _⟩ := splitHypsInhabited_proven
  exact ⟨rt, I, w, H.toSubset, T.toSubset, hI⟩

end PyLean.TypeObj
