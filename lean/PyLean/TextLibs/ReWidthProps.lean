import PyLean.TextLibs.ReParserTokProps
import PyLean.TextLibs.ReDump

/-!
`SubPattern.getwidth`, `dump`, `__init__` and `__getitem__` (`Lib/re/_parser.py:111-228`): each loop equals
a description without accumulators.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re

/-! ### `getwidth` -/

/-- Two results added, the first exception winning. -/
def addW (a b : Except Exc (Nat × Nat)) : Except Exc (Nat × Nat) :=
  match a with
  | .error e => .error e
  | .ok (i, j) =>
    match b with
    | .error e => .error e
    | .ok (l, h) => .ok (i + l, j + h)

mutual
  /-- The width of a `SubPattern`: the cached one, else the sum over its items, each bound cut at
  `MAXWIDTH`. -/
  def widthSpec (gw : List (Option (Nat × Nat))) : WSub → Except Exc (Nat × Nat)
    | .mk (some w) _ => .ok w
    | .mk none data => (sumSpec gw data).map fun w => (Nat.min w.1 MAXWIDTH, Nat.min w.2 MAXWIDTH)

  /-- The sum of the items' widths, up to the first `SUCCESS`. -/
  def sumSpec (gw : List (Option (Nat × Nat))) : List WItem → Except Exc (Nat × Nat)
    | [] => .ok (0, 0)
    | .success :: _ => .ok (0, 0)
    | n :: r => addW (itemSpec gw n) (sumSpec gw r)

  /-- The width of one item. -/
  def itemSpec (gw : List (Option (Nat × Nat))) : WItem → Except Exc (Nat × Nat)
    | .branch alts => (altsSpec gw alts).map fun ws =>
        ((ws.map (·.1)).foldr Nat.min MAXWIDTH, (ws.map (·.2)).foldr Nat.max 0)
    | .atomic p | .subpattern p => widthSpec gw p
    | .repeat_ mn mx p => (widthSpec gw p).map fun w =>
        (w.1 * mn, if mx = MAXREPEAT ∧ w.2 ≠ 0 then MAXWIDTH else w.2 * mx)
    | .unit => .ok (1, 1)
    | .groupref g => groupWidth gw g
    | .gex yes none => (widthSpec gw yes).map fun w => (0, w.2)
    | .gex yes (some no) =>
      match widthSpec gw yes, widthSpec gw no with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok a, .ok b => .ok (Nat.min a.1 b.1, Nat.max a.2 b.2)
    | .success | .other => .ok (0, 0)

  /-- The widths of the alternatives, in order. -/
  def altsSpec (gw : List (Option (Nat × Nat))) : List WSub → Except Exc (List (Nat × Nat))
    | [] => .ok []
    | p :: r =>
      match widthSpec gw p with
      | .error e => .error e
      | .ok w => (altsSpec gw r).map (w :: ·)
end

/-- `loopWidth` from `lo`, `hi`: `lo` is added; `hi` is added, or a repeat put it at `MAXWIDTH` and it is
at least that on both sides. -/
def LoopRel (lo hi : Nat) (a b : Except Exc (Nat × Nat)) : Prop :=
  match b with
  | .error e => a = .error e
  | .ok (l, h) => ∃ h', a = .ok (lo + l, h') ∧ (h' = hi + h ∨ (MAXWIDTH ≤ h' ∧ MAXWIDTH ≤ hi + h))

theorem loop_step {gw : List (Option (Nat × Nat))} {r : List WItem} {lo hi i j hi' : Nat}
    {b : Except Exc (Nat × Nat)}
    (ih : LoopRel (lo + i) hi' (loopWidth gw r (lo + i) hi') b)
    (hh : hi' = hi + j ∨ (MAXWIDTH ≤ hi' ∧ MAXWIDTH ≤ hi + j)) :
    LoopRel lo hi (loopWidth gw r (lo + i) hi') (addW (.ok (i, j)) b) := by
  cases b with
  | error e => exact ih
  | ok w =>
    obtain ⟨l, h⟩ := w
    obtain ⟨h', e, hc⟩ := ih
    refine ⟨h', by rw [e, Nat.add_assoc], ?_⟩
    omega

theorem min_foldr (ws : List (Nat × Nat)) (i j : Nat) :
    ws.foldl (fun a w => (Nat.min a.1 w.1, Nat.max a.2 w.2)) (i, j) =
      (Nat.min i ((ws.map (·.1)).foldr Nat.min MAXWIDTH) , Nat.max j ((ws.map (·.2)).foldr Nat.max 0)) ∨
      ¬ i ≤ MAXWIDTH := by
  induction ws generalizing i j with
  | nil =>
    by_cases h : i ≤ MAXWIDTH
    · left; simp [Nat.min_eq_left h]
    · right; exact h
  | cons w r ih =>
    by_cases h : i ≤ MAXWIDTH
    · left
      rcases ih (Nat.min i w.1) (Nat.max j w.2) with h1 | h1
      · simp only [List.foldl_cons, h1, List.map_cons, List.foldr_cons]
        simp only [Nat.min_def, Nat.max_def]
        congr 1 <;> (repeat' split) <;> omega
      · exact absurd (Nat.le_trans (Nat.min_le_left _ _) h) h1
    · right; exact h

mutual
  theorem subWidth_eq (gw : List (Option (Nat × Nat))) : ∀ p, subWidth gw p = widthSpec gw p
    | .mk (some w) d => by rw [subWidth, widthSpec]
    | .mk none d => by
      have h := loopWidth_eq gw d 0 0
      rw [subWidth, widthSpec]
      cases hs : sumSpec gw d with
      | error e => rw [hs] at h; rw [show loopWidth gw d 0 0 = .error e from h]; rfl
      | ok w =>
        rw [hs] at h
        obtain ⟨h', e, hc⟩ := h
        rw [e]
        simp only [Except.map, Nat.zero_add, Except.ok.injEq, Prod.mk.injEq, true_and]
        simp only [Nat.min_def]
        split <;> split <;> omega

  theorem loopWidth_eq (gw : List (Option (Nat × Nat))) : ∀ (d : List WItem) (lo hi : Nat),
      LoopRel lo hi (loopWidth gw d lo hi) (sumSpec gw d)
    | [], lo, hi => by rw [loopWidth, sumSpec]; exact ⟨hi, rfl, .inl rfl⟩
    | .success :: _, lo, hi => by rw [loopWidth, sumSpec]; exact ⟨hi, rfl, .inl rfl⟩
    | .other :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec]
      · exact loop_step (i := 0) (loopWidth_eq gw r lo hi) (.inl rfl)
      · simp
    | .unit :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec]
      · exact loop_step (loopWidth_eq gw r _ _) (.inl rfl)
      · simp
    | .atomic p :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec, subWidth_eq gw p]
      · cases widthSpec gw p with
        | error e => exact rfl
        | ok w => exact loop_step (loopWidth_eq gw r _ _) (.inl rfl)
      · simp
    | .subpattern p :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec, subWidth_eq gw p]
      · cases widthSpec gw p with
        | error e => exact rfl
        | ok w => exact loop_step (loopWidth_eq gw r _ _) (.inl rfl)
      · simp
    | .repeat_ mn mx p :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec, subWidth_eq gw p]
      · cases widthSpec gw p with
        | error e => exact rfl
        | ok w =>
          obtain ⟨i, j⟩ := w
          refine loop_step (loopWidth_eq gw r _ _) ?_
          by_cases h : mx = MAXREPEAT ∧ j ≠ 0
          · right; simp only [h, ne_eq, not_false_eq_true, and_self, if_true]; omega
          · left; simp only [h, if_false]
      · simp
    | .groupref g :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec]
      · cases groupWidth gw g with
        | error e => exact rfl
        | ok w => exact loop_step (loopWidth_eq gw r _ _) (.inl rfl)
      · simp
    | .gex yes none :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec, subWidth_eq gw yes]
      · cases widthSpec gw yes with
        | error e => exact rfl
        | ok w => exact loop_step (loopWidth_eq gw r _ _) (.inl rfl)
      · simp
    | .gex yes (some no) :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec, subWidth_eq gw yes]
      · cases widthSpec gw yes with
        | error e => exact rfl
        | ok w =>
          simp only [subWidth_eq gw no]
          cases widthSpec gw no with
          | error e => exact rfl
          | ok w => exact loop_step (loopWidth_eq gw r _ _) (.inl rfl)
      · simp
    | .branch alts :: r, lo, hi => by
      rw [loopWidth, sumSpec, itemSpec, altsWidth_eq gw alts]
      · cases altsSpec gw alts with
        | error e => exact rfl
        | ok ws =>
          have := (min_foldr ws MAXWIDTH 0).resolve_right (fun h => h (Nat.le_refl _))
          simp only [Except.map, this]
          have e1 : Nat.min MAXWIDTH ((ws.map (·.1)).foldr Nat.min MAXWIDTH) =
              (ws.map (·.1)).foldr Nat.min MAXWIDTH := by
            apply Nat.min_eq_right
            induction ws with
            | nil => exact Nat.le_refl _
            | cons w r ih =>
              exact Nat.le_trans (Nat.min_le_right _ _)
                (ih ((min_foldr r MAXWIDTH 0).resolve_right (fun h => h (Nat.le_refl _))))
          have e2 : ∀ x, Nat.max 0 x = x := fun x => Nat.max_eq_right (Nat.zero_le _)
          rw [e1, e2]
          exact loop_step (loopWidth_eq gw r _ _) (.inl rfl)
      · simp

  theorem altsWidth_eq (gw : List (Option (Nat × Nat))) : ∀ (alts : List WSub) (i j : Nat),
      altsWidth gw alts i j =
        (altsSpec gw alts).map fun ws => ws.foldl (fun a w => (Nat.min a.1 w.1, Nat.max a.2 w.2)) (i, j)
    | [], i, j => by rw [altsWidth, altsSpec]; rfl
    | p :: r, i, j => by
      rw [altsWidth, altsSpec, subWidth_eq gw p]
      cases widthSpec gw p with
      | error e => rfl
      | ok w =>
        simp only [altsWidth_eq gw r]
        cases altsSpec gw r <;> rfl
end

mutual
  /-- Every `GROUPREF` of a parsed tree is to a closed group. -/
  def RefsOk (gw : List (Option (Nat × Nat))) : List Node → Prop
    | [] => True
    | n :: r => RefOk gw n ∧ RefsOk gw r
  def RefOk (gw : List (Option (Nat × Nat))) : Node → Prop
    | .groupref g => ∃ w, gw[g]? = some (some w)
    | .grouprefExists _ y (some n) => RefsOk gw y ∧ RefsOk gw n
    | .grouprefExists _ y none => RefsOk gw y
    | .branch alts => AltRefsOk gw alts
    | .subpattern _ _ _ p | .repeat_ _ _ _ p | .atomic p => RefsOk gw p
    | _ => True
  def AltRefsOk (gw : List (Option (Nat × Nat))) : List (List Node) → Prop
    | [] => True
    | a :: r => RefsOk gw a ∧ AltRefsOk gw r
end

theorem addW_ok (a b c d : Nat) : addW (.ok (a, b)) (.ok (c, d)) = .ok (a + c, b + d) := rfl

/-- One item of a parsed tree counts the same in `getwidth`'s closed form over trees. -/
theorem widthNode_add (gw : List (Option (Nat × Nat))) (n : Node) (lo hi : Nat) :
    widthNode gw n lo hi = (lo + (widthNode gw n 0 0).1, hi + (widthNode gw n 0 0).2) := by
  cases n with
  | grouprefExists g y no => cases no <;> simp [widthNode]
  | repeat_ k mn mx p =>
    simp only [widthNode, Nat.zero_add]
    split <;> rfl
  | _ => simp [widthNode]

theorem widthSub_eq (gw : List (Option (Nat × Nat))) (p : List Node)
    (h : sumSpec gw (ofNodes p) = .ok (widthList gw p)) :
    widthSpec gw (.mk none (ofNodes p)) = .ok (clampW (widthList gw p)) := by
  rw [widthSpec, h]; rfl

mutual
  theorem widthNodes_eq (gw : List (Option (Nat × Nat))) : ∀ p, RefsOk gw p →
      sumSpec gw (ofNodes p) = .ok (widthList gw p)
    | [], _ => by rw [ofNodes, sumSpec, widthList]
    | n :: r, h => by
      rw [RefsOk] at h
      have h1 := widthNode_eq gw n h.1
      have h2 := widthNodes_eq gw r h.2
      have hs : sumSpec gw (ofNodes (n :: r)) = addW (itemSpec gw (ofNode n)) (sumSpec gw (ofNodes r)) := by
        rw [ofNodes]
        cases n with
        | grouprefExists g y no => cases no <;> simp [ofNode, sumSpec]
        | _ => simp [ofNode, sumSpec]
      rw [hs, h1, h2, widthList]
      rw [widthNode_add gw n (widthList gw r).1 (widthList gw r).2]
      simp only [addW, Except.ok.injEq, Prod.mk.injEq]
      omega

  theorem widthNode_eq (gw : List (Option (Nat × Nat))) : ∀ n, RefOk gw n →
      itemSpec gw (ofNode n) = .ok (widthNode gw n 0 0)
    | .literal _, _ | .notLiteral _, _ | .any, _ | .in_ _, _ => by simp [ofNode, itemSpec, widthNode]
    | .at_ _, _ | .assert_ _ _, _ | .assertNot _ _, _ | .failure, _ => by
      simp [ofNode, itemSpec, widthNode]
    | .groupref g, h => by
      rw [RefOk] at h
      obtain ⟨w, hw⟩ := h
      simp [ofNode, itemSpec, widthNode, groupWidth, hw]
    | .grouprefExists g y (some n), h => by
      rw [RefOk] at h
      rw [ofNode, itemSpec, widthSub_eq gw y (widthNodes_eq gw y h.1), widthSub_eq gw n (widthNodes_eq gw n h.2)]
      simp [widthNode]
    | .grouprefExists g y none, h => by
      rw [RefOk] at h
      rw [ofNode, itemSpec, widthSub_eq gw y (widthNodes_eq gw y h)]
      simp [widthNode, Except.map]
    | .branch alts, h => by
      rw [RefOk] at h
      obtain ⟨ws, h1, h2⟩ := widthAlts_eq gw alts h
      rw [ofNode, itemSpec, h1, widthNode]
      simp [Except.map, h2]
    | .subpattern _ _ _ p, h => by
      rw [RefOk] at h
      rw [ofNode, itemSpec, widthSub_eq gw p (widthNodes_eq gw p h)]
      simp [widthNode]
    | .atomic p, h => by
      rw [RefOk] at h
      rw [ofNode, itemSpec, widthSub_eq gw p (widthNodes_eq gw p h)]
      simp [widthNode]
    | .repeat_ _ mn mx p, h => by
      rw [RefOk] at h
      rw [ofNode, itemSpec, widthSub_eq gw p (widthNodes_eq gw p h)]
      simp [widthNode, Except.map]

  theorem widthAlts_eq (gw : List (Option (Nat × Nat))) : ∀ alts, AltRefsOk gw alts →
      ∃ ws, altsSpec gw (ofAlts alts) = .ok ws ∧
        widthAlts gw alts = ((ws.map (·.1)).foldr Nat.min MAXWIDTH, (ws.map (·.2)).foldr Nat.max 0)
    | [], _ => ⟨[], by rw [ofAlts, altsSpec], by rw [widthAlts]; rfl⟩
    | a :: r, h => by
      rw [AltRefsOk] at h
      obtain ⟨ws, h1, h2⟩ := widthAlts_eq gw r h.2
      refine ⟨clampW (widthList gw a) :: ws, ?_, ?_⟩
      · rw [ofAlts, altsSpec, widthSub_eq gw a (widthNodes_eq gw a h.1), h1]; rfl
      · rw [widthAlts, h2]
        simp only [List.map_cons, List.foldr_cons, Nat.min_def, Nat.max_def]
        congr 1 <;> (repeat' split) <;> omega
end

/-! ### `lo <= hi` -/

mutual
  /-- What holds of every tree the parser builds: a repeat has `min <= max` (:675-677) and a `BRANCH` has
  an alternative. -/
  def Shaped : List Node → Prop
    | [] => True
    | n :: r => ShapedNode n ∧ Shaped r
  def ShapedNode : Node → Prop
    | .repeat_ _ mn mx p => mn ≤ mx ∧ Shaped p
    | .branch alts => alts ≠ [] ∧ ShapedAlts alts
    | .grouprefExists _ y (some n) => Shaped y ∧ Shaped n
    | .grouprefExists _ y none => Shaped y
    | .subpattern _ _ _ p | .atomic p => Shaped p
    | _ => True
  def ShapedAlts : List (List Node) → Prop
    | [] => True
    | a :: r => Shaped a ∧ ShapedAlts r
end

/-- Every width in `state.groupwidths` has `lo <= hi`; `closegroup` stores results of `getwidth` only. -/
def WidthsOrdered (gw : List (Option (Nat × Nat))) : Prop :=
  ∀ (g : Nat) (w : Nat × Nat), gw[g]? = some (some w) → w.1 ≤ w.2

/-- `lo <= hi` before the cut at `MAXWIDTH`: `hi` may be past it and `lo` further still. -/
def Ordered (w : Nat × Nat) : Prop := w.1 ≤ w.2 ∨ MAXWIDTH ≤ w.2

theorem clampW_ordered {w : Nat × Nat} (h : Ordered w) : (clampW w).1 ≤ (clampW w).2 := by
  unfold Ordered at h
  simp only [clampW, Nat.min_def]
  split <;> split <;> omega

theorem ordered_add {lo hi i j : Nat} (h : Ordered (lo, hi)) (h' : i ≤ j) : Ordered (lo + i, hi + j) := by
  unfold Ordered at *; simp only at *; omega

mutual
  theorem widthList_ordered {gw : List (Option (Nat × Nat))} (hg : WidthsOrdered gw) :
      ∀ p, Shaped p → Ordered (widthList gw p)
    | [], _ => by rw [widthList]; exact .inl (Nat.le_refl _)
    | n :: r, h => by
      rw [Shaped] at h
      rw [widthList]
      exact widthNode_ordered hg n h.1 (widthList_ordered hg r h.2)

  theorem widthNode_ordered {gw : List (Option (Nat × Nat))} (hg : WidthsOrdered gw) :
      ∀ n, ShapedNode n → ∀ {lo hi : Nat}, Ordered (lo, hi) → Ordered (widthNode gw n lo hi)
    | .literal _, _, _, _, h | .notLiteral _, _, _, _, h | .any, _, _, _, h | .in_ _, _, _, _, h => by
      rw [widthNode]; exact ordered_add h (Nat.le_refl _)
    | .at_ _, _, _, _, h | .assert_ _ _, _, _, _, h | .assertNot _ _, _, _, _, h | .failure, _, _, _, h => by
      simp only [widthNode]; exact h
    | .groupref g, _, _, _, h => by
      rw [widthNode]
      refine ordered_add h ?_
      cases hq : gw[g]? with
      | none => simp [List.getD, hq]
      | some w =>
        cases w with
        | none => simp [List.getD, hq]
        | some w => simpa [List.getD, hq] using hg g w hq
    | .grouprefExists _ y (some n), hs, _, _, h => by
      rw [ShapedNode] at hs
      have h1 := clampW_ordered (widthList_ordered hg y hs.1)
      have h2 := clampW_ordered (widthList_ordered hg n hs.2)
      simp only [widthNode]
      refine ordered_add h ?_
      simp only [Nat.min_def, Nat.max_def]
      split <;> split <;> omega
    | .grouprefExists _ y none, _, lo, hi, h => by
      simp only [widthNode]
      exact ordered_add (i := 0) h (Nat.zero_le _)
    | .branch alts, hs, _, _, h => by
      rw [ShapedNode] at hs
      rw [widthNode]
      exact ordered_add h (widthAlts_ordered hg alts hs.1 hs.2)
    | .subpattern _ _ _ p, hs, _, _, h | .atomic p, hs, _, _, h => by
      rw [ShapedNode] at hs
      rw [widthNode]
      exact ordered_add h (clampW_ordered (widthList_ordered hg p hs))
    | .repeat_ _ mn mx p, hs, lo, hi, h => by
      rw [ShapedNode] at hs
      have h1 := clampW_ordered (widthList_ordered hg p hs.2)
      rw [widthNode]
      by_cases hm : mx = MAXREPEAT ∧ (clampW (widthList gw p)).2 ≠ 0
      · simp only [hm, ne_eq, not_false_eq_true, and_self, if_true]
        exact .inr (Nat.le_add_left _ _)
      · simp only [hm, if_false]
        exact ordered_add h (Nat.mul_le_mul h1 hs.1)

  theorem widthAlts_ordered {gw : List (Option (Nat × Nat))} (hg : WidthsOrdered gw) :
      ∀ alts, alts ≠ [] → ShapedAlts alts → (widthAlts gw alts).1 ≤ (widthAlts gw alts).2
    | [], h, _ => absurd rfl h
    | a :: r, _, hs => by
      rw [ShapedAlts] at hs
      have h1 := clampW_ordered (widthList_ordered hg a hs.1)
      rw [widthAlts]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans h1 (Nat.le_max_right _ _))
end

/-- `SubPattern.getwidth`, `Lib/re/_parser.py:178-228`, for every tree, every `groupwidths` and any cached
widths in it. A pattern with a cached width returns it, whatever its data. Otherwise the width is the sum
over the items up to the first `SUCCESS`, each bound cut at `MAXWIDTH` (2**64): 1 for a character, a set or
`.`; the least and the greatest over the alternatives of a `BRANCH`; the body of a group; the body times the
bounds for a repeat, with no upper bound for `MAXREPEAT` of a body that can match something; the closed
group's width for a `GROUPREF` (`TypeError` for an open group); for a conditional, the least and the
greatest of both branches, or from 0 without a second one; 0 for anything else. The width is stored in the
pattern, so the next call returns it, and an exception stores nothing. On a tree the parser builds, whose
references are to closed groups, this is `getwidth gw p`, the closed form the compiler model uses; it has
`lo <= hi <= MAXWIDTH` when every repeat has `min <= max`, every `BRANCH` an alternative and every closed
group `lo <= hi`, as in all the parser builds. -/
def GetwidthLaw : Prop :=
  (∀ gw c data, getwidthM gw (.mk c data) =
    match widthSpec gw (.mk c data) with
    | .ok w => (.ok w, .mk (some w) data)
    | .error e => (.error e, .mk c data)) ∧
  (∀ gw w data, getwidthM gw (.mk (some w) data) = (.ok w, .mk (some w) data)) ∧
  (∀ gw p, RefsOk gw p → treeWidth gw p = .ok (getwidth gw p)) ∧
  (∀ gw p, WidthsOrdered gw → Shaped p → (getwidth gw p).1 ≤ (getwidth gw p).2 ∧ (getwidth gw p).2 ≤ MAXWIDTH)

theorem getwidthLaw_proven : GetwidthLaw := by
  refine ⟨fun gw c data => ?_, fun gw w data => ?_, fun gw p h => ?_, fun gw p hg hs =>
    ⟨clampW_ordered (widthList_ordered hg p hs), Nat.min_le_right _ _⟩⟩
  · rw [getwidthM, subWidth_eq]
    cases widthSpec gw (.mk c data) <;> rfl
  · rw [getwidthM, subWidth]
  · rw [treeWidth, subWidth_eq, widthSub_eq gw p (widthNodes_eq gw p h)]; rfl

/-! ### `dump` -/

/-- A line of the dump. -/
def dline (level : Nat) (s : Str) : Str := indent level ++ s ++ [10]

/-- The line of one member of a set. -/
def setLine : SetItem → Str
  | .literal c => lit "LITERAL " ++ dec c
  | .range lo hi => lit "RANGE (" ++ dec lo ++ lit ", " ++ dec hi ++ lit ")"
  | .category c => lit "CATEGORY " ++ catStr c
  | .negate => lit "NEGATE None"

mutual
  /-- The lines `dump(level)` prints for a tree. -/
  def dumpSpec (level : Nat) : List Node → Str
    | [] => []
    | n :: r => nodeSpec level n ++ dumpSpec level r

  /-- One item: its line, then its contents one level deeper. -/
  def nodeSpec (level : Nat) : Node → Str
    | .literal c => dline level (lit "LITERAL " ++ dec c)
    | .notLiteral c => dline level (lit "NOT_LITERAL " ++ dec c)
    | .any => dline level (lit "ANY None")
    | .at_ a => dline level (lit "AT " ++ atStr a)
    | .groupref g => dline level (lit "GROUPREF " ++ dec g)
    | .in_ s => dline level (lit "IN") ++ s.flatMap fun i => dline (level + 1) (setLine i)
    | .branch alts => dline level (lit "BRANCH") ++ altsLines level alts
    | .grouprefExists g yes no =>
      dline level (lit "GROUPREF_EXISTS " ++ dec g) ++ dumpSpec (level + 1) yes ++
        match no with
        | some (n :: r) => dline level (lit "ELSE") ++ (nodeSpec (level + 1) n ++ dumpSpec (level + 1) r)
        | _ => []
    | .atomic p => dline level (lit "ATOMIC_GROUP") ++ dumpSpec (level + 1) p
    | .subpattern g add del p =>
      dline level (lit "SUBPATTERN " ++ (match g with
        | some g => dec g
        | none => lit "None") ++ lit " " ++ dec add ++ lit " " ++ dec del) ++ dumpSpec (level + 1) p
    | .repeat_ k lo hi p =>
      dline level (kindStr k ++ lit " " ++ boundStr lo ++ lit " " ++ boundStr hi) ++ dumpSpec (level + 1) p
    | .assert_ d p => dline level (lit "ASSERT " ++ intStr d) ++ dumpSpec (level + 1) p
    | .assertNot d p => dline level (lit "ASSERT_NOT " ++ intStr d) ++ dumpSpec (level + 1) p
    | .failure => dline level (lit "FAILURE")

  /-- The alternatives of a branch with an `OR` line between them. -/
  def altsLines (level : Nat) : List (List Node) → Str
    | [] => []
    | a :: r => dumpSpec (level + 1) a ++ orLines level r

  def orLines (level : Nat) : List (List Node) → Str
    | [] => []
    | a :: r => dline level (lit "OR") ++ dumpSpec (level + 1) a ++ orLines level r
end

theorem dumpSet_eq (level : Nat) : ∀ (s : List SetItem) (out : Str),
    dumpSet level s out = out ++ s.flatMap fun i => dline (level + 1) (setLine i)
  | [], out => by simp [dumpSet]
  | i :: r, out => by cases i <;> simp [dumpSet, dumpSet_eq level r, dline, setLine]

theorem lit_space : lit " " = [32] := rfl
theorem lit_sp (a b : String) (h : lit a = lit b ++ [32]) (x : Str) : lit a ++ x = lit b ++ 32 :: x := by
  rw [h]; simp

mutual
  theorem dumpOps_eq (level : Nat) : ∀ (p : List Node) (out : Str), dumpOps level p out = out ++ dumpSpec level p
    | [], out => by simp [dumpOps, dumpSpec]
    | n :: r, out => by rw [dumpOps, dumpOp_eq level n, dumpOps_eq level r, dumpSpec, List.append_assoc]

  theorem dumpOp_eq (level : Nat) : ∀ (n : Node) (out : Str), dumpOp level n out = out ++ nodeSpec level n
    | .literal c, out => by simp [dumpOp, nodeSpec, dline, lit_sp "LITERAL " "LITERAL" rfl]
    | .notLiteral c, out => by simp [dumpOp, nodeSpec, dline, lit_sp "NOT_LITERAL " "NOT_LITERAL" rfl]
    | .any, out => by
      simp [dumpOp, nodeSpec, dline, show lit "ANY None" = lit "ANY" ++ 32 :: lit "None" from rfl]
    | .at_ a, out => by simp [dumpOp, nodeSpec, dline, lit_sp "AT " "AT" rfl]
    | .groupref g, out => by simp [dumpOp, nodeSpec, dline, lit_sp "GROUPREF " "GROUPREF" rfl]
    | .in_ s, out => by simp [dumpOp, nodeSpec, dline, dumpSet_eq]
    | .branch [], out => by simp [dumpOp, nodeSpec, dline, dumpAlts, altsLines]
    | .branch (a :: r), out => by
      rw [dumpOp, dumpAlts, dumpOps_eq (level + 1) a, dumpAlts_eq level r, nodeSpec, altsLines]
      simp [dline]
    | .grouprefExists g yes none, out => by
      simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) yes, lit_sp "GROUPREF_EXISTS " "GROUPREF_EXISTS" rfl]
    | .grouprefExists g yes (some []), out => by
      simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) yes, lit_sp "GROUPREF_EXISTS " "GROUPREF_EXISTS" rfl]
    | .grouprefExists g yes (some (n :: r)), out => by
      simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) yes, dumpOps_eq (level + 1) r,
        dumpOp_eq (level + 1) n, lit_sp "GROUPREF_EXISTS " "GROUPREF_EXISTS" rfl]
    | .atomic p, out => by simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) p]
    | .subpattern g add del p, out => by
      cases g <;> simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) p, dumpPrims, lit_space,
        lit_sp "SUBPATTERN " "SUBPATTERN" rfl]
    | .repeat_ k lo hi p, out => by
      simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) p, dumpPrims, lit_space]
    | .assert_ d p, out => by
      simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) p, dumpPrims, lit_sp "ASSERT " "ASSERT" rfl]
    | .assertNot d p, out => by
      simp [dumpOp, nodeSpec, dline, dumpOps_eq (level + 1) p, dumpPrims, lit_sp "ASSERT_NOT " "ASSERT_NOT" rfl]
    | .failure, out => by simp [dumpOp, nodeSpec, dline, dumpPrims]

  theorem dumpAlts_eq (level : Nat) : ∀ (alts : List (List Node)) (i : Nat) (out : Str),
      dumpAlts level (i + 1) alts out = out ++ orLines level alts
    | [], i, out => by simp [dumpAlts, orLines]
    | a :: r, i, out => by
      rw [dumpAlts, dumpOps_eq (level + 1) a, dumpAlts_eq level r, orLines]
      simp [dline]
end

/-- `SubPattern.dump(level)`, `Lib/re/_parser.py:120-161`, the tree `re.DEBUG` prints: for every parsed tree
and level, one line per item at two spaces a level, with the op's name and its plain arguments; the members
of a set, the body of a group, a repeat, a lookaround or an atomic group one level deeper; an `OR` line
between the alternatives of a branch, at the branch's level; an `ELSE` line only when a conditional has a
second branch that is not empty. It is added after what was printed before. -/
def DumpLaw : Prop :=
  ∀ (level : Nat) (p : List Node) (out : Str), dumpOps level p out = out ++ dumpSpec level p

theorem dumpLaw_proven : DumpLaw := dumpOps_eq

/-! ### `SubPattern` objects -/

/-- `SubPattern.__init__(state, data=None)`, `Lib/re/_parser.py:113-118`: the pattern holds the state it is
given and has no cached width. Without `data` it gets a new empty list, which no other pattern holds, so an
item appended to it shows in no list that existed before; with `data` it holds that very list. -/
def SubInitLaw : Prop :=
  ∀ (α : Type) (h : Heap α) (state : Nat),
    (∀ d, spInit state (some d) h = (.ok ⟨state, d, none⟩, h)) ∧
    ∃ p, spInit state none h = (.ok p, h ++ [[]]) ∧ p.state = state ∧ p.width = none ∧
      (h ++ [[]])[p.data]? = some [] ∧ h[p.data]? = none ∧
      ∀ (x : α) (d : Nat), d < h.length → ((h ++ [[]]).modify p.data (· ++ [x]))[d]? = h[d]?

theorem subInitLaw_proven : SubInitLaw := by
  intro α h state
  refine ⟨fun d => rfl, ⟨state, h.length, none⟩, rfl, rfl, rfl, by simp, by simp, ?_⟩
  intro x d hd
  rw [List.getElem?_modify_ne _ _ (by simp only; omega), List.getElem?_append_left hd]

/-- `SubPattern.__getitem__(index)`, `Lib/re/_parser.py:168-171`. A slice `a:b` gives a new `SubPattern` with
the same state and no cached width, on a new list: the items from `a` up to `b`, a negative bound counted
from the end and both cut to the length; every list that existed is unchanged. An int gives the item,
counted from the end when negative, or `IndexError`. `p[-1:]`, which `_parse` uses (:682), is the last item
alone, or nothing for an empty pattern. -/
def SubGetitemLaw : Prop :=
  (∀ (α : Type) (h : Heap α) (p : SPObj) (a b : Option Int),
    spGetitem p (.slice a b) h =
      (.ok (.inl ⟨p.state, h.length, none⟩), h ++ [listSlice (h.getD p.data []) a b])) ∧
  (∀ (α : Type) (l : List α) (a b : Option Int) (k : Nat),
    let pos (d : Int) (o : Option Int) : Int := match o with
      | none => d
      | some i => if i < 0 then max (i + l.length) 0 else min i l.length
    (listSlice l a b)[k]? = if (pos 0 a + k : Int) < pos l.length b then l[(pos 0 a + k).toNat]? else none) ∧
  (∀ (α : Type) (l : List α), listSlice l (some (-1)) none = l.getLast?.toList) ∧
  (∀ (α : Type) (h : Heap α) (p : SPObj) (i : Int),
    let l := h.getD p.data []
    (∀ x, 0 ≤ i → l[i.toNat]? = some x → spGetitem p (.int i) h = (.ok (.inr x), h)) ∧
    (∀ x, i < 0 → 0 ≤ i + l.length → l[(i + l.length).toNat]? = some x →
      spGetitem p (.int i) h = (.ok (.inr x), h)) ∧
    (i < -(l.length : Int) ∨ (l.length : Int) ≤ i →
      spGetitem p (.int i) h = (.error (.index (lit "list index out of range")), h)))

theorem slice_last {α : Type} (l : List α) : listSlice l (some (-1)) none = l.getLast?.toList := by
  have : listSlice l (some (-1)) none = l.drop (l.length - 1) := by
    simp only [listSlice, clip, List.take_length]
    congr 1
    simp only [show ((-1 : Int) < 0) by omega, if_true]
    omega
  rw [this]
  rcases List.eq_nil_or_concat l with rfl | ⟨r, x, rfl⟩
  · rfl
  · simp

theorem subGetitemLaw_proven : SubGetitemLaw := by
  refine ⟨fun α h p a b => rfl, ?_, fun α l => slice_last l, ?_⟩
  · intro α l a b k pos
    have hc : ∀ (d : Nat) (o : Option Int), d ≤ l.length → ((clip l.length d o : Nat) : Int) = pos d o := by
      intro d o hd
      cases o with
      | none => rfl
      | some i =>
        simp only [clip, pos]
        split
        · omega
        · simp only [Nat.min_def]; split <;> omega
    have h1 := hc 0 a (Nat.zero_le _)
    have h2 := hc l.length b (Nat.le_refl _)
    simp only [Int.ofNat_zero, Int.natCast_zero] at h1
    rw [← h1, ← h2, listSlice, List.getElem?_drop, List.getElem?_take]
    have e : ((clip l.length 0 a : Int) + k).toNat = clip l.length 0 a + k := by omega
    rw [e]
    by_cases hh : clip l.length 0 a + k < clip l.length l.length b
    · rw [if_pos hh, if_pos (by omega)]
    · rw [if_neg hh, if_neg (by omega)]
  · intro α h p i l
    have run : ∀ r, listItem l i = r → spGetitem p (.int i) h =
        match r with
        | .ok x => (.ok (.inr x), h)
        | .error e => (.error e, h) := by
      intro r hr
      simp only [spGetitem, M.bind_app, M.get_app, M.lift_app]
      have hr' : listItem (h.getD p.data []) i = r := hr
      rw [hr']
      cases r <;> rfl
    refine ⟨fun x h0 hx => run (.ok x) ?_, fun x h0 h1 hx => run (.ok x) ?_, fun h0 => run (.error _) ?_⟩
    · simp [listItem, Int.not_lt.2 h0, hx]
    · simp [listItem, h0, Int.not_lt.2 h1, hx]
    · rcases h0 with h0 | h0
      · have a : i < 0 := by omega
        have b : i + l.length < 0 := by omega
        simp [listItem, a, b]
      · have a : ¬i < 0 := by omega
        have b : l[i.toNat]? = none := List.getElem?_eq_none (by omega)
        simp [listItem, a, b]

end PyLean.TextLibs.Re.Psr
