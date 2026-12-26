import PyLean.PyGrammar.Check.WalkSpec
import PyLean.PyGrammar.Check.Fuel

/-!
The walkers compute the relation `Pre` of `WalkSpec.lean`, and `Pre` has exactly one result for every
tree of ASDL shape.
-/

namespace PyLean.PyGrammar.Check

open PyLean

/-- A state of configuration `g` in a run with warnings off and the stack limit never reached. -/
structure QuietRun (g : Cfg) (st : PState) : Prop where
  op : st.optimize = g.opt
  fa : st.futureAnnotations = g.fut
  sc : st.syntaxCheckOnly = g.syn
  en : st.enableWarnings = false
  rk : ∀ p, st.recHook p = none
  bs : st.stop = false

/-- Any state of the run, stopped or not, that has not run out of fuel. -/
structure Fueled (g : Cfg) (st : PState) : Prop where
  op : st.optimize = g.opt
  fa : st.futureAnnotations = g.fut
  fu : st.fuelOut = false

/-- With fuel 8 times the size: the quiet walk gives `o`, the steps are `ev`, and no walk, quiet or
not, runs out of fuel. -/
def FoldsTo (g : Cfg) (S : List Encl) (P : List Ctor) (e o : Ast) (ev : List Ev) : Prop :=
  ∀ f, 8 * astSize e ≤ f →
    (∀ st, QuietRun g st → (fold f e st).1 = o ∧ QuietRun g (fold f e st).2) ∧
    (∀ st, Fueled g st → Fueled g (fold f e st).2) ∧
    wFold retImpl g.en g.opt g.fut S P f e = ev

/-- Two field lists agree on the fields the steps read. -/
def SameAt (ss : List Step) (fs fs2 : List Ast) : Prop :=
  ∀ i ∈ allIdx ss, fs2.getD i .null = fs.getD i .null

/-- The same for the remaining steps of a node, `k` steps after the start with `b` fuel. A stopped
run leaves other fields behind than a quiet one, so the fuel part speaks of any fields that agree
where the steps look. -/
def Runs (g : Cfg) (S : List Encl) (P : List Ctor) (b k : Nat) (ss : List Step) (fs fs' : List Ast)
    (ev : List Ev) : Prop :=
  ∀ f, 15 ≤ b → b ≤ f + k →
    (∀ st, QuietRun g st → (runSteps f ss fs st).1 = fs' ∧ QuietRun g (runSteps f ss fs st).2) ∧
    (∀ st fs2, SameAt ss fs fs2 → Fueled g st → Fueled g (runSteps f ss fs2 st).2) ∧
    wSteps retImpl g.en g.opt g.fut S P f ss fs = ev

theorem SameAt.next {ss : List Step} {fs fs2 : List Ast} {i : Nat} (hi : i ∉ allIdx ss)
    (h : ∀ j ∈ allIdx ss, fs2.getD j .null = fs.getD j .null) (v w : Ast) :
    SameAt ss (fs.set i v) (fs2.set i w) := by
  intro j hj
  have hne : j ≠ i := fun he => hi (he ▸ hj)
  rw [getD_set_ne _ _ _ _ hne, getD_set_ne _ _ _ _ hne]
  exact h j hj

section
variable {g : Cfg} {S : List Encl} {P : List Ctor} {b k i : Nat} {ss : List Step}
  {fs fs' : List Ast} {e es : List Ev}

theorem Runs.nil (hk : k ≤ 14) : Runs g S P b k [] fs fs [] := by
  intro f h1 h2
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  exact ⟨fun st q => ⟨rfl, q⟩, fun st _ _ h => h, rfl⟩

theorem Runs.fld {x x' : Ast} (h : FoldsTo g S P x x' e)
    (r : Runs g S P b (k + 1) ss (fs.set i x') fs' es) (hx : fs.getD i .null = x)
    (hs : 8 * astSize x + (k + 1) ≤ b) (hi : i ∉ allIdx ss) :
    Runs g S P b k (.fld i :: ss) fs fs' (e ++ es) := by
  intro f h1 h2
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  obtain ⟨a1, a2, a3⟩ := h f (by omega)
  obtain ⟨b1, b2, b3⟩ := r f h1 (by omega)
  subst hx
  refine ⟨fun st q => ?_, fun st fs2 ha h => ?_, ?_⟩
  · obtain ⟨t, q'⟩ := a1 st q
    simp only [runSteps]
    rw [t]
    exact b1 _ q'
  · simp only [runSteps]
    rw [ha i (by simp [allIdx])]
    exact b2 _ _ (SameAt.next hi (fun j hj => ha j (by simp [allIdx, hj])) _ _) (a2 st h)
  · simp only [wSteps]
    rw [a3, ← b3, wSteps_set _ _ _ _ i x' f S P ss fs hi]

theorem Runs.ann {x x' : Ast} (h : g.fut = true → x' = x ∧ e = [])
    (h' : g.fut = false → FoldsTo g S P x x' e)
    (r : Runs g S P b (k + 1) ss (fs.set i x') fs' es) (hx : fs.getD i .null = x)
    (hs : 8 * astSize x + (k + 1) ≤ b) (hi : i ∉ allIdx ss) :
    Runs g S P b k (.ann i :: ss) fs fs' (e ++ es) := by
  cases hf : g.fut with
  | false =>
    have r' := Runs.fld (h' hf) r hx hs hi
    intro f h1 h2
    obtain ⟨b1, b2, b3⟩ := r' f h1 h2
    obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
    refine ⟨fun st q => ?_, fun st fs2 ha h => ?_, ?_⟩
    · have := b1 st q
      simp only [runSteps, q.fa, hf, Bool.false_eq_true, ↓reduceIte] at this ⊢
      exact this
    · have := b2 st fs2 ha h
      simp only [runSteps, h.fa, hf, Bool.false_eq_true, ↓reduceIte] at this ⊢
      exact this
    · simp only [wSteps, hf, Bool.false_eq_true, ↓reduceIte] at b3 ⊢
      exact b3
  | true =>
    obtain ⟨rfl, rfl⟩ := h hf
    subst hx
    have hset : fs.set i (fs.getD i .null) = fs := set_getD_self fs i
    rw [hset] at r
    intro f h1 h2
    obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b1, b2, b3⟩ := r f h1 (by omega)
    refine ⟨fun st q => ?_, fun st fs2 ha h => ?_, ?_⟩
    · simp only [runSteps, q.fa, hf, ↓reduceIte]
      exact b1 st q
    · simp only [runSteps, h.fa, hf, ↓reduceIte]
      exact b2 st fs2 (fun j hj => ha j (by simp [allIdx, hj])) h
    · rw [hf] at b3
      simp only [wSteps, hf, ↓reduceIte, List.nil_append]
      exact b3

theorem startsWithDoc_eq (xs : List Ast) : startsWithDoc xs = (getDocString xs).isSome := by
  unfold startsWithDoc getDocString
  split
  · rfl
  · rename_i h
    split
    · exact (h _ _ _ _ _ rfl).elim
    · rfl

theorem bodyIn_eq (opt : Int) (xs : List Ast) :
    (if (getDocString xs).isSome && decide (opt ≥ 2) then removeDocstring xs else xs) = bodyIn opt xs := by
  unfold bodyIn
  rw [startsWithDoc_eq]
  by_cases h : (getDocString xs).isSome = true <;> by_cases h2 : 2 ≤ opt <;>
    simp only [h, h2, ge_iff_le, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, and_true, and_false, false_and]
  cases xs with
  | nil => simp [getDocString] at h
  | cons x r =>
    cases r with
    | nil => cases x <;> first | rfl | simp [getDocString] at h
    | cons y r =>
      rw [removeDocstringSpec_proven.2 x y r]
      cases x <;> rfl

theorem bodyOut_eq (opt : Int) (xs ys : List Ast) :
    (if (!(if ((getDocString xs).isSome && decide (opt ≥ 2)) = true then false
        else (getDocString xs).isSome) && (getDocString ys).isSome) = true
      then hideDocstring ys else ys) = bodyOut opt xs ys := by
  unfold bodyOut
  rw [startsWithDoc_eq, startsWithDoc_eq]
  have hd : hideDocstring ys = asJoined ys := by
    unfold hideDocstring asJoined
    split
    · rfl
    · rename_i h
      split
      · exact (h _ _ _ rfl).elim
      · rfl
  rw [← hd]
  by_cases h : (getDocString xs).isSome = true <;> by_cases h2 : 2 ≤ opt <;>
    by_cases h3 : (getDocString ys).isSome = true <;>
    simp [h, h2, h3] <;> omega

theorem sizeList_bodyIn (opt : Int) (xs : List Ast) :
    astSize.sizeList (bodyIn opt xs) ≤ astSize.sizeList xs := by
  unfold bodyIn
  split
  · split
    · simp [astSize.sizeList, astSize]
    · cases xs <;> simp [astSize.sizeList]
  · exact Nat.le_refl _

/-- `astfold_body` of the body `xs`, given the walk of the statements it looks at. -/
theorem foldBody_of {xs ys : List Ast} (h : FoldsTo g S P (.seq (bodyIn g.opt xs)) (.seq ys) e) (f : Nat)
    (hf : 8 * astSize (.seq xs) ≤ f) :
    (∀ st, QuietRun g st → (foldBody f xs st).1 = bodyOut g.opt xs ys ∧ QuietRun g (foldBody f xs st).2) ∧
    (∀ st, Fueled g st → Fueled g (foldBody f xs st).2) ∧
    wBody retImpl g.en g.opt g.fut S P f xs = e := by
  have hsz := sizeList_bodyIn g.opt xs
  simp only [astSize] at hf
  obtain ⟨a1, a2, a3⟩ := h f (by simp only [astSize]; omega)
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  refine ⟨fun st q => ?_, fun st h => ?_, ?_⟩
  · obtain ⟨t, q'⟩ := a1 st q
    simp only [fold] at t q'
    injection t with t
    rw [foldBody_fst, foldBody_snd, q.op, bodyIn_eq]
    dsimp only
    rw [t, bodyOut_eq]
    exact ⟨rfl, q'⟩
  · rw [foldBody_snd, h.op, bodyIn_eq]
    exact a2 st h
  · simp only [wBody, wFold] at a3 ⊢
    rw [bodyIn_eq]
    exact a3

theorem Runs.body {xs ys : List Ast} (h : FoldsTo g S P (.seq (bodyIn g.opt xs)) (.seq ys) e)
    (r : Runs g S P b (k + 1) ss (fs.set i (.seq (bodyOut g.opt xs ys))) fs' es)
    (hx : fs.getD i .null = .seq xs)
    (hs : 8 * astSize (.seq xs) + (k + 1) ≤ b) (hi : i ∉ allIdx ss) :
    Runs g S P b k (.body i :: ss) fs fs' (e ++ es) := by
  intro f h1 h2
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  obtain ⟨a1, a2, a3⟩ := foldBody_of h f (by omega)
  obtain ⟨b1, b2, b3⟩ := r f h1 (by omega)
  refine ⟨fun st q => ?_, fun st fs2 ha h => ?_, ?_⟩
  · obtain ⟨t, q'⟩ := a1 st q
    simp only [runSteps, hx]
    rw [t]
    exact b1 _ q'
  · have hx2 : fs2.getD i .null = .seq xs := by rw [ha i (by simp [allIdx]), hx]
    simp only [runSteps, hx2]
    exact b2 _ _ (SameAt.next hi (fun j hj => ha j (by simp [allIdx, hj])) _ _) (a2 st h)
  · simp only [wSteps, hx]
    rw [a3, ← b3, wSteps_set _ _ _ _ i _ f S P ss fs hi]

theorem Runs.push {x y z : Bool} (hk : k ≤ 13)
    (r : Runs g (enclOf x y z :: S) P b (k + 1) ss fs fs' es) :
    Runs g S P b k (.push x y z :: ss) fs fs' es := by
  intro f h1 h2
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  obtain ⟨b1, b2, b3⟩ := r f h1 (by omega)
  refine ⟨fun st q => ?_, fun st fs2 ha h => ?_, ?_⟩
  · simp only [runSteps]
    exact b1 _ ⟨q.op, q.fa, q.sc, q.en, q.rk, q.bs⟩
  · simp only [runSteps]
    exact b2 _ _ ha ⟨h.op, h.fa, h.fu⟩
  · simp only [wSteps]
    exact b3

theorem Runs.pop (hk : k ≤ 13) (r : Runs g S.tail P b (k + 1) ss fs fs' es) :
    Runs g S P b k (.pop :: ss) fs fs' es := by
  intro f h1 h2
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  obtain ⟨b1, b2, b3⟩ := r f h1 (by omega)
  refine ⟨fun st q => ?_, fun st fs2 ha h => ?_, ?_⟩
  · simp only [runSteps]
    exact b1 _ ⟨q.op, q.fa, q.sc, q.en, q.rk, q.bs⟩
  · simp only [runSteps]
    exact b2 _ _ ha ⟨h.op, h.fa, h.fu⟩
  · simp only [wSteps]
    exact b3

end

/-! ### One node -/

section
variable {g : Cfg} {S : List Encl} {P : List Ctor} {c : Ctor} {fs fs' : List Ast} {l : Option Loc}
  {out : Ast} {ev ev0 : List Ev}

theorem fueled_enter {st : PState} (h : Fueled g st) : Fueled g (nodeEnter c l st).1 := by
  obtain ⟨w, e, b, p, hs⟩ := nodeEnter_shape c l st
  rw [hs]
  exact ⟨h.op, h.fa, h.fu⟩

theorem FoldsTo.of_steps
    (hr : ∀ f, 8 * astSize (.node c fs l) ≤ f + 1 →
      (∀ st, QuietRun g st → (runSteps f (visits c) fs st).1 = fs' ∧ QuietRun g (runSteps f (visits c) fs st).2) ∧
      (∀ st, Fueled g st → Fueled g (runSteps f (visits c) fs st).2) ∧
      wSteps retImpl g.en g.opt g.fut S (c :: P) f (visits c) fs = ev0)
    (hpost : ∀ st, QuietRun g st → ∀ f, 8 * astSize (.node c fs l) ≤ f + 1 →
      postFold st c (mappingKeys st f c fs') l = out)
    (hev : preE retImpl g.en c l S P ++ ev0 = ev) : FoldsTo g S P (.node c fs l) out ev := by
  intro f hf
  have := astSize_pos (.node c fs l)
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  obtain ⟨a1, a2, a3⟩ := hr f hf
  refine ⟨fun st q => ?_, fun st h => ?_, ?_⟩
  · rw [fold_node_eq, nodeEnter_q q.rk q.en q.bs c l]
    obtain ⟨t, q'⟩ := a1 { st with path := c :: st.path } ⟨q.op, q.fa, q.sc, q.en, q.rk, q.bs⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [t, hpost _ q' f hf]
    exact ⟨rfl, ⟨q'.op, q'.fa, q'.sc, q'.en, q'.rk, q'.bs⟩⟩
  · rw [fold_node_eq]
    have h1 := fueled_enter (c := c) (l := l) h
    split
    · exact ⟨h1.op, h1.fa, h1.fu⟩
    · have h2 := a2 _ h1
      exact ⟨h2.op, h2.fa, h2.fu⟩
  · simp only [wFold]
    rw [a3, hev]

/-- A node with children. -/
theorem FoldsTo.node (hr : Runs g S (c :: P) (8 * astSize (.node c fs l) - 1) 0 (visits c) fs fs' ev0)
    (hne : fs.isEmpty = false)
    (hpost : ∀ st, QuietRun g st → ∀ f, 8 * astSize (.node c fs l) ≤ f + 1 →
      postFold st c (mappingKeys st f c fs') l = out)
    (hev : preE retImpl g.en c l S P ++ ev0 = ev) : FoldsTo g S P (.node c fs l) out ev := by
  refine FoldsTo.of_steps (fun f hf => ?_) hpost hev
  have h2 : 2 ≤ astSize (.node c fs l) := by
    cases fs with
    | nil => cases hne
    | cons x r =>
      have := astSize_pos x
      simp only [astSize, astSize.sizeList]
      omega
  obtain ⟨a1, a2, a3⟩ := hr f (by omega) (by omega)
  exact ⟨a1, fun st h => a2 st fs (fun _ _ => rfl) h, a3⟩

/-- A node with nothing to walk. -/
theorem FoldsTo.flat (hv : visits c = [])
    (hpost : ∀ st, QuietRun g st → ∀ f, 8 * astSize (.node c fs l) ≤ f + 1 →
      postFold st c (mappingKeys st f c fs) l = out)
    (hev : preE retImpl g.en c l S P = ev) : FoldsTo g S P (.node c fs l) out ev := by
  refine FoldsTo.of_steps (ev0 := []) (fun f hf => ?_) hpost (by rw [List.append_nil, hev])
  have := astSize_pos (.node c fs l)
  obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  rw [hv]
  exact ⟨fun st q => ⟨rfl, q⟩, fun st h => h, rfl⟩

theorem preE_plain (hc : c ≠ .Return ∧ c ≠ .Break ∧ c ≠ .Continue) (en : Bool) :
    preE retImpl en c l S P = enterPart c P := by
  have : preW retImpl en c l S = [] := by
    unfold preW
    split
    · split
      · exact absurd rfl hc.1
      · exact absurd rfl hc.2.1
      · exact absurd rfl hc.2.2
      · rfl
    · rfl
  simp [preE, this]

theorem preW_exit (en : Bool) (kw : String) :
    ((if en then (match l with
        | some loc => if exitRule S then [cfWarnOf kw loc] else []
        | none => []) else []).map Ev.warn) = exitWarn { g with en := en } S kw l := by
  cases en <;> cases l <;> (try cases S) <;> (try (rename_i e _; cases e)) <;>
    simp [exitWarn, exitRule, cfWarnOf, cfMsg]

/-- The kinds whose `case` only walks the children. -/
def isPlain : Ctor → Bool
  | .Return | .Break | .Continue | .BinOp | .Name | .MatchValue | .MatchMapping => false
  | _ => true

theorem mappingKeys_other (h1 : c ≠ .MatchValue) (h2 : c ≠ .MatchMapping) (st : PState) (f : Nat) :
    mappingKeys st f c fs = fs := by
  unfold mappingKeys
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rfl

theorem postFold_other (h1 : c ≠ .BinOp) (h2 : c ≠ .Name) (st : PState) :
    postFold st c fs l = .node c fs l := by
  unfold postFold
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rfl

theorem isPlain_ne (h : isPlain c = true) : (c ≠ .Return ∧ c ≠ .Break ∧ c ≠ .Continue) ∧ c ≠ .BinOp ∧
    c ≠ .Name ∧ c ≠ .MatchValue ∧ c ≠ .MatchMapping := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> (intro hc; subst hc; cases h)

/-- A node with children that makes no warning of its own and is not changed itself. -/
theorem FoldsTo.plain (hc : isPlain c = true)
    (hr : Runs g S (c :: P) (8 * astSize (.node c fs l) - 1) 0 (visits c) fs fs' ev0)
    (hne : fs.isEmpty = false) (hev : enterPart c P ++ ev0 = ev) :
    FoldsTo g S P (.node c fs l) (.node c fs' l) ev := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isPlain_ne hc
  exact FoldsTo.node hr hne (fun st _ f _ => by rw [mappingKeys_other h4 h5, postFold_other h2 h3])
    (by rw [preE_plain h1, hev])

theorem enterPart_yes (h : entersRec c = true) : enterPart c P = [.enter (c :: P)] := by
  simp [enterPart, h]

theorem enterPart_no (h : entersRec c = false) : enterPart c P = [] := by
  simp [enterPart, h]

theorem isLeaf_facts (h : isLeaf c = true) :
    isPlain c = true ∧ visits c = [] ∧ entersRec c = true := by
  cases c <;> first | (cases h; done) | exact ⟨rfl, rfl, rfl⟩

end

/-- The steps of a node: its recursion check, if it makes one, then the rest. -/
local macro "evs" : tactic => `(tactic| first
  | (rw [enterPart_yes rfl]; simp only [List.cons_append, List.nil_append, List.append_nil, List.append_assoc])
  | (rw [enterPart_no rfl]; simp only [List.nil_append, List.append_nil, List.append_assoc]))

theorem litList_keys {g : Cfg} {ks ks' : List Ast} (h : LitList g ks ks') (st : PState) (hq : QuietRun g st)
    (f : Nat) (hf : astSize.sizeList ks ≤ f) : ks.map (foldMatchValue st f) = ks' := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    simp only [astSize.sizeList] at hf
    rw [List.map_cons, ih (by omega)]
    congr 1
    unfold foldMatchValue
    rw [lit_fold hx st f hq.sc (by omega)]
    rfl

theorem foldBinopIn_eq {g : Cfg} {st : PState} (h : QuietRun g st) (n : Ast) :
    foldBinop st n = foldBinopIn g.syn n := by
  unfold foldBinopIn foldBinop
  simp only [h.sc]

local macro "sz" : tactic => `(tactic| (simp only [astSize, astSize.sizeList] at *; omega))

/-- The walkers compute the relation. -/
theorem pre_foldsTo {g : Cfg} {S : List Encl} {P : List Ctor} {e out : Ast} {ev : List Ev}
    (h : Pre g S P e out ev) : FoldsTo g S P e out ev := by
  induction h with
  | null =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by simp only [astSize] at hf; omega⟩
    exact ⟨fun st q => ⟨rfl, q⟩, fun st h => h, rfl⟩
  | nil =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ n, f = n + 2 := ⟨f - 2, by simp only [astSize] at hf; omega⟩
    exact ⟨fun st q => ⟨rfl, q⟩, fun st h => h, rfl⟩
  | @cons S P x x' xs xs' e1 e2 _ _ h1 h2 =>
    intro f hf
    simp only [astSize, astSize.sizeList] at hf
    have := astSize_pos x
    obtain ⟨f, rfl⟩ : ∃ n, f = n + 2 := ⟨f - 2, by omega⟩
    obtain ⟨a1, a2, a3⟩ := h1 f (by omega)
    obtain ⟨b1, b2, b3⟩ := h2 (f + 1) (by simp only [astSize]; omega)
    refine ⟨fun st q => ?_, fun st h => ?_, ?_⟩
    · obtain ⟨t, q1⟩ := a1 st q
      obtain ⟨t2, q2⟩ := b1 _ q1
      simp only [fold, foldList] at t2 q2 ⊢
      injection t2 with t2
      rw [t, t2]
      exact ⟨rfl, q2⟩
    · have := b2 _ (a2 st h)
      simp only [fold, foldList] at this ⊢
      exact this
    · simp only [wFold, wList] at b3 ⊢
      rw [a3, b3]
  | @leaf S P c fs l hc =>
    obtain ⟨hp, hv, he⟩ := isLeaf_facts hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := isPlain_ne hp
    exact .flat hv (fun st _ f _ => by rw [mappingKeys_other h4 h5, postFold_other h2 h3])
      (by rw [preE_plain h1, enterPart_yes he])
  | @debug S P id ctx cf cl l hs hd =>
    simp only [isDebugName, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    refine .flat rfl (fun st q f _ => ?_) (by rw [preE_plain (by decide), enterPart_yes rfl])
    have hsc : st.syntaxCheckOnly = false := by rw [q.sc, hs]
    obtain ⟨h1, h2⟩ := makeConstSpec_proven.2 st cf cl l hsc
    rw [q.op] at h1 h2
    rw [mappingKeys_other (by decide) (by decide)]
    by_cases ho : g.opt = 0
    · rw [h1 ho]; simp [ho]
    · rw [h2 ho]; simp [ho]
  | @name S P id ctx cf cl l hd =>
    refine .flat rfl (fun st q f _ => ?_) (by rw [preE_plain (by decide), enterPart_yes rfl])
    rw [mappingKeys_other (by decide) (by decide)]
    unfold postFold
    dsimp only
    rw [q.sc]
    rcases hd with hd | hd
    · rw [hd]; rfl
    · split
      · rfl
      · split
        · rename_i heq
          cases heq
          have : (id == debugId) = false := by simpa [isDebugName] using hd
          rw [if_neg]
          simpa [debugId] using this
        · rfl
  | binOp _ _ h1 h2 =>
    exact .node (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide))
      rfl (fun st q _ _ => by
        rw [mappingKeys_other (by decide) (by decide)]; exact foldBinopIn_eq q _)
      (by rw [preE_plain (by decide)]; evs)
  | @return_ S P l value value' e1 _ h1 =>
    refine .node (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (fun st _ _ _ => by
      rw [mappingKeys_other (by decide) (by decide), postFold_other (by decide) (by decide)]; rfl) ?_
    have := preW_exit (g := g) (S := S) (l := l) g.en "return"
    unfold preE
    rw [show ((preW retImpl g.en .Return l S).map Ev.warn) = exitWarn g S "return" l from by
      rw [← this]; cases l <;> rfl]
    evs
  | @break_ S P fs l =>
    refine .flat rfl (fun st _ _ _ => by
      rw [mappingKeys_other (by decide) (by decide), postFold_other (by decide) (by decide)]) ?_
    have := preW_exit (g := g) (S := S) (l := l) g.en "break"
    unfold preE
    rw [show ((preW retImpl g.en .Break l S).map Ev.warn) = exitWarn g S "break" l from by
      rw [← this]; cases l <;> rfl]
    evs
  | @continue_ S P fs l =>
    refine .flat rfl (fun st _ _ _ => by
      rw [mappingKeys_other (by decide) (by decide), postFold_other (by decide) (by decide)]) ?_
    have := preW_exit (g := g) (S := S) (l := l) g.en "continue"
    unfold preE
    rw [show ((preW retImpl g.en .Continue l S).map Ev.warn) = exitWarn g S "continue" l from by
      rw [← this]; cases l <;> rfl]
    evs
  | @matchValue S P v v' l hv =>
    refine .flat rfl (fun st q f hf => ?_) (by rw [preE_plain (by decide), enterPart_yes rfl])
    simp only [astSize, astSize.sizeList] at hf
    rw [postFold_other (by decide) (by decide)]
    simp only [mappingKeys, foldMatchValue]
    rw [lit_fold hv st (f + 1) q.sc (by omega)]
    rfl
  | matchMapping hk _ h1 =>
    refine .node (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl
      (fun st q f hf => ?_) (by rw [preE_plain (by decide)]; evs)
    simp only [astSize, astSize.sizeList] at hf
    rw [postFold_other (by decide) (by decide)]
    simp only [List.set_cons_succ, List.set_cons_zero, mappingKeys]
    rw [litList_keys hk st q (f + 1) (by omega)]
  | boolOp _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | namedExpr _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | unaryOp _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | lambda _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | ifExp _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | dict _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | set _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | listComp _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | setComp _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | dictComp _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | generatorExp _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | await _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | yield _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | yieldFrom _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | compare _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | call _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | formattedValue _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | interpolation _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | joinedStr _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | templateStr _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | attrib _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | subscript _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | starred _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | slice _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | list _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | tuple _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | keyword _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | comprehension _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | arguments _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.fld h4 (.fld h5 (.fld h6 (.fld h7 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | arg h1 _ h1a =>
    exact .plain (by decide) (.ann h1 h1a (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | withitem _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | exceptHandler _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | matchCase _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | typeVar _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | paramSpec _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | typeVarTuple _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | functionDef _ _ _ _ h5 _ h1 h2 h3 h4 h5a =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.push (by decide) (.body h3 (.pop (by decide) (.fld h4 (.ann h5 h5a (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide))) rfl (by sz) (by decide))) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | asyncFunctionDef _ _ _ _ h5 _ h1 h2 h3 h4 h5a =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.push (by decide) (.body h3 (.pop (by decide) (.fld h4 (.ann h5 h5a (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide))) rfl (by sz) (by decide))) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | classDef _ _ _ _ _ h1 h2 h3 h4 h5 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.body h4 (.fld h5 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | delete _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | assign _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | augAssign _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | annAssign _ h2 _ _ h1 h2a h3 =>
    exact .plain (by decide) (.fld h1 (.ann h2 h2a (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | typeAlias _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | for_ _ _ _ _ h1 h2 h3 h4 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.push (by decide) (.fld h3 (.pop (by decide) (.fld h4 (.nil (by decide)) rfl (by sz) (by decide))) rfl (by sz) (by decide))) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | asyncFor _ _ _ _ h1 h2 h3 h4 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.push (by decide) (.fld h3 (.pop (by decide) (.fld h4 (.nil (by decide)) rfl (by sz) (by decide))) rfl (by sz) (by decide))) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | while_ _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.push (by decide) (.fld h2 (.pop (by decide) (.fld h3 (.nil (by decide)) rfl (by sz) (by decide))) rfl (by sz) (by decide))) rfl (by sz) (by decide)) rfl (by evs)
  | if_ _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | with_ _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | asyncWith _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | raise_ _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | try_ _ _ _ _ h1 h2 h3 h4 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.push (by decide) (.fld h4 (.pop (by decide) (.nil (by decide))) rfl (by sz) (by decide))) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | tryStar _ _ _ _ h1 h2 h3 h4 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.push (by decide) (.fld h4 (.pop (by decide) (.nil (by decide))) rfl (by sz) (by decide))) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | assert_ _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | expr _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | match_ _ _ h1 h2 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | matchSequence _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | matchClass _ _ _ h1 h2 h3 =>
    exact .plain (by decide) (.fld h1 (.fld h2 (.fld h3 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | matchAs _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)
  | matchOr _ h1 =>
    exact .plain (by decide) (.fld h1 (.nil (by decide)) rfl (by sz) (by decide)) rfl (by evs)

/-! ### Every tree of ASDL shape has a result -/

theorem wt_cons {n : String} {b : FieldBase} {q : FieldQuant} {r : List (String × FieldBase × FieldQuant)}
    {fs : List Ast} (h : okFields ((n, b, q) :: r) fs = true) :
    ∃ x xs, fs = x :: xs ∧ okField b q x = true ∧ okFields r xs = true := by
  cases fs with
  | nil => simp [okFields] at h
  | cons x xs =>
    simp only [okFields, Bool.and_eq_true] at h
    exact ⟨x, xs, rfl, h.1, h.2⟩

theorem wt_nil {fs : List Ast} (h : okFields [] fs = true) : fs = [] := by
  cases fs with
  | nil => rfl
  | cons => simp [okFields] at h

/-- The ASDL types that have a walker. -/
def walked : FieldBase → Bool
  | .stmt_ | .expr_ | .pattern_ | .keyword_ | .comprehension_ | .arguments_ | .arg_ | .withitem_
  | .excepthandler_ | .match_case_ | .type_param_ => true
  | _ => false

/-- The constructors a walker is called on. -/
def walkedCtor (c : Ctor) : Bool :=
  match c.asdlType? with
  | some b => walked b
  | none => false

theorem okField_one {b : FieldBase} {q : FieldQuant} {x : Ast} (h : okField b q x = true) :
    x = .null ∨ (∃ xs n, x = .seq xs ∧ okList b n xs = true) ∨ okOne b x = true := by
  cases x <;> simp_all [okField, okOne]
  rcases h with h | h
  · exact .inl h.2
  · exact .inr h.2

theorem okList_cons {b : FieldBase} {n : Bool} {x : Ast} {xs : List Ast} (h : okList b n (x :: xs) = true) :
    (x = .null ∨ okOne b x = true) ∧ okList b n xs = true := by
  cases x with
  | null =>
    simp only [okList, Bool.and_eq_true] at h
    exact ⟨.inl rfl, h.2⟩
  | _ =>
    simp only [okList, Bool.and_eq_true] at h
    exact ⟨.inr h.1, h.2⟩

theorem pre_seq {g : Cfg} {S : List Encl} {P : List Ctor} {xs : List Ast} {o : Ast} {ev : List Ev}
    (h : Pre g S P (.seq xs) o ev) : ∃ ys, o = .seq ys := by
  cases h with
  | nil => exact ⟨_, rfl⟩
  | cons => exact ⟨_, rfl⟩

theorem okList_bodyIn {opt : Int} {n : Bool} {xs : List Ast} (h : okList .stmt_ n xs = true) :
    okList .stmt_ n (bodyIn opt xs) = true := by
  unfold bodyIn
  split
  · rename_i hd
    split
    · rename_i c fs l
      have hl : l.isSome = true := by
        have hd := hd.1
        unfold startsWithDoc at hd
        split at hd
        · rename_i heq
          cases heq
          rcases (okList_cons h).1 with h1 | h1
          · cases h1
          · simp only [okOne, Bool.and_eq_true] at h1
            exact h1.2
        · cases hd
      cases l with
      | none => cases hl
      | some p => rfl
    · cases xs with
      | nil => exact h
      | cons x r => exact (okList_cons h).2
  · exact h

theorem asdlType_ident (c : Ctor) : (c.asdlType? == some .identifier) = false := by
  cases c <;> rfl

theorem okField_ident {x : Ast} (h : okField .identifier .one x = true) : ∃ s, x = .ident s := by
  cases x with
  | ident s => exact ⟨s, rfl⟩
  | node c fs l =>
    simp only [okField, asdlType_ident, Bool.false_and, Bool.and_false] at h
    cases h
  | _ => cases h

theorem okField_ctx {x : Ast} (h : okField .expr_context_ .one x = true) :
    ∃ c fs l, x = .node c fs l := by
  cases x with
  | node c fs l => exact ⟨c, fs, l, rfl⟩
  | _ => cases h

theorem litList_total (g : Cfg) : ∀ ks : List Ast, ∃ ks', LitList g ks ks'
  | [] => ⟨[], .nil⟩
  | k :: ks =>
    let ⟨k', h⟩ := lit_total g _ k (Nat.le_refl _)
    let ⟨ks', h'⟩ := litList_total g ks
    ⟨k' :: ks', .cons h h'⟩

/-- A result for every tree of ASDL shape. -/
def Has (g : Cfg) (x : Ast) : Prop :=
  ∀ (S : List Encl) (P : List Ctor), ∃ o ev, Pre g S P x o ev

set_option maxHeartbeats 1600000 in
theorem node_total (g : Cfg) (n : Nat) (ih : ∀ b x, walked b = true → okOne b x = true → astSize x ≤ n → Has g x)
    (b : FieldBase) (hb : walked b = true) (c : Ctor) (fs : List Ast) (l : Option Loc)
    (hc : c.asdlType? = some b) (h : okFields c.fields fs = true)
    (hN : astSize (.node c fs l) ≤ n + 1) (S : List Encl) (P : List Ctor) :
    ∃ o ev, Pre g S P (.node c fs l) o ev := by
  have kl : ∀ {b n'} (xs : List Ast), walked b = true → okList b n' xs = true →
      astSize.sizeList xs ≤ n → Has g (.seq xs) := by
    intro b n' xs hb
    induction xs with
    | nil => intro _ _ S P; exact ⟨_, _, .nil⟩
    | cons x xs hi =>
      intro hx hs S P
      simp only [astSize.sizeList] at hs
      obtain ⟨h1, h2⟩ := okList_cons hx
      obtain ⟨o2, e2, p2⟩ := hi h2 (by omega) S P
      obtain ⟨ys, rfl⟩ := pre_seq p2
      rcases h1 with rfl | h1
      · exact ⟨_, _, .cons .null p2⟩
      · obtain ⟨o1, e1, p1⟩ := ih b x hb h1 (by omega) S P
        exact ⟨_, _, .cons p1 p2⟩
  have k : ∀ {b q x}, walked b = true → okField b q x = true → astSize x ≤ n → Has g x := by
    intro b q x hb hx hs
    rcases okField_one hx with rfl | ⟨xs, m, rfl, h⟩ | h
    · exact fun S P => ⟨_, _, .null⟩
    · exact kl xs hb h (by simp only [astSize] at hs; omega)
    · exact ih b x hb h hs
  have kb : ∀ {x}, okField .stmt_ .seq x = true → astSize x ≤ n → ∀ (S : List Encl) (P : List Ctor),
      ∃ xs, x = .seq xs ∧ ∃ xs' e, Pre g S P (.seq (bodyIn g.opt xs)) (.seq xs') e := by
    intro x hx hs S P
    cases x <;> simp [okField] at hx
    rename_i xs
    have := sizeList_bodyIn g.opt xs
    simp only [astSize] at hs
    obtain ⟨o, e, p⟩ := kl (bodyIn g.opt xs) rfl (okList_bodyIn hx) (by omega) S P
    obtain ⟨ys, rfl⟩ := pre_seq p
    exact ⟨xs, rfl, ys, e, p⟩
  have ka : ∀ {b q x}, walked b = true → okField b q x = true → astSize x ≤ n →
      ∀ (S : List Encl) (P : List Ctor), ∃ x' e, (g.fut = true → x' = x ∧ e = []) ∧
        (g.fut = false → Pre g S P x x' e) := by
    intro b q x hb hx hs S P
    cases hf : g.fut with
    | true => exact ⟨x, [], fun _ => ⟨rfl, rfl⟩, fun h => (by cases h)⟩
    | false =>
      obtain ⟨o, e, p⟩ := k hb hx hs S P
      exact ⟨o, e, fun h => (by cases h), fun _ => p⟩
  have hw : walkedCtor c = true := by simp [walkedCtor, hc, hb]
  clear ih kl hc
  cases c with
  | BoolOp =>
    obtain ⟨op, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨values, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨values', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h1' (by sz) S (.BoolOp :: P)
    exact ⟨_, _, .boolOp h1⟩
  | NamedExpr =>
    obtain ⟨target, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨value, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.NamedExpr :: P)
    exact ⟨_, _, .namedExpr h1⟩
  | BinOp =>
    obtain ⟨left, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨op, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨right, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨left', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.BinOp :: P)
    obtain ⟨right', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h2' (by sz) S (.BinOp :: P)
    exact ⟨_, _, .binOp h1 h2⟩
  | UnaryOp =>
    obtain ⟨op, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨operand, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨operand', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.UnaryOp :: P)
    exact ⟨_, _, .unaryOp h1⟩
  | Lambda =>
    obtain ⟨args, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨args', e1, h1⟩ := k (b := .arguments_) (q := .one) rfl h0' (by sz) S (.Lambda :: P)
    obtain ⟨body', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.Lambda :: P)
    exact ⟨_, _, .lambda h1 h2⟩
  | IfExp =>
    obtain ⟨test, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨orelse, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨test', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.IfExp :: P)
    obtain ⟨body', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.IfExp :: P)
    obtain ⟨orelse', e3, h3⟩ := k (b := .expr_) (q := .one) rfl h2' (by sz) S (.IfExp :: P)
    exact ⟨_, _, .ifExp h1 h2 h3⟩
  | Dict =>
    obtain ⟨keys, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨values, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨keys', e1, h1⟩ := k (b := .expr_) (q := .optSeq) rfl h0' (by sz) S (.Dict :: P)
    obtain ⟨values', e2, h2⟩ := k (b := .expr_) (q := .seq) rfl h1' (by sz) S (.Dict :: P)
    exact ⟨_, _, .dict h1 h2⟩
  | Set =>
    obtain ⟨elts, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨elts', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h0' (by sz) S (.Set :: P)
    exact ⟨_, _, .set h1⟩
  | ListComp =>
    obtain ⟨elt, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨gens, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨elt', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.ListComp :: P)
    obtain ⟨gens', e2, h2⟩ := k (b := .comprehension_) (q := .seq) rfl h1' (by sz) S (.ListComp :: P)
    exact ⟨_, _, .listComp h1 h2⟩
  | SetComp =>
    obtain ⟨elt, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨gens, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨elt', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.SetComp :: P)
    obtain ⟨gens', e2, h2⟩ := k (b := .comprehension_) (q := .seq) rfl h1' (by sz) S (.SetComp :: P)
    exact ⟨_, _, .setComp h1 h2⟩
  | DictComp =>
    obtain ⟨key, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨value, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨gens, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨key', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.DictComp :: P)
    obtain ⟨value', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.DictComp :: P)
    obtain ⟨gens', e3, h3⟩ := k (b := .comprehension_) (q := .seq) rfl h2' (by sz) S (.DictComp :: P)
    exact ⟨_, _, .dictComp h1 h2 h3⟩
  | GeneratorExp =>
    obtain ⟨elt, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨gens, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨elt', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.GeneratorExp :: P)
    obtain ⟨gens', e2, h2⟩ := k (b := .comprehension_) (q := .seq) rfl h1' (by sz) S (.GeneratorExp :: P)
    exact ⟨_, _, .generatorExp h1 h2⟩
  | Await =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Await :: P)
    exact ⟨_, _, .await h1⟩
  | Yield =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h0' (by sz) S (.Yield :: P)
    exact ⟨_, _, .yield h1⟩
  | YieldFrom =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.YieldFrom :: P)
    exact ⟨_, _, .yieldFrom h1⟩
  | Compare =>
    obtain ⟨left, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨ops, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨comps, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨left', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Compare :: P)
    obtain ⟨comps', e2, h2⟩ := k (b := .expr_) (q := .seq) rfl h2' (by sz) S (.Compare :: P)
    exact ⟨_, _, .compare h1 h2⟩
  | Call =>
    obtain ⟨func, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨args, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨keywords, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨func', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Call :: P)
    obtain ⟨args', e2, h2⟩ := k (b := .expr_) (q := .seq) rfl h1' (by sz) S (.Call :: P)
    obtain ⟨keywords', e3, h3⟩ := k (b := .keyword_) (q := .seq) rfl h2' (by sz) S (.Call :: P)
    exact ⟨_, _, .call h1 h2 h3⟩
  | FormattedValue =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨conv, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨spec, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.FormattedValue :: P)
    obtain ⟨spec', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h2' (by sz) S (.FormattedValue :: P)
    exact ⟨_, _, .formattedValue h1 h2⟩
  | Interpolation =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨str, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨conv, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨spec, _, rfl, h3', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Interpolation :: P)
    obtain ⟨spec', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h3' (by sz) S (.Interpolation :: P)
    exact ⟨_, _, .interpolation h1 h2⟩
  | JoinedStr =>
    obtain ⟨values, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨values', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h0' (by sz) S (.JoinedStr :: P)
    exact ⟨_, _, .joinedStr h1⟩
  | TemplateStr =>
    obtain ⟨values, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨values', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h0' (by sz) S (.TemplateStr :: P)
    exact ⟨_, _, .templateStr h1⟩
  | Attribute =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨attr, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨ctx, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Attribute :: P)
    exact ⟨_, _, .attrib h1⟩
  | Subscript =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨slice, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨ctx, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Subscript :: P)
    obtain ⟨slice', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.Subscript :: P)
    exact ⟨_, _, .subscript h1 h2⟩
  | Starred =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨ctx, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Starred :: P)
    exact ⟨_, _, .starred h1⟩
  | Slice =>
    obtain ⟨lower, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨upper, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨step, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨lower', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h0' (by sz) S (.Slice :: P)
    obtain ⟨upper', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.Slice :: P)
    obtain ⟨step', e3, h3⟩ := k (b := .expr_) (q := .opt) rfl h2' (by sz) S (.Slice :: P)
    exact ⟨_, _, .slice h1 h2 h3⟩
  | List =>
    obtain ⟨elts, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨ctx, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨elts', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h0' (by sz) S (.List :: P)
    exact ⟨_, _, .list h1⟩
  | Tuple =>
    obtain ⟨elts, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨ctx, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨elts', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h0' (by sz) S (.Tuple :: P)
    exact ⟨_, _, .tuple h1⟩
  | keyword_ =>
    obtain ⟨arg, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨value, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.keyword_ :: P)
    exact ⟨_, _, .keyword h1⟩
  | comprehension_ =>
    obtain ⟨target, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨iter, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨ifs, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨isAsync, _, rfl, h3', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨target', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.comprehension_ :: P)
    obtain ⟨iter', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.comprehension_ :: P)
    obtain ⟨ifs', e3, h3⟩ := k (b := .expr_) (q := .seq) rfl h2' (by sz) S (.comprehension_ :: P)
    exact ⟨_, _, .comprehension h1 h2 h3⟩
  | arguments_ =>
    obtain ⟨posonly, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨args, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨vararg, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨kwonly, _, rfl, h3', h⟩ := wt_cons h
    obtain ⟨kwDefaults, _, rfl, h4', h⟩ := wt_cons h
    obtain ⟨kwarg, _, rfl, h5', h⟩ := wt_cons h
    obtain ⟨defaults, _, rfl, h6', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨posonly', e1, h1⟩ := k (b := .arg_) (q := .seq) rfl h0' (by sz) S (.arguments_ :: P)
    obtain ⟨args', e2, h2⟩ := k (b := .arg_) (q := .seq) rfl h1' (by sz) S (.arguments_ :: P)
    obtain ⟨vararg', e3, h3⟩ := k (b := .arg_) (q := .opt) rfl h2' (by sz) S (.arguments_ :: P)
    obtain ⟨kwonly', e4, h4⟩ := k (b := .arg_) (q := .seq) rfl h3' (by sz) S (.arguments_ :: P)
    obtain ⟨kwDefaults', e5, h5⟩ := k (b := .expr_) (q := .optSeq) rfl h4' (by sz) S (.arguments_ :: P)
    obtain ⟨kwarg', e6, h6⟩ := k (b := .arg_) (q := .opt) rfl h5' (by sz) S (.arguments_ :: P)
    obtain ⟨defaults', e7, h7⟩ := k (b := .expr_) (q := .seq) rfl h6' (by sz) S (.arguments_ :: P)
    exact ⟨_, _, .arguments h1 h2 h3 h4 h5 h6 h7⟩
  | arg_ =>
    obtain ⟨arg, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨annotation, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨annotation', e1, h1, h1a⟩ := ka (b := .expr_) (q := .opt) rfl h1' (by sz) S (.arg_ :: P)
    exact ⟨_, _, .arg h1 h1a⟩
  | withitem_ =>
    obtain ⟨ctxExpr, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨vars, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨ctxExpr', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.withitem_ :: P)
    obtain ⟨vars', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.withitem_ :: P)
    exact ⟨_, _, .withitem h1 h2⟩
  | ExceptHandler =>
    obtain ⟨typ, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨name, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨typ', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h0' (by sz) S (.ExceptHandler :: P)
    obtain ⟨body', e2, h2⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) S (.ExceptHandler :: P)
    exact ⟨_, _, .exceptHandler h1 h2⟩
  | match_case_ =>
    obtain ⟨pattern, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨guard, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨pattern', e1, h1⟩ := k (b := .pattern_) (q := .one) rfl h0' (by sz) S (.match_case_ :: P)
    obtain ⟨guard', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.match_case_ :: P)
    obtain ⟨body', e3, h3⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) S (.match_case_ :: P)
    exact ⟨_, _, .matchCase h1 h2 h3⟩
  | TypeVar =>
    obtain ⟨name, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨bound, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨default, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨bound', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.TypeVar :: P)
    obtain ⟨default', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h2' (by sz) S (.TypeVar :: P)
    exact ⟨_, _, .typeVar h1 h2⟩
  | ParamSpec =>
    obtain ⟨name, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨default, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨default', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.ParamSpec :: P)
    exact ⟨_, _, .paramSpec h1⟩
  | TypeVarTuple =>
    obtain ⟨name, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨default, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨default', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.TypeVarTuple :: P)
    exact ⟨_, _, .typeVarTuple h1⟩
  | FunctionDef =>
    obtain ⟨name, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨args, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨decorators, _, rfl, h3', h⟩ := wt_cons h
    obtain ⟨returns, _, rfl, h4', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h5', h⟩ := wt_cons h
    obtain ⟨params, _, rfl, h6', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨params', e1, h1⟩ := k (b := .type_param_) (q := .seq) rfl h6' (by sz) S (.FunctionDef :: P)
    obtain ⟨args', e2, h2⟩ := k (b := .arguments_) (q := .one) rfl h1' (by sz) S (.FunctionDef :: P)
    obtain ⟨body, rfl, body', e3, h3⟩ := kb h2' (by sz) (.func :: S) (.FunctionDef :: P)
    obtain ⟨decorators', e4, h4⟩ := k (b := .expr_) (q := .seq) rfl h3' (by sz) S (.FunctionDef :: P)
    obtain ⟨returns', e5, h5, h5a⟩ := ka (b := .expr_) (q := .opt) rfl h4' (by sz) S (.FunctionDef :: P)
    exact ⟨_, _, .functionDef h1 h2 h3 h4 h5 h5a⟩
  | AsyncFunctionDef =>
    obtain ⟨name, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨args, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨decorators, _, rfl, h3', h⟩ := wt_cons h
    obtain ⟨returns, _, rfl, h4', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h5', h⟩ := wt_cons h
    obtain ⟨params, _, rfl, h6', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨params', e1, h1⟩ := k (b := .type_param_) (q := .seq) rfl h6' (by sz) S (.AsyncFunctionDef :: P)
    obtain ⟨args', e2, h2⟩ := k (b := .arguments_) (q := .one) rfl h1' (by sz) S (.AsyncFunctionDef :: P)
    obtain ⟨body, rfl, body', e3, h3⟩ := kb h2' (by sz) (.func :: S) (.AsyncFunctionDef :: P)
    obtain ⟨decorators', e4, h4⟩ := k (b := .expr_) (q := .seq) rfl h3' (by sz) S (.AsyncFunctionDef :: P)
    obtain ⟨returns', e5, h5, h5a⟩ := ka (b := .expr_) (q := .opt) rfl h4' (by sz) S (.AsyncFunctionDef :: P)
    exact ⟨_, _, .asyncFunctionDef h1 h2 h3 h4 h5 h5a⟩
  | ClassDef =>
    obtain ⟨name, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨bases, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨keywords, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h3', h⟩ := wt_cons h
    obtain ⟨decorators, _, rfl, h4', h⟩ := wt_cons h
    obtain ⟨params, _, rfl, h5', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨params', e1, h1⟩ := k (b := .type_param_) (q := .seq) rfl h5' (by sz) S (.ClassDef :: P)
    obtain ⟨bases', e2, h2⟩ := k (b := .expr_) (q := .seq) rfl h1' (by sz) S (.ClassDef :: P)
    obtain ⟨keywords', e3, h3⟩ := k (b := .keyword_) (q := .seq) rfl h2' (by sz) S (.ClassDef :: P)
    obtain ⟨body, rfl, body', e4, h4⟩ := kb h3' (by sz) S (.ClassDef :: P)
    obtain ⟨decorators', e5, h5⟩ := k (b := .expr_) (q := .seq) rfl h4' (by sz) S (.ClassDef :: P)
    exact ⟨_, _, .classDef h1 h2 h3 h4 h5⟩
  | Return =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h0' (by sz) S (.Return :: P)
    exact ⟨_, _, .return_ h1⟩
  | Delete =>
    obtain ⟨targets, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨targets', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h0' (by sz) S (.Delete :: P)
    exact ⟨_, _, .delete h1⟩
  | Assign =>
    obtain ⟨targets, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨value, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨targets', e1, h1⟩ := k (b := .expr_) (q := .seq) rfl h0' (by sz) S (.Assign :: P)
    obtain ⟨value', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.Assign :: P)
    exact ⟨_, _, .assign h1 h2⟩
  | AugAssign =>
    obtain ⟨target, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨op, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨value, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨target', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.AugAssign :: P)
    obtain ⟨value', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h2' (by sz) S (.AugAssign :: P)
    exact ⟨_, _, .augAssign h1 h2⟩
  | AnnAssign =>
    obtain ⟨target, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨annotation, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨value, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨simple, _, rfl, h3', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨target', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.AnnAssign :: P)
    obtain ⟨annotation', e2, h2, h2a⟩ := ka (b := .expr_) (q := .one) rfl h1' (by sz) S (.AnnAssign :: P)
    obtain ⟨value', e3, h3⟩ := k (b := .expr_) (q := .opt) rfl h2' (by sz) S (.AnnAssign :: P)
    exact ⟨_, _, .annAssign h1 h2 h2a h3⟩
  | TypeAlias =>
    obtain ⟨name, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨params, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨value, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨name', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.TypeAlias :: P)
    obtain ⟨params', e2, h2⟩ := k (b := .type_param_) (q := .seq) rfl h1' (by sz) S (.TypeAlias :: P)
    obtain ⟨value', e3, h3⟩ := k (b := .expr_) (q := .one) rfl h2' (by sz) S (.TypeAlias :: P)
    exact ⟨_, _, .typeAlias h1 h2 h3⟩
  | For =>
    obtain ⟨target, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨iter, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨orelse, _, rfl, h3', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h4', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨target', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.For :: P)
    obtain ⟨iter', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.For :: P)
    obtain ⟨body', e3, h3⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) (.loop :: S) (.For :: P)
    obtain ⟨orelse', e4, h4⟩ := k (b := .stmt_) (q := .seq) rfl h3' (by sz) S (.For :: P)
    exact ⟨_, _, .for_ h1 h2 h3 h4⟩
  | AsyncFor =>
    obtain ⟨target, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨iter, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨orelse, _, rfl, h3', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h4', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨target', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.AsyncFor :: P)
    obtain ⟨iter', e2, h2⟩ := k (b := .expr_) (q := .one) rfl h1' (by sz) S (.AsyncFor :: P)
    obtain ⟨body', e3, h3⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) (.loop :: S) (.AsyncFor :: P)
    obtain ⟨orelse', e4, h4⟩ := k (b := .stmt_) (q := .seq) rfl h3' (by sz) S (.AsyncFor :: P)
    exact ⟨_, _, .asyncFor h1 h2 h3 h4⟩
  | While =>
    obtain ⟨test, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨orelse, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨test', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.While :: P)
    obtain ⟨body', e2, h2⟩ := k (b := .stmt_) (q := .seq) rfl h1' (by sz) (.loop :: S) (.While :: P)
    obtain ⟨orelse', e3, h3⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) S (.While :: P)
    exact ⟨_, _, .while_ h1 h2 h3⟩
  | If =>
    obtain ⟨test, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨orelse, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨test', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.If :: P)
    obtain ⟨body', e2, h2⟩ := k (b := .stmt_) (q := .seq) rfl h1' (by sz) S (.If :: P)
    obtain ⟨orelse', e3, h3⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) S (.If :: P)
    exact ⟨_, _, .if_ h1 h2 h3⟩
  | With =>
    obtain ⟨items, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨items', e1, h1⟩ := k (b := .withitem_) (q := .seq) rfl h0' (by sz) S (.With :: P)
    obtain ⟨body', e2, h2⟩ := k (b := .stmt_) (q := .seq) rfl h1' (by sz) S (.With :: P)
    exact ⟨_, _, .with_ h1 h2⟩
  | AsyncWith =>
    obtain ⟨items, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨body, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨comment, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨items', e1, h1⟩ := k (b := .withitem_) (q := .seq) rfl h0' (by sz) S (.AsyncWith :: P)
    obtain ⟨body', e2, h2⟩ := k (b := .stmt_) (q := .seq) rfl h1' (by sz) S (.AsyncWith :: P)
    exact ⟨_, _, .asyncWith h1 h2⟩
  | Raise =>
    obtain ⟨exc, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨cause, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨exc', e1, h1⟩ := k (b := .expr_) (q := .opt) rfl h0' (by sz) S (.Raise :: P)
    obtain ⟨cause', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.Raise :: P)
    exact ⟨_, _, .raise_ h1 h2⟩
  | Try =>
    obtain ⟨body, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨handlers, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨orelse, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨final, _, rfl, h3', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨body', e1, h1⟩ := k (b := .stmt_) (q := .seq) rfl h0' (by sz) S (.Try :: P)
    obtain ⟨handlers', e2, h2⟩ := k (b := .excepthandler_) (q := .seq) rfl h1' (by sz) S (.Try :: P)
    obtain ⟨orelse', e3, h3⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) S (.Try :: P)
    obtain ⟨final', e4, h4⟩ := k (b := .stmt_) (q := .seq) rfl h3' (by sz) (.fin :: S) (.Try :: P)
    exact ⟨_, _, .try_ h1 h2 h3 h4⟩
  | TryStar =>
    obtain ⟨body, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨handlers, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨orelse, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨final, _, rfl, h3', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨body', e1, h1⟩ := k (b := .stmt_) (q := .seq) rfl h0' (by sz) S (.TryStar :: P)
    obtain ⟨handlers', e2, h2⟩ := k (b := .excepthandler_) (q := .seq) rfl h1' (by sz) S (.TryStar :: P)
    obtain ⟨orelse', e3, h3⟩ := k (b := .stmt_) (q := .seq) rfl h2' (by sz) S (.TryStar :: P)
    obtain ⟨final', e4, h4⟩ := k (b := .stmt_) (q := .seq) rfl h3' (by sz) (.fin :: S) (.TryStar :: P)
    exact ⟨_, _, .tryStar h1 h2 h3 h4⟩
  | Assert =>
    obtain ⟨test, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨msg, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨test', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Assert :: P)
    obtain ⟨msg', e2, h2⟩ := k (b := .expr_) (q := .opt) rfl h1' (by sz) S (.Assert :: P)
    exact ⟨_, _, .assert_ h1 h2⟩
  | Expr =>
    obtain ⟨value, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨value', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Expr :: P)
    exact ⟨_, _, .expr h1⟩
  | Match =>
    obtain ⟨subject, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨cases, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨subject', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.Match :: P)
    obtain ⟨cases', e2, h2⟩ := k (b := .match_case_) (q := .seq) rfl h1' (by sz) S (.Match :: P)
    exact ⟨_, _, .match_ h1 h2⟩
  | MatchSequence =>
    obtain ⟨patterns, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨patterns', e1, h1⟩ := k (b := .pattern_) (q := .seq) rfl h0' (by sz) S (.MatchSequence :: P)
    exact ⟨_, _, .matchSequence h1⟩
  | MatchClass =>
    obtain ⟨cls, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨patterns, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨attrs, _, rfl, h2', h⟩ := wt_cons h
    obtain ⟨kwPatterns, _, rfl, h3', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨cls', e1, h1⟩ := k (b := .expr_) (q := .one) rfl h0' (by sz) S (.MatchClass :: P)
    obtain ⟨patterns', e2, h2⟩ := k (b := .pattern_) (q := .seq) rfl h1' (by sz) S (.MatchClass :: P)
    obtain ⟨kwPatterns', e3, h3⟩ := k (b := .pattern_) (q := .seq) rfl h3' (by sz) S (.MatchClass :: P)
    exact ⟨_, _, .matchClass h1 h2 h3⟩
  | MatchAs =>
    obtain ⟨pattern, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨name, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨pattern', e1, h1⟩ := k (b := .pattern_) (q := .opt) rfl h0' (by sz) S (.MatchAs :: P)
    exact ⟨_, _, .matchAs h1⟩
  | MatchOr =>
    obtain ⟨patterns, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨patterns', e1, h1⟩ := k (b := .pattern_) (q := .seq) rfl h0' (by sz) S (.MatchOr :: P)
    exact ⟨_, _, .matchOr h1⟩
  | Constant => exact ⟨_, _, .leaf rfl⟩
  | Import => exact ⟨_, _, .leaf rfl⟩
  | ImportFrom => exact ⟨_, _, .leaf rfl⟩
  | Global => exact ⟨_, _, .leaf rfl⟩
  | Nonlocal => exact ⟨_, _, .leaf rfl⟩
  | Pass => exact ⟨_, _, .leaf rfl⟩
  | MatchSingleton => exact ⟨_, _, .leaf rfl⟩
  | MatchStar => exact ⟨_, _, .leaf rfl⟩
  | Break => exact ⟨_, _, .break_⟩
  | Continue => exact ⟨_, _, .continue_⟩
  | Name =>
    obtain ⟨id, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨ctx, _, rfl, h1', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨id, rfl⟩ := okField_ident h0'
    obtain ⟨ctx, cf, cl, rfl⟩ := okField_ctx h1'
    by_cases hs : g.syn = true
    · exact ⟨_, _, .name (.inl hs)⟩
    · by_cases hd : isDebugName id ctx = true
      · exact ⟨_, _, .debug (by simpa using hs) hd⟩
      · exact ⟨_, _, .name (.inr (by simpa using hd))⟩
  | MatchValue =>
    obtain ⟨v, _, rfl, h0', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    obtain ⟨v', hv⟩ := lit_total g _ v (Nat.le_refl _)
    exact ⟨_, _, .matchValue hv⟩
  | MatchMapping =>
    obtain ⟨keys, _, rfl, h0', h⟩ := wt_cons h
    obtain ⟨patterns, _, rfl, h1', h⟩ := wt_cons h
    obtain ⟨rest, _, rfl, h2', h⟩ := wt_cons h
    obtain rfl := wt_nil h
    cases keys <;> simp [okField] at h0'
    rename_i keys
    obtain ⟨keys', hk⟩ := litList_total g keys
    obtain ⟨patterns', e1, h1⟩ := k (b := .pattern_) (q := .seq) rfl h1' (by sz) S (.MatchMapping :: P)
    exact ⟨_, _, .matchMapping hk h1⟩
  | _ => cases hw

theorem pre_total (g : Cfg) : ∀ (n : Nat) (b : FieldBase) (x : Ast), walked b = true → okOne b x = true →
    astSize x ≤ n → Has g x
  | 0, _, x, _, _, hs => by have := astSize_pos x; omega
  | n + 1, b, x, hb, hx, hs => by
    intro S P
    cases x with
    | node c fs l =>
      simp only [okOne, Bool.and_eq_true, beq_iff_eq] at hx
      exact node_total g n (pre_total g n) b hb c fs l hx.1.1 hx.1.2 hs S P
    | ident _ => cases b <;> simp_all [okOne, walked]
    | str _ => cases b <;> simp_all [okOne, walked]
    | int _ => cases b <;> simp_all [okOne, walked]
    | const _ => cases b <;> simp_all [okOne, walked]
    | null => simp [okOne] at hx
    | seq _ => simp [okOne] at hx
    | tok _ => simp [okOne] at hx

/-! ### One result, and the walkers compute it -/

/-- `Pre` has at most one result. -/
theorem pre_unique {g : Cfg} {S : List Encl} {P : List Ctor} {e o1 o2 : Ast} {ev1 ev2 : List Ev}
    (h1 : Pre g S P e o1 ev1) (h2 : Pre g S P e o2 ev2) : o1 = o2 ∧ ev1 = ev2 := by
  obtain ⟨a1, _, a3⟩ := pre_foldsTo h1 _ (Nat.le_refl _)
  obtain ⟨b1, _, b3⟩ := pre_foldsTo h2 _ (Nat.le_refl _)
  have q : QuietRun g (preprocessInit g.opt g.fut g.syn false (fun _ _ => .ok) (fun _ => none)) :=
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  exact ⟨(a1 _ q).1.symm.trans (b1 _ q).1, a3.symm.trans b3⟩

/-- A walker `F` (on fuel) does what `Pre` says, for a tree of ASDL type `b`, in any state in which no
exception is set: whatever the optimize level, mode, future flag, warning switch, warnings machinery
(`warnHook`) and C stack (`recHook`).

* `Pre` has a result, and only one: the tree `out` and the steps `ev`.
* The steps are handed over in order until one raises (`emitAll`): that fixes the warnings made and
  the exception left set.
* The walker returns 0 exactly when an exception is set, and otherwise the tree is `out`.
* The contexts and enclosing nodes are the ones before the call; the model has fuel to spare.

Hypotheses are the ASDL shape (`okOne`; every tree out of the parser or `ast.compile` has it) and the
invariants of `_PyASTPreprocessState`: the array holds the contexts `S` (`Rep`), no exception is set. -/
def WalksAs (F : Nat → Ast → FM Ast) (b : FieldBase) : Prop :=
  ∀ (e : Ast) (st : PState) (S : List Encl) (f : Nat), okOne b e = true → 8 * astSize e ≤ f →
    Rep st S → st.stop = false → st.err = none → st.fuelOut = false →
    ∃ out ev, Pre (cfgOf st) S st.path e out ev ∧
      (∀ o v, Pre (cfgOf st) S st.path e o v → o = out ∧ v = ev) ∧
      ((F f e st).2.warnings, (F f e st).2.err) = emitAll st.warnHook st.recHook (st.warnings, none) ev ∧
      (F f e st).2.stop = (F f e st).2.err.isSome ∧
      ((F f e st).2.stop = false → (F f e st).1 = out) ∧
      Rep (F f e st).2 S ∧ (F f e st).2.path = st.path ∧ (F f e st).2.fuelOut = false

/-- `astfold_expr`, `astfold_stmt`, `astfold_pattern`, `astfold_type_param`, `astfold_arguments`,
`astfold_arg`, `astfold_keyword`, `astfold_comprehension`, `astfold_withitem`,
`astfold_excepthandler` and `astfold_match_case`, each on its own type. -/
def WalkersExact : Prop := ∀ b, walked b = true → WalksAs fold b

theorem walkersExact_proven : WalkersExact := by
  intro b hb e st S f he hf hr hst herr hfu
  obtain ⟨out, ev, p⟩ := pre_total (cfgOf st) _ b e hb he (Nat.le_refl _) S st.path
  obtain ⟨a1, a2, a3⟩ := pre_foldsTo p f hf
  have fu := (a2 st ⟨rfl, rfl, hfu⟩).fu
  have hi : Inv st := by unfold Inv; rw [hst, herr]; rfl
  obtain ⟨r1, i1, p1, o1⟩ := (cf_all f).1 e st S hr hi fu
  refine ⟨out, ev, p, fun o v h => pre_unique h p, ?_, i1, fun hs => ?_, r1, p1, fu⟩
  · unfold Out at o1
    rw [herr] at o1
    rw [o1]
    exact congrArg _ a3
  · have q : QuietRun (cfgOf st) { st with enableWarnings := false, recHook := fun _ => none } :=
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, hst⟩
    have t := (q_all f).1 e st { st with enableWarnings := false, recHook := fun _ => none }
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, hst⟩ hs
    rw [← t.1]
    exact (a1 _ q).1

/-- `_PyAST_Preprocess` and `astfold_mod` with `astfold_body`: for every module of ASDL shape there is
exactly one result `out` and one list of steps `ev` under `PreMod`; the warnings are those of the steps
up to the first that raises, that exception is the outcome, and with none the outcome is `out`. -/
def ModuleAs (F : Ast → Int → Bool → Bool → Bool → (List Warn → Warn → WarnRes) →
    (List Ctor → Option PyExc) → Except PreErr Ast × List Warn) : Prop :=
  ∀ (m : Ast) (opt : Int) (fut syn en : Bool) (hook : List Warn → Warn → WarnRes)
    (rec : List Ctor → Option PyExc), okOne .mod_ m = true →
    ∃ out ev, PreMod ⟨opt, fut, syn, en⟩ m out ev ∧
      (∀ o v, PreMod ⟨opt, fut, syn, en⟩ m o v → o = out ∧ v = ev) ∧
      F m opt fut syn en hook rec =
        (match (emitAll hook rec ([], none) ev).2 with
          | some x => .error x
          | none => .ok out,
         (emitAll hook rec ([], none) ev).1.reverse)

def ModuleExact : Prop := ModuleAs pyASTPreprocess

/-- What `PreMod` says of the fuelled walk. -/
theorem preMod_foldMod {g : Cfg} {m o : Ast} {ev : List Ev} (h : PreMod g m o ev) (f : Nat)
    (hf : 8 * astSize m ≤ f) :
    (∀ st, QuietRun g st → (foldMod f m st).1 = o) ∧
    (∀ st, Fueled g st → Fueled g (foldMod f m st).2) ∧
    wMod retImpl g.en g.opt g.fut f m = ev := by
  cases h with
  | module p =>
    simp only [astSize, astSize.sizeList] at hf
    obtain ⟨a1, a2, a3⟩ := foldBody_of (pre_foldsTo p) f (by simp only [astSize]; omega)
    refine ⟨fun st q => ?_, fun st h => a2 st h, a3⟩
    simp only [foldMod, seqL]
    rw [(a1 st q).1]
  | interactive p =>
    simp only [astSize, astSize.sizeList] at hf
    obtain ⟨a1, a2, a3⟩ := pre_foldsTo p (f + 1) (by simp only [astSize]; omega)
    refine ⟨fun st q => ?_, fun st h => a2 st h, a3⟩
    have t := (a1 st q).1
    simp only [fold] at t
    simp only [foldMod, seqL]
    rw [t]
  | expression p =>
    simp only [astSize, astSize.sizeList] at hf
    obtain ⟨a1, a2, a3⟩ := pre_foldsTo p f (by omega)
    refine ⟨fun st q => ?_, fun st h => a2 st h, a3⟩
    simp only [foldMod]
    rw [(a1 st q).1]
  | functionType => exact ⟨fun st q => rfl, fun st h => h, rfl⟩

theorem okList_total {g : Cfg} {b : FieldBase} (hb : walked b = true) (n : Bool) :
    ∀ xs : List Ast, okList b n xs = true → ∀ S P, ∃ ys ev, Pre g S P (.seq xs) (.seq ys) ev
  | [], _, _, _ => ⟨_, _, .nil⟩
  | x :: xs, h, S, P => by
    obtain ⟨h1, h2⟩ := okList_cons h
    obtain ⟨ys, e2, p2⟩ := okList_total hb n xs h2 S P
    rcases h1 with rfl | h1
    · exact ⟨_, _, .cons .null p2⟩
    · obtain ⟨o, e, p⟩ := pre_total g _ b x hb h1 (Nat.le_refl _) S P
      exact ⟨_, _, .cons p p2⟩

theorem preMod_total (g : Cfg) (m : Ast) (h : okOne .mod_ m = true) : ∃ o ev, PreMod g m o ev := by
  cases m with
  | node c fs l =>
    simp only [okOne, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hc, h⟩, _⟩ := h
    have hm : c = .Module ∨ c = .Interactive ∨ c = .Expression ∨ c = .FunctionType := by
      revert hc; cases c <;> decide
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨body, _, rfl, h0, h⟩ := wt_cons h
      obtain ⟨ign, _, rfl, h1, h⟩ := wt_cons h
      obtain rfl := wt_nil h
      cases body <;> simp [okField] at h0
      obtain ⟨ys, ev, p⟩ := okList_total (g := g) (b := .stmt_) rfl false _
        (okList_bodyIn (opt := g.opt) h0) [] []
      exact ⟨_, _, .module p⟩
    · obtain ⟨body, _, rfl, h0, h⟩ := wt_cons h
      obtain rfl := wt_nil h
      cases body <;> simp [okField] at h0
      obtain ⟨ys, ev, p⟩ := okList_total (g := g) (b := .stmt_) rfl false _ h0 [] []
      exact ⟨_, _, .interactive p⟩
    · obtain ⟨body, _, rfl, h0, h⟩ := wt_cons h
      obtain rfl := wt_nil h
      rcases okField_one h0 with rfl | ⟨xs, n, rfl, _⟩ | h1
      · simp [okField] at h0
      · simp [okField] at h0
      · obtain ⟨o, e, p⟩ := pre_total g _ .expr_ body rfl h1 (Nat.le_refl _) [] []
        exact ⟨_, _, .expression p⟩
    · exact ⟨_, _, .functionType⟩
  | _ => simp [okOne] at h

theorem moduleExact_proven : ModuleExact := by
  intro m opt fut syn en hook rec hm
  obtain ⟨out, ev, p⟩ := preMod_total ⟨opt, fut, syn, en⟩ m hm
  refine ⟨out, ev, p, fun o v h => ?_, ?_⟩
  · obtain ⟨a1, _, a3⟩ := preMod_foldMod h _ (Nat.le_refl _)
    obtain ⟨b1, _, b3⟩ := preMod_foldMod p _ (Nat.le_refl _)
    have q : QuietRun ⟨opt, fut, syn, en⟩
        (preprocessInit opt fut syn false (fun _ _ => .ok) (fun _ => none)) :=
      ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
    exact ⟨(a1 _ q).symm.trans (b1 _ q), a3.symm.trans b3⟩
  · obtain ⟨b1, b2, b3⟩ := preMod_foldMod p (8 * astSize m + 64) (by omega)
    have fu := (b2 (preprocessInit opt fut syn en hook rec) ⟨rfl, rfl, rfl⟩).fu
    obtain ⟨iF, o⟩ := mod_out (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)
      ⟨rfl, fun k hk => by simp at hk⟩ rfl rfl fu
    have o' : ((foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.warnings,
        (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.err) =
        emitAll hook rec ([], none) ev := by
      rw [← b3]; exact o
    unfold pyASTPreprocess
    dsimp only
    rw [fu, ← o']
    unfold Inv at iF
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
    cases he : (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.err with
    | some x =>
      rw [he] at iF
      simp [iF]
    | none =>
      rw [he] at iF
      have hs : (foldMod (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)).2.stop
          = false := iF
      have t := mod_q (8 * astSize m + 64) m (preprocessInit opt fut syn en hook rec)
        (preprocessInit opt fut syn false (fun _ _ => .ok) (fun _ => none))
        ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩ hs
      rw [hs, ← t.1, b1 _ ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩]
      simp

end PyLean.PyGrammar.Check
