import PyLean.CoreLibs.Misc.Graphlib.EffTape

/-!
The statements of `EffSpec.lean` and `EffCycle.lean` leave no choice: `x_unique` says that a function that satisfies one is
the mirror, on every input and in every world (`_find_cycle`: whenever it ends). So a wrong function is rejected by running
it next to the mirror in the world of `EffTape.lean`; here are at least three for each row, most of them ones that an earlier
statement about the row let through.
-/

namespace PyLean.CoreLibs.Misc.Graphlib.Eff

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref)

section
variable {σ τ α β : Type}

/-! ### Uniqueness -/

theorem then_det {r : Except Exc α × τ} {R R' : Except Exc β × τ} {k k' : α → τ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hr : r with ⟨e | a, s⟩
  · exact (h.1 e s hr).trans (h'.1 e s hr).symm
  · exact hk a s (h.2 a s hr) (h'.2 a s hr)

theorem find_det {W : World σ} {c : Box} {keys : List Ref} {node : Ref} {s : σ} {put : σ → τ} {R R' : Except Exc β × τ}
    {k k' : Option (Fin keys.length) → σ → Prop} (h : FindThen W c keys node s put R k) (h' : FindThen W c keys node s put R' k')
    (hk : ∀ o s, k o s → k' o s → R = R') : R = R' := by
  rcases hr : W.lookup c keys node s with ⟨e | a, s1⟩
  · exact (h.1 e s1 hr).trans (h'.1 e s1 hr).symm
  · exact hk a s1 (h.2 a s1 hr) (h'.2 a s1 hr)

theorem key_det {W : World σ} {keys : List Ref} {node : Ref} {s : σ} {put : σ → τ} {R R' : Except Exc β × τ}
    {k k' : Fin keys.length → σ → Prop} (h : KeyThen W keys node s put R k) (h' : KeyThen W keys node s put R' k')
    (hk : ∀ i s, k i s → k' i s → R = R') : R = R' :=
  find_det h h' fun o s a b => by
    cases o with
    | none => exact (a.1 rfl).trans (b.1 rfl).symm
    | some i => exact hk i s (a.2 i rfl) (b.2 i rfl)

theorem repr_det {W : World σ} {node : Ref} {s : σ} {put : σ → τ} {R R' : Except Exc β × τ} {k k' : String → σ → Prop}
    (h : ReprThen W node s put R k) (h' : ReprThen W node s put R' k') (hk : ∀ t s, k t s → k' t s → R = R') : R = R' := by
  rcases hr : W.repr node s with ⟨e | a, s1⟩
  · exact (h.1 e s1 hr).trans (h'.1 e s1 hr).symm
  · exact hk a s1 (h.2 a s1 hr) (h'.2 a s1 hr)

theorem info_det {W : World σ} {node : Ref} {S : Sorter} {s : σ} {R R' : Except Exc β × (Sorter × σ)}
    {k k' : Nat → Sorter → σ → Prop} (h : InfoThen W node S s R k) (h' : InfoThen W node S s R' k')
    (hk : ∀ i S s, k i S s → k' i S s → R = R') : R = R' :=
  find_det h h' fun o s1 a b => by
    cases o with
    | some i => exact hk _ _ _ (a.1 i rfl) (b.1 i rfl)
    | none =>
      refine find_det (a.2 rfl) (b.2 rfl) fun o s2 a b => ?_
      cases o with
      | some i => exact hk _ _ _ (a.2 i rfl) (b.2 i rfl)
      | none => exact hk _ _ _ (a.1 rfl) (b.1 rfl)

theorem edges_det {W : World σ} {node : Ref} {R R' : Except Exc Unit × (Sorter × σ)} : ∀ (preds : List Ref) (S : Sorter)
    (s : σ), EdgesThen W node R preds S s → EdgesThen W node R' preds S s → R = R'
  | [], _, _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: preds, _, _, h, h' => info_det h h' fun _ _ s a b => edges_det preds _ s a b

theorem nodeinfo_unique {f : {σ : Type} → World σ → Ref → SM σ Nat} (h : NodeinfoIs f) (W : World σ) (node : Ref)
    (s : Sorter × σ) : f W node s = getNodeinfo W node s :=
  info_det (h σ W node s.1 s.2) (nodeinfoBody_proven σ W node s.1 s.2) fun _ _ _ a b => a.trans b.symm

theorem add_unique {f : {σ : Type} → World σ → Ref → List Ref → SM σ Unit} (h : AddIs f) (W : World σ) (node : Ref)
    (preds : List Ref) (s : Sorter × σ) : f W node preds s = addE W node preds s := by
  obtain ⟨a, b⟩ := h σ W node preds s.1 s.2
  obtain ⟨a', b'⟩ := addBody_proven σ W node preds s.1 s.2
  by_cases hr : s.1.ready = none
  · exact info_det (b hr) (b' hr) fun _ _ s1 a b => edges_det preds _ s1 a b
  · exact (a hr).trans (a' hr).symm

theorem items_det {W : World σ} {I : InitWorld σ} {R R' : Except Exc Unit × (Sorter × σ)} : ∀ (fuel : Nat) (s : Sorter × σ),
    ItemsThen W I R fuel s → ItemsThen W I R' fuel s → R = R'
  | 0, _, h, h' => Eq.trans h (Eq.symm h')
  | fuel + 1, _, h, h' => then_det h h' fun o _ a b => by
    cases o with
    | none => exact (a.1 rfl).trans (b.1 rfl).symm
    | some item =>
      refine then_det (a.2 item rfl) (b.2 item rfl) fun p _ a b => then_det a b fun g _ a b => then_det a b fun preds _ a b => ?_
      cases g with
      | none => exact then_det (a.1 rfl) (b.1 rfl) fun _ s a b => items_det fuel s a b
      | some g => exact then_det (a.2 g rfl) (b.2 g rfl) fun _ s a b => items_det fuel s a b

theorem init_unique {f : {σ : Type} → World σ → InitWorld σ → Nat → Bool → SM σ Unit} (h : InitIs f) (W : World σ)
    (I : InitWorld σ) (fuel : Nat) (isNone : Bool) (s : Sorter × σ) : f W I fuel isNone s = initE W I fuel isNone s := by
  obtain ⟨a, b⟩ := h σ W I fuel s.1 s.2
  obtain ⟨a', b'⟩ := initBody_proven σ W I fuel s.1 s.2
  cases isNone
  · exact then_det b b' fun _ s a b => items_det fuel s a b
  · exact a.trans a'.symm

theorem marks_det {W : World σ} {R R' : Except Exc β × (Sorter × σ)} {k k' : Sorter → σ → Prop}
    (hk : ∀ S s, k S s → k' S s → R = R') : ∀ (l : List Ref) (S : Sorter) (s : σ),
    MarksThen W R k l S s → MarksThen W R' k' l S s → R = R'
  | [], S, s, h, h' => hk S s h h'
  | _ :: l, _, _, h, h' => key_det h h' fun _ s a b => marks_det hk l _ s a b

theorem getReady_unique {f : {σ : Type} → World σ → SM σ (List Ref)} (h : GetReadyIs f) (W : World σ) (s : Sorter × σ) :
    f W s = getReadyE W s := by
  obtain ⟨a, b⟩ := h σ W s.1 s.2
  obtain ⟨a', b'⟩ := getReadyBody_proven σ W s.1 s.2
  cases hr : s.1.ready with
  | none => exact (a hr).trans (a' hr).symm
  | some l => exact marks_det (fun _ _ a b => a.trans b.symm) l _ _ (b l hr) (b' l hr)

theorem release_det {W : World σ} {R R' : Except Exc β × (Sorter × σ)} {k k' : Sorter → σ → Prop}
    (hk : ∀ S s, k S s → k' S s → R = R') : ∀ (l : List Ref) (S : Sorter) (s : σ),
    ReleaseThen W R k l S s → ReleaseThen W R' k' l S s → R = R'
  | [], S, s, h, h' => hk S s h h'
  | _ :: l, _, _, h, h' => key_det h h' fun _ s a b => release_det hk l _ s a b

theorem doneThen_det {W : World σ} {R R' : Except Exc Unit × (Sorter × σ)} : ∀ (nodes : List Ref) (S : Sorter) (s : σ),
    DoneThen W R nodes S s → DoneThen W R' nodes S s → R = R'
  | [], _, _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: nodes, S, _, h, h' => find_det h h' fun o _ a b => by
    cases o with
    | none => exact repr_det (a.1 rfl) (b.1 rfl) fun _ _ a b => a.trans b.symm
    | some i =>
      obtain ⟨a1, a2, a3, a4⟩ := a.2 i rfl
      obtain ⟨b1, b2, b3, b4⟩ := b.2 i rfl
      by_cases h1 : 0 ≤ (infoAt S.node2info i).npredecessors
      · exact repr_det (a1 h1) (b1 h1) fun _ _ a b => a.trans b.symm
      by_cases h2 : (infoAt S.node2info i).npredecessors = -2
      · exact repr_det (a2 h2) (b2 h2) fun _ _ a b => a.trans b.symm
      by_cases h3 : (infoAt S.node2info i).npredecessors < -2
      · exact repr_det (a3 h3) (b3 h3) fun _ _ a b => a.trans b.symm
      · exact release_det (fun S s a b => doneThen_det nodes _ s a b) _ _ _ (a4 (by omega)) (b4 (by omega))

theorem done_unique {f : {σ : Type} → World σ → List Ref → SM σ Unit} (h : DoneIs f) (W : World σ) (nodes : List Ref)
    (s : Sorter × σ) : f W nodes s = doneE W nodes s := by
  obtain ⟨a, b⟩ := h σ W nodes s.1 s.2
  obtain ⟨a', b'⟩ := doneBody_proven σ W nodes s.1 s.2
  by_cases hr : s.1.ready = none
  · exact (a hr).trans (a' hr).symm
  · exact doneThen_det nodes _ _ (b hr) (b' hr)

theorem searchFrom_det {W : World σ} {m : N2I} {R R' : Except Exc (Option (List Ref)) × σ} : ∀ (nodes : List Ref) (a : Acc)
    (s : σ), SearchFrom W m R nodes a s → SearchFrom W m R' nodes a s → R = R'
  | [], _, _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: nodes, a, _, h, h' => find_det h h' fun o s1 p q => by
    by_cases ho : o = none
    · obtain ⟨r, hr, h1, h2, h3⟩ := p.2 ho
      obtain ⟨r', hr', h1', h2', h3'⟩ := q.2 ho
      cases search_det hr hr'
      rcases r with ⟨e | c | a', s2⟩
      · exact (h1 e s2 rfl).trans (h1' e s2 rfl).symm
      · exact (h2 c s2 rfl).trans (h2' c s2 rfl).symm
      · exact searchFrom_det nodes a' s2 (h3 a' s2 rfl) (h3' a' s2 rfl)
    · exact searchFrom_det nodes a s1 (p.1 ho) (q.1 ho)

/-- Two functions that end, end alike. -/
theorem findCycle_unique {f : {σ : Type} → World σ → Nat → N2I → XM σ (Option (List Ref))} (h : FindCycleIs f) (W : World σ)
    (m : N2I) (s : σ) (n k : Nat) (hn : (f W n m s).1 ≠ .error .fuel) (hk : (findCycleE W k m s).1 ≠ .error .fuel) :
    f W n m s = findCycleE W k m s :=
  searchFrom_det _ _ _ ((h σ W m s _).2 ⟨⟨n, rfl⟩, hn⟩) ((findCycleBody_proven σ W m s _).2 ⟨⟨k, rfl⟩, hk⟩)

/-- And one ends when the other does. -/
theorem findCycle_ends {f : {σ : Type} → World σ → Nat → N2I → XM σ (Option (List Ref))} (h : FindCycleIs f) (W : World σ)
    (m : N2I) (s : σ) : (∃ n, (f W n m s).1 ≠ .error .fuel) ↔ ∃ k, (findCycleE W k m s).1 ≠ .error .fuel := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨⟨k, hk⟩, hR⟩ := (findCycleBody_proven σ W m s _).1 ((h σ W m s _).2 ⟨⟨n, rfl⟩, hn⟩)
    exact ⟨k, fun e => hR ((congrArg Prod.fst hk).symm.trans e)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨⟨k, hk⟩, hR⟩ := (h σ W m s _).1 ((findCycleBody_proven σ W m s _).2 ⟨⟨n, rfl⟩, hn⟩)
    exact ⟨k, fun e => hR ((congrArg Prod.fst hk).symm.trans e)⟩

theorem prepare_unique {f : {σ : Type} → World σ → Nat → SM σ Unit} (h : PrepareIs f) (W : World σ) (fuel : Nat)
    (s : Sorter × σ) : f W fuel s = prepareE W fuel s := by
  obtain ⟨a, b⟩ := h σ W fuel s.1 s.2
  obtain ⟨a', b'⟩ := prepareBody_proven σ W fuel s.1 s.2
  by_cases hp : 0 < s.1.npassedout
  · exact (a hp).trans (a' hp).symm
  · obtain ⟨p, q, r⟩ := b (by omega)
    obtain ⟨p', q', r'⟩ := b' (by omega)
    rcases hc : findCycleE W fuel s.1.node2info s.2 with ⟨e | _ | c, s1⟩
    · exact (p e s1 hc).trans (p' e s1 hc).symm
    · exact (q s1 hc).trans (q' s1 hc).symm
    · exact (r c s1 hc).trans (r' c s1 hc).symm

theorem resumes_det {W : World σ} {s : Sorter × σ} {R R' : Except Exc (Option Ref) × Gen × (Sorter × σ)}
    (h : Resumes W s R) (h' : Resumes W s R') : R = R' := by
  cases hr : s.1.ready with
  | none => exact (h.1 hr).trans (h'.1 hr).symm
  | some l =>
    obtain ⟨a, b, c⟩ := h.2 l hr
    obtain ⟨a', b', c'⟩ := h'.2 l hr
    by_cases hl : l = []
    · by_cases hn : s.1.npassedout ≤ s.1.nfinished
      · exact (a hl hn).trans (a' hl hn).symm
      · exact (b hl (by omega)).trans (b' hl (by omega)).symm
    · obtain ⟨p, q⟩ := c hl
      obtain ⟨p', q'⟩ := c' hl
      rcases hg : getReadyE W s with ⟨e | _ | ⟨x, xs⟩, s1⟩
      · exact (p e s1 hg).trans (p' e s1 hg).symm
      · exfalso
        have : ∀ (k : Sorter → σ → Prop) (l : List Ref) (S : Sorter) (s0 : σ), (∀ S s, ¬ k S s) →
            ¬ MarksThen W ((.ok [], s1) : Except Exc (List Ref) × _) k l S s0 := by
          intro k l
          induction l with
          | nil => intro S s0 hk h; exact hk _ _ h
          | cons x l ih =>
            intro S s0 hk h
            rcases hf : W.lookup .dict (keysOf S.node2info) x s0 with ⟨e | _ | i, s2⟩
            · exact nomatch h.1 e s2 hf
            · exact nomatch (h.2 _ s2 hf).1 rfl
            · exact ih _ _ hk ((h.2 _ s2 hf).2 i rfl)
        have hm := (getReadyBody_proven σ W s.1 s.2).2 l hr
        dsimp only at hm
        rw [show getReadyE W (s.1, s.2) = _ from hg] at hm
        refine this _ _ _ _ (fun S s h => ?_) hm
        have h := congrArg Prod.fst h
        injection h with h
        exact hl h.symm
      · exact (q x xs s1 hg).trans (q' x xs s1 hg).symm

theorem static_unique {f : {σ : Type} → World σ → Nat → Gen → Sorter × σ → Except Exc (Option Ref) × Gen × (Sorter × σ)}
    (h : StaticNextIs f) (W : World σ) (fuel : Nat) (g : Gen) (s : Sorter × σ) :
    f W (fuel + 1) g s = staticNext W (fuel + 1) g s := by
  obtain ⟨a, b, c, d, e⟩ := h σ W fuel s
  obtain ⟨a', b', c', d', e'⟩ := staticNextBody_proven σ W fuel s
  cases g with
  | finished => exact a.trans a'.symm
  | start =>
    rcases hp : prepareE W (fuel + 1) s with ⟨x | _, s1⟩
    · exact (d x s1 hp).trans (d' x s1 hp).symm
    · exact resumes_det (e s1 hp) (e' s1 hp)
  | group rest g =>
    cases rest with
    | cons x rest => exact (b x rest g).trans (b' x rest g).symm
    | nil =>
      rcases hp : doneE W g s with ⟨x | _, s1⟩
      · exact ((c g).1 x s1 hp).trans ((c' g).1 x s1 hp).symm
      · exact resumes_det ((c g).2 s1 hp) ((c' g).2 s1 hp)

end

/-! ### Wrong functions -/

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (by rw [h]) else .isFalse fun e => h (by injection e)
  | .error a, .error b => if h : a = b then .isTrue (by rw [h]) else .isFalse fun e => h (by injection e)
  | .ok _, .error _ => .isFalse fun e => nomatch e
  | .error _, .ok _ => .isFalse fun e => nomatch e

open Tape in
/-- The state of a case: a sorter, and a tape. -/
def at' (S : Sorter) (tape : List Out := []) (pairs : List (Ref × List Ref) := []) (sub : Bool := false) : Sorter × TS :=
  (S, ⟨tape, [], pairs, 0, sub⟩)

/-- A sorter that no node was passed out of. -/
def fresh (m : N2I) (ready : Option (List Ref) := none) : Sorter := ⟨m, ready, 0, 0⟩

def boom : Tape.Out := .exc (.valueError "boom")

section
variable {σ : Type}

/-- A new node goes to the front. -/
def infoFront (W : World σ) (node : Ref) : SM σ Nat := fun s =>
  match getNodeinfo W node s with
  | (.ok i, t) =>
    if t.1.node2info.length = s.1.node2info.length + 1 then
      (.ok 0, ({ t.1 with node2info := (node, Info.new node) :: s.1.node2info }, t.2))
    else (.ok i, t)
  | r => r
/-- A new `_NodeInfo` is returned but not stored. -/
def infoLost (W : World σ) (node : Ref) : SM σ Nat := fun s =>
  match getNodeinfo W node s with
  | (.ok i, t) => (.ok i, (s.1, t.2))
  | r => r
/-- `setdefault`: one lookup, not two. -/
def infoOnce (W : World σ) (node : Ref) : SM σ Nat := fun s =>
  match look W .dict (keysOf s.1.node2info) node s.2 with
  | (.error e, t) => (.error e, (s.1, t))
  | (.ok (some i), t) => (.ok i, (s.1, t))
  | (.ok none, t) =>
    (.ok s.1.node2info.length, ({ s.1 with node2info := s.1.node2info ++ [(node, Info.new node)] }, t))

theorem info_reject {f : {σ : Type} → World σ → Ref → SM σ Nat} (node : Ref) (s : Sorter × Tape.TS)
    (hne : f Tape.world node s ≠ getNodeinfo Tape.world node s) : ¬ NodeinfoIs f := fun h => hne (nodeinfo_unique h _ _ _)

theorem nodeinfo_wrong : ¬ NodeinfoIs infoFront ∧ ¬ NodeinfoIs infoLost ∧ ¬ NodeinfoIs infoOnce :=
  ⟨info_reject 2 (at' (fresh [(0, ⟨0, 0, []⟩)])) (by decide +kernel), info_reject 2 (at' (fresh [])) (by decide +kernel),
   info_reject 2 (at' (fresh [])) (by decide +kernel)⟩

/-- Nothing is added. -/
def addNothing (_ : World σ) (_ : Ref) (_ : List Ref) : SM σ Unit := pure ()
/-- The predecessors are ignored. -/
def addAlone (W : World σ) (node : Ref) (_ : List Ref) : SM σ Unit := addE W node []
/-- Each edge raises the count by one when it is made, so a failure leaves a smaller count. -/
def addStepwise (W : World σ) (node : Ref) (preds : List Ref) : SM σ Unit := do
  addE W node []
  each (fun p => do
    addE W p []
    let S ← get
    updInfo ((keysOf S.node2info).idxOf p) fun i => { i with successors := i.successors ++ [node] }
    updInfo ((keysOf S.node2info).idxOf node) fun i => { i with npredecessors := i.npredecessors + 1 }) preds
/-- A predecessor given twice counts once. -/
def addSet (W : World σ) (node : Ref) (preds : List Ref) : SM σ Unit := addE W node preds.eraseDups
/-- The edge goes the other way. -/
def addReversed (W : World σ) (node : Ref) (preds : List Ref) : SM σ Unit := each (fun p => addE W p [node]) preds

theorem add_reject {f : {σ : Type} → World σ → Ref → List Ref → SM σ Unit} (node : Ref) (preds : List Ref)
    (s : Sorter × Tape.TS) (hne : (f Tape.world node preds s).2.1 ≠ (addE Tape.world node preds s).2.1) : ¬ AddIs f := fun h =>
  hne (by rw [add_unique h])

theorem add_wrong : ¬ AddIs addNothing ∧ ¬ AddIs addAlone ∧ ¬ AddIs addStepwise ∧ ¬ AddIs addSet ∧ ¬ AddIs addReversed :=
  ⟨add_reject 0 [] (at' (fresh [])) (by decide +kernel), add_reject 0 [2] (at' (fresh [])) (by decide +kernel),
   add_reject 0 [2, 4] (at' (fresh []) [.ok, .ok, boom]) (by decide +kernel),
   add_reject 0 [2, 2] (at' (fresh [])) (by decide +kernel), add_reject 0 [2] (at' (fresh [])) (by decide +kernel)⟩

/-- The graph is ignored. -/
def initIgnores (W : World σ) (I : InitWorld σ) (fuel : Nat) (_ : Bool) : SM σ Unit := initE W I fuel true
/-- What the object held before stays. -/
def initKeeps (W : World σ) (I : InitWorld σ) (fuel : Nat) (isNone : Bool) : SM σ Unit :=
  if isNone then pure () else do I.items; initLoop W I fuel
/-- Another `add` of the class is not called. -/
def initOwnAdd (W : World σ) (I : InitWorld σ) : Nat → Bool → SM σ Unit := initE W { I with getAdd := pure none }
/-- The predecessors are unpacked before `self.add` is read. -/
def initStarFirst (W : World σ) (I : InitWorld σ) : Nat → Bool → SM σ Unit := initE W { I with
  unpack := fun item => do let p ← I.unpack item; let _ ← I.star p.2; pure p }
/-- Every exception of the iterator ends the graph. -/
def initQuiet (W : World σ) (I : InitWorld σ) : Nat → Bool → SM σ Unit := initE W { I with
  next := fun s => match I.next s with | (.error _, s) => (.ok none, s) | r => r }

theorem init_reject {f : {σ : Type} → World σ → InitWorld σ → Nat → Bool → SM σ Unit} (isNone : Bool) (s : Sorter × Tape.TS)
    (hne : f Tape.world Tape.initWorld 3 isNone s ≠ initE Tape.world Tape.initWorld 3 isNone s) : ¬ InitIs f := fun h =>
  hne (init_unique h _ _ _ _ _)

theorem init_wrong : ¬ InitIs initIgnores ∧ ¬ InitIs initKeeps ∧ ¬ InitIs initOwnAdd ∧ ¬ InitIs initStarFirst ∧
    ¬ InitIs initQuiet :=
  ⟨init_reject false (at' (fresh []) [] [(0, [])]) (by decide +kernel),
   init_reject true (at' (fresh [(0, ⟨0, 0, []⟩)] (some [0]))) (by decide +kernel),
   init_reject false (at' (fresh []) [.ok, .ok, .ok, .no, .ok, .no] [(0, [])] true) (by decide +kernel),
   init_reject false (at' (fresh []) [] [(0, [])]) (by decide +kernel),
   init_reject false (at' (fresh []) [.ok, boom] [(0, [])]) (by decide +kernel)⟩

/-- The nodes are not marked. -/
def readyUnmarked (_ : World σ) : SM σ (List Ref) := do
  let S ← get
  match S.ready with
  | none => raise notPrepared
  | some l => do upd fun S => { S with ready := some [], npassedout := S.npassedout + l.length }; pure l
/-- The list is cleared and counted before the nodes are marked. -/
def readyEarly (W : World σ) : SM σ (List Ref) := do
  let l ← readyUnmarked W
  let S ← get
  each (fun node => do
    let i ← out (lookKey W (keysOf S.node2info) node)
    updInfo i fun i => { i with npredecessors := -1 }) l
  pure l
/-- The list is not cleared. -/
def readyKeeps (W : World σ) : SM σ (List Ref) := fun s =>
  match getReadyE W s with
  | (.ok l, t) => (.ok l, ({ t.1 with ready := some l }, t.2))
  | r => r
/-- One call counts one node. -/
def readyCountsOne (W : World σ) : SM σ (List Ref) := fun s =>
  match getReadyE W s with
  | (.ok l, t) => (.ok l, ({ t.1 with npassedout := s.1.npassedout + 1 }, t.2))
  | r => r

theorem ready_reject {f : {σ : Type} → World σ → SM σ (List Ref)} (s : Sorter × Tape.TS)
    (hne : (f Tape.world s).2.1 ≠ (getReadyE Tape.world s).2.1) : ¬ GetReadyIs f := fun h => hne (by rw [getReady_unique h])

def two : Sorter := fresh [(0, ⟨0, 0, []⟩), (2, ⟨2, 0, []⟩)] (some [0, 2])

theorem getReady_wrong : ¬ GetReadyIs readyUnmarked ∧ ¬ GetReadyIs readyEarly ∧ ¬ GetReadyIs readyKeeps ∧
    ¬ GetReadyIs readyCountsOne :=
  ⟨ready_reject (at' two) (by decide +kernel), ready_reject (at' two [.ok, boom]) (by decide +kernel),
   ready_reject (at' two) (by decide +kernel), ready_reject (at' two) (by decide +kernel)⟩

/-- 0 and 2 passed out, 4 a successor of 0 twice, 6 of 0 and of 2. -/
def running : Sorter := ⟨[(0, ⟨0, -1, [4, 4, 6]⟩), (2, ⟨2, -1, [6]⟩), (4, ⟨4, 2, []⟩), (6, ⟨6, 2, []⟩)], some [], 2, 0⟩

/-- On a failure nothing has changed. -/
def doneAll (W : World σ) (nodes : List Ref) : SM σ Unit := fun s =>
  match doneE W nodes s with
  | (.error e, t) => (.error e, (s.1, t.2))
  | r => r
/-- Successors that become ready are put in front. -/
def doneFront (W : World σ) (nodes : List Ref) : SM σ Unit := fun s =>
  let r := doneE W nodes s
  let old := (s.1.ready.getD []).length
  (r.1, ({ r.2.1 with ready := r.2.1.ready.map fun l => l.drop old ++ l.take old }, r.2.2))
/-- `_nfinished` grows before the successors are released. -/
def doneCountsFirst (W : World σ) (nodes : List Ref) : SM σ Unit := fun s =>
  match doneE W nodes s with
  | (.error (.py (.valueError "boom")), t) => (.error (.py (.valueError "boom")), ({ t.1 with nfinished := t.1.nfinished + 1 }, t.2))
  | r => r
/-- The node is not marked as done. -/
def doneUnmarked (W : World σ) (nodes : List Ref) : SM σ Unit := fun s =>
  let r := doneE W nodes s
  let unmark := fun e : Ref × Info => if e.2.npredecessors = -2 then (e.1, { e.2 with npredecessors := -1 }) else e
  (r.1, ({ r.2.1 with node2info := r.2.1.node2info.map unmark }, r.2.2))
/-- An unknown node is ignored. -/
def doneIgnores (W : World σ) (nodes : List Ref) : SM σ Unit := fun s => doneE W (nodes.filter (· ∈ keysOf s.1.node2info)) s

theorem done_reject {f : {σ : Type} → World σ → List Ref → SM σ Unit} (nodes : List Ref) (s : Sorter × Tape.TS)
    (hne : (f Tape.world nodes s).1 ≠ (doneE Tape.world nodes s).1 ∨ (f Tape.world nodes s).2.1 ≠ (doneE Tape.world nodes s).2.1) :
    ¬ DoneIs f := fun h => by
  rw [done_unique h] at hne; exact hne.elim (· rfl) (· rfl)

theorem done_wrong : ¬ DoneIs doneAll ∧ ¬ DoneIs doneFront ∧ ¬ DoneIs doneCountsFirst ∧ ¬ DoneIs doneUnmarked ∧
    ¬ DoneIs doneIgnores :=
  ⟨done_reject [0, 4, 2] (at' running) (.inr (by decide +kernel)),
   done_reject [0] (at' { running with ready := some [8] }) (.inr (by decide +kernel)),
   done_reject [0] (at' running [.ok, .ok, boom]) (.inr (by decide +kernel)),
   done_reject [2] (at' running) (.inr (by decide +kernel)), done_reject [98] (at' running) (.inl (by decide +kernel))⟩

/-- Two cycles: 0 -> 2 -> 0 and 2 -> 4 -> 2; 6 comes before 0. -/
def twoCycles : N2I := [(6, ⟨6, 0, [0]⟩), (0, ⟨0, 2, [2]⟩), (2, ⟨2, 2, [4, 0]⟩), (4, ⟨4, 1, [2]⟩)]

def mapCycle (f : List Ref → Option (List Ref)) (W : World σ) (fuel : Nat) (m : N2I) : XM σ (Option (List Ref)) := do
  match ← findCycleE W fuel m with
  | some c => pure (f c)
  | none => pure none
/-- No cycle is ever found. -/
def cycleNever : {σ : Type} → World σ → Nat → N2I → XM σ (Option (List Ref)) := mapCycle fun _ => none
/-- The cycle comes without its last node, the first one again. -/
def cycleOpen : {σ : Type} → World σ → Nat → N2I → XM σ (Option (List Ref)) := mapCycle fun c => some c.dropLast
/-- The cycle is walked twice. -/
def cycleTwice : {σ : Type} → World σ → Nat → N2I → XM σ (Option (List Ref)) := mapCycle fun c => some (c ++ c.tail)
/-- The successors are taken from the last to the first. -/
def cycleReversed (W : World σ) (fuel : Nat) (m : N2I) : XM σ (Option (List Ref)) :=
  findCycleE W fuel (m.map fun e => (e.1, { e.2 with successors := e.2.successors.reverse }))
/-- An exception of a lookup counts as no cycle. -/
def cycleQuiet (W : World σ) (fuel : Nat) (m : N2I) : XM σ (Option (List Ref)) := fun s =>
  match findCycleE W fuel m s with
  | (.error (.py _), s) => (.ok none, s)
  | r => r
/-- It never ends. -/
def cycleHangs (_ : World σ) (_ : Nat) (_ : N2I) : XM σ (Option (List Ref)) := raise .fuel

def t0 (tape : List Tape.Out := []) : Tape.TS := ⟨tape, [], [], 0, false⟩

theorem cycle_reject {f : {σ : Type} → World σ → Nat → N2I → XM σ (Option (List Ref))} (s : Tape.TS)
    (hk : (findCycleE Tape.world 20 twoCycles s).1 ≠ .error .fuel) (hn : (f Tape.world 20 twoCycles s).1 ≠ .error .fuel)
    (hne : (f Tape.world 20 twoCycles s).1 ≠ (findCycleE Tape.world 20 twoCycles s).1) : ¬ FindCycleIs f := fun h =>
  hne (by rw [findCycle_unique h Tape.world twoCycles s 20 20 hn hk])

theorem findCycle_wrong : ¬ FindCycleIs cycleNever ∧ ¬ FindCycleIs cycleOpen ∧ ¬ FindCycleIs cycleTwice ∧
    ¬ FindCycleIs cycleReversed ∧ ¬ FindCycleIs cycleQuiet ∧ ¬ FindCycleIs cycleHangs :=
  ⟨cycle_reject (t0) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   cycle_reject (t0) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   cycle_reject (t0) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   cycle_reject (t0) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   cycle_reject (t0 [.ok, boom]) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   fun h => by
    obtain ⟨n, hn⟩ := (findCycle_ends h Tape.world twoCycles t0).2 ⟨20, by decide +kernel⟩
    exact hn rfl⟩

/-- `_ready_nodes` is set only when there is no cycle. -/
def prepareLate (W : World σ) (fuel : Nat) : SM σ Unit := fun s =>
  match prepareE W fuel s with
  | (.error e, t) => (.error e, (s.1, t.2))
  | r => r
/-- `_ready_nodes` is computed again each time. -/
def prepareAgain (W : World σ) (fuel : Nat) : SM σ Unit := do
  upd fun S => if S.npassedout = 0 then { S with ready := none } else S
  prepareE W fuel
/-- The ready nodes come in reverse. -/
def prepareReversed (W : World σ) (fuel : Nat) : SM σ Unit := do
  let S ← get
  prepareE W fuel
  if S.ready.isNone then upd fun S => { S with ready := S.ready.map List.reverse } else pure ()
/-- A second call does not look for a cycle again. -/
def prepareOnce (W : World σ) (fuel : Nat) : SM σ Unit := do
  let S ← get
  if S.ready.isSome ∧ S.npassedout = 0 then pure () else prepareE W fuel

theorem prepare_reject {f : {σ : Type} → World σ → Nat → SM σ Unit} (S : Sorter)
    (hne : (f Tape.world 20 (at' S)).1 ≠ (prepareE Tape.world 20 (at' S)).1 ∨
      (f Tape.world 20 (at' S)).2.1 ≠ (prepareE Tape.world 20 (at' S)).2.1) : ¬ PrepareIs f := fun h => by
  rw [prepare_unique h] at hne; exact hne.elim (· rfl) (· rfl)

theorem prepare_wrong : ¬ PrepareIs prepareLate ∧ ¬ PrepareIs prepareAgain ∧ ¬ PrepareIs prepareReversed ∧
    ¬ PrepareIs prepareOnce :=
  ⟨prepare_reject (fresh twoCycles) (.inr (by decide +kernel)),
   prepare_reject (fresh [(0, ⟨0, 0, []⟩)] (some [])) (.inr (by decide +kernel)),
   prepare_reject { two with ready := none } (.inr (by decide +kernel)),
   prepare_reject (fresh twoCycles (some [6])) (.inl (by decide +kernel))⟩

abbrev Step (σ : Type) := Except Exc (Option Ref) × Gen × (Sorter × σ)

/-- `done` runs as soon as the last node of a group is given. -/
def staticEager (W : World σ) (fuel : Nat) (g : Gen) (s : Sorter × σ) : Step σ :=
  match staticNext W fuel g s with
  | (r, .group [] l, s) => match doneE W l s with
    | (.ok _, s) => (r, .group [] [], s)
    | (.error _, s) => (r, .finished, s)
  | r => r
/-- `StopIteration` of user code ends the iteration. -/
def staticStops (W : World σ) (fuel : Nat) (g : Gen) (s : Sorter × σ) : Step σ :=
  match staticNext W fuel g s with
  | (.error (.py (.named "RuntimeError" _)), g, s) => (.ok none, g, s)
  | r => r
/-- A cycle is found out only when no node is left. -/
def staticLate (W : World σ) (fuel : Nat) (g : Gen) (s : Sorter × σ) : Step σ :=
  match g with
  | .start => match prepareE W fuel s with
    | (.error (.cycleError _), s) => staticNext W fuel (.group [] []) s
    | _ => staticNext W fuel g s
  | _ => staticNext W fuel g s
/-- After an exception the generator can go on. -/
def staticRetries (W : World σ) (fuel : Nat) (g : Gen) (s : Sorter × σ) : Step σ :=
  match staticNext W fuel g s with
  | (.error e, _, s) => (.error e, g, s)
  | r => r
/-- One node at a time: the rest of a group comes from the sorter again. -/
def staticSingle (W : World σ) (fuel : Nat) (g : Gen) (s : Sorter × σ) : Step σ :=
  match staticNext W fuel g s with
  | (.ok (some x), .group (_ :: _) _, s) => (.ok (some x), .group [] [x], s)
  | r => r

theorem static_reject {f : {σ : Type} → World σ → Nat → Gen → Sorter × σ → Step σ} (g : Gen) (s : Sorter × Tape.TS)
    (hne : ((f Tape.world 20 g s).1, (f Tape.world 20 g s).2.1, (f Tape.world 20 g s).2.2.1) ≠
      ((staticNext Tape.world 20 g s).1, (staticNext Tape.world 20 g s).2.1, (staticNext Tape.world 20 g s).2.2.1)) :
    ¬ StaticNextIs f := fun h => hne (by rw [static_unique h Tape.world 19 g s])

theorem static_wrong : ¬ StaticNextIs staticEager ∧ ¬ StaticNextIs staticStops ∧ ¬ StaticNextIs staticLate ∧
    ¬ StaticNextIs staticRetries ∧ ¬ StaticNextIs staticSingle :=
  ⟨static_reject .start (at' (fresh [(0, ⟨0, 0, []⟩)])) (by decide +kernel),
   static_reject .start (at' (fresh [(0, ⟨0, 0, []⟩)]) [.exc .stopIteration]) (by decide +kernel),
   static_reject .start (at' (fresh twoCycles)) (by decide +kernel),
   static_reject .start (at' (fresh [(0, ⟨0, 0, []⟩)]) [boom]) (by decide +kernel),
   static_reject .start (at' { two with ready := none }) (by decide +kernel)⟩

end

end PyLean.CoreLibs.Misc.Graphlib.Eff
