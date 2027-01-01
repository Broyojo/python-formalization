import PyLean.TextLibs.Aio.ToolsData

/-! Lib/asyncio/tools.py, CPython 3.15.2: _build_tree() (:66-101), with its law: a node stands for each way, from a task, through the frames that wait -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- id2label, children, cor_nodes, and the number that next_cor_id gives next -/
structure Tree where
  labels : List (Node × T)
  kids : List (Node × List Node) := []
  cors : List (Node × List (T × Node)) := []
  next : Nat := 1
/-- get_or_create_cor_node(parent, frame) (:72-81). That cor_nodes[parent] makes an empty dict is not seen from outside. -/
def corNode (p : Node) (f : T) (t : Tree) : Node × Tree :=
  let m := (dget t.cors p).getD []
  match dget m f with
  | some n => (n, t)
  | none =>
    let n := Node.cor t.next
    (n, ⟨dput t.labels n f, dput t.kids p ((dget t.kids p).getD [] ++ [n]), dput t.cors p (dput m f n), t.next + 1⟩)
/-- `for frame in ...: cur = get_or_create_cor_node(cur, frame)` -/
def walk : Node → List T → Tree → Node × Tree
  | p, [], t => (p, t)
  | p, f :: l, t => let r := corNode p f t; walk r.1 l r.2
/-- :89-91 -/
def addChild (n c : Node) (t : Tree) : Tree :=
  let ks := (dget t.kids n).getD []
  if c ∈ ks then t else { t with kids := dput t.kids n (ks ++ [c]) }
def treeAwait (t : Tree) (a : Key × List T × Key) : Tree := let r := walk (.task a.1) a.2.1.reverse t; addChild r.1 (.task a.2.2) r.2
def treeLeaf (awaits : List (Key × List T × Key)) (stacks : List (Key × List T)) (t : Tree) (p : Key × T) : Tree :=
  if p.1 ∈ awaits.map (·.1) then t else match dget stacks p.1 with
    | some s => (walk (.task p.1) s.reverse t).2
    | none => t
/-- _build_tree(id2name, awaits, task_stacks) (:66-101) -/
def buildTree (i : Ix) : List (Node × T) × List (Node × List Node) :=
  let t := i.awaits.foldl treeAwait { labels := i.names.map fun p => (.task p.1, p.2) }
  let t := i.names.foldl (treeLeaf i.awaits i.stacks) t
  (t.labels, t.kids)

/-! ### The law: ways -/
/-- A way: the task that it begins with, and the frames, the one nearest to the task first -/
abbrev Way := Key × List T
/-- The steps of a way with the frames l, which comes from w -/
def steps : Way → List T → List (Way × Way)
  | _, [] => []
  | w, f :: l => (w, (w.1, w.2 ++ [f])) :: steps (w.1, w.2 ++ [f]) l
/-- All steps, in the order in which they are made: those of each await, the last one to the task that waits; then those of the tasks for which nothing waits -/
def stepsOf (i : Ix) : List (Way × Way) :=
  (i.awaits.flatMap fun a => steps (a.1, []) a.2.1.reverse ++ [((a.1, a.2.1.reverse), (a.2.2, []))]) ++
  i.names.flatMap fun p => if p.1 ∈ i.awaits.map (·.1) then [] else steps (p.1, []) ((dget i.stacks p.1).getD []).reverse
/-- The ways with a frame, each once, in the order in which they are made -/
def waysOf (E : List (Way × Way)) : List Way := firsts ((E.map (·.2)).filter fun w => !w.2.isEmpty)
/-- The node of a way: the task itself, or 'cN' for the N-th way with a frame -/
def nodeOf (ds : List Way) (w : Way) : Node := if w.2 = [] then .task w.1 else .cor (ds.idxOf w + 1)
/-- children: for each way from which a step goes out, the ends of its steps, each once, in order -/
def kidsOf (node : Way → Node) (E : List (Way × Way)) : List (Node × List Node) :=
  (firsts (E.map (·.1))).map fun p => (node p, (firsts ((E.filter fun e => decide (e.1 = p)).map (·.2))).map node)
def labelsOf (L : List (Node × T)) (ds : List Way) : List (Node × T) := L ++ ds.zipIdx.map fun p => (.cor (p.2 + 1), p.1.2.getLastD [])
def BuildTree (p : Ix → List (Node × T) × List (Node × List Node)) : Prop := ∀ i, (i.names.map (·.1)).Nodup →
  p i = (labelsOf (i.names.map fun n => (.task n.1, n.2)) (waysOf (stepsOf i)), kidsOf (nodeOf (waysOf (stepsOf i))) (stepsOf i))

/-! ### The proof -/
theorem ways_snoc {E : List (Way × Way)} {e : Way × Way} : waysOf (E ++ [e]) = if e.2.2 = [] then waysOf E else if e.2 ∈ waysOf E then waysOf E else waysOf E ++ [e.2] := by
  unfold waysOf
  rw [List.map_append, List.filter_append]
  by_cases h : e.2.2 = []
  · simp [h]
  · have : ((List.map (·.2) [e]).filter fun w : Way => !w.2.isEmpty) = [e.2] := by simp [h]
    rw [this, firsts_snoc, if_neg h]; by_cases q : e.2 ∈ (E.map (·.2)).filter fun w : Way => !w.2.isEmpty
    · rw [if_pos q, if_pos (mem_firsts.2 q)]
    · rw [if_neg q, if_neg fun z => q (mem_firsts.1 z)]
/-- A way that has a node: a task, or one that was made -/
def Made (ds : List Way) (w : Way) : Prop := w.2 = [] ∨ w ∈ ds
theorem node_inj {ds : List Way} {a b : Way} (ha : Made ds a) (hb : Made ds b) (h : nodeOf ds a = nodeOf ds b) : a = b := by
  unfold nodeOf at h
  by_cases h1 : a.2 = [] <;> by_cases h2 : b.2 = []
  · rw [if_pos h1, if_pos h2] at h; cases h'' : a; cases h3 : b; rw [h''] at h h1; rw [h3] at h h2; cases h; dsimp only at h1 h2; rw [h1, h2]
  · rw [if_pos h1, if_neg h2] at h; cases h
  · rw [if_neg h1, if_pos h2] at h; cases h
  · rw [if_neg h1, if_neg h2] at h
    have ma := ha.resolve_left h1; have mb := hb.resolve_left h2
    have e : ds.idxOf a = ds.idxOf b := by injection h with h; omega
    have la := List.idxOf_lt_length_iff.2 ma; have lb := List.idxOf_lt_length_iff.2 mb
    have ga : ds[ds.idxOf a] = a := List.getElem_idxOf la
    have gb : ds[ds.idxOf b] = b := List.getElem_idxOf lb
    rw [← ga, ← gb]; simp only [e]
theorem node_more {ds : List Way} {w x : Way} (h : Made ds w) : nodeOf (ds ++ [x]) w = nodeOf ds w := by
  unfold nodeOf; by_cases e : w.2 = []
  · rw [if_pos e, if_pos e]
  · rw [if_neg e, if_neg e, List.idxOf_append, if_pos (h.resolve_left e)]
theorem node_new {ds : List Way} {x : Way} (h : x ∉ ds) (n : x.2 ≠ []) : nodeOf (ds ++ [x]) x = .cor (ds.length + 1) := by
  unfold nodeOf; rw [if_neg n, List.idxOf_append, if_neg h]; simp
/-- dget of kidsOf -/
theorem kids_get {node : Way → Node} {E : List (Way × Way)} {w : Way} (inj : ∀ a ∈ E.map (·.1), node a = node w → a = w) :
    dget (kidsOf node E) (node w) = if w ∈ E.map (·.1) then some ((firsts ((E.filter fun e => decide (e.1 = w)).map (·.2))).map node) else none := by
  unfold kidsOf
  have key : ∀ l : List Way, (∀ a ∈ l, node a = node w → a = w) → ∀ g : Way → List Node, dget (l.map fun p => (node p, g p)) (node w) = if w ∈ l then some (g w) else none := by
    intro l; induction l with
    | nil => intros; rfl
    | cons a l ih =>
      intro h g; simp only [List.map_cons, dget, List.mem_cons]
      by_cases e : node a = node w
      · have := h a List.mem_cons_self e; subst this; simp
      · have ne : w ≠ a := fun q => e (by rw [q])
        rw [if_neg e, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]; simp [ne]
  rw [key _ (fun a ha => inj a (mem_firsts.1 ha)) _]; simp only [mem_firsts]
theorem map_dput {node : Way → Node} {g : Way → List Node} {w : Way} {v : List Node} : ∀ {l : List Way}, l.Nodup → (∀ a ∈ l, node a = node w → a = w) →
    dput (l.map fun p => (node p, g p)) (node w) v = (if w ∈ l then l else l ++ [w]).map fun p => (node p, if p = w then v else g p)
  | [], _, _ => by simp [dput]
  | a :: l, nd, inj => by
    have ih := map_dput (g := g) (v := v) (List.nodup_cons.1 nd).2 fun b hb => inj b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, dput]
    by_cases e : node a = node w
    · have := inj a List.mem_cons_self e; subst this
      rw [if_pos rfl, if_pos List.mem_cons_self]; simp only [List.map_cons, if_pos]
      congr 1; refine List.map_congr_left fun b hb => ?_
      rw [if_neg fun q => (List.nodup_cons.1 nd).1 (by rw [← q]; exact hb)]
    · have ne : a ≠ w := fun q => e (by rw [q])
      rw [if_neg e, ih]; have ne' : w ≠ a := fun q => ne q.symm
      by_cases m : w ∈ l <;> simp [m, ne, ne']
/-- One more step: a child that is new comes at the end. -/
theorem kids_snoc {node : Way → Node} {E : List (Way × Way)} {w c : Way} (inj : ∀ a ∈ E.map (·.1), node a = node w → a = w) :
    kidsOf node (E ++ [(w, c)]) = if (w, c) ∈ E then kidsOf node E else dput (kidsOf node E) (node w) (((dget (kidsOf node E) (node w)).getD []) ++ [node c]) := by
  have src : firsts ((E ++ [(w, c)]).map (·.1)) = if w ∈ firsts (E.map (·.1)) then firsts (E.map (·.1)) else firsts (E.map (·.1)) ++ [w] := by
    rw [List.map_append]; exact firsts_snoc.trans (by simp only [mem_firsts])
  have tgt : ∀ p, firsts (((E ++ [(w, c)]).filter fun e => decide (e.1 = p)).map (·.2)) = if p = w ∧ (w, c) ∉ E then firsts ((E.filter fun e => decide (e.1 = p)).map (·.2)) ++ [c] else firsts ((E.filter fun e => decide (e.1 = p)).map (·.2)) := fun p => by
    rw [List.filter_append]
    by_cases e : w = p
    · subst e
      have : ([(w, c)].filter fun e : Way × Way => decide (e.1 = w)) = [(w, c)] := by simp
      have m : c ∈ (E.filter fun e => decide (e.1 = w)).map (·.2) ↔ (w, c) ∈ E := by simp
      rw [this, List.map_append]; refine firsts_snoc.trans ?_
      by_cases g : (w, c) ∈ E
      · rw [if_pos (m.2 g), if_neg fun o => o.2 g]
      · rw [if_neg fun o => g (m.1 o), if_pos ⟨rfl, g⟩]
    · have : ([(w, c)].filter fun x : Way × Way => decide (x.1 = p)) = [] := by simp [e]
      rw [this, List.append_nil, if_neg fun o => e o.1.symm]
  by_cases g : (w, c) ∈ E
  · rw [if_pos g]; unfold kidsOf
    have m : w ∈ firsts (E.map (·.1)) := mem_firsts.2 (List.mem_map.2 ⟨_, g, rfl⟩)
    rw [src, if_pos m]; refine List.map_congr_left fun p _ => ?_
    rw [tgt, if_neg fun o => o.2 g]
  · rw [if_neg g, kids_get inj]
    have base := map_dput (node := node) (g := fun p => (firsts ((E.filter fun e => decide (e.1 = p)).map (·.2))).map node) (w := w)
      (v := ((if w ∈ E.map (·.1) then some ((firsts ((E.filter fun e => decide (e.1 = w)).map (·.2))).map node) else none).getD []) ++ [node c])
      (nodup_firsts (l := E.map (·.1))) fun a ha => inj a (mem_firsts.1 ha)
    unfold kidsOf; rw [base, src]; refine List.map_congr_left fun p _ => ?_
    rw [tgt]; by_cases e : p = w
    · subst e; rw [if_pos ⟨rfl, g⟩, if_pos rfl]; by_cases m : p ∈ E.map (·.1)
      · rw [if_pos m]; simp
      · have : E.filter (fun e => decide (e.1 = p)) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          rw [decide_eq_true_eq]; intro q; exact m (List.mem_map.2 ⟨x, hx, q⟩)
        rw [if_neg m, this]; rfl
    · rw [if_neg fun o => e o.1, if_neg e]
theorem kids_congr {n m : Way → Node} {E : List (Way × Way)} (h : ∀ e ∈ E, n e.1 = m e.1 ∧ n e.2 = m e.2) : kidsOf n E = kidsOf m E := by
  unfold kidsOf; refine List.map_congr_left fun p hp => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (mem_firsts.1 hp)
  rw [(h e he).1]; congr 1; refine List.map_congr_left fun c hc => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (mem_firsts.1 hc)
  exact (h d (List.mem_filter.1 hd).1).2

/-- What is so after the steps E; L are the names of the tasks. -/
structure Grown (L : List (Node × T)) (E : List (Way × Way)) (t : Tree) : Prop where
  labels : t.labels = labelsOf L (waysOf E)
  next : t.next = (waysOf E).length + 1
  kids : t.kids = kidsOf (nodeOf (waysOf E)) E
  src : ∀ e ∈ E, Made (waysOf E) e.1
  from_ : ∀ e ∈ E, ∀ k l f, e.2 = (k, l ++ [f]) → e.1 = (k, l)
  cors : ∀ w f, Made (waysOf E) w → dget ((dget t.cors (nodeOf (waysOf E) w)).getD []) f = if (w.1, w.2 ++ [f]) ∈ waysOf E then some (nodeOf (waysOf E) (w.1, w.2 ++ [f])) else none
  free : ∀ n, t.next ≤ n → dget t.cors (.cor n) = none
theorem mem_ways {E : List (Way × Way)} {w : Way} : w ∈ waysOf E ↔ w.2 ≠ [] ∧ ∃ e ∈ E, e.2 = w := by
  unfold waysOf; rw [mem_firsts, List.mem_filter, List.mem_map]; constructor
  · rintro ⟨h, g⟩; exact ⟨fun e => (by rw [e] at g; cases g), h⟩
  · rintro ⟨g, h⟩; exact ⟨h, by cases e : w.2 with | nil => exact absurd e g | cons _ _ => rfl⟩
theorem made_end {E : List (Way × Way)} {e} (h : e ∈ E) : Made (waysOf E) e.2 := by
  by_cases g : e.2.2 = []
  · exact .inl g
  · exact .inr (mem_ways.2 ⟨g, e, h, rfl⟩)
theorem made_more {ds : List Way} {w x} (h : Made ds w) : Made (ds ++ [x]) w := h.imp id (List.mem_append_left _)
variable {L : List (Node × T)}
theorem grown_inj {E t} (h : Grown L E t) {w} (m : Made (waysOf E) w) : ∀ a ∈ E.map (·.1), nodeOf (waysOf E) a = nodeOf (waysOf E) w → a = w := fun a ha e => by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha; exact node_inj (h.src d hd) m e
theorem cor_step (hL : ∀ n, .cor n ∉ L.map (·.1)) {E t} (h : Grown L E t) {w : Way} (m : Made (waysOf E) w) (f : T) :
    ∃ t', corNode (nodeOf (waysOf E) w) f t = (nodeOf (waysOf (E ++ [(w, (w.1, w.2 ++ [f]))])) (w.1, w.2 ++ [f]), t') ∧ Grown L (E ++ [(w, (w.1, w.2 ++ [f]))]) t' ∧ Made (waysOf (E ++ [(w, (w.1, w.2 ++ [f]))])) (w.1, w.2 ++ [f]) := by
  have hw := h.cors w f m
  have ne : w.2 ++ [f] ≠ [] := by simp
  have fr : ∀ e ∈ E ++ [(w, (w.1, w.2 ++ [f]))], ∀ k l g, e.2 = (k, l ++ [g]) → e.1 = (k, l) := fun e he k l g q => by
    rcases List.mem_append.1 he with he | he
    · exact h.from_ e he k l g q
    · have := List.mem_singleton.1 he; subst this; dsimp only at q ⊢; injection q with q1 q2; have := List.append_inj' q2 rfl; rw [← q1, ← this.1]
  have W := ways_snoc (E := E) (e := (w, (w.1, w.2 ++ [f]))); rw [if_neg ne] at W
  have mm : ∀ W' : List Way, W' = waysOf (E ++ [(w, (w.1, w.2 ++ [f]))]) → Made W' (w.1, w.2 ++ [f]) := fun W' e => by rw [e]; exact made_end (e := (w, _)) (List.mem_append_right _ (List.mem_singleton.2 rfl))
  by_cases c : (w.1, w.2 ++ [f]) ∈ waysOf E
  · rw [if_pos c] at hw W
    obtain ⟨_, e, he, q⟩ := mem_ways.1 c
    have e1 := h.from_ e he _ _ _ q
    have inE : (w, (w.1, w.2 ++ [f])) ∈ E := by have : e = (w, (w.1, w.2 ++ [f])) := Prod.ext e1 q; rw [← this]; exact he
    refine ⟨t, ?_, ⟨by rw [W]; exact h.labels, by rw [W]; exact h.next, ?_, fun e he => ?_, fr, by rw [W]; exact h.cors, h.free⟩, mm _ rfl⟩
    · unfold corNode; dsimp only; rw [hw, W]
    · rw [W, kids_snoc (grown_inj h m), if_pos inE]; exact h.kids
    · rw [W]; rcases List.mem_append.1 he with he | he
      · exact h.src e he
      · rw [List.mem_singleton.1 he]; exact m
  · rw [if_neg c] at hw W
    have notE : (w, (w.1, w.2 ++ [f])) ∉ E := fun g => c (mem_ways.2 ⟨ne, _, g, rfl⟩)
    have new : nodeOf (waysOf E ++ [(w.1, w.2 ++ [f])]) (w.1, w.2 ++ [f]) = .cor t.next := by rw [node_new c ne, h.next]
    have srcs : ∀ e ∈ E ++ [(w, (w.1, w.2 ++ [f]))], Made (waysOf E) e.1 := fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact h.src e he
      · rw [List.mem_singleton.1 he]; exact m
    refine ⟨⟨dput t.labels (.cor t.next) f, dput t.kids (nodeOf (waysOf E) w) ((dget t.kids (nodeOf (waysOf E) w)).getD [] ++ [.cor t.next]), dput t.cors (nodeOf (waysOf E) w) (dput ((dget t.cors (nodeOf (waysOf E) w)).getD []) f (.cor t.next)), t.next + 1⟩, ?_, ⟨?_, ?_, ?_, fun e he => by rw [W]; exact made_more (srcs e he), fr, fun v g hv => ?_, fun n hn => ?_⟩, mm _ rfl⟩
    · unfold corNode; dsimp only; rw [hw, W, new]
    · rw [W]; dsimp only; rw [h.labels, h.next]
      have : Node.cor ((waysOf E).length + 1) ∉ (labelsOf L (waysOf E)).map (·.1) := fun g => by
        unfold labelsOf at g; rw [List.map_append] at g; rcases List.mem_append.1 g with g | g
        · exact hL _ g
        · rw [List.map_map] at g; obtain ⟨p, hp, q⟩ := List.mem_map.1 g
          have := List.mem_zipIdx hp; injection q with q; omega
      rw [dput_new this]; unfold labelsOf; simp [List.zipIdx_append]
    · rw [W]; dsimp only; rw [h.next, List.length_append]; rfl
    · rw [W]; dsimp only
      have cg : kidsOf (nodeOf (waysOf E)) E = kidsOf (nodeOf (waysOf E ++ [(w.1, w.2 ++ [f])])) E := kids_congr fun e he => ⟨(node_more (h.src e he)).symm, (node_more (made_end he)).symm⟩
      rw [kids_snoc (fun a ha e => ?_), if_neg notE, h.kids, cg, new, node_more m]
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
      exact node_inj (made_more (h.src d hd)) (made_more m) e
    · rw [W] at hv ⊢; dsimp only
      by_cases vw : v = w
      · subst vw; rw [node_more m, dget_dput, if_pos rfl, Option.getD_some, dget_dput]
        by_cases fg : f = g
        · subst fg; rw [if_pos rfl, if_pos (List.mem_append_right _ (List.mem_singleton.2 rfl)), new]
        · rw [if_neg fg, h.cors v g m]
          have ng : (v.1, v.2 ++ [g]) ≠ (v.1, v.2 ++ [f]) := fun q => by injection q with _ q; have := List.append_inj' q rfl; exact fg (by have := this.2; cases this; rfl)
          by_cases i : (v.1, v.2 ++ [g]) ∈ waysOf E
          · rw [if_pos i, if_pos (List.mem_append_left _ i), node_more (.inr i)]
          · rw [if_neg i, if_neg fun q => (List.mem_append.1 q).elim i fun q => ng (List.mem_singleton.1 q)]
      · have nn : nodeOf (waysOf E ++ [(w.1, w.2 ++ [f])]) w ≠ nodeOf (waysOf E ++ [(w.1, w.2 ++ [f])]) v := fun q => vw (node_inj (made_more m) hv q).symm
        rw [← node_more (x := (w.1, w.2 ++ [f])) m, dget_dput, if_neg nn]
        by_cases o : Made (waysOf E) v
        · rw [node_more o, h.cors v g o]
          have ng : (v.1, v.2 ++ [g]) ≠ (w.1, w.2 ++ [f]) := fun q => by injection q with q1 q; have := List.append_inj' q rfl; exact vw (Prod.ext q1 this.1)
          by_cases i : (v.1, v.2 ++ [g]) ∈ waysOf E
          · rw [if_pos i, if_pos (List.mem_append_left _ i), node_more (.inr i)]
          · rw [if_neg i, if_neg fun q => (List.mem_append.1 q).elim i fun q => ng (List.mem_singleton.1 q)]
        · have vn : v = (w.1, w.2 ++ [f]) := by
            rcases hv with q | q
            · exact absurd (.inl q) o
            · exact (List.mem_append.1 q).elim (fun q => absurd (.inr q) o) List.mem_singleton.1
          rw [vn, new, h.free _ (Nat.le_refl _)]; rw [if_neg]; · rfl
          intro q; rcases List.mem_append.1 q with q | q
          · obtain ⟨_, e, he, r⟩ := mem_ways.1 q
            have := h.src e he; rw [h.from_ e he _ _ _ r] at this
            exact this.elim ne c
          · have := List.mem_singleton.1 q; injection this with _ q; have := congrArg List.length q; simp at this
    · dsimp only at hn ⊢; rw [dget_dput, if_neg, h.free n (by omega)]
      intro q; unfold nodeOf at q; split at q
      · cases q
      · rename_i z; injection q with q; have := List.idxOf_lt_length_iff.2 (m.resolve_left z); rw [h.next] at hn; omega
theorem walk_grown (hL : ∀ n, .cor n ∉ L.map (·.1)) : ∀ (l : List T) {E t} (w : Way), Grown L E t → Made (waysOf E) w →
    ∃ t', walk (nodeOf (waysOf E) w) l t = (nodeOf (waysOf (E ++ steps w l)) (w.1, w.2 ++ l), t') ∧ Grown L (E ++ steps w l) t' ∧ Made (waysOf (E ++ steps w l)) (w.1, w.2 ++ l)
  | [], E, t, w, h, m => by simp only [steps, List.append_nil, walk]; exact ⟨t, rfl, h, m⟩
  | f :: l, E, t, w, h, m => by
    obtain ⟨t1, e1, g1, m1⟩ := cor_step hL h m f
    obtain ⟨t2, e2, g2, m2⟩ := walk_grown hL l (w.1, w.2 ++ [f]) g1 m1
    refine ⟨t2, ?_, ?_, ?_⟩
    · simp only [walk, e1, e2]; simp [steps, List.append_assoc]
    · simpa [steps, List.append_assoc] using g2
    · simpa [steps, List.append_assoc] using m2
theorem child_grown {E t} (h : Grown L E t) {w : Way} (m : Made (waysOf E) w) (c : Key) : Grown L (E ++ [(w, (c, []))]) (addChild (nodeOf (waysOf E) w) (.task c) t) := by
  have W : waysOf (E ++ [(w, ((c, []) : Way))]) = waysOf E := by rw [ways_snoc, if_pos rfl]
  have tn : Node.task c = nodeOf (waysOf E) (c, []) := by unfold nodeOf; rw [if_pos rfl]
  have memk : .task c ∈ (dget t.kids (nodeOf (waysOf E) w)).getD [] ↔ (w, ((c, []) : Way)) ∈ E := by
    rw [h.kids, kids_get (grown_inj h m)]; constructor
    · intro g; split at g
      · rw [Option.getD_some] at g; obtain ⟨x, hx, q⟩ := List.mem_map.1 g
        obtain ⟨e, he, r⟩ := List.mem_map.1 (mem_firsts.1 hx)
        have he' := List.mem_filter.1 he
        have : x = (c, []) := node_inj (ds := waysOf E) (by rw [← r]; exact made_end he'.1) (.inl rfl) (q.trans tn)
        have r1 := of_decide_eq_true he'.2
        have : e = (w, (c, [])) := Prod.ext r1 (r.trans this); rw [← this]; exact he'.1
      · cases g
    · intro g; rw [if_pos (List.mem_map.2 ⟨_, g, rfl⟩), Option.getD_some]
      exact List.mem_map.2 ⟨(c, []), mem_firsts.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨g, decide_eq_true rfl⟩, rfl⟩), tn.symm⟩
  have fr : ∀ e ∈ E ++ [(w, ((c, []) : Way))], ∀ k l f, e.2 = (k, l ++ [f]) → e.1 = (k, l) := fun e he k l f q => by
    rcases List.mem_append.1 he with he | he
    · exact h.from_ e he k l f q
    · rw [List.mem_singleton.1 he] at q; injection q with _ q; simp at q
  have sr : ∀ e ∈ E ++ [(w, ((c, []) : Way))], Made (waysOf E) e.1 := fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact h.src e he
    · rw [List.mem_singleton.1 he]; exact m
  unfold addChild; dsimp only
  by_cases g : (w, ((c, []) : Way)) ∈ E
  · rw [if_pos (memk.2 g)]
    exact ⟨by rw [W]; exact h.labels, by rw [W]; exact h.next, by rw [W, kids_snoc (grown_inj h m), if_pos g]; exact h.kids, by rw [W]; exact sr, fr, by rw [W]; exact h.cors, h.free⟩
  · rw [if_neg fun q => g (memk.1 q)]
    exact ⟨by rw [W]; exact h.labels, by rw [W]; exact h.next, by rw [W, kids_snoc (grown_inj h m), if_neg g, ← h.kids, ← tn], by rw [W]; exact sr, fr, by rw [W]; exact h.cors, h.free⟩
theorem awaits_grown (hL : ∀ n, .cor n ∉ L.map (·.1)) : ∀ (l : List (Key × List T × Key)) {E t}, Grown L E t →
    Grown L (E ++ l.flatMap fun a => steps (a.1, []) a.2.1.reverse ++ [((a.1, a.2.1.reverse), (a.2.2, []))]) (l.foldl treeAwait t)
  | [], E, t, h => by simpa using h
  | a :: l, E, t, h => by
    obtain ⟨t1, e1, g1, m1⟩ := walk_grown hL a.2.1.reverse (a.1, []) h (.inl rfl)
    have : nodeOf (waysOf E) (a.1, []) = .task a.1 := by unfold nodeOf; rw [if_pos rfl]
    rw [this] at e1
    have := awaits_grown hL l (child_grown g1 m1 a.2.2)
    rw [List.foldl_cons]; unfold treeAwait at this ⊢; dsimp only at this ⊢; rw [e1]
    simpa [List.append_assoc] using this
theorem leaves_grown (hL : ∀ n, .cor n ∉ L.map (·.1)) (aw : List (Key × List T × Key)) (st : List (Key × List T)) : ∀ (l : List (Key × T)) {E t}, Grown L E t →
    Grown L (E ++ l.flatMap fun p => if p.1 ∈ aw.map (·.1) then [] else steps (p.1, []) ((dget st p.1).getD []).reverse) (l.foldl (treeLeaf aw st) t)
  | [], E, t, h => by simpa using h
  | a :: l, E, t, h => by
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    refine leaves_grown hL aw st l ?_
    unfold treeLeaf; split
    · simpa using h
    · cases d : dget st a.1 with
      | none => simpa [steps] using h
      | some s =>
        obtain ⟨t1, e1, g1, _⟩ := walk_grown hL s.reverse (a.1, []) h (.inl rfl)
        have : nodeOf (waysOf E) (a.1, []) = .task a.1 := by unfold nodeOf; rw [if_pos rfl]
        rw [this] at e1; dsimp only; rw [e1]; exact g1
theorem grown_all (i : Ix) : Grown (i.names.map fun p => (Node.task p.1, p.2)) (stepsOf i) (i.names.foldl (treeLeaf i.awaits i.stacks) (i.awaits.foldl treeAwait { labels := i.names.map fun p => (.task p.1, p.2) })) := by
  have hL : ∀ n, Node.cor n ∉ (i.names.map fun p => (Node.task p.1, p.2)).map (·.1) := fun n h => by
    rw [List.map_map] at h; obtain ⟨_, _, q⟩ := List.mem_map.1 h; cases q
  have h0 : Grown (i.names.map fun p => (Node.task p.1, p.2)) [] { labels := i.names.map fun p => (Node.task p.1, p.2) } :=
    ⟨by simp [labelsOf, waysOf, firsts], rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ => by simp [waysOf, firsts, dget], fun _ _ => rfl⟩
  have h2 := leaves_grown hL i.awaits i.stacks i.names (awaits_grown hL i.awaits h0)
  rw [List.nil_append] at h2; exact h2
theorem buildTree_law : BuildTree buildTree := fun i _ => Prod.ext (grown_all i).labels (grown_all i).kids
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.Tools
