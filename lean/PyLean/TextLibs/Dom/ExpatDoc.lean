import PyLean.TextLibs.Dom.ExpatLaw

/-!
A whole document: what `parseString` gives for the calls that expat makes for an XML declaration, comments and processing instructions, a DOCTYPE with its declarations, and the content after it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- What stands in an internal subset -/
inductive Dl
  | ent (d : Decl) (param : Bool)
  | nota (d : Decl)
  | elem (name : T) (ctype : Nat)
  | att (elem name type : T) (dflt : Option T) (req : Bool)
  | com (d : T)
  | pi (target data : T)
def Dl.ev : Dl → Ev
  | .ent d p => .entity d.name p d.value d.sys d.pub d.nota
  | .nota d => .notation d.name d.sys d.pub
  | .elem n t => .elDecl n t
  | .att e n t d r => .attDecl e n t d r
  | .com d => .com d
  | .pi t d => .pi t d
structure Dtd where
  name : T
  sys : Option T
  pub : Option T
  /-- the declarations between the brackets, if there are brackets -/
  sub : Option (List Dl)
/-- A document: the XML declaration, comments and processing instructions before the DOCTYPE, the DOCTYPE, and all that follows -/
structure Dc where
  decl : Option (Option T × Option T × Int)
  before : Ct
  dt : Option Dtd
  after : Ct
def Dtd.evs (d : Dtd) : List Ev := .startDt d.name d.sys d.pub d.sub.isSome :: ((d.sub.getD []).map Dl.ev ++ [.endDt])
def Dc.evs (D : Dc) : List Ev := (match D.decl with | some (v, e, a) => [Ev.xmlDecl v e a] | none => []) ++ (events D.before ++ ((match D.dt with | some d => d.evs | none => []) ++ events D.after))
/-- No element -/
def Misc : Ct → Prop
  | .nil => True
  | .com _ r | .pi _ _ r => Misc r
  | _ => False

/-! ### What the declarations say -/
/-- The general entities, in order; none when the option leaves them out -/
def entsOf (o : Opt) (ds : List Dl) : List Decl := if o.entities = true then ds.filterMap fun | .ent d false => some d | _ => none else []
def notsOf (ds : List Dl) : List Decl := ds.filterMap fun | .nota d => some { d with nota := none, value := none } | _ => none
/-- The attributes that are declared for the element q -/
def attsFor (q : T) (ds : List Dl) : List (T × T × Option T × Bool) := ds.filterMap fun | .att e n t d r => if e = q then some (n, t, d, r) else none | _ => none
/-- The content types that are declared for the element q -/
def modelsFor (q : T) (ds : List Dl) : List Nat := ds.filterMap fun | .elem n t => if n = q then some t else none | _ => none
/-- The table has, for each element name: nothing when no declaration names it, and else its declared attributes in order and its content type. -/
def TableOk (I : List (T × Info)) (ds : List Dl) : Prop := ∀ q, getInfo q I = if attsFor q ds = [] ∧ modelsFor q ds = [] then none else some { attrs := attsFor q ds, model := (modelsFor q ds).head? }
def Twice (ds : List Dl) : Prop := ∃ q, 2 ≤ (modelsFor q ds).length
def Dc.decls (D : Dc) : List Dl := match D.dt with | some d => d.sub.getD [] | none => []

theorem getInfo_set (n : T) (i : Info) (q : T) : ∀ I, getInfo q (setInfo n i I) = if q = n then some i else getInfo q I
  | [] => by unfold setInfo getInfo; by_cases h : q = n
             · subst h; simp
             · rw [if_neg h, if_neg (fun e => h e.symm)]; rfl
  | (m, j) :: r => by
    unfold setInfo
    by_cases hm : m = n
    · subst hm; rw [if_pos rfl]; unfold getInfo
      by_cases h : q = m
      · subst h; simp
      · rw [if_neg h, if_neg (fun e => h e.symm), if_neg (fun e => h e.symm)]
    · rw [if_neg hm]; unfold getInfo
      by_cases h : m = q
      · subst h; rw [if_pos rfl, if_neg hm, if_pos rfl]
      · rw [if_neg h, if_neg h]; exact getInfo_set n i q r
/-- The state inside the brackets -/
structure InDt (o : Opt) (s : B) : Prop where
  dt : hasDt s = true
  ent : s.ent = o.entities
  nota : s.nota = true
  com : s.com = false
  pi : s.pi = false
theorem decl_step {o : Opt} (hf : o.flt = none) (I0 : List (T × Info)) {s : B} (K : InDt o s) (ds : List Dl) (T0 : TableOk s.info ds) (d : Dl) (e : Twice (ds ++ [d]) → False) :
    ∃ s1, on o d.ev s = Xb.ok s1 ∧ s1 = { s with info := s1.info, ents := s.ents ++ entsOf o [d], nots := s.nots ++ notsOf [d] } ∧ TableOk s1.info (ds ++ [d]) := by
  have ap : ∀ q, attsFor q (ds ++ [d]) = attsFor q ds ++ attsFor q [d] ∧ modelsFor q (ds ++ [d]) = modelsFor q ds ++ modelsFor q [d] := fun q => ⟨List.filterMap_append, List.filterMap_append⟩
  have same : (∀ q, attsFor q [d] = [] ∧ modelsFor q [d] = []) → TableOk s.info (ds ++ [d]) := fun h q => by rw [(ap q).1, (ap q).2, (h q).1, (h q).2, List.append_nil, List.append_nil]; exact T0 q
  have hdt := K.dt
  cases d with
  | ent d p =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.ent = true then onEntity o ⟨d.name, d.pub, d.sys, d.nota, d.value⟩ p s else _) = _ ∧ _
    by_cases h : o.entities = true
    · rw [if_pos (by rw [K.ent, h])]; unfold onEntity
      cases p with
      | true => rw [if_pos (.inl rfl)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf], t⟩
      | false => rw [if_neg (by simp [h]), if_neg (by rw [hdt]; simp), hf]; exact ⟨_, rfl, by cases s; simp [entsOf, notsOf, h], t⟩
    · rw [if_neg (by rw [K.ent]; exact h)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf, h], t⟩
  | nota d =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.nota = true then onNotation o ⟨d.name, d.pub, d.sys, none, none⟩ s else _) = _ ∧ _
    rw [if_pos K.nota]; unfold onNotation; rw [if_neg (by rw [hdt]; simp), hf]
    exact ⟨_, rfl, by cases s; simp [entsOf, notsOf], t⟩
  | com d =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.com = true then _ else _) = _ ∧ _
    rw [if_neg (by rw [K.com]; simp)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf], t⟩
  | pi x d =>
    have t := same fun q => ⟨rfl, rfl⟩
    show ∃ s1, (if s.pi = true then _ else _) = _ ∧ _
    rw [if_neg (by rw [K.pi]; simp)]; exact ⟨s, rfl, by cases s; simp [entsOf, notsOf], t⟩
  | att el n ty df r =>
    refine ⟨_, rfl, by cases s; simp [entsOf, notsOf], fun q => ?_⟩
    dsimp only
    rw [getInfo_set, (ap q).1, (ap q).2]
    have m0 : modelsFor q [.att el n ty df r] = [] := rfl
    have a0 : attsFor q [.att el n ty df r] = if el = q then [(n, ty, df, r)] else [] := by
      by_cases h : el = q <;> simp [attsFor, h]
    rw [m0, a0, List.append_nil]
    by_cases h : q = el
    · subst h; rw [if_pos rfl, if_pos rfl, if_neg (by simp), T0 q]
      by_cases h2 : attsFor q ds = [] ∧ modelsFor q ds = []
      · rw [if_pos h2, h2.1, h2.2]; rfl
      · rw [if_neg h2]; rfl
    · rw [if_neg h, if_neg (show ¬el = q from fun e => h e.symm), List.append_nil]; exact T0 q
  | elem n t =>
    have m0 : ∀ q, modelsFor q [.elem n t] = if n = q then [t] else [] := fun q => by by_cases h : n = q <;> simp [modelsFor, h]
    have a0 : ∀ q, attsFor q [.elem n t] = [] := fun q => rfl
    have mn : modelsFor n ds = [] := by
      cases h : modelsFor n ds with
      | nil => rfl
      | cons a l => exact (e ⟨n, by rw [(ap n).2, m0, if_pos rfl, h]; simp⟩).elim
    show ∃ s1, onElDecl n t s = _ ∧ _
    unfold onElDecl
    have key : ∀ i : Info, i.attrs = attsFor n ds → i.model = some t → TableOk (setInfo n i s.info) (ds ++ [.elem n t]) := fun i h1 h2 q => by
      rw [getInfo_set, (ap q).1, (ap q).2, m0, a0, List.append_nil]
      by_cases h : q = n
      · subst h; rw [if_pos rfl, if_pos rfl, if_neg (by simp), mn, ← h1]; cases i; simp only at h2; subst h2; rfl
      · rw [if_neg h, if_neg (show ¬n = q from fun e => h e.symm), List.append_nil]; exact T0 q
    have hh := T0 n; rw [mn] at hh
    by_cases ha : attsFor n ds = []
    · rw [if_pos ⟨ha, rfl⟩] at hh; rw [hh]
      exact ⟨_, rfl, by cases s; simp [entsOf, notsOf], key _ ha.symm rfl⟩
    · rw [if_neg (fun h => ha h.1)] at hh; rw [hh]; dsimp only
      rw [if_neg (by simp)]
      exact ⟨_, rfl, by cases s; simp [entsOf, notsOf], key _ rfl rfl⟩
theorem twice_mono {ds : List Dl} (es : List Dl) (h : Twice ds) : Twice (ds ++ es) := by
  obtain ⟨q, h⟩ := h; refine ⟨q, ?_⟩; rw [show modelsFor q (ds ++ es) = modelsFor q ds ++ modelsFor q es from List.filterMap_append, List.length_append]; omega
theorem entsOf_append (o : Opt) (a b : List Dl) : entsOf o (a ++ b) = entsOf o a ++ entsOf o b := by unfold entsOf; split; exact List.filterMap_append; rfl
theorem decls_ok {o : Opt} (hf : o.flt = none) : ∀ (es ds : List Dl) (s : B), InDt o s → TableOk s.info ds → ¬Twice (ds ++ es) →
    ∃ s1, run o (es.map Dl.ev) s = Xb.ok s1 ∧ s1 = { s with info := s1.info, ents := s.ents ++ entsOf o es, nots := s.nots ++ notsOf es } ∧ TableOk s1.info (ds ++ es)
  | [], ds, s, K, T0, _ => ⟨s, rfl, by cases s; simp [entsOf, notsOf], by simpa using T0⟩
  | d :: es, ds, s, K, T0, nt => by
    have e0 : ds ++ d :: es = ds ++ [d] ++ es := by simp
    obtain ⟨a, a1, a2, a3⟩ := decl_step hf s.info K ds T0 d fun h => nt (e0 ▸ twice_mono es h)
    have K' : InDt o a := by rw [a2]; exact ⟨K.dt, K.ent, K.nota, K.com, K.pi⟩
    obtain ⟨b, b1, b2, b3⟩ := decls_ok hf es (ds ++ [d]) a K' a3 (by rw [← e0]; exact nt)
    refine ⟨b, by rw [List.map_cons, run_cons o _ _ a1, b1], ?_, by rw [e0]; exact b3⟩
    have h1 : entsOf o (d :: es) = entsOf o [d] ++ entsOf o es := entsOf_append o [d] es
    have h2 : notsOf (d :: es) = notsOf [d] ++ notsOf es := List.filterMap_append (l := [d])
    rw [b2, a2, h1, h2]; simp
/-- A second ELEMENT declaration for a name: AssertionError without a text. The heap is as it was. -/
theorem decls_twice {o : Opt} (hf : o.flt = none) (r : List Ev) : ∀ (es ds : List Dl) (s : B), InDt o s → TableOk s.info ds → ¬Twice ds → Twice (ds ++ es) →
    ∃ s1, run o (es.map Dl.ev ++ r) s = fail (asrt none) s1 ∧ s1.h = s.h
  | [], ds, s, K, T0, n1, n2 => absurd (by simpa using n2) n1
  | d :: es, ds, s, K, T0, n1, n2 => by
    have e0 : ds ++ d :: es = ds ++ [d] ++ es := by simp
    by_cases nt : Twice (ds ++ [d])
    · obtain ⟨q, hq⟩ := nt
      have a0 : (modelsFor q ds).length < 2 := Nat.lt_of_not_le fun h => n1 ⟨q, h⟩
      rw [show modelsFor q (ds ++ [d]) = modelsFor q ds ++ modelsFor q [d] from List.filterMap_append, List.length_append] at hq
      cases d with
      | elem n t =>
        have m0 : modelsFor q [.elem n t] = if n = q then [t] else [] := by by_cases h : n = q <;> simp [modelsFor, h]
        rw [m0] at hq
        by_cases h : n = q
        · subst h
          rw [if_pos rfl] at hq
          have h1 := T0 n
          have ne : modelsFor n ds ≠ [] := fun h => by rw [h] at hq; simp at hq
          rw [if_neg (fun h => ne h.2)] at h1
          have e1 : on o (Dl.elem n t).ev s = fail (asrt none) s := by
            show onElDecl n t s = _
            unfold onElDecl; rw [h1]; dsimp only; rw [if_pos]
            intro h; exact ne (List.head?_eq_none_iff.1 h)
          exact ⟨s, by rw [List.map_cons, List.cons_append, run, e1]; rfl, rfl⟩
        · rw [if_neg h] at hq; simp at hq; omega
      | _ => simp [modelsFor] at hq; simp [modelsFor] at a0; omega
    · obtain ⟨a, a1, a2, a3⟩ := decl_step hf s.info K ds T0 d nt
      have K' : InDt o a := by rw [a2]; exact ⟨K.dt, K.ent, K.nota, K.com, K.pi⟩
      obtain ⟨b, b1, b2⟩ := decls_twice hf r es (ds ++ [d]) a K' a3 nt (by rw [← e0]; exact n2)
      exact ⟨b, by rw [List.map_cons, List.cons_append, run_cons o _ _ a1, b1], b2.trans (by rw [a2])⟩

/-! ### The DOCTYPE and the document -/
theorem com_fin {o : Opt} (hf : o.flt = none) (d : T) (s : B) : (on o (.com d) s).2.finE = s.finE := by
  show (if s.com = true then onCom o d s else Xb.ok s).2.finE = _
  split
  · unfold onCom put judge; dsimp only; rw [hf]; cases s.cur <;> rfl
  · rfl
theorem pi_fin {o : Opt} (hf : o.flt = none) (t d : T) (s : B) : (on o (.pi t d) s).2.finE = s.finE := by
  show (if s.pi = true then onPi o t d s else Xb.ok s).2.finE = _
  split
  · unfold onPi put judge; dsimp only; rw [hf]; cases s.cur <;> rfl
  · rfl
theorem step_fin {o : Opt} {e : Ev} {r : List Ev} {s s' : B} (h : run o (e :: r) s = Xb.ok s') : ∃ a, on o e s = Xb.ok a ∧ run o r a = Xb.ok s' := by
  rw [run] at h
  generalize on o e s = x at h ⊢
  obtain ⟨x, a⟩ := x
  cases x with
  | error e => cases h
  | ok u => exact ⟨a, rfl, h⟩
theorem misc_fin {o : Opt} (hf : o.flt = none) (t : Ct) : ∀ (s s' : B), Misc t → run o (events t) s = Xb.ok s' → s'.finE = s.finE := by
  induction t with
  | nil => intro s s' _ h; injection h with _ h; rw [← h]
  | com d r ih =>
    intro s s' m h; obtain ⟨a, a1, a2⟩ := step_fin h
    have := com_fin hf d s; rw [a1] at this; rw [ih a s' m a2]; exact this
  | pi x d r ih =>
    intro s s' m h; obtain ⟨a, a1, a2⟩ := step_fin h
    have := pi_fin hf x d s; rw [a1] at this; rw [ih a s' m a2]; exact this
  | el => intro _ _ m; exact m.elim
  | text => intro _ _ m; exact m.elim
  | cdata => intro _ _ m; exact m.elim
/-- The node of the DOCTYPE. Its name is what stands behind the first colon (`DocumentType.__init__` splits it). -/
def dtNode (d : Dtd) (doc : Nat) : Nd := { ty := 10, name := (nssplit d.name).2, pub := d.pub, sys := d.sys, noName := decide (d.name = []), doc := some doc }
theorem startDt_eq {o : Opt} (hf : o.flt = none) (s : B) (d : Dtd) (doc : Nat) (hd : s.doc = doc) (g : H) (hg : appendRaw doc s.h.top (alloc (dtNode d doc) s.h).2 = g) :
    on o (.startDt d.name d.sys d.pub d.sub.isSome) s = Xb.ok (if d.sub.isSome = true then { s with h := g.upd doc fun x => { x with doctype := some s.h.top }, com := false, pi := false, endDt := true, ents := [], nots := [] } else { s with h := g.upd doc fun x => { x with doctype := some s.h.top } }) := by
  subst hd hg
  show onStartDt o _ _ _ _ s = _
  unfold onStartDt createDocumentType
  rw [hf]
  show andThen (Xb.ok { s with h := (appendRaw s.doc s.h.top ((alloc _ s.h).2.upd s.h.top _)).upd s.doc _ }) _ = _
  rw [upd_alloc, andThen_ok]
  split <;> rfl
/-- What changes in the Document itself keeps all links. -/
theorem docUpd_ok {o : Opt} {s : B} {c : Nat} (K : Ok o s c) (f : Nd → Nd) (hf : ∀ x, (f x).ty = x.ty ∧ (f x).kids = x.kids ∧ (f x).parent = x.parent ∧ (f x).prev = x.prev ∧ (f x).next = x.next) : Ok o { s with h := s.h.upd c f } c := by
  have e : ∀ y, ((s.h.upd c f).nd y).ty = (s.h.nd y).ty ∧ ((s.h.upd c f).nd y).kids = (s.h.nd y).kids ∧ ((s.h.upd c f).nd y).parent = (s.h.nd y).parent ∧ ((s.h.upd c f).nd y).prev = (s.h.nd y).prev ∧ ((s.h.upd c f).nd y).next = (s.h.nd y).next := fun y => by
    rw [upd_nd]; split; exact hf _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨K.cur, K.lt, K.good.ext (Nat.le_refl _) (fun y _ => e y) fun y hy => ?_, ?_, ?_, ?_, K.crut, K.chars, K.pi, K.com, K.cds, K.cd, K.nsq, K.fin⟩
  · have f := e y; have a := K.good.free y hy; have b := K.good.links_.free y a.1
    exact ⟨f.2.2.1.trans a.1, f.2.2.2.1.trans b.1, f.2.2.2.2.trans b.2, .inl (f.2.1.trans a.2)⟩
  · show childTypes ((s.h.upd c f).nd c).ty ≠ []; rw [(e c).1]; exact K.cl
  · show ((s.h.upd c f).nd c).ty ≠ 2; rw [(e c).1]; exact K.c2
  · show c ∉ ((s.h.upd c f).nd c).kids; rw [(e c).2.1]; exact K.cc

/-- The document in the heap g of the builder s, which has come from h: a new Document with the XML declaration in its fields; its children are the nodes l1 for what stands before the DOCTYPE, the DocumentType, and the nodes l2 for the content after it. Parents and siblings agree with the lists of children everywhere (`Good`), and nothing that was there has changed. -/
structure DocBuilt (o : Opt) (D : Dc) (sub : Option T) (h : H) (s : B) : Prop where
  good : Good s.h
  top : h.top < s.h.top
  old : ∀ y < h.top, norm (s.h.nd y) = norm (h.nd y)
  ents : s.ents = entsOf o D.decls
  nots : s.nots = notsOf D.decls
  info : TableOk s.info D.decls
  tree : ∃ (l1 l2 : List Nat) (dn : Option Nat), (s.h.nd h.top).kids = l1 ++ dn.toList ++ l2 ∧
    Desc s.h (IsD h.top) (h.top + 1) s.h.top l1 (treeOf o [] none D.before) ∧ Desc s.h (IsD h.top) (h.top + 1) s.h.top l2 (treeOf o s.info none D.after) ∧
    norm { s.h.nd h.top with kids := [] } = norm { ty := 9, name := cs "#document", ver := D.decl.bind (·.1), enc := D.decl.bind (·.2.1), alone := D.decl.bind fun d => if d.2.2 ≥ 0 then some (decide (d.2.2 ≠ 0)) else none, doctype := dn } ∧
    (match D.dt, dn with
      | none, none => True
      | some d, some n => h.top < n ∧ n < s.h.top ∧ lk (s.h.nd n) = lk { dtNode d h.top with sub := sub }
      | _, _ => False)
/-- parseString without a filter. Two ELEMENT declarations for one name: a bare AssertionError. Else the document. -/
def DocLaw (p : Opt → List Ev → Option T → H → Except E Nat × B) : Prop := ∀ (o : Opt) (D : Dc) (sub : Option T) (h : H), o.flt = none → Good h → Misc D.before → CtOk o D.after →
  (¬Twice D.decls → ∃ s, p o D.evs sub h = (.ok h.top, s) ∧ DocBuilt o D sub h s) ∧
  (Twice D.decls → ∃ s, p o D.evs sub h = (.error ⟨"AssertionError", []⟩, s) ∧ ∀ y < h.top, norm (s.h.nd y) = norm (h.nd y))

theorem misc_ok {o : Opt} : ∀ t : Ct, Misc t → CtOk o t
  | .nil, _ => trivial
  | .com _ r, h => misc_ok r h
  | .pi _ _ r, h => misc_ok r h
theorem misc_info {o : Opt} (I : List (T × Info)) : ∀ (t : Ct), Misc t → treeOf o I none t = treeOf o [] none t
  | .nil, _ => rfl
  | .com _ r, h => by unfold treeOf; rw [misc_info I r h]
  | .pi _ _ r, h => by unfold treeOf; rw [misc_info I r h]
theorem misc_last {h : H} {dc : Option Nat → Prop} {lo hi : Nat} {o : Opt} {I : List (T × Info)} : ∀ (t : Ct) (l : List Nat), Misc t → Desc h dc lo hi l (treeOf o I none t) → ∀ x ∈ l, (h.nd x).ty ≠ 3
  | .nil, l, _, D => by unfold treeOf at D; cases D; intro x hx; cases hx
  | .com d r, l, m, D => by
    unfold treeOf at D
    split at D
    · simp only [pendTr, Tr.app] at D
      generalize ht : Tr.leaf 8 (cs "#comment") d (treeOf o I none r) = t at D
      cases D with
      | nil => cases ht
      | el => cases ht
      | leaf c r' n c1 c2 c3 c4 D =>
        injection ht with t1 t2 t3 t4; subst t4
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · rw [← t1]; decide
        · exact misc_last r _ m D x hx
    · exact misc_last r l m D
  | .pi x' d r, l, m, D => by
    unfold treeOf at D
    simp only [pendTr, Tr.app] at D
    generalize ht : Tr.leaf 7 x' d (treeOf o I none r) = t at D
    cases D with
    | nil => cases ht
    | el => cases ht
    | leaf c r' n c1 c2 c3 c4 D =>
      injection ht with t1 t2 t3 t4; subst t4
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · rw [← t1]; decide
      · exact misc_last r _ m D x hx
theorem B.ext' {x y : B} (h1 : x.h = y.h) (h2 : x.doc = y.doc) (h3 : x.cur = y.cur) (h4 : x.info = y.info) (h5 : x.cd = y.cd) (h6 : x.cont = y.cont) (h7 : x.nsq = y.nsq) (h8 : x.ents = y.ents) (h9 : x.nots = y.nots) (h10 : x.first = y.first)
    (h11 : x.crut = y.crut) (h12 : x.finE = y.finE) (h13 : x.pi = y.pi) (h14 : x.com = y.com) (h15 : x.chars = y.chars) (h16 : x.cds = y.cds) (h17 : x.ent = y.ent) (h18 : x.nota = y.nota) (h19 : x.endDt = y.endDt) : x = y := by
  cases x; cases y; simp only at *; subst_vars; rfl
/-- The new Document, with the XML declaration -/
def doc0 (D : Dc) : Nd := { ty := 9, name := cs "#document", ver := D.decl.bind (·.1), enc := D.decl.bind (·.2.1), alone := D.decl.bind fun d => if d.2.2 ≥ 0 then some (decide (d.2.2 ≠ 0)) else none }
theorem docLaw_proven : DocLaw parse := by
  intro o D sub h hf G m0 okA
  -- the first state, and the XML declaration
  have G0 : Good (alloc (doc0 D) h).2 := G.alloc _ rfl ⟨rfl, rfl, rfl⟩
  let s0 : B := { init o h with h := (alloc (doc0 D) h).2 }
  have n0 : s0.h.nd h.top = doc0 D := if_pos rfl
  have K0 : Ok o s0 h.top := ⟨rfl, Nat.lt_succ_self _, G0, by rw [n0]; exact (by decide : childTypes 9 ≠ []), by rw [n0]; exact (by decide : (9 : Nat) ≠ 2), by rw [n0]; exact List.not_mem_nil, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  have old0 : ∀ y < h.top, s0.h.nd y = h.nd y := fun y hy => if_neg (by omega)
  have R0 : ∀ r, run o ((match D.decl with | some (v, e, a) => [Ev.xmlDecl v e a] | none => []) ++ r) (init o h) = run o r s0 := by
    intro r
    cases hd : D.decl with
    | none =>
      have : init o h = s0 := by simp only [s0, doc0, hd]; rfl
      rw [this]; rfl
    | some x =>
      obtain ⟨v, e, a⟩ := x
      refine run_cons o _ _ ?_
      show onXmlDecl v e a (init o h) = _
      unfold onXmlDecl; simp only [s0]; congr 1
      show ({ init o h with h := (alloc _ h).2.upd h.top _ } : B) = _
      rw [upd_alloc]; simp only [doc0, hd]; rfl
  -- what stands before the DOCTYPE
  have t0 : s0.h.top = h.top + 1 := rfl
  obtain ⟨s1, r1, S1⟩ := content_ok hf D.before s0 h.top (h.top + 1) [] none (misc_ok _ m0) K0 (Nat.lt_succ_self _) (Nat.le_refl _) ⟨[], by rw [n0]; rfl, .nil, fun _ x hx => by cases hx⟩
  have f1 := misc_fin hf _ _ _ m0 r1
  obtain ⟨l1, k1, D1⟩ := S1.kids
  rw [List.nil_append] at k1
  have i1 : s1.info = [] := S1.pre.same.info
  have d1 : s1.doc = h.top := S1.pre.same.doc
  have e1 : s1.ents = [] ∧ s1.nots = [] ∧ s1.ent = o.entities ∧ s1.nota = true ∧ s1.endDt = false := S1.pre.same.ents
  have nt1 := misc_last D.before l1 m0 D1
  have tp1 := S1.pre.top
  have o1 : ∀ y < h.top, norm (s1.h.nd y) = norm (h.nd y) := fun y hy => (S1.pre.far y (by omega) (by omega) (by rw [n0]; exact List.not_mem_nil)).trans (by rw [old0 y hy])
  have self1 : norm { s1.h.nd h.top with kids := [] } = norm (doc0 D) := S1.pre.self.trans (by rw [n0]; rfl)
  have start : ∀ r, run o ((match D.decl with | some (v, e, a) => [Ev.xmlDecl v e a] | none => []) ++ (events D.before ++ r)) (init o h) = run o r s1 := fun r => by rw [R0, run_append o _ _ r1]
  cases hdt : D.dt with
  | none =>
    have dn : D.decls = [] := by unfold Dc.decls; rw [hdt]
    refine ⟨fun _ => ?_, fun ⟨q, hq⟩ => by rw [dn] at hq; simp [modelsFor] at hq⟩
    obtain ⟨s2, r2, S2⟩ := content_ok hf D.after s1 h.top s1.h.top l1 none okA S1.ok S1.ok.lt (Nat.le_refl _) ⟨[], by simpa using k1, .nil, fun _ x hx => nt1 x (List.mem_of_getLast? hx)⟩
    obtain ⟨l2, k2, D2⟩ := S2.kids
    have tp2 := S2.pre.top
    have self2 : norm { s2.h.nd h.top with kids := [] } = norm (doc0 D) := S2.pre.self.trans self1
    have hnd : (s2.h.nd h.top).doctype = none := congrArg Nd.doctype self2
    have dd : s2.doc = h.top := S2.pre.same.doc.trans d1
    refine ⟨s2, ?_, S2.ok.good, by omega, fun y hy => (S2.pre.far y (by omega) (by omega) (by rw [k1]; exact fun hm => by have := D1.mem y hm; omega)).trans (o1 y hy), ?_, ?_, ?_, l1, l2, none, by rw [k2]; simp, ?_, ?_, self2, ?_⟩
    · unfold parse Dc.evs; rw [hdt, start, List.nil_append, r2]; dsimp only [Xb.ok]; rw [dd, hnd]
    · rw [S2.pre.same.ents.1, e1.1, dn]; unfold entsOf; split <;> rfl
    · rw [S2.pre.same.ents.2.1, e1.2.1, dn]; rfl
    · rw [S2.pre.same.info, i1, dn]; intro q; rfl
    · exact D1.frame (Nat.le_refl _) (by omega) fun x x1 x2 => S2.pre.lk_ x x2 (by omega)
    · rw [d1] at D2; rw [S2.pre.same.info]; exact D2.frame (by omega) (Nat.le_refl _) fun _ _ _ => rfl
    · rw [hdt]; trivial
  | some d =>
    -- the DocumentType is put into the document
    obtain ⟨_, K2, P2, k2, tp2, lx2, pa2⟩ := node_step S1.ok (dtNode d h.top) rfl ⟨rfl, rfl, rfl⟩
    generalize hg : appendRaw h.top s1.h.top (alloc (dtNode d h.top) s1.h).2 = g2 at K2 P2 k2 tp2 lx2 pa2
    have K3 := docUpd_ok K2 (fun x => { x with doctype := some s1.h.top }) fun x => ⟨rfl, rfl, rfl, rfl, rfl⟩
    let g3 := g2.upd h.top fun x => { x with doctype := some s1.h.top }
    have g3n : ∀ y, y ≠ h.top → g3.nd y = g2.nd y := fun y hy => if_neg hy
    have g3d : g3.nd h.top = { g2.nd h.top with doctype := some s1.h.top } := if_pos rfl
    let a : B := { s1 with h := g3 }
    let b : B := if d.sub.isSome = true then { a with com := false, pi := false, endDt := true, ents := [], nots := [] } else a
    have es : ∀ r, run o (Ev.startDt d.name d.sys d.pub d.sub.isSome :: r) s1 = run o r b := by
      intro r
      exact run_cons o _ _ (startDt_eq hf s1 d h.top d1 g2 hg)
    have dn : D.decls = d.sub.getD [] := by unfold Dc.decls; rw [hdt]
    have oldg : ∀ y < h.top, norm (g3.nd y) = norm (h.nd y) := fun y hy => by
      rw [g3n y (by omega)]
      exact (P2.far y (by omega) (by omega) (by rw [k1]; exact fun hm => by have := D1.mem y hm; omega)).trans (o1 y hy)
    -- the declarations, and the end of the DOCTYPE
    have fin : ∀ s3 : B, s3 = { s1 with h := g3, info := s3.info, ents := entsOf o D.decls, nots := notsOf D.decls, endDt := s3.endDt, finE := s3.finE } → (s3.finE = true → s3.info = []) → TableOk s3.info D.decls → 
        ∃ s, (match run o (events D.after) s3 with
          | (.ok (), s) => ((.ok s.doc, match (s.h.nd s.doc).doctype with | some d => { s with h := s.h.upd d fun x => { x with sub := sub } } | none => s) : Except E Nat × B)
          | (.error e, s) => if e = escape then (.ok s.doc, s) else (.error e, s)) = (.ok h.top, s) ∧ DocBuilt o D sub h s := by
      intro s3 h3 hfin htab
      have h3h : s3.h = g3 := by rw [h3]
      have K4 : Ok o s3 h.top := by rw [h3]; exact ⟨K3.cur, K3.lt, K3.good, K3.cl, K3.c2, K3.cc, K3.crut, K3.chars, K3.pi, K3.com, K3.cds, K3.cd, K3.nsq, hfin⟩
      have kd : (s3.h.nd h.top).kids = l1 ++ [s1.h.top] := by rw [h3h, g3d]; show (g2.nd h.top).kids = _; rw [k2, k1]
      have ts : s3.h.top = s1.h.top + 1 := by rw [h3h]; exact tp2
      have fd : lk (s3.h.nd s1.h.top) = lk (dtNode d h.top) := by rw [h3h, g3n _ (by omega)]; exact lx2
      obtain ⟨s4, r4, S4⟩ := content_ok hf D.after s3 h.top s3.h.top (l1 ++ [s1.h.top]) none okA K4 K4.lt (Nat.le_refl _) ⟨[], by simpa using kd, .nil, fun _ x hx => by
        rw [List.getLast?_append] at hx; simp at hx; subst hx; rw [(lk_f fd).1]; exact (by decide : (10 : Nat) ≠ 3)⟩
      obtain ⟨l2, k4, D4⟩ := S4.kids
      have tp4 := S4.pre.top
      have d3 : s3.doc = h.top := by rw [h3]; exact d1
      have d4 : s4.doc = h.top := S4.pre.same.doc.trans d3
      have self4 : norm { s4.h.nd h.top with kids := [] } = norm { doc0 D with doctype := some s1.h.top } := by
        refine S4.pre.self.trans ?_
        rw [h3h, g3d]
        have := congrArg (fun u : Nd => { u with doctype := some s1.h.top }) (P2.self.trans self1)
        exact this
      have hdd : (s4.h.nd h.top).doctype = some s1.h.top := congrArg Nd.doctype self4
      have en := S4.pre.same.ents
      have nd4 : lk (s4.h.nd s1.h.top) = lk (dtNode d h.top) := (S4.pre.lk_ _ (by omega) (by omega)).trans fd
      -- the internal subset is written into the DocumentType
      let g := s4.h.upd s1.h.top fun x => { x with sub := sub }
      have gn : ∀ y, y ≠ s1.h.top → g.nd y = s4.h.nd y := fun y hy => if_neg hy
      have gd : g.nd s1.h.top = { s4.h.nd s1.h.top with sub := sub } := if_pos rfl
      have g5 : ∀ y, (g.nd y).ty = (s4.h.nd y).ty ∧ (g.nd y).kids = (s4.h.nd y).kids ∧ (g.nd y).parent = (s4.h.nd y).parent ∧ (g.nd y).prev = (s4.h.nd y).prev ∧ (g.nd y).next = (s4.h.nd y).next := fun y => by
        by_cases e : y = s1.h.top
        · subst e; rw [gd]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [gn y e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨{ s4 with h := g }, by rw [r4]; dsimp only [Xb.ok]; rw [d4, hdd], S4.ok.good.ext (Nat.le_refl _) (fun y _ => g5 y) (fun y hy => ?_), by show h.top < s4.h.top; omega, fun y hy => ?_, ?_, ?_, ?_, l1, l2, some s1.h.top, ?_, ?_, ?_, ?_, ?_⟩
      · have f := g5 y; have a := S4.ok.good.free y hy; have b := S4.ok.good.links_.free y a.1
        exact ⟨f.2.2.1.trans a.1, f.2.2.2.1.trans b.1, f.2.2.2.2.trans b.2, .inl (f.2.1.trans a.2)⟩
      · show norm (g.nd y) = _
        rw [gn y (by omega)]
        have nk : y ∉ (s3.h.nd h.top).kids := by
          rw [kd]; intro hm
          rcases List.mem_append.1 hm with hm | hm
          · have := D1.mem y hm; omega
          · have := List.mem_singleton.1 hm; omega
        exact (S4.pre.far y (by omega) (by omega) nk).trans (by rw [h3h]; exact oldg y hy)
      · show s4.ents = _; rw [en.1, h3]
      · show s4.nots = _; rw [en.2.1, h3]
      · show TableOk s4.info _; rw [S4.pre.same.info]; exact htab
      · show (g.nd h.top).kids = _; rw [gn _ (by omega), k4]; simp
      · refine D1.frame (Nat.le_refl _) (by show s1.h.top ≤ s4.h.top; omega) fun x x1 x2 => ?_
        show lk (g.nd x) = _
        rw [gn x (by omega), S4.pre.lk_ x (by omega) (by omega), h3h, g3n x (by omega), P2.lk_ x x2 (by omega)]
      · rw [d3] at D4
        show Desc g _ _ s4.h.top l2 (treeOf o s4.info none D.after)
        rw [S4.pre.same.info]
        exact D4.frame (by omega) (Nat.le_refl _) fun x x1 x2 => by rw [gn x (by omega)]
      · show norm { g.nd h.top with kids := [] } = _
        rw [gn _ (by omega)]; exact self4
      · rw [hdt]
        refine ⟨by omega, by show s1.h.top < s4.h.top; omega, ?_⟩
        show lk (g.nd s1.h.top) = _
        rw [gd]
        have := congrArg (fun u : Nd => { u with sub := sub }) nd4
        exact this
    have fe1 : s1.finE = false := f1
    have T0 : TableOk [] [] := fun q => rfl
    cases hs : d.sub with
    | none =>
      have dn' : D.decls = [] := by rw [dn, hs]; rfl
      refine ⟨fun _ => ?_, fun ⟨q, hq⟩ => by rw [dn'] at hq; simp [modelsFor] at hq⟩
      have hb : b = a := by simp only [b, hs]; rfl
      obtain ⟨s, q1, q2⟩ := fin a (by rw [dn', show entsOf o [] = [] by unfold entsOf; split <;> rfl]; show ({ s1 with h := g3 } : B) = _; have h1 := e1.1; have h2 := e1.2.1; simp only [a]; rw [h1, h2]; rfl) (fun h => by rw [show a.finE = false from fe1] at h; cases h) (by rw [dn', show a.info = [] from i1]; exact T0)
      refine ⟨s, ?_, q2⟩
      rw [← q1]; unfold parse Dc.evs; rw [hdt, start]; unfold Dtd.evs; rw [List.cons_append, es, hb, hs]
      have : on o .endDt a = Xb.ok a := by show (if a.endDt = true then _ else _) = _; rw [if_neg]; rw [show a.endDt = false from e1.2.2.2.2]; simp
      show (match run o (.endDt :: events D.after) a with | (.ok (), s) => _ | (.error e, s) => _) = _
      rw [run_cons o _ _ this]
      rfl
    | some ds =>
      have dn' : D.decls = ds := by rw [dn, hs]; rfl
      have hb : b = { a with com := false, pi := false, endDt := true, ents := [], nots := [] } := by simp only [b, hs]; rfl
      have I : InDt o b := by
        rw [hb]; refine ⟨?_, e1.2.2.1, e1.2.2.2.1, rfl, rfl⟩
        show ((g3.nd s1.doc).doctype).isSome = true; rw [d1, g3d]; rfl
      have T1 : TableOk b.info [] := by rw [hb]; show TableOk s1.info []; rw [i1]; exact T0
      have hrun : run o D.evs (init o h) = run o (ds.map Dl.ev ++ (.endDt :: events D.after)) b := by
        unfold Dc.evs; rw [hdt, start]; show run o (Dtd.evs d ++ events D.after) s1 = _; unfold Dtd.evs; rw [List.cons_append, es, hs]; simp
      refine ⟨fun nt => ?_, fun tw => ?_⟩
      · rw [dn'] at nt
        obtain ⟨b1, q1, q2, q3⟩ := decls_ok hf ds [] b I T1 (by simpa using nt)
        rw [List.nil_append] at q3
        have hbf : b1.finE = false := by rw [q2, hb]; exact fe1
        have q4 : on o .endDt b1 = Xb.ok { b1 with com := o.comments, pi := true, finE := b1.info.isEmpty } := by
          show (if b1.endDt = true then onEndDt o b1 else _) = _
          rw [if_pos (by rw [q2, hb])]; unfold onEndDt
          rw [show b1.com = false by rw [q2, hb], hf, hbf]; simp
        have c1 := S1.ok.com
        have c2 := S1.ok.pi
        have b3 : b.ents = [] ∧ b.nots = [] := by rw [hb]; exact ⟨rfl, rfl⟩
        have q5 : b1.ents = entsOf o ds ∧ b1.nots = notsOf ds := by rw [q2]; exact ⟨by show b.ents ++ _ = _; rw [b3.1]; rfl, by show b.nots ++ _ = _; rw [b3.2]; rfl⟩
        obtain ⟨s, w1, w2⟩ := fin { b1 with com := o.comments, pi := true, finE := b1.info.isEmpty } (by
            rw [dn']
            apply B.ext' <;> first | rfl | exact c1.symm | exact c2.symm | exact q5.1 | exact q5.2 | (show _ = _; dsimp only; rw [q2, hb])) (fun h => List.isEmpty_iff.1 h) (by rw [dn']; exact q3)
        refine ⟨s, ?_, w2⟩
        rw [run_append o _ _ q1, run_cons o _ _ q4] at hrun
        rw [← w1]; unfold parse; rw [hrun]; rfl
      · rw [dn'] at tw
        obtain ⟨b1, q1, q2⟩ := decls_twice hf (.endDt :: events D.after) ds [] b I T1 (fun ⟨q, hq⟩ => by simp [modelsFor] at hq) (by simpa using tw)
        refine ⟨b1, ?_, fun y hy => by rw [q2, hb]; exact oldg y hy⟩
        rw [q1] at hrun
        unfold parse; rw [hrun]
        dsimp only [fail]
        rw [if_neg (by decide)]; rfl
end PyLean.TextLibs.Dom.Xb
