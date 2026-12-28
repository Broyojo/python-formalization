import PyLean.TextLibs.Dom.ExpatHeap

/-!
The tree that the builder makes from the calls for a piece of content: elements with namespace declarations and attributes, text, CDATA sections, comments and processing instructions.

`Ct` is the content as a grammar gives it, `events` are the calls of expat for it, `treeOf` is the tree: text joins over everything that leaves no node, a CDATA section is one node and an empty one is none,
the white text of an element with element content goes when the option asks for that.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- A name as expat gives it with namespaces: as it stands when it is in no namespace, and else URI, local name and, if there is one, prefix. -/
inductive Nm | plain (n : T) | qual (uri loc : T) (pre : Option T)
/-- The text that the handler gets: the parts with a space between them -/
def Nm.raw : Nm → T
  | .plain n => n
  | .qual u l none => u ++ 32 :: l
  | .qual u l (some p) => u ++ 32 :: (l ++ 32 :: p)
/-- The name as it stands in the document -/
def Nm.q : Nm → T
  | .plain n => n
  | .qual _ l none => l
  | .qual _ l (some p) => p ++ 58 :: l
def Nm.ns : Nm → Option T | .plain _ => none | .qual u _ _ => some u
def Nm.pre : Nm → Option T | .plain _ => none | .qual _ _ p => p
/-- With namespaces: no part has a space or a colon (a URI may have a colon). Without: every name is plain, and any text. -/
def Nm.Ok (ns : Bool) : Nm → Prop
  | .plain n => ns = true → 32 ∉ n ∧ 58 ∉ n
  | .qual u l p => ns = true ∧ 32 ∉ u ∧ 32 ∉ l ∧ 58 ∉ l ∧ ∀ q, p = some q → 32 ∉ q ∧ 58 ∉ q

/-- Content: a list of pieces, each with what follows it -/
inductive Ct
  | nil
  | el (n : Nm) (decls : List (Option T × Option T)) (attrs : List (Nm × T)) (kids next : Ct)
  | text (d : T) (next : Ct)
  | cdata (chunks : List T) (next : Ct)
  | com (d : T) (next : Ct)
  | pi (target data : T) (next : Ct)
/-- The calls that expat makes for it -/
def events : Ct → List Ev
  | .nil => []
  | .el n ds as k r => ds.map (fun p => .nsDecl p.1 p.2) ++ .start n.raw (as.map fun a => (a.1.raw, a.2)) :: (events k ++ .stop n.raw :: events r)
  | .text d r => .text d :: events r
  | .cdata cs r => .cdOn :: (cs.map .text ++ .cdOff :: events r)
  | .com d r => .com d :: events r
  | .pi t d r => .pi t d :: events r

/-! ### The tree -/
/-- `xmlns:p="u"` and `xmlns="u"` as attributes; `xmlns=""` has the URI None, and here the empty value (`AttOk` says that it is None) -/
def declAtr : Option T × Option T → Atr
  | (some (c :: p), u) => (cs "xmlns:" ++ c :: p, u.getD [], some xmlnsURI, some (cs "xmlns"), false)
  | (_, u) => (cs "xmlns", u.getD [], some xmlnsURI, none, false)
def nmAtr (a : Nm × T) : Atr := (a.1.q, a.2, a.1.ns, a.1.pre, false)
/-- The attributes of an element: first the namespace declarations, if they are asked for, then the others, each in the order of the document -/
def atsOf (o : Opt) (ds : List (Option T × Option T)) (as : List (Nm × T)) : List Atr := (if o.ns = true ∧ o.nsDecls = true then ds.map declAtr else []) ++ as.map nmAtr
def pendTr : Option T → Tr | none => .nil | some d => .leaf 3 (cs "#text") d .nil
def _root_.PyLean.TextLibs.Dom.Tr.app : Tr → Tr → Tr
  | .nil, t => t
  | .el n ns p l k r, t => .el n ns p l k (r.app t)
  | .leaf ty n d r, t => .leaf ty n d (r.app t)
/-- Without the Text nodes of white space only, at the top level -/
def dropWs : Tr → Tr
  | .nil => .nil
  | .el n ns p l k r => .el n ns p l k (dropWs r)
  | .leaf ty n d r => if ty = 3 ∧ (∀ c ∈ d, isWs c = true) then dropWs r else .leaf ty n d (dropWs r)
/-- The DTD declares q with element content: there is a model that is neither ANY nor MIXED. -/
def ElemOnly (I : List (T × Info)) (q : T) : Prop := ∃ i m, getInfo q I = some i ∧ i.model = some m ∧ m ≠ 2 ∧ m ≠ 3
open Classical in
noncomputable def kidsOf (o : Opt) (I : List (T × Info)) (q : T) (t : Tr) : Tr := if o.white = false ∧ ElemOnly I q then dropWs t else t
def joinT (p : Option T) (d : T) : Option T := some (p.getD [] ++ d)
/-- The nodes for a content, when the text p stands before it -/
noncomputable def treeOf (o : Opt) (I : List (T × Info)) : Option T → Ct → Tr
  | p, .nil => pendTr p
  | p, .text d r => treeOf o I (joinT p d) r
  | p, .cdata ds r =>
    if ds = [] then treeOf o I p r else
    if o.cdata = true then Tr.app (pendTr p) (.leaf 4 (cs "#cdata-section") ds.flatten (treeOf o I none r)) else treeOf o I (joinT p ds.flatten) r
  | p, .com d r => if o.comments = true then Tr.app (pendTr p) (.leaf 8 (cs "#comment") d (treeOf o I none r)) else treeOf o I p r
  | p, .pi t d r => Tr.app (pendTr p) (.leaf 7 t d (treeOf o I none r))
  | p, .el n ds as k r => Tr.app (pendTr p) (.el n.q n.ns n.pre (atsOf o ds as) (kidsOf o I n.q (treeOf o I none k)) (treeOf o I none r))
/-- What expat sees to: no attribute twice, by name and by namespace and local name; the names have their form; a declared prefix has no colon; the URI of a declaration is not empty (it is None for `xmlns=""`), and no other attribute is in the namespace of the declarations. -/
def CtOk (o : Opt) : Ct → Prop
  | .nil => True
  | .text _ r | .com _ r | .pi _ _ r | .cdata _ r => CtOk o r
  | .el n ds as k r => n.Ok o.ns ∧ (∀ a ∈ as, a.1.Ok o.ns) ∧ (∀ d ∈ ds, ∀ p, d.1 = some p → 58 ∉ p) ∧ (∀ d ∈ ds, d.2 ≠ some []) ∧ (∀ a ∈ as, a.1.ns ≠ some xmlnsURI) ∧
      ((atsOf o ds as).map (·.1)).Nodup ∧ ((atsOf o ds as).map fun a => (a.2.2.1, afterColon a.1)).Nodup ∧ CtOk o k ∧ CtOk o r

/-! ### Trees one after the other -/
theorem _root_.PyLean.TextLibs.Dom.Desc.app {h : H} {dc : Option Nat → Prop} {lo hi : Nat} {l m : List Nat} {t u : Tr} (D : Desc h dc lo hi l t) (E : Desc h dc lo hi m u) : Desc h dc lo hi (l ++ m) (t.app u) := by
  induction D with
  | nil => exact E
  | el c r la k n c1 c2 c3 c4 A K _ _ i2 => exact .el c (r ++ m) la k _ c1 c2 c3 c4 A K i2
  | leaf c r n c1 c2 c3 c4 _ i2 => exact .leaf c (r ++ m) _ c1 c2 c3 c4 i2
theorem _root_.PyLean.TextLibs.Dom.Tr.app_assoc (a b c : Tr) : (a.app b).app c = a.app (b.app c) := by
  induction a with
  | nil => rfl
  | el _ _ _ _ _ r _ ih => simp only [Tr.app, ih]
  | leaf _ _ _ r ih => simp only [Tr.app, ih]
theorem _root_.PyLean.TextLibs.Dom.Desc.mem {h : H} {dc : Option Nat → Prop} {lo hi : Nat} {l : List Nat} {t : Tr} (D : Desc h dc lo hi l t) : ∀ x ∈ l, lo ≤ x ∧ x < hi := by
  induction D with
  | nil => intro x hx; cases hx
  | el c r la k n c1 c2 c3 c4 A K _ _ i2 => intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact ⟨c1, c2⟩; exact i2 x hx
  | leaf c r n c1 c2 c3 c4 _ i2 => intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact ⟨c1, c2⟩; exact i2 x hx

/-! ### The state between two calls -/
structure Ok (lw : Nat) (o : Opt) (s : B) (c : Nat) : Prop where
  cur : s.cur = some c
  lt : c < s.h.top
  good : Good s.h
  cl : childTypes (s.h.nd c).ty ≠ []
  c2 : (s.h.nd c).ty ≠ 2
  cc : c ∉ (s.h.nd c).kids
  crut : s.crut = []
  chars : s.chars = true
  pi : s.pi = true
  com : s.com = o.comments
  cds : s.cds = o.cdata
  cd : s.cd = false
  nsq : s.nsq = []
  fin : s.finE = true → s.info = [] ∨ o.white = true
  atts : AttsOk lw s.doc s.h
/-- What stays in the builder -/
structure Same (s s' : B) : Prop where
  doc : s'.doc = s.doc
  info : s'.info = s.info
  ents : s'.ents = s.ents ∧ s'.nots = s.nots ∧ s'.ent = s.ent ∧ s'.nota = s.nota ∧ s'.endDt = s.endDt
theorem Same.refl (s : B) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {a b c : B} (x : Same a b) (y : Same b c) : Same a c :=
  ⟨y.doc.trans x.doc, y.info.trans x.info, y.ents.1.trans x.ents.1, y.ents.2.1.trans x.ents.2.1, y.ents.2.2.1.trans x.ents.2.2.1, y.ents.2.2.2.1.trans x.ents.2.2.2.1, y.ents.2.2.2.2.trans x.ents.2.2.2.2⟩
/-- From s to s' only the children of c, the sibling links of its last child and nodes from lo on have changed. -/
structure Pre (s s' : B) (c lo : Nat) : Prop where
  same : Same s s'
  top : s.h.top ≤ s'.h.top
  self : norm { s'.h.nd c with kids := [] } = norm { s.h.nd c with kids := [] }
  lk_ : ∀ y < lo, y ≠ c → lk (s'.h.nd y) = lk (s.h.nd y)
  far : ∀ y < lo, y ≠ c → y ∉ (s.h.nd c).kids → norm (s'.h.nd y) = norm (s.h.nd y)
  mem : ∀ y ∈ (s.h.nd c).kids, y < lo → y ∈ (s'.h.nd c).kids
  mem' : ∀ y ∈ (s'.h.nd c).kids, y < lo → y ∈ (s.h.nd c).kids
theorem Pre.trans {a b d : B} {c lo lo' : Nat} (x : Pre a b c lo) (y : Pre b d c lo') (l : lo ≤ lo') : Pre a d c lo :=
  ⟨x.same.trans y.same, Nat.le_trans x.top y.top, y.self.trans x.self, fun z hz zc => (y.lk_ z (by omega) zc).trans (x.lk_ z hz zc),
    fun z hz zc zk => (y.far z (by omega) zc fun hm => zk (x.mem' z hm hz)).trans (x.far z hz zc zk), fun z hz zl => y.mem z (x.mem z hz zl) (by omega), fun z hz zl => x.mem' z (y.mem' z hz (by omega)) zl⟩
/-- The tree t has come behind the children k0 of c. -/
structure Seg (lw : Nat) (o : Opt) (s s' : B) (c lo : Nat) (k0 : List Nat) (t : Tr) : Prop where
  ok : Ok lw o s' c
  pre : Pre s s' c lo
  kids : ∃ l, (s'.h.nd c).kids = k0 ++ l ∧ Desc s'.h (IsD s.doc) lo s'.h.top l t
/-- The Text that is last, when the text p is not at an end yet -/
def Pend (s : B) (c lo : Nat) (k0 : List Nat) (p : Option T) : Prop :=
  ∃ l0, (s.h.nd c).kids = k0 ++ l0 ∧ Desc s.h (IsD s.doc) lo s.h.top l0 (pendTr p) ∧ (p = none → ∀ x, k0.getLast? = some x → (s.h.nd x).ty ≠ 3)

theorem Seg.cons {lw : Nat} {o : Opt} {s s1 s2 : B} {c lo : Nat} {k0 : List Nat} {p : Option T} {u r : Tr} (hl : lo ≤ s.h.top) (hc : c < lo) (P : Pend s c lo k0 p)
    (A : Seg lw o s s1 c s.h.top (s.h.nd c).kids u) (R : Seg lw o s1 s2 c s1.h.top (s1.h.nd c).kids r) : Seg lw o s s2 c lo k0 (Tr.app (pendTr p) (u.app r)) := by
  obtain ⟨l0, e0, D0, _⟩ := P
  obtain ⟨l1, e1, D1⟩ := A.kids
  obtain ⟨l2, e2, D2⟩ := R.kids
  have t1 := A.pre.top; have t2 := R.pre.top
  have d1 : s1.doc = s.doc := A.pre.same.doc
  have q := A.pre.trans R.pre t1
  refine ⟨R.ok, ⟨q.same, q.top, q.self, fun y hy => q.lk_ y (by omega), fun y hy => q.far y (by omega), fun y hy _ => q.mem y hy (by omega), fun y hy _ => q.mem' y hy (by omega)⟩, l0 ++ (l1 ++ l2), ?_, ?_⟩
  · rw [e2, e1, e0]; simp
  · refine (D0.frame (Nat.le_refl _) (by omega) fun x h1 h2 => q.lk_ x h2 (by omega)).app ((D1.frame hl t2 fun x h1 h2 => R.pre.lk_ x h2 (by omega)).app ?_)
    rw [d1] at D2
    exact D2.frame (by omega) (Nat.le_refl _) fun _ _ _ => rfl
theorem Seg.before {lw : Nat} {o : Opt} {s s1 s2 : B} {c lo : Nat} {k0 : List Nat} {t : Tr} (P : Pre s s1 c lo) (A : Seg lw o s1 s2 c lo k0 t) : Seg lw o s s2 c lo k0 t :=
  ⟨A.ok, P.trans A.pre (Nat.le_refl _), by rw [← P.same.doc]; exact A.kids⟩

/-! ### One new node -/
theorem upd_alloc (x : Nd) (h : H) (f : Nd → Nd) : (alloc x h).2.upd h.top f = (alloc (f x) h).2 := by
  unfold alloc H.upd; congr 1; funext j; by_cases j1 : j = h.top <;> simp [j1]
/-- The state after a new node x is put at the end of c -/
theorem node_step {lw : Nat} {o : Opt} {s : B} {c : Nat} (K : Ok lw o s c) (x : Nd) (h1 : x.kids = []) (h3 : x.ty ≠ 2) (h2 : x.parent = none ∧ x.prev = none ∧ x.next = none) :
    let g := appendRaw c s.h.top (alloc x s.h).2
    Appended (alloc x s.h).2 g c s.h.top ∧ Ok lw o { s with h := g } c ∧ Pre s { s with h := g } c s.h.top ∧ (g.nd c).kids = (s.h.nd c).kids ++ [s.h.top] ∧ g.top = s.h.top + 1 ∧ lk (g.nd s.h.top) = lk x ∧ (g.nd s.h.top).parent = some c := by
  intro g
  have G1 := K.good.alloc x h1 h2
  have lt := K.lt
  have o1 : ∀ y, y ≠ s.h.top → (alloc x s.h).2.nd y = s.h.nd y := fun y hy => if_neg hy
  have n1 : (alloc x s.h).2.nd s.h.top = x := if_pos rfl
  have oc := o1 c (by omega)
  have A : Appended (alloc x s.h).2 g c s.h.top := app_good G1 (show c < s.h.top + 1 by omega) (Nat.lt_succ_self _) (by omega) (by rw [oc]; exact K.c2) (by rw [oc]; exact K.cc) (by rw [oc]; exact K.cl) (by rw [n1]; exact h2.1)
  have ks : (g.nd c).kids = (s.h.nd c).kids ++ [s.h.top] := by rw [A.kids, oc]
  have self : norm { g.nd c with kids := [] } = norm { s.h.nd c with kids := [] } := by rw [A.self, oc]
  have ty : (g.nd c).ty = (s.h.nd c).ty := by have := (lk_f (lk_norm self)).1; exact this
  have tp : g.top = s.h.top + 1 := A.top
  have c3 : (s.h.nd c).ty ≠ 3 := fun h => K.cl (by rw [h]; rfl)
  have at_ : AttsOk lw s.doc g := K.atts.keep (c := c) (by omega) K.c2 c3 ty (fun y hy yc hp => by
      have e1 := o1 y (by omega)
      by_cases yk : y ∈ (s.h.nd c).kids
      · rcases hp with hp | hp
        · refine .inr ⟨by rw [A.lk_ y yc, e1], .inl hp⟩
        · rw [K.good.par.down c y K.c2 yk] at hp; cases hp
      · exact .inl (by rw [A.far y yc (by omega) (by rw [oc]; exact yk), e1])) (fun y hy yc => by rw [(lk_f (A.lk_ y yc)).1, o1 y (by omega)]) fun y y1 y2 y3 => by
      have : y = s.h.top := by omega
      subst this; rw [(lk_f (A.lk_ _ (by omega))).1, n1] at y3; exact absurd y3 h3
  refine ⟨A, ⟨K.cur, ?_, A.good, ?_, ?_, ?_, K.crut, K.chars, K.pi, K.com, K.cds, K.cd, K.nsq, K.fin, at_⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, self, fun y hy yc => ?_, fun y hy yc yk => ?_, fun y hy _ => ?_, fun y hy yl => ?_⟩, ks, tp, ?_, A.parent⟩
  · show c < g.top; omega
  · show childTypes (g.nd c).ty ≠ []; rw [ty]; exact K.cl
  · show (g.nd c).ty ≠ 2; rw [ty]; exact K.c2
  · show c ∉ (g.nd c).kids; rw [ks]; intro hm; rcases List.mem_append.1 hm with h | h; exact K.cc h; have := List.mem_singleton.1 h; omega
  · show s.h.top ≤ g.top; omega
  · show lk (g.nd y) = _; rw [A.lk_ y yc, o1 y (by omega)]
  · show norm (g.nd y) = _; rw [A.far y yc (by omega) (by rw [oc]; exact yk), o1 y (by omega)]
  · show y ∈ (g.nd c).kids; rw [ks]; exact List.mem_append_left _ hy
  · have : y ∈ (g.nd c).kids := hy
    rw [ks] at this; rcases List.mem_append.1 this with h | h; exact h; have := List.mem_singleton.1 h; omega
  · rw [A.lk_ _ (by omega), n1]
theorem leaf_step {lw : Nat} {o : Opt} {s : B} {c : Nat} (K : Ok lw o s c) (ty : Nat) (n d : T) (hn : leafName ty n) :
    Seg lw o s { s with h := appendRaw c s.h.top (alloc { ty := ty, name := n, data := d, doc := some s.doc } s.h).2 } c s.h.top (s.h.nd c).kids (.leaf ty n d .nil) := by
  obtain ⟨_, K1, P, ks, tp, lx, _⟩ := node_step K { ty := ty, name := n, data := d, doc := some s.doc } rfl (by rintro rfl; rcases hn with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ <;> cases h) ⟨rfl, rfl, rfl⟩
  refine ⟨K1, P, [s.h.top], ks, ?_⟩
  have f := lk_f lx
  generalize appendRaw c s.h.top (alloc { ty := ty, name := n, data := d, doc := some s.doc } s.h).2 = g at f tp ⊢
  have := Desc.leaf (h := g) (dc := IsD s.doc) (lo := s.h.top) (hi := g.top) s.h.top [] .nil (Nat.le_refl _) (by omega) (by rw [f.1, f.2.1]; exact hn) f.2.2.2.2.2.2.1 .nil
  rw [f.1, f.2.1, f.2.2.1] at this
  exact this
theorem Seg.pend {lw : Nat} {o : Opt} {s s1 : B} {c : Nat} {u : Tr} (A : Seg lw o s s1 c s.h.top (s.h.nd c).kids u) (h : ∀ x, (s1.h.nd c).kids.getLast? = some x → (s1.h.nd x).ty ≠ 3) : Pend s1 c s1.h.top (s1.h.nd c).kids none :=
  ⟨[], by simp, .nil, fun _ => h⟩

/-! ### Text -/
theorem last_eq {s : B} {c : Nat} (h : s.cur = some c) : last s = (s.h.nd c).kids.getLast? := by unfold last; rw [h]
theorem sData_lk (h : H) (x : Nat) (v : T) (y : Nat) : (h.sData x v).nd y = if y = x then { h.nd y with data := v } else h.nd y := rfl
/-- Only the data of x changes. -/
theorem sData_ok {lw : Nat} {o : Opt} {s : B} {c : Nat} (K : Ok lw o s c) (x : Nat) (v : T) (xc : x ≠ c) (xk : x ∈ (s.h.nd c).kids) (x2 : (s.h.nd x).ty ≠ 2) (lo : Nat) (lx : lo ≤ x) : Ok lw o { s with h := s.h.sData x v } c ∧ Pre s { s with h := s.h.sData x v } c lo := by
  have e : ∀ y, ((s.h.sData x v).nd y).ty = (s.h.nd y).ty ∧ ((s.h.sData x v).nd y).kids = (s.h.nd y).kids ∧ ((s.h.sData x v).nd y).parent = (s.h.nd y).parent ∧ ((s.h.sData x v).nd y).prev = (s.h.nd y).prev ∧ ((s.h.sData x v).nd y).next = (s.h.nd y).next := fun y => by
    rw [sData_lk]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have n : ∀ y, y ≠ x → (s.h.sData x v).nd y = s.h.nd y := fun y hy => if_neg hy
  have oc := n c (Ne.symm xc)
  have G : Good (s.h.sData x v) := K.good.ext (Nat.le_refl _) (fun y _ => e y) fun y hy => by
    have f := e y; have a := K.good.free y hy; have b := K.good.links_.free y a.1
    exact ⟨f.2.2.1.trans a.1, f.2.2.2.1.trans b.1, f.2.2.2.2.trans b.2, .inl (f.2.1.trans a.2)⟩
  have at_ : AttsOk lw s.doc (s.h.sData x v) := K.atts.keep (c := c) (Nat.le_refl _) K.c2 (fun h => K.cl (by rw [h]; rfl)) (e c).1 (fun y hy yc hp => .inl (by
      have : y ≠ x := by
        rintro rfl
        rcases hp with hp | hp
        · exact x2 hp
        · rw [K.good.par.down c y K.c2 xk] at hp; cases hp
      rw [n y this])) (fun y _ _ => (e y).1) fun y y1 y2 _ => absurd (show y < s.h.top from y2) (by omega)
  refine ⟨⟨K.cur, K.lt, G, ?_, ?_, ?_, K.crut, K.chars, K.pi, K.com, K.cds, K.cd, K.nsq, K.fin, at_⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _, ?_, fun y hy yc => ?_, fun y hy yc _ => ?_, fun y hy _ => ?_, fun y hy _ => ?_⟩
  · show childTypes ((s.h.sData x v).nd c).ty ≠ []; rw [oc]; exact K.cl
  · show ((s.h.sData x v).nd c).ty ≠ 2; rw [oc]; exact K.c2
  · show c ∉ ((s.h.sData x v).nd c).kids; rw [oc]; exact K.cc
  · show norm { (s.h.sData x v).nd c with kids := [] } = _; rw [oc]
  · show lk ((s.h.sData x v).nd y) = _; rw [n y (by omega)]
  · show norm ((s.h.sData x v).nd y) = _; rw [n y (by omega)]
  · show y ∈ ((s.h.sData x v).nd c).kids; rw [oc]; exact hy
  · have : y ∈ ((s.h.sData x v).nd c).kids := hy
    rw [oc] at this; exact this
theorem _root_.PyLean.TextLibs.Dom.Desc.one {h : H} {dc : Option Nat → Prop} {lo hi : Nat} {l : List Nat} {ty : Nat} {n d : T} (D : Desc h dc lo hi l (.leaf ty n d .nil)) : ∃ x, l = [x] ∧ lo ≤ x ∧ x < hi ∧ (h.nd x).ty = ty ∧ (h.nd x).name = n ∧ (h.nd x).data = d ∧ dc (h.nd x).doc ∧ leafName ty n := by
  cases D with
  | leaf c r _ c1 c2 c3 c4 D => cases D; exact ⟨c, rfl, c1, c2, rfl, rfl, rfl, c4, c3⟩
theorem _root_.PyLean.TextLibs.Dom.Desc.mk1 {h : H} {dc : Option Nat → Prop} {lo hi x : Nat} {ty : Nat} {n d : T} (h1 : lo ≤ x) (h2 : x < hi) (h3 : (h.nd x).ty = ty) (h4 : (h.nd x).name = n) (h5 : (h.nd x).data = d) (h6 : dc (h.nd x).doc) (h7 : leafName ty n) : Desc h dc lo hi [x] (.leaf ty n d .nil) := by
  subst h3 h4 h5; exact .leaf x [] .nil h1 h2 h7 h6 .nil
theorem put_eq {s : B} {c : Nat} (h : s.cur = some c) (n : Nat) (g : H) : put n { s with h := g } = Xb.ok { s with h := appendRaw c n g } := by
  unfold put; simp only [h]
theorem text_eq {s : B} {c : Nat} (h : s.cur = some c) (d : T) : text d s = Xb.ok { s with h := appendRaw c s.h.top (alloc { ty := 3, name := cs "#text", data := d, doc := some s.doc } s.h).2 } := by
  rw [← put_eq h]
  unfold text newText
  simp only [if_true, H.sData]
  show put s.h.top { s with h := ((alloc _ s.h).2.upd s.h.top _).upd s.h.top _ } = _
  rw [upd_alloc, upd_alloc]
theorem text_step {lw : Nat} {o : Opt} {s : B} {c lo : Nat} {k0 : List Nat} {p : Option T} (K : Ok lw o s c) (hc : c < lo) (hl : lo ≤ s.h.top) (P : Pend s c lo k0 p) (d : T) :
    ∃ s1, on o (.text d) s = Xb.ok s1 ∧ Ok lw o s1 c ∧ Pre s s1 c lo ∧ Pend s1 c lo k0 (joinT p d) := by
  have e1 : on o (.text d) s = onText d s := by
    show (if s.chars = true then (if o.cdata = true then onTextC d s else onText d s) else Xb.ok s) = _
    rw [if_pos K.chars]
    have : onTextC d s = onText d s := by unfold onTextC; rw [if_neg (by rw [K.cd]; simp)]
    rw [this, ite_self]
  rw [e1]; unfold onText
  rw [last_eq K.cur]
  obtain ⟨l0, e0, D0, nt⟩ := P
  have new : (∀ x, (s.h.nd c).kids.getLast? = some x → (s.h.nd x).ty ≠ 3) → p = none → ∃ s1, text d s = Xb.ok s1 ∧ Ok lw o s1 c ∧ Pre s s1 c lo ∧ Pend s1 c lo k0 (joinT p d) := by
    intro _ hp
    subst hp
    have : l0 = [] := by cases D0; rfl
    subst this
    refine ⟨_, text_eq K.cur d, ?_⟩
    have L := leaf_step K 3 (cs "#text") d (.inl ⟨rfl, rfl⟩)
    refine ⟨L.ok, ⟨L.pre.same, L.pre.top, L.pre.self, fun y hy => L.pre.lk_ y (by omega), fun y hy => L.pre.far y (by omega), fun y hy _ => L.pre.mem y hy ((K.good.low c).1 y hy), fun y hy _ => L.pre.mem' y hy (by omega)⟩, ?_⟩
    obtain ⟨l, k1, D1⟩ := L.kids
    refine ⟨l, by rw [k1, e0]; simp, ?_, fun h => by cases h⟩
    exact D1.frame hl (Nat.le_refl _) fun _ _ _ => rfl
  cases p with
  | none =>
    have hl0 : l0 = [] := by cases D0; rfl
    have nt' : ∀ x, (s.h.nd c).kids.getLast? = some x → (s.h.nd x).ty ≠ 3 := by rw [e0, hl0, List.append_nil]; exact nt rfl
    cases q : (s.h.nd c).kids.getLast? with
    | none => exact new (by rw [q]; intro x hx; cases hx) rfl
    | some x => dsimp only; rw [if_neg (nt' x q)]; exact new nt' rfl
  | some p =>
    obtain ⟨x, hx, x1, x2, x3, x4, x5, x6, x7⟩ := D0.one
    subst hx
    have q : (s.h.nd c).kids.getLast? = some x := by rw [e0]; simp
    rw [q]; dsimp only; rw [if_pos x3]
    have S := sData_ok K x ((s.h.nd x).data ++ d) (by omega) (by rw [e0]; simp) (by rw [x3]; decide) lo x1
    have xx : (s.h.sData x ((s.h.nd x).data ++ d)).nd x = { s.h.nd x with data := (s.h.nd x).data ++ d } := if_pos rfl
    have cc : (s.h.sData x ((s.h.nd x).data ++ d)).nd c = s.h.nd c := if_neg (by omega)
    refine ⟨_, rfl, S.1, S.2, [x], ?_, ?_, fun h => by cases h⟩
    · show ((s.h.sData x ((s.h.nd x).data ++ d)).nd c).kids = _; rw [cc, e0]
    · refine Desc.mk1 x1 x2 ?_ ?_ ?_ ?_ x7
      · show ((s.h.sData x ((s.h.nd x).data ++ d)).nd x).ty = 3; rw [xx]; exact x3
      · show ((s.h.sData x ((s.h.nd x).data ++ d)).nd x).name = _; rw [xx]; exact x4
      · show ((s.h.sData x ((s.h.nd x).data ++ d)).nd x).data = _; rw [xx, ← x5]; rfl
      · show IsD s.doc ((s.h.sData x ((s.h.nd x).data ++ d)).nd x).doc; rw [xx]; exact x6
end PyLean.TextLibs.Dom.Xb
