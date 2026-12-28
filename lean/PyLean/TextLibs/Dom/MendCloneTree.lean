import PyLean.TextLibs.Dom.MendCloneType

/-! `_clone_node` of an Element, a leaf and a DocumentFragment: the copy, and the calls of the handlers (Lib/xml/dom/minidom.py:1903-1982) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Easy

/-- The children that `_clone_node` goes into: those of an Element or a DocumentFragment -/
def skids (h : H) (x : Nat) : List Nat := if (h.nd x).ty = 1 ∨ (h.nd x).ty = 11 then (h.nd x).kids else []
/-- P pairs each node of the trees l of h with the node in its place in the trees l' of g, a node after all that is below it and siblings from left to right. The nodes l' and below have numbers in lo..hi. -/
inductive Pairs (h g : H) (lo hi : Nat) : List Nat → List Nat → List (Nat × Nat) → Prop
  | nil : Pairs h g lo hi [] [] []
  | cons (x c : Nat) (r r' : List Nat) (P Q : List (Nat × Nat)) : lo ≤ c → c < hi → Pairs h g lo hi (skids h x) (skids g c) P → Pairs h g lo hi r r' Q → Pairs h g lo hi (x :: r) (c :: r') (P ++ (x, c) :: Q)
theorem skids_lk {h g : H} {x : Nat} (e : lk (g.nd x) = lk (h.nd x)) : skids g x = skids h x := by unfold skids; have f := lk_f e; rw [f.1, f.2.2.2.2.2.2.2.1]
theorem Pairs.frame {h g g' : H} {lo hi lo' hi' : Nat} {l l' : List Nat} {P : List (Nat × Nat)} (D : Pairs h g lo hi l l' P) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (e : ∀ x, lo ≤ x → x < hi → lk (g'.nd x) = lk (g.nd x)) : Pairs h g' lo' hi' l l' P := by
  induction D with
  | nil => exact .nil
  | cons x c r r' P Q a b _ _ i1 i2 => exact .cons x c r r' P Q (by omega) (by omega) (by rw [skids_lk (e c a b)]; exact i1) i2
theorem Pairs.append {h g : H} {lo hi : Nat} {l l' m m' : List Nat} {P Q : List (Nat × Nat)} (D : Pairs h g lo hi l l' P) (F : Pairs h g lo hi m m' Q) : Pairs h g lo hi (l ++ m) (l' ++ m') (P ++ Q) := by
  induction D with
  | nil => exact F
  | cons x c r r' P Q' a b d _ _ i2 => simp only [List.cons_append, List.append_assoc]; exact .cons x c _ _ P _ a b d i2
/-- NODE_CLONED if the node belongs to the document d of the copy, else NODE_IMPORTED -/
def opFor (h : H) (d s : Nat) : Nat := if (h.nd s).doc = some d then 1 else 2
def treeCalls (h : H) (d : Nat) (ud : Nat → UD) (P : List (Nat × Nat)) : List Call := P.flatMap fun p => due (opFor h d p.1) p.1 p.2 ((ud p.1).getD [])
theorem treeCalls_append (h : H) (d : Nat) (ud : Nat → UD) (P Q : List (Nat × Nat)) : treeCalls h d ud (P ++ Q) = treeCalls h d ud P ++ treeCalls h d ud Q := by simp [treeCalls]
theorem treeCalls_one (h : H) (d : Nat) (ud : Nat → UD) (s c : Nat) : treeCalls h d ud [(s, c)] = due (opFor h d s) s c ((ud s).getD []) := by simp [treeCalls]
theorem hand_at (op s d : Nat) (x : X) (g : H) (l : List Call) : handX quiet op s d { x with h := g, log := l } = (.ok (), { x with h := g, log := l ++ due op s d ((x.ud s).getD []) }) := hand_quiet op s d _

/-- The copy of an Element with its attributes, before its children -/
theorem el_start {N d : Nat} {h : H} {c : Nat} {la : List Nat} (G : Good h) (cN : c < N) (Nt : N ≤ h.top) (ty : (h.nd c).ty = 1) (dc : (h.nd c).doc ≠ none) (A : Att h 0 N c la) :
    ∃ h1 g1, createElementNS d (h.nd c).ns (h.nd c).name h = (h.top, h1) ∧ cloneAttrs h.top ((attrsOf (ensure c h1) c).map (·.2)) (ensure c h1) = (.ok (), g1) ∧ Good g1 ∧ h.top < g1.top ∧ (∀ y < h.top, norm (g1.nd y) = norm (h.nd y)) ∧
      (g1.nd h.top).ty = 1 ∧ (g1.nd h.top).kids = [] ∧ (g1.nd h.top).parent = none ∧ (g1.nd c).kids = (h.nd c).kids := by
  let u : Nd := { ty := 1, name := (h.nd c).name, ns := (h.nd c).ns, pre := (nssplit (h.nd c).name).1, doc := some d }
  let h1 := (alloc u h).2
  have a1 : createElementNS d (h.nd c).ns (h.nd c).name h = (h.top, h1) := by
    unfold createElementNS newElement withDoc alloc H.upd; simp only [h1, u, alloc, Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = h.top <;> simp [e]
  have n1 : ∀ y, y ≠ h.top → h1.nd y = h.nd y := fun y hy => if_neg hy
  have n0 : h1.nd h.top = u := if_pos rfl
  have G1 : Good h1 := G.alloc u rfl ⟨rfl, rfl, rfl⟩
  have E1 : (h1.nd c).attrs = none → (h1.nd c).attrsNS = none ∨ (h1.nd c).attrsNS = some [] := by rw [n1 c (by omega)]; exact A.empties
  let h2 := ensure c h1
  have t2 : h2.top = h.top + 1 := ensure_top c h1
  have m2 : ∀ y, norm (h2.nd y) = norm (h1.nd y) := ens_norm E1
  have G2 : Good h2 := G1.congr (ensure_top c h1) m2
  have e2 : h2.nd h.top = u := by show (ensure c h1).nd h.top = u; rw [ensure_nd, if_neg (fun hh => by omega), n0]
  have old2 : ∀ y < h.top, norm (h2.nd y) = norm (h.nd y) := fun y hy => by rw [m2, n1 y (by omega)]
  have fc := lk_f (lk_norm (old2 c (by omega)))
  have at2 : (attrsOf h2 c).map (·.2) = la := by
    have : attrsOf h2 c = attrsOf h c := fc.2.2.2.2.2.2.2.2.2.2.1
    rw [this, A.names_]; unfold table; simp [Function.comp_def]
  have nm : ∀ a ∈ la, (h2.nd a).name = (h.nd a).name ∧ keyOf h2 a = keyOf h a ∧ localName h2 a = localName h a ∧ atOf h2 a = atOf h a := fun a ha => by
    have q := lk_norm (old2 a (by have := (A.each a ha).2.1; omega)); have f := lk_f q
    exact ⟨f.2.1, (key_lk q).1, (key_lk q).2, by unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]⟩
  obtain ⟨g1, lb, r1, r2, r3, r4, r5, r6, r7⟩ := attrs_loop N h.top d la [] h2 G2 Nt (by omega) (by rw [e2]) (by rw [e2]) (fun _ => by rw [e2]; exact .inl rfl)
    ⟨by unfold attrsOf; rw [e2]; rfl, by unfold attrsNSOf; rw [e2]; rfl, .nil, .nil, fun _ h => by cases h⟩
    ⟨by rw [List.map_congr_left fun a ha => (nm a ha).1]; exact A.names, by rw [List.map_congr_left fun a ha => (nm a ha).2.1]; exact A.keys, fun a ha => ⟨(A.each a ha).2.1, by rw [(nm a ha).2.2.1, (nm a ha).1]; exact (A.each a ha).2.2.2.2⟩⟩
    (fun _ _ _ h => by cases h)
  have old1 : ∀ y < h.top, norm (g1.nd y) = norm (h.nd y) := fun y hy => (r3.2 y (by omega) (by omega)).trans (old2 y hy)
  rw [e2] at r7
  have p1 : (g1.nd h.top).ty = 1 := by have q := congrArg Nd.ty r7; exact q
  have p2 : (g1.nd h.top).name = (h.nd c).name := by have q := congrArg Nd.name r7; exact q
  have p3 : (g1.nd h.top).ns = (h.nd c).ns := by have q := congrArg Nd.ns r7; exact q
  have p4 : (g1.nd h.top).pre = (nssplit (h.nd c).name).1 := by have q := congrArg Nd.pre r7; exact q
  have p5 : (g1.nd h.top).doc = some d := by have q := congrArg Nd.doc r7; exact q
  have p6 : (g1.nd h.top).kids = [] := by have q := congrArg Nd.kids r7; exact q
  have p7 : (g1.nd h.top).parent = none := by have q := congrArg Nd.parent r7; exact q
  exact ⟨h1, g1, a1, by rw [at2]; exact r1, r2, by have := r3.1; omega, old1, p1, p6, p7, (lk_f (lk_norm (old1 c (by omega)))).2.2.2.2.2.2.2.1⟩

def ManyX (n N d : Nat) (ud : Nat → UD) (h0 : H) (l : List Nat) : Prop := ∀ (x : X) (cc : Nat), x.ud = ud → Good x.h → N ≤ cc → cc < x.h.top → ((x.h.nd cc).ty = 1 ∨ (x.h.nd cc).ty = 11) → (x.h.nd cc).parent = none →
  (∀ k ∈ (x.h.nd cc).kids, N ≤ k) → (∀ k < N, lk (x.h.nd k) = lk (h0.nd k)) →
  ∃ g l' P, kidsX (cloneX quiet n · true d) cc l x = (.ok (), { x with h := g, log := x.log ++ treeCalls h0 d ud P }) ∧ cloneKids (fun k h => cloneNode_ n k true d h) cc l x.h = (.ok (), g) ∧
    (g.nd cc).kids = (x.h.nd cc).kids ++ l' ∧ Pairs h0 g x.h.top g.top l l' P
/-- One copy: the heap is that of `cloneNode_`, and the calls are those for the pairs below, then that for the node. -/
def OneX (n N d : Nat) (ud : Nat → UD) (h0 : H) (c : Nat) : Prop := ∀ x : X, x.ud = ud → Good x.h → N ≤ x.h.top → (∀ k < N, lk (x.h.nd k) = lk (h0.nd k)) →
  ∃ g P u, cloneX quiet n c true d x = (.ok x.h.top, { x with h := g, log := x.log ++ treeCalls h0 d ud (P ++ [(c, x.h.top)]) }) ∧ cloneNode_ n c true d x.h = (.ok x.h.top, g) ∧
    Pairs h0 g x.h.top g.top (skids h0 c) (skids g x.h.top) P ∧ Copied x.h g x.h.top d u ∧ ((g.nd x.h.top).ty = 1 ∨ leafName (g.nd x.h.top).ty (g.nd x.h.top).name)
theorem kidsX_step {n N d : Nat} {ud : Nat → UD} {h0 : H} {c : Nat} {r : List Nat} {k : Tr} (M : Many (fun _ => False) n N d true h0 r k) (MX : ManyX n N d ud h0 r) (O : OneX n N d ud h0 c) : ManyX n N d ud h0 (c :: r) := by
  intro x cc hu G Nc ct tc pc kN s0
  obtain ⟨g1, P, u, e1, e1', D1, O1, ty5'⟩ := O x hu G (by omega) s0
  have oc := norm5 (O1.old cc ct)
  have tc1 : (g1.nd cc).ty = 1 ∨ (g1.nd cc).ty = 11 := by rw [oc.1]; exact tc
  have ho := O1.hi
  obtain ⟨g2, e2, G2, t2, k2, l2, nn2, c2⟩ := app_step O1.good (cc := cc) (e := x.h.top) (by omega) O1.hi (by omega) tc1 (by rw [oc.2.2.1]; exact pc) O1.loose
    (by rcases ty5' with t | ⟨t, _⟩ | ⟨t, _⟩ | t | ⟨t, _⟩ <;> rcases tc1 with w | w <;> rw [t, w] <;> decide) (by rcases ty5' with t | ⟨t, _⟩ | ⟨t, _⟩ | t | ⟨t, _⟩ <;> rw [t] <;> decide)
  rw [oc.2.1] at k2 nn2
  have tc2 : (g2.nd cc).ty = (g1.nd cc).ty := by have q := congrArg Nd.ty c2; exact q
  have pc2 : (g2.nd cc).parent = (g1.nd cc).parent := by have q := congrArg Nd.parent c2; exact q
  have h3 : N ≤ cc ∧ cc < g2.top ∧ ((g2.nd cc).ty = 1 ∨ (g2.nd cc).ty = 11) ∧ (g2.nd cc).parent = none ∧ (∀ k ∈ (g2.nd cc).kids, N ≤ k) ∧ (∀ k < N, lk (g2.nd k) = lk (h0.nd k)) :=
    ⟨Nc, by omega, by rw [tc2]; exact tc1, by rw [pc2, oc.2.2.1]; exact pc, by rw [k2]; intro y hy; rcases List.mem_append.1 hy with hy | hy; exact kN y hy; rw [List.mem_singleton.1 hy]; omega,
      fun y hy => by rw [l2 y (by omega), lk_norm (O1.old y (by omega))]; exact s0 y hy⟩
  obtain ⟨g3, l', Q, e3, e3', k3, D3⟩ := MX { x with h := g2, log := x.log ++ treeCalls h0 d ud (P ++ [(c, x.h.top)]) } cc hu G2 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2
  obtain ⟨g3', l3', e4, _, t3, _, l3, _⟩ := M g2 cc G2 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2
  have eg : g3' = g3 := by have q := e4.symm.trans e3'; exact congrArg Prod.snd q
  subst eg
  have step : ∀ y, x.h.top ≤ y → y < g1.top → lk (g3'.nd y) = lk (g1.nd y) := fun y h1 h2 => by rw [(l3 y (by omega) (by omega)).1, l2 y (by omega)]
  refine ⟨g3', x.h.top :: l', P ++ (c, x.h.top) :: Q, ?_, ?_, by rw [k3]; simp only [k2, List.append_assoc]; rfl, ?_⟩
  · unfold kidsX; rw [e1]; simp only [bndX_ok, onH, e2]
    rw [e3]
    have : P ++ (c, x.h.top) :: Q = (P ++ [(c, x.h.top)]) ++ Q := by simp
    rw [this, treeCalls_append h0 d ud (P ++ [(c, x.h.top)]) Q, List.append_assoc]
  · unfold cloneKids; simp only [e1', bnd_ok, e2]; exact e3'
  · refine .cons c x.h.top r l' P Q (Nat.le_refl _) (by omega) ?_ (D3.frame (by simp only; omega) (Nat.le_refl _) fun _ _ _ => rfl)
    rw [skids_lk (step x.h.top (Nat.le_refl _) ho)]
    exact D1.frame (Nat.le_refl _) (by omega) step
theorem leaf_ty {t : Nat} {n : T} (L : leafName t n) : t ≠ 1 ∧ t ≠ 11 ∧ t ≠ 10 := by rcases L with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ <;> rw [h] <;> decide
theorem oneX_leaf {n N d : Nat} {ud : Nat → UD} {h0 : H} {c : Nat} (cN : c < N) (dc : (h0.nd c).doc ≠ none) (L : leafName (h0.nd c).ty (h0.nd c).name) : OneX (n + 1) N d ud h0 c := by
  intro x hu G Nt s0
  have f := lk_f (s0 c cN)
  have L' : leafName (x.h.nd c).ty (x.h.nd c).name := by rw [f.1, f.2.1]; exact L
  have dc' : (x.h.nd c).doc ≠ none := by rw [f.2.2.2.2.2.2.1]; exact dc
  obtain ⟨g, e, C⟩ := one_leaf (n := n) (d := d) (deep := true) G dc' L'
  obtain ⟨t1, t2, t3⟩ := leaf_ty L'
  have tg := C.tree.leaf_ty
  obtain ⟨u1, u2, _⟩ := leaf_ty tg
  obtain ⟨v1, v2, _⟩ := leaf_ty L
  refine ⟨g, [], _, ?_, e, by unfold skids; rw [if_neg (by simp [v1, v2]), if_neg (by simp [u1, u2])]; exact .nil, C, .inr tg⟩
  rw [cloneX_plain quiet dc' t1 t2 t3]
  simp only [onH, e, bndX_ok, hand_quiet]
  rw [List.nil_append, treeCalls_one, hu]; unfold opFor; rw [f.2.2.2.2.2.2.1]
theorem oneX_el {n N d : Nat} {ud : Nat → UD} {h0 : H} {c : Nat} {la : List Nat} {k : Tr} (cN : c < N) (ty : (h0.nd c).ty = 1) (dc : (h0.nd c).doc ≠ none) (A : Att h0 0 N c la)
    (M : Many (fun _ => False) n N d true h0 (h0.nd c).kids k) (MX : ManyX n N d ud h0 (h0.nd c).kids) : OneX (n + 1) N d ud h0 c := by
  intro x hu G Nt s0
  have f := lk_f (s0 c cN)
  have ty' : (x.h.nd c).ty = 1 := f.1.trans ty
  have dc' : (x.h.nd c).doc ≠ none := by rw [f.2.2.2.2.2.2.1]; exact dc
  have A' : Att x.h 0 N c la := A.frame (s0 c cN) fun a ha => s0 a (A.each a ha).2.1
  have kk : (x.h.nd c).kids = (h0.nd c).kids := f.2.2.2.2.2.2.2.1
  obtain ⟨g, e, C⟩ := one_el (n := n) (d := d) (deep := true) (k := k) G cN Nt ty' dc' A' (fun _ => by rw [kk]; exact fun h' cc a b c' d' e' f' g' => M h' cc a b c' d' e' f' fun y hy => (g' y hy).trans (s0 y hy))
  obtain ⟨h1, g1, a1, a2, G1, t1, o1, p1, p2, p3, p4⟩ := el_start (d := d) G cN Nt ty' dc' A'
  have old : ∀ y < N, lk (g1.nd y) = lk (h0.nd y) := fun y hy => (lk_norm (o1 y (by omega))).trans (s0 y hy)
  obtain ⟨g2, l', P, e2, e2', k2, D⟩ := MX { x with h := g1 } x.h.top hu G1 Nt t1 (.inl p1) p3 (by simp only [p2]; intro y hy; cases hy) old
  have eg : g2 = g := by
    have q : cloneNode_ (n + 1) c true d x.h = (.ok x.h.top, g2) := by
      rw [cloneNode_, if_neg dc']; simp only [ty', a1]; rw [a2]; simp only [bnd_ok, if_true, p4, kk]; rw [e2']; rfl
    exact congrArg Prod.snd (q.symm.trans e)
  subst eg
  have tg := C.tree.el_ty
  refine ⟨g2, P, _, ?_, e, ?_, C, .inl tg⟩
  · unfold cloneX; rw [if_neg dc']; simp only [ty', a1, onH, a2, bndX_ok, if_true, p4, kk]
    rw [e2]; simp only [bndX_ok, hand_at]
    rw [treeCalls_append, treeCalls_one, hu, List.append_assoc]; unfold opFor; rw [f.2.2.2.2.2.2.1]
  · have s1 : skids h0 c = (h0.nd c).kids := by unfold skids; rw [if_pos (.inl ty)]
    have s2 : skids g2 x.h.top = l' := by unfold skids; rw [if_pos (.inl tg), k2]; simp only [p2, List.nil_append]
    rw [s1, s2]; exact D.frame (by simp only; omega) (Nat.le_refl _) fun _ _ _ => rfl
theorem manyX {N d : Nat} {ud : Nat → UD} {h0 : H} {l : List Nat} {t : Tr} (D : Desc h0 (· ≠ none) 0 N l t) : ∀ n, t.size ≤ n → ManyX n N d ud h0 l := by
  induction D with
  | nil => intro n _ x cc hu G _ _ _ _ _ _; exact ⟨x.h, [], [], by simp [kidsX, treeCalls], rfl, by simp, .nil⟩
  | el c r la k t' c1 c2 c3 c4 A Dk Dr ik ir =>
    intro n hn
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact kidsX_step (many Dr (m + 1) (by omega)) (ir (m + 1) (by omega)) (oneX_el c2 c3 c4 A (many Dk m (by omega)) (ik m (by omega)))
  | leaf c r t' c1 c2 c3 c4 Dr ir =>
    intro n hn
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact kidsX_step (many Dr (m + 1) (by omega)) (ir (m + 1) (by omega)) (oneX_leaf c2 c4 c3)

/-- For an Element, a Text, a CDATASection, a ProcessingInstruction or a Comment s with the tree t: the copy c, as in `Copied`, with the calls for the pairs below s if deep, in post-order, and then the call for s -/
theorem cloneX_tree {x : X} {s d n : Nat} {deep : Bool} {t : Tr} (G : Good x.h) (D : Desc x.h (· ≠ none) 0 x.h.top [s] t) (hn : t.size ≤ n) :
    ∃ g P, cloneX quiet n s deep d x = (.ok x.h.top, { x with h := g, log := x.log ++ treeCalls x.h d x.ud (P ++ [(s, x.h.top)]) }) ∧ Copied x.h g x.h.top d (copyOf deep t) ∧
      (if deep = true then Pairs x.h g x.h.top g.top (skids x.h s) (skids g x.h.top) P else P = []) := by
  obtain ⟨⟨g, c, e, _, C⟩, _, _⟩ := cloneLaw_proven x.h s d n deep t G D hn
  cases D with
  | el _ _ la k _ c1 c2 c3 c4 A Dk Dr =>
    cases Dr
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases deep with
    | true =>
      obtain ⟨g', P, u, e1, e1', D1, _, _⟩ := oneX_el (d := d) (ud := x.ud) c2 c3 c4 A (many Dk m (by omega)) (manyX Dk m (by omega)) x rfl G (Nat.le_refl _) fun _ _ => rfl
      have q := e.symm.trans e1'
      have q1 : c = x.h.top := Except.ok.inj (congrArg Prod.fst q)
      have q2 : g = g' := congrArg Prod.snd q
      subst q1; subst q2
      exact ⟨g, P, e1, C, D1⟩
    | false =>
      obtain ⟨h1, g1, a1, a2, G1, t1, o1, p1, p2, p3, p4⟩ := el_start (d := d) G c2 (Nat.le_refl _) c3 c4 A
      have q0 : cloneNode_ (m + 1) s false d x.h = (.ok x.h.top, g1) := by rw [cloneNode_, if_neg c4]; simp only [c3, a1]; rw [a2]; rfl
      have q := e.symm.trans q0
      have q1 : c = x.h.top := Except.ok.inj (congrArg Prod.fst q)
      have q2 : g = g1 := congrArg Prod.snd q
      subst q1; subst q2
      refine ⟨g, [], ?_, C, rfl⟩
      unfold cloneX; rw [if_neg c4]; simp only [c3, a1, onH, a2, bndX_ok, Bool.false_eq_true, if_false, hand_quiet]
      rw [List.nil_append, treeCalls_one]; rfl
  | leaf _ _ _ c1 c2 c3 c4 Dr =>
    cases Dr
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t1, t2, t3⟩ := leaf_ty c3
    have ec : c = x.h.top := by
      obtain ⟨g', e', _⟩ := one_leaf (n := m) (d := d) (deep := deep) G c4 c3
      exact Except.ok.inj (congrArg Prod.fst (e.symm.trans e'))
    subst ec
    refine ⟨g, [], ?_, C, ?_⟩
    · rw [cloneX_plain quiet c4 t1 t2 t3]; simp only [onH, e, bndX_ok, hand_quiet]
      rw [List.nil_append, treeCalls_one]; rfl
    · cases deep with
      | false => rfl
      | true =>
        have tg := C.tree.leaf_ty
        obtain ⟨u1, u2, _⟩ := leaf_ty tg
        rw [if_pos rfl]; unfold skids; rw [if_neg (by simp [t1, t2]), if_neg (by simp [u1, u2])]; exact .nil
/-- A DocumentFragment s with the trees t: a new DocumentFragment, if deep with copies of the trees -/
theorem cloneX_frag {x : X} {s d n : Nat} {deep : Bool} {t : Tr} (G : Good x.h) (st : s < x.h.top) (ty : (x.h.nd s).ty = 11) (dc : (x.h.nd s).doc ≠ none) (D : Desc x.h (· ≠ none) 0 x.h.top (x.h.nd s).kids t) (hn : t.size ≤ n) :
    ∃ g l P, cloneX quiet (n + 1) s deep d x = (.ok x.h.top, { x with h := g, log := x.log ++ treeCalls x.h d x.ud (P ++ [(s, x.h.top)]) }) ∧ Good g ∧ x.h.top < g.top ∧ (∀ y < x.h.top, norm (g.nd y) = norm (x.h.nd y)) ∧
      norm (g.nd x.h.top) = norm { ty := 11, name := cs "#document-fragment", doc := some d, kids := l } ∧
      (if deep = true then Desc g (IsD d) x.h.top g.top l t.up ∧ Pairs x.h g x.h.top g.top (x.h.nd s).kids l P else l = [] ∧ P = [] ∧ g.top = x.h.top + 1) := by
  let u : Nd := { ty := 11, name := cs "#document-fragment", doc := some d }
  let h1 := (alloc u x.h).2
  have a1 : createDocumentFragment d x.h = (x.h.top, h1) := by
    unfold createDocumentFragment withDoc alloc H.upd; simp only [h1, u, alloc, Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = x.h.top <;> simp [e]
  have n1 : ∀ y, y ≠ x.h.top → h1.nd y = x.h.nd y := fun y hy => if_neg hy
  have n0 : h1.nd x.h.top = u := if_pos rfl
  have G1 : Good h1 := G.alloc u rfl ⟨rfl, rfl, rfl⟩
  have ks : (h1.nd s).kids = (x.h.nd s).kids := by rw [n1 s (by omega)]
  cases deep with
  | false =>
    refine ⟨h1, [], [], ?_, G1, Nat.lt_succ_self _, fun y hy => by rw [n1 y (by omega)], by rw [n0], rfl, rfl, rfl⟩
    unfold cloneX; rw [if_neg dc]; simp only [ty, a1, Bool.false_eq_true, if_false, bndX_ok, hand_quiet]
    rw [List.nil_append, treeCalls_one]; rfl
  | true =>
    have hy : ((h1.nd x.h.top).ty = 1 ∨ (h1.nd x.h.top).ty = 11) ∧ (h1.nd x.h.top).parent = none ∧ (∀ k ∈ (h1.nd x.h.top).kids, x.h.top ≤ k) ∧ ∀ k < x.h.top, lk (h1.nd k) = lk (x.h.nd k) := by
      rw [n0]; exact ⟨.inr rfl, rfl, (fun _ h => by cases h), fun k hk => by rw [n1 k (by omega)]⟩
    obtain ⟨g, l, P, e2, e2', k2, Q⟩ := manyX (d := d) (ud := x.ud) D n hn { x with h := h1 } x.h.top rfl G1 (Nat.le_refl _) (Nat.lt_succ_self _) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
    obtain ⟨g', l', e3, G3, t3, k3, o3, c3, D3⟩ := many (d := d) D n hn h1 x.h.top G1 (Nat.le_refl _) (Nat.lt_succ_self _) hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
    have eg : g' = g := congrArg Prod.snd (e3.symm.trans e2'); subst eg
    simp only [n0] at k2 k3 c3 o3
    have el : l' = l := by have q := k3.symm.trans k2; simpa [u] using q
    subst el
    have tt : h1.top = x.h.top + 1 := rfl
    refine ⟨g', l', P, ?_, G3, by omega, fun y hy => by rw [(o3 y (by omega) (by omega)).2 (by simp [u]), n1 y (by omega)], ?_, by rw [if_pos rfl]; exact ⟨D3.wide (by omega) (Nat.le_refl _), Q.frame (by simp only; omega) (Nat.le_refl _) fun _ _ _ => rfl⟩⟩
    · unfold cloneX; rw [if_neg dc]; simp only [ty, a1, if_true, ks]
      rw [e2]; simp only [bndX_ok, hand_at]
      rw [treeCalls_append, treeCalls_one, List.append_assoc]; rfl
    · have q := congrArg (fun v : Nd => { v with kids := l' }) c3
      have q1 : (g'.nd x.h.top).kids = l' := by simpa [u] using k3
      have : norm (g'.nd x.h.top) = { norm { g'.nd x.h.top with kids := [] } with kids := l' } := by
        conv => rhs; rw [← q1]
        rfl
      rw [this]; exact q
end PyLean.TextLibs.Dom.Mend
