import PyLean.TextLibs.Dom.ExpatElem

/-! The calls for a content put its tree behind the children of the current node, and change nothing else. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

theorem run_cons (o : Opt) (e : Ev) (r : List Ev) {s s1 : B} (h : on o e s = Xb.ok s1) : run o (e :: r) s = run o r s1 := by rw [run, h, andThen_ok]
theorem run_append (o : Opt) : ∀ (a b : List Ev) {s s1 : B}, run o a s = Xb.ok s1 → run o (a ++ b) s = run o b s1
  | [], b, s, s1, h => by rw [run] at h; injection h with _ h; subst h; rfl
  | e :: a, b, s, s1, h => by
    rw [run] at h; rw [List.cons_append, run]
    generalize on o e s = r at h ⊢
    obtain ⟨x, s2⟩ := r
    cases x with
    | error x => cases h
    | ok x => exact run_append o a b h

/-- The nodes that a pending text has are the tree already. -/
theorem Seg.nil {lw : Nat} {o : Opt} {s : B} {c lo : Nat} {k0 : List Nat} {p : Option T} (K : Ok lw o s c) (P : Pend s c lo k0 p) : Seg lw o s s c lo k0 (pendTr p) := by
  obtain ⟨l, h1, h2, _⟩ := P
  exact ⟨K, ⟨.refl s, Nat.le_refl _, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ h _ => h, fun _ h _ => h⟩, l, h1, h2⟩

/-- An element, once its content is known to be done right -/
theorem elem_step {lw : Nat} {o : Opt} (hf : o.flt = none) {s : B} {c : Nat} (K : Ok lw o s c) (n : Nm) (ds : List (Option T × Option T)) (as : List (Nm × T)) (k : Ct) (r : List Ev) (h1 : n.Ok o.ns) (h2 : ∀ a ∈ as, a.1.Ok o.ns) (h3 : ∀ d ∈ ds, ∀ p, d.1 = some p → 58 ∉ p) (h6 : ∀ d ∈ ds, d.2 ≠ some []) (h7 : ∀ a ∈ as, a.1.ns ≠ some xmlnsURI)
    (h4 : ((atsOf o ds as).map (·.1)).Nodup) (h5 : ((atsOf o ds as).map fun a => (a.2.2.1, afterColon a.1)).Nodup)
    (ih : ∀ (s : B) (c lo : Nat) (k0 : List Nat) (p : Option T), Ok lw o s c → c < lo → lo ≤ s.h.top → Pend s c lo k0 p → ∃ s', run o (events k) s = Xb.ok s' ∧ Seg lw o s s' c lo k0 (treeOf o s.info p k)) :
    ∃ s1, run o (ds.map (fun p => .nsDecl p.1 p.2) ++ .start n.raw (as.map fun a => (a.1.raw, a.2)) :: (events k ++ .stop n.raw :: r)) s = run o r s1 ∧
      Seg lw o s s1 c s.h.top (s.h.nd c).kids (.el n.q n.ns n.pre (atsOf o ds as) (kidsOf o s.info n.q (treeOf o s.info none k)) .nil) ∧ (∀ x, (s1.h.nd c).kids.getLast? = some x → (s1.h.nd x).ty ≠ 3) := by
  obtain ⟨a, a1, E⟩ := start_ok hf K n ds as h1 h2 h3 h6 h7 h4 h5 (events k ++ .stop n.raw :: r)
  have lt := K.lt
  have t1 : s.h.top + 1 ≤ a.h.top := E.ok.lt
  obtain ⟨b, b1, S⟩ := ih a s.h.top a.h.top [] none E.ok (by omega) (Nat.le_refl _) ⟨[], by rw [E.kids]; rfl, .nil, fun _ x hx => by cases hx⟩
  obtain ⟨l, l1, D⟩ := S.kids
  rw [List.nil_append] at l1
  have t2 := S.pre.top
  have w := lk_f (lk_norm S.pre.self)
  have w3 := norm_f S.pre.self
  have ty : (b.h.nd s.h.top).ty = 1 := Eq.trans w.1 E.ty
  have nm : (b.h.nd s.h.top).name = n.q := Eq.trans w.2.1 E.name
  have ns : (b.h.nd s.h.top).ns = n.ns := Eq.trans w.2.2.2.1 E.ns
  have pr : (b.h.nd s.h.top).pre = n.pre := Eq.trans w.2.2.2.2.1 E.pre_
  have dc : (b.h.nd s.h.top).doc = some s.doc := Eq.trans w.2.2.2.2.2.2.1 E.doc
  have lc : localName b.h s.h.top = some (afterColon n.q) := by
    rw [← E.loc]; unfold localName; simp only []
    have e1 : (b.h.nd s.h.top).loc = (a.h.nd s.h.top).loc := w.2.2.2.2.2.1
    rw [ty, E.ty, nm, E.name, e1]
  have ib : b.info = s.info := S.pre.same.info.trans E.pre.same.info
  have db : b.doc = s.doc := S.pre.same.doc.trans E.pre.same.doc
  obtain ⟨d, d1, d2, d3, d4, d5, d6, d7, d8⟩ := stop_ok hf h1 S.ok ty nm ns pr lc (Eq.trans w3.1 E.parent) (show s.h.top < a.h.top by omega) (by rw [l1, db]; have := D; rw [E.pre.same.doc] at this; exact this)
  have hc : c ≠ s.h.top := by omega
  have nk : ∀ y < a.h.top, y ∉ (b.h.nd s.h.top).kids := fun y hy hm => by rw [l1] at hm; have := D.mem y hm; omega
  -- all from the start tag to the end tag, for the nodes that are not the element
  have fr : ∀ y < a.h.top, y ≠ s.h.top → norm (d.h.nd y) = norm (a.h.nd y) := fun y hy yc => (d7 y yc (nk y hy)).trans (S.pre.far y hy yc (by rw [E.kids]; simp))
  have cn := fr c (by omega) hc
  have kc : (d.h.nd c).kids = (s.h.nd c).kids ++ [s.h.top] := (norm5 cn).2.1.trans E.kc
  have top : d.h.top = b.h.top := d4
  have z := lk_f (lk_norm d8)
  have ty' : (d.h.nd s.h.top).ty = 1 := Eq.trans z.1 ty
  have nm' : (d.h.nd s.h.top).name = n.q := Eq.trans z.2.1 nm
  have ns' : (d.h.nd s.h.top).ns = n.ns := Eq.trans z.2.2.2.1 ns
  have pr' : (d.h.nd s.h.top).pre = n.pre := Eq.trans z.2.2.2.2.1 pr
  have dc' : (d.h.nd s.h.top).doc = some s.doc := Eq.trans z.2.2.2.2.2.2.1 dc
  have an : attrsOf d.h s.h.top = attrsOf a.h s.h.top := Eq.trans z.2.2.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2.2.1
  have ak : attrsNSOf d.h s.h.top = attrsNSOf a.h s.h.top := Eq.trans z.2.2.2.2.2.2.2.2.2.2.2 w.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨la, A, A2⟩ := E.att
  have la_ : ∀ x ∈ la, lk (d.h.nd x) = lk (a.h.nd x) := fun x hx => by have := A.each x hx; exact lk_norm (fr x (by omega) (by omega))
  have m1 : ∀ x ∈ la, (d.h.nd x).name = (a.h.nd x).name := fun x hx => (lk_f (la_ x hx)).2.1
  have m2 : ∀ x ∈ la, keyOf d.h x = keyOf a.h x := fun x hx => (key_lk (la_ x hx)).1
  have A' : Att d.h s.h.top d.h.top s.h.top la := ⟨by rw [an, A.names_, table_congr _ m1], by rw [ak, A.keys_, table_congr _ m2], by rw [List.map_congr_left m1]; exact A.names, by rw [List.map_congr_left m2]; exact A.keys, fun x hx => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := A.each x hx
    have f := lk_f (la_ x hx)
    exact ⟨by omega, by omega, f.1.trans a3, f.2.2.2.2.2.2.2.2.1.trans a4, by rw [(key_lk (la_ x hx)).2, f.2.1]; exact a5⟩⟩
  have A3 : la.map (atOf d.h) = atsOf o ds as := by
    rw [← A2]; refine List.map_congr_left fun x hx => ?_
    have f := lk_f (la_ x hx); unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]
  have fE : ∀ y < s.h.top, y ≠ c → lk (d.h.nd y) = lk (s.h.nd y) := fun y hy yc => (lk_norm (fr y (by omega) (by omega))).trans (E.pre.lk_ y hy yc)
  have sf : norm { d.h.nd c with kids := [] } = norm { s.h.nd c with kids := [] } := by
    have h1 := congrArg (fun u : Nd => norm { u with kids := [] }) cn
    exact Eq.trans h1 E.pre.self
  have tc : (d.h.nd c).ty = (s.h.nd c).ty := (lk_f (lk_norm sf)).1
  refine ⟨d, ?_, ⟨⟨by rw [d2], ?_, d3, by rw [tc]; exact K.cl, by rw [tc]; exact K.c2, ?_, by rw [d2]; exact S.ok.crut, by rw [d2]; exact S.ok.chars, by rw [d2]; exact S.ok.pi, by rw [d2]; exact S.ok.com, by rw [d2]; exact S.ok.cds, by rw [d2]; exact S.ok.cd, by rw [d2]; exact S.ok.nsq, by rw [d2]; exact S.ok.fin, ?_⟩,
    ⟨(E.pre.same.trans S.pre.same).trans (by rw [d2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), ?_, sf, fE, fun y hy yc yk => (fr y (by omega) (by omega)).trans (E.pre.far y hy yc yk), fun y hy _ => by rw [kc]; exact List.mem_append_left _ hy, fun y hy yl => ?_⟩, [s.h.top], kc, ?_⟩, fun x hx => ?_⟩
  · rw [a1, run_append o _ _ b1, run_cons o _ _ d1]
  · rw [top]; omega
  · rw [kc]; intro hm; rcases List.mem_append.1 hm with h | h; exact K.cc h; exact hc (List.mem_singleton.1 h)
  · have dd : d.doc = s.doc := by rw [d2]; exact db
    rw [dd]
    have A0 : AttsOk lw s.doc b.h := by have := S.ok.atts; rwa [db] at this
    have ek : ∀ y, y ∈ (b.h.nd s.h.top).kids → (b.h.nd y).parent = some s.h.top := fun y hy => S.ok.good.par.down _ y (by rw [ty]; decide) hy
    refine A0.keep (c := s.h.top) (by omega) (by rw [ty]; decide) (by rw [ty]; decide) (ty'.trans ty.symm) (fun y hy yc hp => ?_) (fun y hy yc => (lk_f (d6 y yc)).1) fun y y1 y2 _ => by omega
    by_cases yk : y ∈ (b.h.nd s.h.top).kids
    · rcases hp with hp | hp
      · exact .inr ⟨d6 y yc, .inl hp⟩
      · rw [ek y yk] at hp; cases hp
    · exact .inl (d7 y yc yk)
  · rw [top]; omega
  · rw [kc] at hy; rcases List.mem_append.1 hy with h | h; exact h; have := List.mem_singleton.1 h; omega
  · have := Desc.el (h := d.h) (dc := IsD s.doc) (lo := s.h.top) (hi := d.h.top) s.h.top [] la _ .nil (Nat.le_refl _) (by omega) ty' dc' A' (by rw [db, ib] at d5; exact d5.frame (by omega) (Nat.le_refl _) fun _ _ _ => rfl) .nil
    rw [nm', ns', pr', A3] at this; rw [E.pre.same.info] at this; exact this
  · rw [kc, List.getLast?_append] at hx; simp at hx; subst hx; rw [ty']; decide

/-! ### CDATA sections -/
theorem Pre.re {s s' a b : B} {c lo : Nat} (q : Pre s s' c lo) (h1 : a.h = s.h) (h2 : b.h = s'.h) (m : Same a b) : Pre a b c lo := by
  obtain ⟨_, q1, q2, q3, q4, q5, q6⟩ := q
  rw [← h1, ← h2] at q1 q2 q3 q4 q5 q6
  exact ⟨m, q1, q2, q3, q4, q5, q6⟩
theorem chunks_off {lw : Nat} {o : Opt} (hc : o.cdata = false) : ∀ (ds : List T) (r : List Ev) (s : B) (c lo : Nat) (k0 : List Nat) (p : Option T), Ok lw o s c → c < lo → lo ≤ s.h.top → Pend s c lo k0 p →
    ∃ s1, run o (ds.map .text ++ r) s = run o r s1 ∧ Ok lw o s1 c ∧ Pre s s1 c lo ∧ Pend s1 c lo k0 (if ds = [] then p else joinT p ds.flatten)
  | [], r, s, c, lo, k0, p, K, _, _, P => ⟨s, rfl, K, ⟨.refl s, Nat.le_refl _, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ h _ => h, fun _ h _ => h⟩, P⟩
  | d :: ds, r, s, c, lo, k0, p, K, h1, h2, P => by
    obtain ⟨a, a1, a2, a3, a4⟩ := text_step K h1 h2 P d
    obtain ⟨b, b1, b2, b3, b4⟩ := chunks_off hc ds r a c lo k0 _ a2 h1 (by have := a3.top; omega) a4
    refine ⟨b, by rw [List.map_cons, List.cons_append, run_cons o _ _ a1, b1], b2, a3.trans b3 (Nat.le_refl _), ?_⟩
    rw [if_neg (by simp)]
    by_cases h : ds = []
    · subst h; simpa using b4
    · rw [if_neg h] at b4; unfold joinT at b4 ⊢; simpa using b4
/-- The second and later texts of a CDATA section -/
theorem chunks_on {lw : Nat} {o : Opt} (hc : o.cdata = true) (x c : Nat) (l : List Nat) : ∀ (ds : List T) (s : B), Ok lw o { s with cd := false } c → s.cd = true → s.cont = true → (s.h.nd c).kids = l ++ [x] → x ≠ c → (s.h.nd x).ty = 4 →
    ∃ s1, run o (ds.map .text) s = Xb.ok s1 ∧ s1 = { s with h := s1.h } ∧ Ok lw o { s1 with cd := false } c ∧ Pre s s1 c x ∧ s1.h.top = s.h.top ∧ s1.h.nd x = { s.h.nd x with data := (s.h.nd x).data ++ ds.flatten } ∧ (s1.h.nd c).kids = l ++ [x]
  | [], s, K, _, _, h1, _, _ => ⟨s, rfl, rfl, K, ⟨.refl s, Nat.le_refl _, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ h _ => h, fun _ h _ => h⟩, rfl, by simp, h1⟩
  | d :: ds, s, K, h1, h2, h3, h4, h5 => by
    have S := sData_ok K x ((s.h.nd x).data ++ d) h4 (by show x ∈ (s.h.nd c).kids; rw [h3]; simp) (by show (s.h.nd x).ty ≠ 2; rw [h5]; decide) x (Nat.le_refl _)
    have xx : (s.h.sData x ((s.h.nd x).data ++ d)).nd x = { s.h.nd x with data := (s.h.nd x).data ++ d } := if_pos rfl
    have cc : (s.h.sData x ((s.h.nd x).data ++ d)).nd c = s.h.nd c := if_neg (Ne.symm h4)
    have e1 : on o (.text d) s = Xb.ok { s with h := s.h.sData x ((s.h.nd x).data ++ d) } := by
      show (if s.chars = true then (if o.cdata = true then onTextC d s else onText d s) else Xb.ok s) = _
      rw [if_pos K.chars, if_pos hc]; unfold onTextC; rw [if_pos h1]; dsimp only; rw [if_pos h2, last_eq (show s.cur = some c from K.cur), h3]
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
      rw [if_pos h5]; rfl
    obtain ⟨b, b1, b2, b3, b4, b5, b6, b7⟩ := chunks_on hc x c l ds { s with h := s.h.sData x ((s.h.nd x).data ++ d) } S.1 h1 h2 (by show ((s.h.sData x ((s.h.nd x).data ++ d)).nd c).kids = _; rw [cc]; exact h3) h4 (by show ((s.h.sData x ((s.h.nd x).data ++ d)).nd x).ty = 4; rw [xx]; exact h5)
    have q := S.2
    refine ⟨b, by rw [List.map_cons, run_cons o _ _ e1, b1], by rw [b2], b3, Pre.trans (b := { s with h := s.h.sData x ((s.h.nd x).data ++ d) }) (q.re rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) b4 (Nat.le_refl _), b5, ?_, b7⟩
    rw [b6, xx]; simp
theorem cdata_step {lw : Nat} {o : Opt} (hc : o.cdata = true) {s : B} {c : Nat} (K : Ok lw o s c) (ds : List T) (hd : ds ≠ []) (r : List Ev) :
    ∃ s1, run o (.cdOn :: (ds.map .text ++ .cdOff :: r)) s = run o r s1 ∧ Seg lw o s s1 c s.h.top (s.h.nd c).kids (.leaf 4 (cs "#cdata-section") ds.flatten .nil) ∧ (∀ x, (s1.h.nd c).kids.getLast? = some x → (s1.h.nd x).ty ≠ 3) := by
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hd
  have e0 : on o .cdOn s = Xb.ok { s with cd := true, cont := false } := by show (if s.cds = true then _ else _) = _; rw [if_pos (by rw [K.cds, hc])]
  let g := appendRaw c s.h.top (alloc { ty := 4, name := cs "#cdata-section", data := d, doc := some s.doc } s.h).2
  have L := leaf_step K 4 (cs "#cdata-section") d (.inr (.inl ⟨rfl, rfl⟩))
  have e1 : on o (.text d) { s with cd := true, cont := false } = Xb.ok { s with h := g, cd := true, cont := true } := by
    show (if s.chars = true then (if o.cdata = true then onTextC d _ else onText d _) else _) = _
    rw [if_pos K.chars, if_pos hc]; unfold onTextC; dsimp only; rw [if_pos rfl, if_neg (by simp)]
    unfold createCDATASection newText withDoc
    simp only [H.sData]
    show put s.h.top { s with h := ((alloc _ s.h).2.upd s.h.top _).upd s.h.top _, cd := true, cont := true } = _
    rw [upd_alloc, upd_alloc]
    exact put_eq (s := { s with cd := true, cont := true }) K.cur _ _
  obtain ⟨l, k1, D⟩ := L.kids
  have K1 := L.ok
  have k1 : (g.nd c).kids = (s.h.nd c).kids ++ l := k1
  have D : Desc g (IsD s.doc) s.h.top g.top l (.leaf 4 (cs "#cdata-section") d .nil) := D
  obtain ⟨x, hx, x1, x2, x3, x4, x5, x6, x7⟩ := D.one
  subst hx
  have lt := K.lt
  obtain ⟨b, b1, b2, b3, b4, b5, b6, b7⟩ := chunks_on hc x c (s.h.nd c).kids ds { s with h := g, cd := true, cont := true } ⟨K1.cur, K1.lt, K1.good, K1.cl, K1.c2, K1.cc, K1.crut, K1.chars, K1.pi, K1.com, K1.cds, rfl, K1.nsq, K1.fin, K1.atts⟩ rfl rfl k1 (by omega) x3
  have e2 : on o .cdOff b = Xb.ok { b with cd := false, cont := false } := by
    show (if b.cds = true then _ else _) = _; rw [if_pos (by rw [b2]; show s.cds = true; rw [K.cds, hc])]
  have q := L.pre
  have b6 : b.h.nd x = { g.nd x with data := (g.nd x).data ++ ds.flatten } := b6
  have b5 : b.h.top = g.top := b5
  refine ⟨{ b with cd := false, cont := false }, ?_, ⟨⟨b3.cur, b3.lt, b3.good, b3.cl, b3.c2, b3.cc, b3.crut, b3.chars, b3.pi, b3.com, b3.cds, rfl, b3.nsq, b3.fin, b3.atts⟩, ?_, [x], b7, ?_⟩, fun y hy => ?_⟩
  · rw [run_cons o _ _ e0, List.map_cons, List.cons_append, run_cons o _ _ e1, run_append o _ _ b1, run_cons o _ _ e2]
  · have t := Pre.trans (a := s) (b := { s with h := g, cd := true, cont := true }) (q.re rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) b4 x1
    exact t.re rfl rfl ⟨t.same.doc, t.same.info, t.same.ents⟩
  · refine Desc.mk1 x1 (by show x < b.h.top; omega) ?_ ?_ ?_ ?_ x7
    · show (b.h.nd x).ty = 4; rw [b6]; exact x3
    · show (b.h.nd x).name = _; rw [b6]; exact x4
    · show (b.h.nd x).data = _; rw [b6, x5]; rfl
    · show IsD s.doc (b.h.nd x).doc; rw [b6]; exact x6
  · have hy : (b.h.nd c).kids.getLast? = some y := hy
    rw [b7] at hy; simp at hy; subst hy
    show (b.h.nd x).ty ≠ 3; rw [b6]; show (g.nd x).ty ≠ 3; rw [x3]; decide

/-! ### All of it -/
theorem content_ok {lw : Nat} {o : Opt} (hf : o.flt = none) : ∀ (t : Ct) (s : B) (c lo : Nat) (k0 : List Nat) (p : Option T), CtOk o t → Ok lw o s c → c < lo → lo ≤ s.h.top → Pend s c lo k0 p →
    ∃ s', run o (events t) s = Xb.ok s' ∧ Seg lw o s s' c lo k0 (treeOf o s.info p t) := by
  intro t
  -- one node with its tree u, then the rest
  have next : ∀ (r : Ct), (∀ (s : B) (c lo : Nat) (k0 : List Nat) (p : Option T), CtOk o r → Ok lw o s c → c < lo → lo ≤ s.h.top → Pend s c lo k0 p → ∃ s', run o (events r) s = Xb.ok s' ∧ Seg lw o s s' c lo k0 (treeOf o s.info p r)) →
      ∀ (s s1 : B) (c lo : Nat) (k0 : List Nat) (p : Option T) (u : Tr), CtOk o r → c < lo → lo ≤ s.h.top → Pend s c lo k0 p → Seg lw o s s1 c s.h.top (s.h.nd c).kids u → (∀ x, (s1.h.nd c).kids.getLast? = some x → (s1.h.nd x).ty ≠ 3) →
        ∃ s', run o (events r) s1 = Xb.ok s' ∧ Seg lw o s s' c lo k0 (Tr.app (pendTr p) (u.app (treeOf o s.info none r))) := by
    intro r ih s s1 c lo k0 p u h1 h2 h3 P A nl
    have := A.pre.top
    obtain ⟨s', e, R⟩ := ih s1 c s1.h.top _ none h1 A.ok (by omega) (Nat.le_refl _) (A.pend nl)
    rw [A.pre.same.info] at R
    exact ⟨s', e, Seg.cons h3 h2 P A R⟩
  have lastLeaf : ∀ {s : B} {c : Nat} {n d : T} (ty : Nat), ty ≠ 3 → ∀ {s1 : B}, Seg lw o s s1 c s.h.top (s.h.nd c).kids (.leaf ty n d .nil) → ∀ x, (s1.h.nd c).kids.getLast? = some x → (s1.h.nd x).ty ≠ 3 := by
    intro s c n d ty h s1 A x hx
    obtain ⟨l, l1, D⟩ := A.kids
    obtain ⟨y, hy, _, _, y3, _⟩ := D.one
    subst hy; rw [l1] at hx; simp at hx; subst hx; rw [y3]; exact h
  induction t with
  | nil => intro s c lo k0 p _ K _ _ P; exact ⟨s, rfl, .nil K P⟩
  | text d r ih =>
    intro s c lo k0 p h K h1 h2 P
    obtain ⟨a, a1, a2, a3, a4⟩ := text_step K h1 h2 P d
    obtain ⟨b, b1, b2⟩ := ih a c lo k0 _ h a2 h1 (by have := a3.top; omega) a4
    rw [a3.same.info] at b2
    exact ⟨b, by show run o (_ :: _) _ = _; rw [run_cons o _ _ a1, b1], b2.before a3⟩
  | cdata ds r ih =>
    intro s c lo k0 p h K h1 h2 P
    by_cases hc : o.cdata = true
    · by_cases hd : ds = []
      · subst hd
        have e0 : on o .cdOn s = Xb.ok { s with cd := true, cont := false } := by show (if s.cds = true then _ else _) = _; rw [if_pos (by rw [K.cds, hc])]
        have e1 : on o .cdOff { s with cd := true, cont := false } = Xb.ok { s with cd := false, cont := false } := by show (if s.cds = true then _ else _) = _; rw [if_pos (by rw [K.cds, hc])]
        obtain ⟨b, b1, b2⟩ := ih { s with cd := false, cont := false } c lo k0 p h ⟨K.cur, K.lt, K.good, K.cl, K.c2, K.cc, K.crut, K.chars, K.pi, K.com, K.cds, rfl, K.nsq, K.fin, K.atts⟩ h1 h2 P
        refine ⟨b, by show run o (_ :: _ :: _) _ = _; rw [run_cons o _ _ e0, run_cons o _ _ e1, b1], ?_⟩
        unfold treeOf; rw [if_pos rfl]
        exact Seg.before (s1 := { s with cd := false, cont := false }) (t := treeOf o s.info p r) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ h _ => h, fun _ h _ => h⟩ b2
      · obtain ⟨a, a1, A, nl⟩ := cdata_step hc K ds hd (events r)
        obtain ⟨b, b1, R⟩ := next r ih s a c lo k0 p _ h h1 h2 P A nl
        refine ⟨b, by show run o (.cdOn :: _) _ = _; rw [a1, b1], ?_⟩
        unfold treeOf; rw [if_neg hd, if_pos hc]; exact R
    · have hc' : o.cdata = false := by simpa using hc
      have off : ∀ (e : Ev) (s : B), s.cds = false → e = .cdOn ∨ e = .cdOff → on o e s = Xb.ok s := by
        rintro e s h (rfl | rfl) <;> (show (if s.cds = true then _ else _) = _; rw [if_neg (by rw [h]; simp)])
      obtain ⟨a, a1, a2, a3, a4⟩ := chunks_off hc' ds (.cdOff :: events r) s c lo k0 p K h1 h2 P
      obtain ⟨b, b1, b2⟩ := ih a c lo k0 _ h a2 h1 (by have := a3.top; omega) a4
      rw [a3.same.info] at b2
      refine ⟨b, by show run o (.cdOn :: _) _ = _; rw [run_cons o _ _ (off _ _ (by rw [K.cds, hc']) (.inl rfl)), a1, run_cons o _ _ (off _ _ (by rw [a2.cds, hc']) (.inr rfl)), b1], ?_⟩
      have := b2.before a3
      unfold treeOf
      by_cases hd : ds = []
      · rw [if_pos hd]; rw [if_pos hd] at this; exact this
      · rw [if_neg hd, if_neg hc]; rw [if_neg hd] at this; exact this
  | com d r ih =>
    intro s c lo k0 p h K h1 h2 P
    by_cases hc : o.comments = true
    · have A := leaf_step K 8 (cs "#comment") d (.inr (.inr (.inr ⟨rfl, rfl⟩)))
      obtain ⟨b, b1, R⟩ := next r ih s _ c lo k0 p _ h h1 h2 P A (lastLeaf 8 (by decide) A)
      have e1 : on o (.com d) s = Xb.ok { s with h := appendRaw c s.h.top (alloc { ty := 8, name := cs "#comment", data := d, doc := some s.doc } s.h).2 } := by
        show (if s.com = true then onCom o d s else _) = _
        rw [if_pos (by rw [K.com, hc])]; unfold onCom createComment withDoc
        show andThen (put s.h.top { s with h := (alloc _ s.h).2.upd s.h.top _ }) _ = _
        rw [upd_alloc, put_eq K.cur, andThen_ok]; unfold judge; rw [hf]
      refine ⟨b, by show run o (.com d :: _) _ = _; rw [run_cons o _ _ e1, b1], ?_⟩
      unfold treeOf; rw [if_pos hc]; exact R
    · obtain ⟨b, b1, b2⟩ := ih s c lo k0 p h K h1 h2 P
      refine ⟨b, by
        show run o (.com d :: _) _ = _
        have e1 : on o (.com d) s = Xb.ok s := by show (if s.com = true then onCom o d s else _) = _; rw [if_neg (by rw [K.com]; exact hc)]
        rw [run_cons o _ _ e1, b1], ?_⟩
      unfold treeOf; rw [if_neg hc]; exact b2
  | pi t d r ih =>
    intro s c lo k0 p h K h1 h2 P
    have A := leaf_step K 7 t d (.inr (.inr (.inl rfl)))
    obtain ⟨b, b1, R⟩ := next r ih s _ c lo k0 p _ h h1 h2 P A (lastLeaf 7 (by decide) A)
    have e1 : on o (.pi t d) s = Xb.ok { s with h := appendRaw c s.h.top (alloc { ty := 7, name := t, data := d, doc := some s.doc } s.h).2 } := by
      show (if s.pi = true then onPi o t d s else _) = _
      rw [if_pos K.pi]; unfold onPi createProcessingInstruction withDoc
      show andThen (put s.h.top { s with h := (alloc _ s.h).2.upd s.h.top _ }) _ = _
      rw [upd_alloc, put_eq K.cur, andThen_ok]; unfold judge; rw [hf]
    exact ⟨b, by show run o (.pi t d :: _) _ = _; rw [run_cons o _ _ e1, b1], R⟩
  | el n ds as k r ik ih =>
    intro s c lo k0 p h K h1 h2 P
    obtain ⟨g1, g2, g3, g8, g9, g4, g5, g6, g7⟩ := h
    obtain ⟨a, a1, A, nl⟩ := elem_step hf K n ds as k (events r) g1 g2 g3 g8 g9 g4 g5 fun s c lo k0 p => ik s c lo k0 p g6
    obtain ⟨b, b1, R⟩ := next r ih s a c lo k0 p _ g7 h1 h2 P A nl
    exact ⟨b, by show run o (_ ++ _) _ = _; rw [a1, b1], R⟩
end PyLean.TextLibs.Dom.Xb
