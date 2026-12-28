import PyLean.TextLibs.Dom.ExpatTree

/-! The steps of the builder for an element: its start tag with the attributes, its end tag with the white text that goes; and CDATA sections -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### Names -/
theorem split_none : ∀ (l : T), 32 ∉ l → splitSp l = [l]
  | [], _ => rfl
  | c :: t, h => by
    have h1 : c ≠ 32 := fun e => h (by simp [e])
    unfold splitSp; rw [if_neg h1, split_none t fun hm => h (by simp [hm])]
theorem split_cons : ∀ (u r : T), 32 ∉ u → splitSp (u ++ 32 :: r) = u :: splitSp r
  | [], r, _ => by simp [splitSp]
  | c :: t, r, h => by
    have h1 : c ≠ 32 := fun e => h (by simp [e])
    rw [List.cons_append]; conv => lhs; unfold splitSp
    rw [if_neg h1, split_cons t r fun hm => h (by simp [hm])]
/-- `_parse_ns_name` takes apart what expat has put together. -/
theorem nsName_raw {ns : Bool} {u l : T} {p : Option T} (h : (Nm.qual u l p).Ok ns) : nsName (Nm.qual u l p).raw = .ok (u, l, p, (Nm.qual u l p).q) := by
  obtain ⟨_, h1, h2, _, h3⟩ := h
  cases p with
  | none => unfold nsName Nm.raw; rw [split_cons _ _ h1, split_none _ h2]; rfl
  | some p =>
    unfold nsName Nm.raw; rw [split_cons _ _ h1, split_cons _ _ h2, split_none _ (h3 p rfl).1]
    simp [Nm.q, show cs ":" = [58] by decide]
theorem raw_space {ns : Bool} : ∀ {n : Nm}, n.Ok ns → ns = true → (32 ∈ n.raw ↔ ∃ u l p, n = .qual u l p)
  | .plain n, h, hn => ⟨fun h1 => absurd h1 (h hn).1, fun ⟨_, _, _, h1⟩ => by cases h1⟩
  | .qual u l p, h, hn => ⟨fun _ => ⟨u, l, p, rfl⟩, fun _ => by cases p <;> simp [Nm.raw]⟩
theorem after_plain {n : T} (h : 58 ∉ n) : afterColon n = n := by unfold afterColon nssplit; rw [if_neg h]
theorem after_colon {p l : T} (h : 58 ∉ p) : afterColon (p ++ 58 :: l) = l := by
  unfold afterColon nssplit
  rw [if_pos (by simp)]
  have : ∀ p : T, 58 ∉ p → (p ++ 58 :: l).dropWhile (· ≠ 58) = 58 :: l := by
    intro p; induction p with
    | nil => intro _; simp
    | cons a r ih => intro h; have h1 : a ≠ 58 := fun e => h (by simp [e]); rw [List.cons_append, List.dropWhile_cons, if_pos (by simpa using h1)]; exact ih fun hm => h (by simp [hm])
  show ((p ++ 58 :: l).dropWhile (· ≠ 58)).drop 1 = l
  rw [this p h]; rfl
theorem Nm.local {ns : Bool} {u l : T} {p : Option T} (h : (Nm.qual u l p).Ok ns) : afterColon (Nm.qual u l p).q = l := by
  obtain ⟨_, _, _, h2, h3⟩ := h
  cases p with
  | none => exact after_plain h2
  | some p => exact after_colon (h3 p rfl).2

/-! ### The attributes -/
structure Rc where
  q : T
  ns : Option T
  loc : Option T
  pre : Option T
  v : Option T
def Rc.atr (r : Rc) : Atr := (r.q, r.v.getD [], r.ns, r.pre, false)
/-- The value is None just for an empty namespace declaration. -/
def Rc.Fair (r : Rc) : Prop := r.v = none ↔ r.ns = some xmlnsURI ∧ r.v.getD [] = []
def Rc.key (r : Rc) : Key := (r.ns, some (afterColon r.q))
def adds (F : Rc → H → R Unit) : List Rc → H → R Unit
  | [], h => (.ok (), h)
  | r :: l, h => bnd (F r h) fun _ h => adds F l h
/-- F adds one attribute when the element has none of the name and none of the pair. -/
def Adds (F : Rc → H → R Unit) (d e : Nat) (r : Rc) : Prop := ∀ h : H, e < h.top → (h.nd e).doc = some d → Emp h e → dget r.q (attrsOf h e) = none → dget (r.ns, some (r.loc.getD (afterColon r.q))) (attrsNSOf h e) = none →
  ∃ g, F r h = (.ok (), g) ∧ Added h g d e r.q r.ns r.loc r.pre r.v
theorem adds_ok (lw : Nat) (F : Rc → H → R Unit) (d e : Nat) : ∀ (rs : List Rc) (lb : List Nat) (h : H), (∀ r ∈ rs, (Adds F d e r ∧ r.Fair) ∧ r.loc.getD (afterColon r.q) = afterColon r.q) → Good h → e < h.top → (h.nd e).ty = 1 → (h.nd e).doc = some d → Emp h e →
    Att h (e + 1) h.top e lb → (rs.map Rc.q).Nodup → (rs.map Rc.key).Nodup → (∀ r ∈ rs, ∀ b ∈ lb, r.q ≠ (h.nd b).name ∧ r.key ≠ keyOf h b) →
    ∃ g lb', adds F rs h = (.ok (), g) ∧ Good g ∧ Still h g e ∧ Emp g e ∧ Att g (e + 1) g.top e (lb ++ lb') ∧ (lb ++ lb').map (atOf g) = lb.map (atOf h) ++ rs.map Rc.atr ∧
      norm { g.nd e with attrs := none, attrsNS := none } = norm { h.nd e with attrs := none, attrsNS := none } ∧ (AttsOk lw d h → AttsOk lw d g) := by
  intro rs
  induction rs with
  | nil => intro lb h _ G _ _ _ em A _ _ _; exact ⟨h, [], rfl, G, ⟨Nat.le_refl _, fun _ _ _ => rfl⟩, em, by simpa using A, by simp, rfl, id⟩
  | cons r rs ih =>
    intro lb h hF G ct ty dc an A Sn Sk dis
    have da := dis r (.head _)
    obtain ⟨⟨F1, fair⟩, lo⟩ := hF r (.head _)
    have n1 : dget r.q (attrsOf h e) = none := by
      rw [A.names_]; refine dget_none (f := fun a => (h.nd a).name) (l := lb) (k := r.q) fun hm => ?_
      obtain ⟨b, b1, b2⟩ := List.mem_map.1 hm; exact (da b b1).1 b2.symm
    have n2 : dget r.key (attrsNSOf h e) = none := by
      rw [A.keys_]; refine dget_none (f := keyOf h) (l := lb) (k := r.key) fun hm => ?_
      obtain ⟨b, b1, b2⟩ := List.mem_map.1 hm; exact (da b b1).2 b2.symm
    obtain ⟨g, e1, M⟩ := F1 h ct dc an n1 (by rw [lo]; exact n2)
    have tp := M.top
    have s2 := M.el; rw [lo] at s2
    have fc := lk_f (lk_norm s2)
    have ft := lk_f (lk_norm M.at_)
    have oldn : ∀ x < h.top, x ≠ e → norm (g.nd x) = norm (h.nd x) := fun x hx xc => M.far x xc (by omega) (by omega)
    have cT : e ≠ h.top := by omega
    have fT := lk_f (lk_norm M.tx)
    have nT := norm_f M.tx
    have nt := norm_f M.at_
    have nC := norm_f s2
    have keyT : keyOf g h.top = r.key := by
      have : localName g h.top = some (afterColon r.q) := by
        unfold localName; simp only []; rw [if_pos (.inr ft.1), ft.2.2.2.2.2.1, ft.2.1]
        cases hl : r.loc with
        | none => rfl
        | some l => rw [hl] at lo; exact congrArg some lo
      unfold keyOf Rc.key; rw [this, ft.2.2.2.1]
    have Gk : Good g := by
      refine G.ext (by omega) (fun x hx => ?_) (fun x hx => ?_)
      · by_cases xc : x = e
        · subst xc; exact ⟨fc.1, fc.2.2.2.2.2.2.2.1, nC⟩
        · exact norm5 (oldn x hx xc)
      · by_cases x1 : x = h.top
        · subst x1; exact ⟨nt.1, nt.2.1, nt.2.2, .inr ⟨ft.1, by omega, fun y hy => by
            have h9 := ft.2.2.2.2.2.2.2.1; rw [h9] at hy
            have := List.mem_singleton.1 hy; omega⟩⟩
        · by_cases x2 : x = h.top + 1
          · subst x2; exact ⟨nT.1, nT.2.1, nT.2.2, .inl fT.2.2.2.2.2.2.2.1⟩
          · have f := norm5 (M.far x (by omega) x1 x2); have := G.free x hx; have l := G.links_.free x this.1
            exact ⟨f.2.2.1.trans this.1, f.2.2.2.1.trans l.1, f.2.2.2.2.trans l.2, .inl (f.2.1.trans this.2)⟩
    have lbk : ∀ b ∈ lb, norm (g.nd b) = norm (h.nd b) := fun b hb => by have := A.each b hb; exact oldn b (by omega) (by omega)
    have nameT : (g.nd h.top).name = r.q := ft.2.1
    have mn : ∀ b ∈ lb, (g.nd b).name = (h.nd b).name := fun b hb => (lk_f (lk_norm (lbk b hb))).2.1
    have mk : ∀ b ∈ lb, keyOf g b = keyOf h b := fun b hb => (key_lk (lk_norm (lbk b hb))).1
    have Ak : Att g (e + 1) g.top e (lb ++ [h.top]) := by
      refine ⟨?_, ?_, ?_, ?_, fun b hb => ?_⟩
      · have : attrsOf g e = attrsOf h e ++ [(r.q, h.top)] := by unfold attrsOf; exact fc.2.2.2.2.2.2.2.2.2.2.1
        rw [this, A.names_, table_snoc, table_congr _ mn, nameT]
      · have : attrsNSOf g e = attrsNSOf h e ++ [(r.key, h.top)] := by unfold attrsNSOf; exact fc.2.2.2.2.2.2.2.2.2.2.2
        rw [this, A.keys_, table_snoc, table_congr _ mk, keyT]
      · rw [List.map_append, List.map_congr_left mn]
        refine List.nodup_append.2 ⟨A.names, by simp, fun x hx y hy => ?_⟩
        obtain ⟨b, b1, b2⟩ := List.mem_map.1 hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton, nameT] at hy
        rw [← b2, hy]; exact fun h => (da b b1).1 h.symm
      · rw [List.map_append, List.map_congr_left mk]
        refine List.nodup_append.2 ⟨A.keys, by simp, fun x hx y hy => ?_⟩
        obtain ⟨b, b1, b2⟩ := List.mem_map.1 hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton, keyT] at hy
        rw [← b2, hy]; exact fun h => (da b b1).2 h.symm
      · rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨q1, q2, q3, q4, q5⟩ := A.each b hb
          have f := lk_f (lk_norm (lbk b hb))
          exact ⟨q1, by omega, f.1.trans q3, f.2.2.2.2.2.2.2.2.1.trans q4, by rw [(key_lk (lk_norm (lbk b hb))).2, f.2.1]; exact q5⟩
        · have := List.mem_singleton.1 hb; subst this
          refine ⟨by omega, by omega, ft.1, ft.2.2.2.2.2.2.2.2.1, ?_⟩
          have h2 := congrArg Prod.snd keyT
          rw [nameT]; exact h2
    simp only [List.map_cons, List.nodup_cons] at Sn Sk
    have ck : (g.nd e).attrs ≠ none := by
      intro h0
      have : (g.nd e).attrs.getD [] = attrsOf h e ++ [(r.q, h.top)] := fc.2.2.2.2.2.2.2.2.2.2.1
      rw [h0] at this; simp at this
    obtain ⟨g', lb', r1, r2, r3, r8, r4, r5, r7, r9⟩ := ih (lb ++ [h.top]) g (fun r hr => hF r (.tail _ hr)) Gk (by omega) (fc.1.trans ty) (fc.2.2.2.2.2.2.1.trans dc) (fun hh => absurd hh ck) Ak Sn.2 Sk.2
      (fun x hx b hb => by
        rcases List.mem_append.1 hb with hb | hb
        · rw [mn b hb, mk b hb]; exact dis x (.tail _ hx) b hb
        · have := List.mem_singleton.1 hb; subst this
          rw [nameT, keyT]
          exact ⟨fun h => Sn.1 (List.mem_map.2 ⟨x, hx, h⟩), fun h => Sk.1 (List.mem_map.2 ⟨x, hx, h⟩)⟩)
    refine ⟨g', h.top :: lb', ?_, r2, ⟨by have := r3.1; omega, fun x hx xc => (r3.2 x (by omega) xc).trans (oldn x hx xc)⟩, r8, by simpa using r4, ?_, ?_, fun A0 => r9 (A0.added M ty fair)⟩
    · unfold adds; rw [e1, bnd_ok]; exact r1
    · have : lb ++ h.top :: lb' = lb ++ [h.top] ++ lb' := by simp
      rw [this, r5, List.map_append, List.map_cons, List.map_cons, List.map_nil, List.append_assoc]
      congr 1
      · refine List.map_congr_left fun x hx => ?_
        have f := lk_f (lk_norm (lbk x hx))
        unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]
      · show [atOf g h.top] ++ _ = _
        have : atOf g h.top = r.atr := by unfold atOf Rc.atr; rw [ft.2.1, ft.2.2.1, ft.2.2.2.1, ft.2.2.2.2.1, ft.2.2.2.2.2.2.2.2.2.1]
        rw [this]; rfl
    · rw [r7]
      have h1 := congrArg (fun u : Nd => norm { u with attrs := none, attrsNS := none }) s2
      exact h1

/-! ### The three loops are such loops -/
def rcD : Option T × Option T → Rc
  | (some (c :: p), u) => ⟨cs "xmlns:" ++ c :: p, some xmlnsURI, some (c :: p), some (cs "xmlns"), u⟩
  | (_, u) => ⟨cs "xmlns", some xmlnsURI, some (cs "xmlns"), none, u⟩
def rcN (a : Nm × T) : Rc := ⟨a.1.q, a.1.ns, some (afterColon a.1.q), a.1.pre, some a.2⟩
def rc0 (a : Nm × T) : Rc := ⟨a.1.q, none, none, none, some a.2⟩
def F0 (d e : Nat) (r : Rc) : H → R Unit := addAttrU d e r.q r.ns r.loc r.pre r.v
def FN (d e : Nat) (r : Rc) : H → R Unit := addAttrN d e r.q r.ns r.loc r.pre (r.v.getD [])
theorem attrsD_eq (d e : Nat) : ∀ (l : List (Option T × Option T)) (h : H), attrsD d e l h = adds (F0 d e) (l.map rcD) h
  | [], _ => rfl
  | (p, u) :: r, h => by
    unfold attrsD; rw [List.map_cons, adds]
    have : (fun (_ : Unit) h => attrsD d e r h) = fun _ h => adds (F0 d e) (r.map rcD) h := by funext _ h; exact attrsD_eq d e r h
    rw [this]
    match p with
    | none => rfl
    | some [] => rfl
    | some (c :: p) => rfl
theorem attrsN_eq (d e : Nat) : ∀ (l : List (Nm × T)) (h : H), (∀ a ∈ l, a.1.Ok true) → attrsN d e (l.map fun a => (a.1.raw, a.2)) h = adds (FN d e) (l.map rcN) h
  | [], _, _ => rfl
  | (n, v) :: r, h, K => by
    rw [List.map_cons, List.map_cons, adds]; unfold attrsN
    have : (fun (_ : Unit) h => attrsN d e (r.map fun a => (a.1.raw, a.2)) h) = fun _ h => adds (FN d e) (r.map rcN) h := by funext _ h; exact attrsN_eq d e r h fun a ha => K a (.tail _ ha)
    rw [this]
    have k := K _ (.head _)
    cases n with
    | plain n => dsimp only at k ⊢; rw [if_neg (by unfold Nm.raw; exact (k rfl).1)]; unfold FN rcN; simp only [Nm.raw, Nm.q, Nm.ns, Nm.pre]; rw [after_plain (k rfl).2]; rfl
    | qual u l p => dsimp only at k ⊢; rw [if_pos ((raw_space k rfl).2 ⟨u, l, p, rfl⟩), nsName_raw k]; unfold FN rcN; simp only [Nm.ns, Nm.pre]; rw [Nm.local k]; rfl
theorem attrs0_eq (d e : Nat) : ∀ (l : List (Nm × T)) (h : H), (∀ a ∈ l, a.1.Ok false) → attrs0 d e (l.map fun a => (a.1.raw, a.2)) h = adds (F0 d e) (l.map rc0) h
  | [], _, _ => rfl
  | (n, v) :: r, h, K => by
    rw [List.map_cons, List.map_cons, adds]; unfold attrs0
    have : (fun (_ : Unit) h => attrs0 d e (r.map fun a => (a.1.raw, a.2)) h) = fun _ h => adds (F0 d e) (r.map rc0) h := by funext _ h; exact attrs0_eq d e r h fun a ha => K a (.tail _ ha)
    rw [this]
    have k := K _ (.head _)
    cases n with
    | plain n => rfl
    | qual u l p => exact absurd k.1 (by simp)
theorem F0_adds (d e : Nat) (r : Rc) : Adds (F0 d e) d e r := fun h h1 h2 h3 h4 h5 => addAttrU_ok h1 h2 _ _ _ _ _ h3 h4 h5
theorem FN_adds (d e : Nat) (a : Nm × T) : Adds (FN d e) d e (rcN a) := fun h h1 h2 h3 h4 h5 => addAttrN_ok h1 _ _ _ _ _ h4 h5

theorem fair_some {r : Rc} {v : T} (h : r.ns ≠ some xmlnsURI) (hv : r.v = some v := by rfl) : r.Fair := by
  unfold Rc.Fair; rw [hv]; exact ⟨fun e => (by cases e), fun h1 => absurd h1.1 h⟩
theorem fairD (d : Option T × Option T) (h : d.2 ≠ some []) : (rcD d).Fair := by
  obtain ⟨p, u⟩ := d
  have hn : (rcD (p, u)).ns = some xmlnsURI ∧ (rcD (p, u)).v = u := by rcases p with _ | _ | _ <;> exact ⟨rfl, rfl⟩
  unfold Rc.Fair; rw [hn.1, hn.2]
  cases u with
  | none => simp
  | some u => cases u with
    | nil => exact absurd rfl h
    | cons a b => simp

/-! ### The start tag -/
structure Enter (lw : Nat) (o : Opt) (s s1 : B) (c : Nat) (n : Nm) (l : List Atr) : Prop where
  ok : Ok lw o s1 s.h.top
  pre : Pre s s1 c s.h.top
  kc : (s1.h.nd c).kids = (s.h.nd c).kids ++ [s.h.top]
  ty : (s1.h.nd s.h.top).ty = 1
  name : (s1.h.nd s.h.top).name = n.q
  ns : (s1.h.nd s.h.top).ns = n.ns
  pre_ : (s1.h.nd s.h.top).pre = n.pre
  loc : localName s1.h s.h.top = some (afterColon n.q)
  doc : (s1.h.nd s.h.top).doc = some s.doc
  parent : (s1.h.nd s.h.top).parent = some c
  kids : (s1.h.nd s.h.top).kids = []
  att : ∃ la, Att s1.h (s.h.top + 1) s1.h.top s.h.top la ∧ la.map (atOf s1.h) = l
/-- The attributes of a new element, with either loop -/
theorem enter_ok {lw : Nat} {o : Opt} {s : B} {c : Nat} (K : Ok lw o s c) (n : Nm) (rs : List Rc) (A : H → R Unit) (l : List Atr) (hl : rs.map Rc.atr = l) (N1 : (l.map (·.1)).Nodup) (N2 : (l.map fun a => (a.2.2.1, afterColon a.1)).Nodup)
    (fi : Bool) (nq : List (Option T × Option T)) (fE : Bool) (hE : fE = true → s.info = [] ∨ o.white = true)
    (hA : ∀ h : H, Good h → s.h.top < h.top → (h.nd s.h.top).ty = 1 → (h.nd s.h.top).doc = some s.doc → Emp h s.h.top → Att h (s.h.top + 1) h.top s.h.top [] →
      ∃ g la, A h = (.ok (), g) ∧ Good g ∧ Still h g s.h.top ∧ Emp g s.h.top ∧ Att g (s.h.top + 1) g.top s.h.top la ∧ la.map (atOf g) = l ∧ norm { g.nd s.h.top with attrs := none, attrsNS := none } = norm { h.nd s.h.top with attrs := none, attrsNS := none } ∧ (AttsOk lw s.doc h → AttsOk lw s.doc g)) :
    let X : Nd := { ty := 1, name := n.q, ns := n.ns, pre := n.pre, doc := some s.doc }
    ∃ g, A (appendRaw c s.h.top (alloc X s.h).2) = (.ok (), g) ∧ Enter lw o s { s with h := g, cur := some s.h.top, first := fi, nsq := [], finE := fE } c n l := by
  intro X
  obtain ⟨_, K1, P, ks, tp, lx, pa⟩ := node_step K X rfl (by show (1 : Nat) ≠ 2; decide) ⟨rfl, rfl, rfl⟩
  generalize appendRaw c s.h.top (alloc X s.h).2 = h at K1 P ks tp lx pa ⊢
  have f := lk_f lx
  have lt := K.lt
  have e0 : (h.nd s.h.top).attrs = none ∨ (h.nd s.h.top).attrs = some [] := by
    have h1 : (h.nd s.h.top).attrs.getD [] = [] := f.2.2.2.2.2.2.2.2.2.2.1
    cases q : (h.nd s.h.top).attrs with
    | none => exact .inl rfl
    | some m => rw [q] at h1; exact .inr (congrArg some h1)
  have e1 : (h.nd s.h.top).attrsNS.getD [] = [] := f.2.2.2.2.2.2.2.2.2.2.2
  have em : Emp h s.h.top := fun _ => by
    cases q : (h.nd s.h.top).attrsNS with
    | none => exact .inl rfl
    | some m => rw [q] at e1; exact .inr (congrArg some e1)
  obtain ⟨g, la, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hA h K1.good (by omega) f.1 f.2.2.2.2.2.2.1 em ⟨f.2.2.2.2.2.2.2.2.2.2.1, e1, .nil, .nil, fun _ h => by cases h⟩
  have q := lk_f (lk_norm a7)
  have q3 := norm_f a7
  have t1 := a3.1
  have lE : (g.nd s.h.top).loc = none := q.2.2.2.2.2.1.trans f.2.2.2.2.2.1
  have old : ∀ y < s.h.top, norm (g.nd y) = norm (h.nd y) := fun y hy => a3.2 y (by omega) (by omega)
  have kc : (g.nd c).kids = (h.nd c).kids := (norm5 (old c lt)).2.1
  refine ⟨g, a1, ⟨⟨rfl, ?_, a2, ?_, ?_, ?_, K.crut, K.chars, K.pi, K.com, K.cds, K.cd, rfl, hE, a8 K1.atts⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, fun y hy yc => ?_, fun y hy yc yk => ?_, fun y hy yl => ?_, fun y hy yl => ?_⟩, kc.trans ks, q.1.trans f.1, q.2.1.trans f.2.1, q.2.2.2.1.trans f.2.2.2.1, q.2.2.2.2.1.trans f.2.2.2.2.1, ?_, q.2.2.2.2.2.2.1.trans f.2.2.2.2.2.2.1, q3.1.trans pa, q.2.2.2.2.2.2.2.1.trans f.2.2.2.2.2.2.2.1, la, a5, a6⟩⟩
  · show s.h.top < g.top; omega
  · show childTypes (g.nd s.h.top).ty ≠ []; rw [show (g.nd s.h.top).ty = 1 from q.1.trans f.1]; decide
  · show (g.nd s.h.top).ty ≠ 2; rw [show (g.nd s.h.top).ty = 1 from q.1.trans f.1]; decide
  · show s.h.top ∉ (g.nd s.h.top).kids; rw [show (g.nd s.h.top).kids = [] from q.2.2.2.2.2.2.2.1.trans f.2.2.2.2.2.2.2.1]; simp
  · show s.h.top ≤ g.top; omega
  · have h1 := congrArg (fun u : Nd => norm { u with kids := [] }) (old c lt)
    exact Eq.trans h1 P.self
  · exact (lk_norm (old y hy)).trans (P.lk_ y hy yc)
  · exact (old y hy).trans (P.far y hy yc yk)
  · show y ∈ (g.nd c).kids; rw [kc]; exact P.mem y hy yl
  · refine P.mem' y ?_ yl; show y ∈ (h.nd c).kids; rw [← kc]; exact hy
  · show localName g s.h.top = _; unfold localName; simp only []; rw [if_pos (.inl (q.1.trans f.1)), lE, q.2.1.trans f.2.1]
theorem run_decls (o : Opt) : ∀ (ds : List (Option T × Option T)) (s : B) (r : List Ev), run o (ds.map (fun p => .nsDecl p.1 p.2) ++ r) s = run o r (if o.ns = true ∧ o.nsDecls = true then { s with nsq := s.nsq ++ ds } else s)
  | [], s, r => by simp
  | (p, u) :: ds, s, r => by
    rw [List.map_cons, List.cons_append, run]
    unfold on
    dsimp only
    split
    · next h => show run o _ _ = _; rw [run_decls o ds]; rw [if_pos h]; simp
    · next h => show run o _ _ = _; rw [run_decls o ds]; rw [if_neg h]
theorem crut_self {s : B} (h : s.crut = []) : { s with crut := [] } = s := by cases s; simp only at h; subst h; rfl
theorem bnd_inv {α β : Type} {r : R α} {f : α → H → R β} {y : β} {g : H} (h : bnd r f = (.ok y, g)) : ∃ x g1, r = (.ok x, g1) ∧ f x g1 = (.ok y, g) := by
  obtain ⟨a, g1⟩ := r
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, g1, rfl, h⟩
theorem andThen_ok (s : B) (f : B → S) : andThen (Xb.ok s) f = f s := rfl
theorem lift_ok {r : R α} {x : α} {g : H} (h : r = (.ok x, g)) (s : B) : lift r s = Xb.ok { s with h := g } := by rw [h]; rfl
theorem start_ok {lw : Nat} {o : Opt} (hf : o.flt = none) {s : B} {c : Nat} (K : Ok lw o s c) (n : Nm) (ds : List (Option T × Option T)) (as : List (Nm × T)) (hn : n.Ok o.ns) (ha : ∀ a ∈ as, a.1.Ok o.ns)
    (hd : ∀ d ∈ ds, ∀ p, d.1 = some p → 58 ∉ p) (hu : ∀ d ∈ ds, d.2 ≠ some []) (hx : ∀ a ∈ as, a.1.ns ≠ some xmlnsURI) (N1 : ((atsOf o ds as).map (·.1)).Nodup) (N2 : ((atsOf o ds as).map fun a => (a.2.2.1, afterColon a.1)).Nodup) (r : List Ev) :
    ∃ s1, run o (ds.map (fun p => .nsDecl p.1 p.2) ++ .start n.raw (as.map fun a => (a.1.raw, a.2)) :: r) s = run o r s1 ∧ Enter lw o s s1 c n (atsOf o ds as) := by
  rw [run_decls]
  have k2 : (atsOf o ds as).map (fun a => ((a.2.2.1, some (afterColon a.1)) : Key)) = ((atsOf o ds as).map fun a => (a.2.2.1, afterColon a.1)).map fun k => (k.1, some k.2) := by rw [List.map_map]; rfl
  have N3 : ((atsOf o ds as).map (fun a => ((a.2.2.1, some (afterColon a.1)) : Key))).Nodup := by
    rw [k2]; exact List.Pairwise.map _ (fun a b h e => h (by injection e with e1 e2; injection e2 with e2; exact Prod.ext e1 e2)) N2
  -- the flag that is set at the first element
  have fin' : ∀ b : Bool, (b = true → s.finE = true ∨ s.info = []) → (b = true → s.info = [] ∨ o.white = true) := fun b h e => (h e).elim K.fin .inl
  by_cases hns : o.ns = true
  · -- with namespaces
    have hatr : ∀ d : Option T × Option T, (rcD d).atr = declAtr d := by rintro ⟨_ | _ | _, _⟩ <;> rfl
    let q := if o.ns = true ∧ o.nsDecls = true then ds else []
    have eA : atsOf o ds as = (q.map rcD ++ as.map rcN).map Rc.atr := by
      unfold atsOf; simp only [q, List.map_append, List.map_map]
      congr 1
      · split
        · exact List.map_congr_left fun d _ => (hatr d).symm
        · rfl
    have hq : ∀ d ∈ q, d ∈ ds := fun d hd => by simp only [q] at hd; split at hd; exact hd; cases hd
    have hs : (if o.ns = true ∧ o.nsDecls = true then { s with nsq := s.nsq ++ ds } else s) = { s with nsq := q } := by
      simp only [q]; have := K.nsq; cases s; simp only at this; subst this; split <;> simp
    rw [hs]
    let A : H → R Unit := fun h => bnd (attrsD s.doc s.h.top q h) fun _ h => if as = [] then (.ok (), h) else attrsN s.doc s.h.top (as.map fun a => (a.1.raw, a.2)) (ensure s.h.top h)
    have names := N1; rw [eA] at names N3
    rw [List.map_map, List.map_append] at names N3
    have names : (q.map rcD).map Rc.q ++ (as.map rcN).map Rc.q |>.Nodup := names
    have keys : (q.map rcD).map Rc.key ++ (as.map rcN).map Rc.key |>.Nodup := N3
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 names
    obtain ⟨k1, k2, k3⟩ := List.nodup_append.1 keys
    obtain ⟨g, g1, En⟩ := enter_ok K n (q.map rcD ++ as.map rcN) A _ eA.symm N1 N2 false [] (if s.first = true then (s.finE || (o.flt.isNone && s.info.isEmpty)) else s.finE)
      (by
        apply fin'; split
        · intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.imp id (·.2)
        · exact .inl)
      (by
        intro h G lt ty dc em At
        obtain ⟨h1, l1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := adds_ok lw (F0 s.doc s.h.top) s.doc s.h.top (q.map rcD) [] h (fun r hr => ⟨⟨F0_adds _ _ _, by
          obtain ⟨d, d1, d2⟩ := List.mem_map.1 hr; subst d2; exact fairD d (hu d (hq d d1))⟩, by
          obtain ⟨d, d1, d2⟩ := List.mem_map.1 hr; subst d2
          obtain ⟨p, u⟩ := d
          match p with
          | none => rfl
          | some [] => rfl
          | some (c :: p) =>
            show c :: p = afterColon (cs "xmlns:" ++ c :: p)
            rw [show cs "xmlns:" = cs "xmlns" ++ [58] by decide, List.append_assoc]
            exact (after_colon (by decide)).symm⟩) G lt ty dc em At n1 k1 (fun _ _ _ hb => by cases hb)
        have w := lk_f (lk_norm a7)
        simp only [A]; rw [attrsD_eq, a1, bnd_ok]
        by_cases has : as = []
        · subst has; rw [if_pos rfl]
          exact ⟨h1, _, rfl, a2, a3, a4, by simpa using a5, by rw [eA]; simpa using a6, a7, a8⟩
        · rw [if_neg has, attrsN_eq _ _ _ _ (fun a ha' => by have := ha a ha'; rwa [hns] at this)]
          have en := ens_norm (h := h1) (c := s.h.top) a4
          have lt1 := a3.1
          have fr : ∀ y, lk ((ensure s.h.top h1).nd y) = lk (h1.nd y) := fun y => lk_norm (en y)
          have wt := lk_f (fr s.h.top)
          obtain ⟨h2, l2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := adds_ok lw (FN s.doc s.h.top) s.doc s.h.top (as.map rcN) l1 (ensure s.h.top h1) (fun r hr => by
              obtain ⟨d, d1, d2⟩ := List.mem_map.1 hr; subst d2; exact ⟨⟨FN_adds _ _ _, fair_some (hx d d1)⟩, rfl⟩) (a2.congr (ensure_top _ _) en) (by rw [ensure_top]; omega) (wt.1.trans (w.1.trans ty)) (wt.2.2.2.2.2.2.1.trans (w.2.2.2.2.2.2.1.trans dc))
            (fun hh => by
              rw [ensure_nd] at hh ⊢
              split
              · exact .inr rfl
              · next hne => rw [if_neg hne] at hh; exact absurd ⟨rfl, hh⟩ hne)
            (by rw [ensure_top]; have := a5.frame (fr _) fun a _ => fr a; simpa using this) n2 k2
            (fun r hr b hb => by
              have hb' : (h1.nd b).name ∈ (q.map rcD).map Rc.q ∧ keyOf h1 b ∈ (q.map rcD).map Rc.key := by
                have m1 : atOf h1 b ∈ (q.map rcD).map Rc.atr := by rw [show (q.map rcD).map Rc.atr = ([] ++ l1).map (atOf h1) by rw [a6]; rfl]; exact List.mem_map_of_mem (by simpa using hb)
                obtain ⟨x, x1, x2⟩ := List.mem_map.1 m1
                have e1 : x.q = (h1.nd b).name := congrArg (·.1) x2
                have e2 : x.ns = (h1.nd b).ns := congrArg (·.2.2.1) x2
                refine ⟨List.mem_map.2 ⟨x, x1, e1⟩, List.mem_map.2 ⟨x, x1, ?_⟩⟩
                unfold Rc.key keyOf; rw [e1, e2, (a5.each b (by simpa using hb)).2.2.2.2]
              have f := key_lk (fr b)
              rw [(lk_f (fr b)).2.1, f.1]
              exact ⟨fun e => n3 _ hb'.1 _ (List.mem_map_of_mem hr) e.symm, fun e => k3 _ hb'.2 _ (List.mem_map_of_mem hr) e.symm⟩)
          have b31 := b3.1; rw [ensure_top] at b31; have b32 := b3.2; rw [ensure_top] at b32
          refine ⟨h2, l1 ++ l2, b1, b2, ⟨by omega, fun y hy yc => ?_⟩, b4, by have := b5; simpa using this, ?_, ?_⟩
          · exact (b32 y (by omega) yc).trans ((en y).trans (a3.2 y hy yc))
          · rw [b6, eA, List.map_append]
            congr 1
            have : l1.map (atOf (ensure s.h.top h1)) = l1.map (atOf h1) := List.map_congr_left fun x _ => by
              have f := lk_f (fr x); unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]
            rw [this]; simpa using a6
          · refine ⟨?_, fun A0 => b8 ((a8 A0).keep (c := s.h.top) (by rw [ensure_top]; omega) (by rw [w.1, ty]; decide) (by rw [w.1, ty]; decide) (lk_f (fr _)).1 (fun y _ _ _ => .inl (en y)) (fun y _ _ => (lk_f (fr y)).1) fun y y1 y2 _ => by rw [ensure_top] at y2; omega)⟩
            rw [b7]
            have h3 := congrArg (fun u : Nd => norm { u with attrs := none, attrsNS := none }) (en s.h.top)
            exact Eq.trans h3 a7)
    refine ⟨_, ?_, En⟩
    rw [run]
    have hp : (if 32 ∈ n.raw then (nsName n.raw).map fun (u, _, p, q) => (some u, p, q) else .ok (none, none, n.raw) : Except E (Option T × Option T × T)) = .ok (n.ns, n.pre, n.q) := by
      rw [hns] at hn
      cases n with
      | plain n => rw [if_neg (show 32 ∉ (Nm.plain n).raw from (hn rfl).1)]; rfl
      | qual u l p => rw [if_pos ((raw_space hn rfl).2 ⟨u, l, p, rfl⟩), nsName_raw hn]; rfl
    have : on o (.start n.raw (as.map fun a => (a.1.raw, a.2))) { s with nsq := q } = Xb.ok { s with h := g, cur := some s.h.top, first := false, nsq := [], finE := if s.first = true then (s.finE || (o.flt.isNone && s.info.isEmpty)) else s.finE } := by
      obtain ⟨_, h1, b1, b2⟩ := bnd_inv g1
      show onStart o _ _ s.crut _ = _
      rw [K.crut]; unfold onStart elBase
      have hc := K.cur; have hcr := K.crut
      have key : ∀ s' : B, s'.h = s.h → s'.doc = s.doc → s'.cur = some c → s'.nsq = q → elN n.raw (as.map fun a => (a.1.raw, a.2)) s' = Xb.ok { s' with h := g, cur := some s.h.top, nsq := [] } := by
        intro s' h1' h2' h3' h4'
        unfold elN; rw [hp]; dsimp only [newElement]
        have : ∀ x : Nd, (alloc x s'.h).1 = s.h.top := fun x => by rw [h1']; rfl
        simp only [this]
        have : ∀ (x : Nd) f, (alloc x s'.h).2.upd s.h.top f = (alloc (f x) s.h).2 := fun x f => by rw [h1']; exact upd_alloc x s.h f
        simp only [this]
        rw [put_eq h3', andThen_ok]
        dsimp only
        rw [h2', h4', lift_ok b1, andThen_ok]
        dsimp only
        by_cases has : as = []
        · subst has
          rw [if_pos rfl] at b2; injection b2 with _ b2; subst b2; rfl
        · rw [if_neg has] at b2
          rw [if_neg (by simpa using has), lift_ok b2]
      dsimp only
      rw [if_pos hns]
      by_cases hfi : s.first = true
      · rw [if_pos hfi, if_pos hfi]; refine Eq.trans (key _ ?_ ?_ ?_ ?_) ?_; rfl; rfl; exact hc; (first | rfl | exact hq); simp only [hcr]
      · have hfi' : s.first = false := by simpa using hfi
        rw [if_neg hfi, if_neg hfi]; refine Eq.trans (key _ ?_ ?_ ?_ ?_) ?_; rfl; rfl; exact hc; (first | rfl | exact hq); simp only [hcr, hfi']
    rw [this]; rfl
  · -- without
    have hns' : o.ns = false := by simpa using hns
    rw [if_neg (fun h => hns h.1)]
    have eA : atsOf o ds as = (as.map rc0).map Rc.atr := by
      unfold atsOf; rw [if_neg (fun h => hns h.1), List.nil_append, List.map_map]
      refine List.map_congr_left fun a ha' => ?_
      have := ha a ha'
      obtain ⟨n, v⟩ := a
      cases n with
      | plain n => rfl
      | qual u l p => exact absurd this.1 hns
    have names := N1; rw [eA] at names N3
    rw [List.map_map] at names N3
    have names : ((as.map rc0).map Rc.q).Nodup := names
    have keys : ((as.map rc0).map Rc.key).Nodup := N3
    obtain ⟨g, g1, En⟩ := enter_ok K n (as.map rc0) (attrs0 s.doc s.h.top (as.map fun a => (a.1.raw, a.2))) _ eA.symm N1 N2 false [] (if s.first = true then (s.finE || (o.flt.isNone && s.info.isEmpty)) else s.finE)
      (by
        apply fin'; split
        · intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.imp id (·.2)
        · exact .inl)
      (by
        intro h G lt ty dc em At
        obtain ⟨h1, l1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := adds_ok lw (F0 s.doc s.h.top) s.doc s.h.top (as.map rc0) [] h (fun r hr => ⟨⟨F0_adds _ _ _, by
          obtain ⟨d, d1, d2⟩ := List.mem_map.1 hr; subst d2; exact fair_some (r := rc0 d) (by show (none : Option T) ≠ _; simp)⟩, by
          obtain ⟨d, d1, d2⟩ := List.mem_map.1 hr; subst d2; rfl⟩) G lt ty dc em At names keys (fun _ _ _ hb => by cases hb)
        rw [attrs0_eq _ _ _ _ (fun a ha' => by have := ha a ha'; rwa [hns'] at this), a1]
        exact ⟨h1, _, rfl, a2, a3, a4, by simpa using a5, by rw [eA]; simpa using a6, a7, a8⟩)
    refine ⟨_, ?_, En⟩
    rw [run]
    have hp : n.raw = n.q ∧ n.ns = none ∧ n.pre = none := by
      cases n with
      | plain n => exact ⟨rfl, rfl, rfl⟩
      | qual u l p => exact absurd hn.1 hns
    have : on o (.start n.raw (as.map fun a => (a.1.raw, a.2))) s = Xb.ok { s with h := g, cur := some s.h.top, first := false, nsq := [], finE := if s.first = true then (s.finE || (o.flt.isNone && s.info.isEmpty)) else s.finE } := by
      show onStart o _ _ s.crut _ = _
      rw [K.crut]; unfold onStart elBase
      have hc := K.cur; have hcr := K.crut; have hq := K.nsq
      have key : ∀ s' : B, s'.h = s.h → s'.doc = s.doc → s'.cur = some c → s'.nsq = [] → el0 o n.raw (as.map fun a => (a.1.raw, a.2)) s' = Xb.ok { s' with h := g, cur := some s.h.top } := by
        intro s' h1' h2' h3' h4'
        unfold el0; dsimp only [createElement, withDoc, newElement]
        have : ∀ x : Nd, (alloc x s'.h).1 = s.h.top := fun x => by rw [h1']; rfl
        simp only [this]
        have : ∀ (x : Nd) f, (alloc x s'.h).2.upd s.h.top f = (alloc (f x) s.h).2 := fun x f => by rw [h1']; exact upd_alloc x s.h f
        simp only [this]
        rw [put_eq h3', andThen_ok]
        dsimp only
        rw [hp.2.1, hp.2.2, ← hp.1] at g1
        rw [h2', lift_ok g1, andThen_ok]
        unfold finStart; rw [hf]; simp
      dsimp only
      rw [if_neg hns]
      by_cases hfi : s.first = true
      · rw [if_pos hfi, if_pos hfi]; refine Eq.trans (key _ ?_ ?_ ?_ ?_) ?_; rfl; rfl; exact hc; (first | rfl | exact hq); simp only [hcr, hq]
      · have hfi' : s.first = false := by simpa using hfi
        rw [if_neg hfi, if_neg hfi]; refine Eq.trans (key _ ?_ ?_ ?_ ?_) ?_; rfl; rfl; exact hc; (first | rfl | exact hq); simp only [hcr, hfi', hq]
    rw [this]; rfl

/-! ### The end tag -/
theorem dropAll_ok (e : Nat) : ∀ (xs : List Nat) (h : H), Good h → (h.nd e).ty = 1 → e ∉ (h.nd e).kids → xs.Nodup → (∀ x ∈ xs, x ∈ (h.nd e).kids) →
    ∃ g, dropAll e xs h = (.ok (), g) ∧ Good g ∧ g.top = h.top ∧ (g.nd e).kids = (h.nd e).kids.filter (fun k => !xs.contains k) ∧ (∀ y, y ≠ e → lk (g.nd y) = lk (h.nd y)) ∧ (∀ y, y ≠ e → y ∉ (h.nd e).kids → norm (g.nd y) = norm (h.nd y)) ∧
      norm { g.nd e with kids := [] } = norm { h.nd e with kids := [] }
  | [], h, G, _, _, _, _ => ⟨h, rfl, G, rfl, (List.filter_eq_self.2 (fun _ _ => rfl)).symm, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
  | x :: r, h, G, ty, ne, nd, sub => by
    obtain ⟨g, e1, M⟩ := remove_good G ty (sub x (.head _)) ne
    have tg : (g.nd e).ty = 1 := by have := (lk_f (lk_norm M.self)).1; exact Eq.trans this ty
    have kn : (h.nd e).kids.Nodup := G.par.nodup e (by rw [ty]; decide)
    rw [List.nodup_cons] at nd
    obtain ⟨g', f1, f2, f3, f4, f5, f6, f7⟩ := dropAll_ok e r g M.good tg (by rw [M.kids]; exact fun hm => ne (List.mem_of_mem_erase hm)) nd.2 (fun y hy => by
      have yx : y ≠ x := by rintro rfl; exact nd.1 hy
      rw [M.kids, List.mem_erase_of_ne yx]; exact sub y (.tail _ hy))
    refine ⟨g', by unfold dropAll; rw [e1, bnd_ok]; exact f1, f2, f3.trans M.top, ?_, fun y hy => (f5 y hy).trans (M.lk_ y hy), fun y hy yk => (f6 y hy (by rw [M.kids]; exact fun hm => yk (List.mem_of_mem_erase hm))).trans (M.far y hy yk), f7.trans M.self⟩
    rw [f4, M.kids, kn.erase_eq_filter, List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    rw [List.contains_cons]; by_cases h : y = x <;> by_cases h' : y ∈ r <;> simp [h, h', bne]
def white (h : H) (k : Nat) : Bool := (h.nd k).ty == 3 && (h.nd k).data.all isWs
theorem Desc_drop {h : H} {dc : Option Nat → Prop} {lo hi : Nat} {l : List Nat} {t : Tr} (D : Desc h dc lo hi l t) : Desc h dc lo hi (l.filter fun k => !white h k) (dropWs t) := by
  induction D with
  | nil => exact .nil
  | el c r la k n c1 c2 c3 c4 A K _ _ i2 =>
    have : white h c = false := by unfold white; rw [c3]; rfl
    rw [List.filter_cons, if_pos (by rw [this]; rfl)]
    exact .el c _ la k _ c1 c2 c3 c4 A K i2
  | leaf c r n c1 c2 c3 c4 _ i2 =>
    unfold dropWs
    by_cases w : (h.nd c).ty = 3 ∧ (∀ x ∈ (h.nd c).data, isWs x = true)
    · rw [if_pos w, List.filter_cons, if_neg]
      · exact i2
      · have : white h c = true := by unfold white; rw [w.1]; simpa using w.2
        rw [this]; decide
    · rw [if_neg w, List.filter_cons, if_pos]
      · exact .leaf c _ _ c1 c2 c3 c4 i2
      · have : white h c = false := by
          cases q : white h c with
          | false => rfl
          | true => exact absurd (by unfold white at q; simpa using q) w
        rw [this]; rfl
/-- The end tag of e, whose parent is c -/
theorem stop_ok {lw : Nat} {o : Opt} (hf : o.flt = none) {s : B} {c e : Nat} {n : Nm} {t : Tr} {lo : Nat} (hn : n.Ok o.ns) (K : Ok lw o s e) (ty : (s.h.nd e).ty = 1) (nm : (s.h.nd e).name = n.q) (ns : (s.h.nd e).ns = n.ns) (pr : (s.h.nd e).pre = n.pre)
    (lc : localName s.h e = some (afterColon n.q)) (pa : (s.h.nd e).parent = some c) (el : e < lo) (D : Desc s.h (IsD s.doc) lo s.h.top (s.h.nd e).kids t) :
    ∃ s1, on o (.stop n.raw) s = Xb.ok s1 ∧ s1 = { s with h := s1.h, cur := some c } ∧ Good s1.h ∧ s1.h.top = s.h.top ∧ Desc s1.h (IsD s.doc) lo s1.h.top (s1.h.nd e).kids (kidsOf o s.info n.q t) ∧
      (∀ y, y ≠ e → lk (s1.h.nd y) = lk (s.h.nd y)) ∧ (∀ y, y ≠ e → y ∉ (s.h.nd e).kids → norm (s1.h.nd y) = norm (s.h.nd y)) ∧ norm { s1.h.nd e with kids := [] } = norm { s.h.nd e with kids := [] } := by
  have e1 : on o (.stop n.raw) s = finEnd o e { s with cur := some c } := by
    have h0 : onStop o n.raw s.crut s = stopBase o n.raw s := by rw [K.crut]; unfold onStop; rw [crut_self K.crut]
    show onStop o _ s.crut s = _
    rw [h0]; unfold stopBase; rw [K.cur]; dsimp only
    rw [pa]
    by_cases hns : o.ns = false
    · rw [if_pos hns]
    · have hns' : o.ns = true := by simpa using hns
      rw [if_neg hns]
      rw [hns'] at hn
      cases n with
      | plain n =>
        rw [if_neg (show 32 ∉ (Nm.plain n).raw from (hn rfl).1), if_neg (by rw [nm]; exact fun h => h rfl), if_neg (by rw [ns]; exact fun h => h rfl)]
      | qual u l p => rw [if_pos ((raw_space hn rfl).2 ⟨u, l, p, rfl⟩), nsName_raw hn]; dsimp only; rw [if_pos ⟨ns, by rw [lc, Nm.local hn], pr⟩]
  have keep : ∀ s1 : B, on o (.stop n.raw) s = Xb.ok { s with cur := some c } → (kidsOf o s.info n.q t = t) → ∃ s1, on o (.stop n.raw) s = Xb.ok s1 ∧ s1 = { s with h := s1.h, cur := some c } ∧ Good s1.h ∧ s1.h.top = s.h.top ∧ Desc s1.h (IsD s.doc) lo s1.h.top (s1.h.nd e).kids (kidsOf o s.info n.q t) ∧
      (∀ y, y ≠ e → lk (s1.h.nd y) = lk (s.h.nd y)) ∧ (∀ y, y ≠ e → y ∉ (s.h.nd e).kids → norm (s1.h.nd y) = norm (s.h.nd y)) ∧ norm { s1.h.nd e with kids := [] } = norm { s.h.nd e with kids := [] } := fun _ h1 h2 =>
    ⟨_, h1, rfl, K.good, rfl, by rw [h2]; exact D, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
  by_cases hE : s.finE = true
  · refine keep s (by rw [e1]; unfold finEnd; rw [if_pos hE]) ?_
    unfold kidsOf; rw [if_neg]; rintro ⟨h0, i, m, h1, _⟩; rcases K.fin hE with h2 | h2; rw [h2] at h1; cases h1; rw [h2] at h0; cases h0
  · have e2 : finEnd o e { s with cur := some c } = match getInfo n.q s.info with | some i => lift (dropWhite o e i s.h) { s with cur := some c } | none => Xb.ok { s with cur := some c } := by
      unfold finEnd; rw [if_neg hE, hf]; dsimp only; rw [nm]
      cases getInfo n.q s.info with
      | none => rfl
      | some i =>
        dsimp only; unfold andThen
        generalize lift (dropWhite o e i s.h) { s with cur := some c } = r
        obtain ⟨a, b⟩ := r
        cases a <;> rfl
    rw [e2] at e1
    cases hi : getInfo n.q s.info with
    | none =>
      rw [hi] at e1
      refine keep s e1 ?_
      unfold kidsOf; rw [if_neg]; rintro ⟨_, i, m, h1, _⟩; rw [hi] at h1; cases h1
    | some i =>
      rw [hi] at e1; dsimp only at e1
      by_cases hw : o.white = true ∨ i.elContent = false
      · refine keep s (by rw [e1]; unfold dropWhite; rw [if_pos hw]; rfl) ?_
        unfold kidsOf; rw [if_neg]; rintro ⟨h0, i', m, h1, h2, h3, h4⟩
        rw [hi] at h1; cases h1
        rcases hw with hw | hw
        · rw [h0] at hw; cases hw
        · unfold Info.elContent at hw; rw [h2] at hw; simp [h3, h4] at hw
      · have kn : (s.h.nd e).kids.Nodup := K.good.par.nodup e K.c2
        obtain ⟨g, f1, f2, f3, f4, f5, f6, f7⟩ := dropAll_ok e ((s.h.nd e).kids.filter fun k => white s.h k) s.h K.good ty K.cc (kn.filter _) (fun x hx => (List.mem_filter.1 hx).1)
        have e3 : dropWhite o e i s.h = (.ok (), g) := by unfold dropWhite; rw [if_neg hw]; exact f1
        refine ⟨_, by rw [e1, lift_ok e3], rfl, f2, f3, ?_, f5, f6, f7⟩
        have hk : kidsOf o s.info n.q t = dropWs t := by
          unfold kidsOf; rw [if_pos]
          rw [not_or] at hw
          refine ⟨by simpa using hw.1, i, ?_⟩
          have h2 := hw.2; unfold Info.elContent at h2
          cases hm : i.model with
          | none => rw [hm] at h2; simp at h2
          | some m => rw [hm] at h2; simp at h2; exact ⟨m, hi, rfl, h2⟩
        rw [hk]
        show Desc g _ lo g.top (g.nd e).kids _
        rw [f4]
        have : (s.h.nd e).kids.filter (fun k => !((s.h.nd e).kids.filter fun k => white s.h k).contains k) = (s.h.nd e).kids.filter fun k => !white s.h k := by
          refine List.filter_congr fun x hx => ?_
          congr 1
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]; simp [hx]
        rw [this]
        exact (Desc_drop D).frame (Nat.le_refl _) (by omega) fun x h1 _ => f5 x (by omega)
end PyLean.TextLibs.Dom.Xb
