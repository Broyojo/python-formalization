import PyLean.TextLibs.Dom.ExpatFlt
import PyLean.TextLibs.Dom.ExpatInfo

/-! Wrong builders, which the laws of the expatbuilder files exclude; and what is not true of the real one -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom
deriving instance DecidableEq for Tr

/-! ### The document law as a test -/
def read (h : H) : Nat → List Nat → Tr
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | k + 1, c :: r => if (h.nd c).ty = 1 then .el (h.nd c).name (h.nd c).ns (h.nd c).pre ((attrsOf h c).map fun p => atOf h p.2) (read h k (h.nd c).kids) (read h k r) else .leaf (h.nd c).ty (h.nd c).name (h.nd c).data (read h k r)
theorem read_ok {h : H} {dc : Option Nat → Prop} {lo hi : Nat} {l : List Nat} {t : Tr} (D : Desc h dc lo hi l t) : ∀ k, t.size ≤ k → read h (k + 1) l = t := by
  induction D with
  | nil => intro k _; cases k <;> rfl
  | el c r la k n c1 c2 c3 c4 A K _ i1 i2 =>
    intro m hm; simp only [Tr.size] at hm
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    unfold read; rw [if_pos c3, i1 m (by omega), i2 m (by omega), A.names_]
    congr 1; unfold table; rw [List.map_map]; rfl
  | leaf c r n c1 c2 c3 c4 _ i2 =>
    intro m hm; simp only [Tr.size] at hm
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have : (h.nd c).ty ≠ 1 := by rcases c3 with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ <;> rw [h] <;> decide
    unfold read; rw [if_neg this, i2 m (by omega)]
/-- The tree, computed; `E`: the names that are declared with element content -/
def treeC (o : Opt) (E : T → Bool) : Option T → Ct → Tr
  | p, .nil => pendTr p
  | p, .text d r => treeC o E (joinT p d) r
  | p, .cdata ds r =>
    if ds = [] then treeC o E p r else
    if o.cdata = true then Tr.app (pendTr p) (.leaf 4 (cs "#cdata-section") ds.flatten (treeC o E none r)) else treeC o E (joinT p ds.flatten) r
  | p, .com d r => if o.comments = true then Tr.app (pendTr p) (.leaf 8 (cs "#comment") d (treeC o E none r)) else treeC o E p r
  | p, .pi t d r => Tr.app (pendTr p) (.leaf 7 t d (treeC o E none r))
  | p, .el n ds as k r => Tr.app (pendTr p) (.el n.q n.ns n.pre (atsOf o ds as) (if o.white = false ∧ E n.q = true then dropWs (treeC o E none k) else treeC o E none k) (treeC o E none r))
theorem treeC_eq {o : Opt} {I : List (T × Info)} {E : T → Bool} (h : ∀ q, ElemOnly I q ↔ E q = true) : ∀ (t : Ct) (p : Option T), treeOf o I p t = treeC o E p t := by
  intro t
  induction t with
  | nil => intro p; rfl
  | text d r ih => intro p; unfold treeOf treeC; exact ih _
  | cdata ds r ih => intro p; unfold treeOf treeC; rw [ih, ih, ih]
  | com d r ih => intro p; unfold treeOf treeC; rw [ih, ih]
  | pi t d r ih => intro p; unfold treeOf treeC; rw [ih]
  | el n ds as k r ik ih => intro p; unfold treeOf treeC kidsOf; rw [ih, ik]; simp only [h]
def onlyE (ds : List Dl) (q : T) : Bool := match modelsFor q ds with | m :: _ => m != 2 && m != 3 | [] => false
theorem onlyE_ok {I : List (T × Info)} {ds : List Dl} (h : TableOk I ds) (q : T) : ElemOnly I q ↔ onlyE ds q = true := by
  unfold ElemOnly onlyE; rw [h q]
  cases hm : modelsFor q ds with
  | nil => by_cases ha : attsFor q ds = [] <;> simp [ha]
  | cons m r => simp
def h0 : H := ⟨fun _ => {}, 0⟩
theorem good_h0 : Good h0 := ⟨⟨fun _ _ h => by (cases h), fun _ _ _ h => by (cases h), fun _ _ => .nil, fun _ _ => rfl⟩, ⟨fun _ _ _ => trivial, fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => by (cases h)⟩, fun _ => ⟨fun _ h => by (cases h), fun _ h => by (cases h)⟩, fun _ _ => ⟨rfl, rfl⟩⟩
def treeOk (o : Opt) (D : Dc) (sub : Option T) (s : B) : Bool :=
  let x := s.h.nd 0
  decide (read s.h 61 (x.kids.filter fun k => (s.h.nd k).ty != 10) = (treeC o (fun _ => false) none D.before).app (treeC o (onlyE D.decls) none D.after)) &&
  decide (s.ents = entsOf o D.decls ∧ s.nots = notsOf D.decls) &&
  (match D.dt, x.doctype with
    | none, none => true
    | some d, some n => x.kids.contains n && decide ((s.h.nd n).ty = 10 ∧ (s.h.nd n).name = (nssplit d.name).2 ∧ (s.h.nd n).pub = d.pub ∧ (s.h.nd n).sys = d.sys ∧ (s.h.nd n).sub = sub ∧ (s.h.nd n).doc = some 0)
    | _, _ => false) &&
  decide (x.ver = D.decl.bind (·.1) ∧ x.enc = D.decl.bind (·.2.1)) && x.kids.all fun k => decide ((s.h.nd k).parent = some 0)
def passes (p : Opt → List Ev → Option T → H → Except E Nat × B) (o : Opt) (D : Dc) (sub : Option T) (twice : Bool) : Bool := match p o D.evs sub h0 with
  | (.ok n, s) => !twice && n == 0 && treeOk o D sub s
  | (.error _, _) => twice
theorem law_passes {p : Opt → List Ev → Option T → H → Except E Nat × B} (L : DocLaw p) (o : Opt) (D : Dc) (sub : Option T) (hf : o.flt = none) (m : Misc D.before) (k : CtOk o D.after)
    (hs : ((treeC o (fun _ => false) none D.before).app (treeC o (onlyE D.decls) none D.after)).size ≤ 60) : (¬Twice D.decls → passes p o D sub false = true) ∧ (Twice D.decls → passes p o D sub true = true) := by
  obtain ⟨L1, L2⟩ := L o D sub h0 hf good_h0 m k
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, e, B⟩ := L1 h
    obtain ⟨l1, l2, dn, k1, d1, d2, n1, t1⟩ := B.tree
    have f := lk_f (lk_norm n1)
    have hdt : (s.h.nd 0).doctype = dn := congrArg Nd.doctype n1
    have hv : (s.h.nd 0).ver = D.decl.bind (·.1) := congrArg Nd.ver n1
    have he : (s.h.nd 0).enc = D.decl.bind (·.2.1) := congrArg Nd.enc n1
    have k1 : (s.h.nd 0).kids = l1 ++ dn.toList ++ l2 := k1
    have t10 : ∀ {l : List Nat} {t : Tr}, Desc s.h (IsD h0.top) (h0.top + 1) s.h.top l t → (∀ x ∈ l, (s.h.nd x).ty = 10 → leafName 10 (s.h.nd x).name) := by
      intro l t D; induction D with
      | nil => intro x hx; cases hx
      | el c r la k n c1 c2 c3 c4 A K _ _ i2 => intro x hx h; rcases List.mem_cons.1 hx with rfl | hx; rw [c3] at h; cases h; exact i2 x hx h
      | leaf c r n c1 c2 c3 c4 _ i2 => intro x hx h; rcases List.mem_cons.1 hx with rfl | hx; rw [h] at c3; exact c3; exact i2 x hx h
    have flt : ∀ {l : List Nat} {t : Tr}, Desc s.h (IsD h0.top) (h0.top + 1) s.h.top l t → l.filter (fun k => (s.h.nd k).ty != 10) = l := by
      intro l t D
      refine List.filter_eq_self.2 fun x hx => ?_
      by_cases h : (s.h.nd x).ty = 10
      · have h1 := t10 D x hx h
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ <;> cases h
      · simpa using h
    have dk : ∀ n, dn = some n → ∃ d, D.dt = some d ∧ lk (s.h.nd n) = lk { dtNode d 0 with sub := sub } := fun n hn => by
      subst hn
      cases hd : D.dt with
      | none => rw [hd] at t1; exact t1.elim
      | some d => rw [hd] at t1; exact ⟨d, rfl, t1.2.2⟩
    have ks : (s.h.nd 0).kids.filter (fun k => (s.h.nd k).ty != 10) = l1 ++ l2 := by
      rw [k1, List.filter_append, List.filter_append, flt d1, flt d2]
      cases dn with
      | none => simp
      | some n => obtain ⟨d, _, h2⟩ := dk n rfl; have := (lk_f h2).1; simp [show (s.h.nd n).ty = 10 from this]
    have E := treeC_eq (o := o) (onlyE_ok B.info)
    have E0 := treeC_eq (o := o) (I := []) (E := fun _ => false) fun q => by unfold ElemOnly; simp [getInfo]
    have rd : read s.h 61 (l1 ++ l2) = (treeC o (fun _ => false) none D.before).app (treeC o (onlyE D.decls) none D.after) := by
      rw [E0] at d1; rw [E] at d2
      exact read_ok (d1.app d2) 60 hs
    unfold passes; rw [e]
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    unfold treeOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨by rw [ks]; exact rd, B.ents, B.nots⟩, ?_⟩, hv, he⟩, fun x hx => B.good.par.down 0 x (by rw [show (s.h.nd 0).ty = 9 from f.1]; decide) hx⟩
    rw [hdt]
    cases hd : D.dt with
    | none => rw [hd] at t1; cases dn with | none => rfl | some n => exact t1.elim
    | some d =>
      rw [hd] at t1
      cases dn with
      | none => exact t1.elim
      | some n =>
        have g := t1.2.2
        have f := lk_f g
        have pb : (s.h.nd n).pub = d.pub := congrArg Nd.pub g
        have sy : (s.h.nd n).sys = d.sys := congrArg Nd.sys g
        have sb : (s.h.nd n).sub = sub := congrArg Nd.sub g
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [k1]; simp, f.1, f.2.1, pb, sy, sb, f.2.2.2.2.2.2.1⟩
  · obtain ⟨s, e, _⟩ := L2 h
    unfold passes; rw [e]

/-! ### Two documents -/
def nm (s : String) : Nm := .plain (cs s)
/-- `<?xml ..?><!--m--><!DOCTYPE p:r PUBLIC "x" "y" [<!ELEMENT r (a, b)><!ELEMENT a ANY><!ENTITY e "v"><!ENTITY % h "w"><!NOTATION n SYSTEM "s">]>`, and then
    `<r xmlns:p="u" p:i="1" j="2"> <a> t<!--c-->u<?t d?><![CDATA[v]]></a> <b/></r>`, with the CDATA section in two pieces -/
def docX : Dc :=
  { decl := some (some (cs "1.0"), some (cs "utf-8"), 1), before := .com (cs "m") .nil,
    dt := some ⟨cs "p:r", some (cs "y"), some (cs "x"), some [.elem (cs "r") 6, .elem (cs "a") 2, .ent { name := cs "e", pub := none, sys := none, value := some (cs "v") } false, .ent { name := cs "h", pub := none, sys := none, value := some (cs "w") } true, .nota { name := cs "n", pub := none, sys := some (cs "s") }]⟩,
    after := .el (nm "r") [(some (cs "p"), cs "u")] [(.qual (cs "u") (cs "i") (some (cs "p")), cs "1"), (nm "j", cs "2")]
      (.text (cs " ") (.el (nm "a") [] [] (.text (cs " t") (.com (cs "c") (.text (cs "u") (.pi (cs "t") (cs "d") (.cdata [cs "v", cs "w"] .nil))))) (.text (cs " ") (.el (nm "b") [] [] .nil .nil)))) .nil }
def optX : Opt := { white := false, entities := false }
def optY : Opt := { white := false, comments := false }
theorem docX_once : ¬Twice docX.decls := by
  rintro ⟨q, h⟩
  have : ∀ q, (modelsFor q docX.decls).length ≤ (if cs "r" = q then 1 else 0) + (if cs "a" = q then 1 else 0) := fun q => by
    by_cases h1 : cs "r" = q <;> by_cases h2 : cs "a" = q <;> simp [modelsFor, docX, Dc.decls, h1, h2]
  have h1 := this q
  by_cases h2 : cs "r" = q
  · have : ¬cs "a" = q := fun h3 => absurd (h2.trans h3.symm) (by decide)
    simp only [h2, this, if_true, if_false] at h1; omega
  · simp only [h2, if_false] at h1; split at h1 <;> omega
theorem ctOkX (o : Opt) (h1 : o.ns = true) (h2 : o.nsDecls = true) : CtOk o docX.after := by
  have pl : ∀ s : String, 32 ∉ cs s ∧ 58 ∉ cs s → (nm s).Ok o.ns := fun s h _ => h
  have em : ((atsOf o [] []).map (·.1)).Nodup ∧ ((atsOf o [] []).map fun a => (a.2.2.1, afterColon a.1)).Nodup := by unfold atsOf; simp
  refine ⟨pl "r" (by decide), ?_, ?_, ?_, ?_, ⟨pl "a" (by decide), (fun _ h => by cases h), (fun _ h => by cases h), em.1, em.2, trivial, pl "b" (by decide), (fun _ h => by cases h), (fun _ h => by cases h), em.1, em.2, trivial, trivial⟩, trivial⟩
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h1, by decide, by decide, by decide, fun q h => by cases h; decide⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact pl "j" (by decide)
      · cases ha
  · intro d hd p hp; rcases List.mem_cons.1 hd with rfl | hd
    · cases hp; decide
    · cases hd
  · unfold atsOf; rw [h1, h2]; decide +kernel
  · unfold atsOf; rw [h1, h2]; decide +kernel
/-- A builder that does something else for these calls is not one of the law. -/
theorem wrongX {p : Opt → List Ev → Option T → H → Except E Nat × B} (h : passes p optX docX (some (cs "z")) false = false) : ¬DocLaw p := fun L => by
  have := (law_passes L optX docX (some (cs "z")) rfl trivial (ctOkX _ rfl rfl) (by decide +kernel)).1 docX_once
  rw [h] at this; cases this
theorem wrongY {p : Opt → List Ev → Option T → H → Except E Nat × B} (h : passes p optY docX (some (cs "z")) false = false) : ¬DocLaw p := fun L => by
  have := (law_passes L optY docX (some (cs "z")) rfl trivial (ctOkX _ rfl rfl) (by decide +kernel)).1 docX_once
  rw [h] at this; cases this
/-- The test is one that the real builder passes. -/
theorem parse_passes : passes parse optX docX (some (cs "z")) false = true ∧ passes parse optY docX (some (cs "z")) false = true := by decide +kernel
/-- The builder with another step -/
def runW (st : Opt → Ev → B → S) (o : Opt) : List Ev → B → S
  | [], s => Xb.ok s
  | e :: r, s => andThen (st o e s) (runW st o r)
def parseW (st : Opt → Ev → B → S) (o : Opt) (evs : List Ev) (sub : Option T) (h : H) : Except E Nat × B :=
  match runW st o evs (init o h) with
  | (.ok (), s) => (.ok s.doc, match (s.h.nd s.doc).doctype with | some d => { s with h := s.h.upd d fun x => { x with sub := sub } } | none => s)
  | (.error e, s) => if e = escape then (.ok s.doc, s) else (.error e, s)
/-- comments are left out always -/
theorem xb_wrong1 : ¬DocLaw fun o => parse { o with comments := false } := wrongX (by decide +kernel)
/-- a CDATA section is text -/
theorem xb_wrong2 : ¬DocLaw fun o => parse { o with cdata := false } := wrongX (by decide +kernel)
/-- no attribute for a namespace declaration -/
theorem xb_wrong3 : ¬DocLaw fun o => parse { o with nsDecls := false } := wrongX (by decide +kernel)
/-- white text stays always -/
theorem xb_wrong4 : ¬DocLaw fun o => parse { o with white := true } := wrongX (by decide +kernel)
/-- entities are listed always -/
theorem xb_wrong5 : ¬DocLaw fun o => parse { o with entities := true } := wrongX (by decide +kernel)
/-- each text is a node -/
theorem xb_wrong6 : ¬DocLaw (parseW fun o e s => match e with | .text d => if s.cd = true then on o e s else text d s | _ => on o e s) := wrongY (by decide +kernel)
/-- each piece of a CDATA section is a node -/
theorem xb_wrong7 : ¬DocLaw (parseW fun o e s => on o e { s with cont := false }) := wrongX (by decide +kernel)
/-- the end of a CDATA section is not seen -/
theorem xb_wrong8 : ¬DocLaw (parseW fun o e s => match e with | .cdOn => Xb.ok s | _ => on o e s) := wrongX (by decide +kernel)
/-- white text goes whatever content is declared -/
theorem xb_wrong9 : ¬DocLaw (parseW fun o e s => match e with | .elDecl n _ => on o (.elDecl n 1) s | .start n l => on o (.start n l) s | .text d => on o (.text (if d = cs " t" then cs " " else d)) s | _ => on o e s) := wrongX (by decide +kernel)
/-- comments do not come back after the DOCTYPE -/
theorem xb_wrong10 : ¬DocLaw (parseW fun o e s => match e with | .endDt => Xb.ok s | _ => on o e s) := wrongX (by decide +kernel)
/-- the attributes are in the other order -/
theorem xb_wrong11 : ¬DocLaw (parseW fun o e s => match e with | .start n l => on o (.start n l.reverse) s | _ => on o e s) := wrongX (by decide +kernel)
/-- a parameter entity is listed too -/
theorem xb_wrong12 : ¬DocLaw (parseW fun o e s => match e with | .entity n _ v y p t => on o (.entity n false v y p t) s | _ => on o e s) := wrongY (by decide +kernel)
/-- the internal subset is not kept -/
theorem xb_wrong13 : ¬DocLaw fun o l _ => parse o l none := wrongX (by decide +kernel)
/-- the document does not know its DOCTYPE -/
theorem xb_wrong14 : ¬DocLaw fun o l y h => match parse o l y h with | (r, s) => (r, { s with h := s.h.upd s.doc fun x => { x with doctype := none } }) := wrongX (by decide +kernel)
/-- the comments inside the DOCTYPE come into the document -/
theorem xb_wrong15 : ¬DocLaw (parseW fun o e s => match e with | .endDt => andThen (on o e s) fun s => on o (.com (cs "in")) s | _ => on o e s) := wrongX (by decide +kernel)
/-- Two ELEMENT declarations for one name: the second one counts, or the first one -/
def docT : Dc := { decl := none, before := .nil, dt := some ⟨cs "a", none, none, some [.elem (cs "a") 2, .elem (cs "a") 1]⟩, after := .el (nm "a") [] [] .nil .nil }
theorem docT_ok (o : Opt) : CtOk o docT.after := ⟨fun _ => by decide, (fun _ h => by cases h), (fun _ h => by cases h), by unfold atsOf; simp, by unfold atsOf; simp, trivial, trivial⟩
theorem wrongT {p : Opt → List Ev → Option T → H → Except E Nat × B} (h : passes p {} docT none true = false) : ¬DocLaw p := fun L => by
  have := (law_passes L {} docT none rfl trivial (docT_ok _) (by decide +kernel)).2 ⟨cs "a", by decide +kernel⟩
  rw [h] at this; cases this
theorem xb_wrong16 : ¬DocLaw (parseW fun o e s => match e with | .elDecl n t => Xb.ok { s with info := setInfo n { ((getInfo n s.info).getD {}) with model := some t } s.info } | _ => on o e s) := wrongT (by decide +kernel)
theorem xb_wrong17 : ¬DocLaw (parseW fun o e s => match e with | .elDecl n t => (.ok (), (on o e s).2) | _ => on o e s) := wrongT (by decide +kernel)
end PyLean.TextLibs.Dom.Xb
