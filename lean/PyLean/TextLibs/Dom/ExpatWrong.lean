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
/-- Each Attr that is there belongs to the document 0, and has its Text. -/
def attsT (h : H) : Bool := (List.range h.top).all fun x => (h.nd x).ty != 2 || ((h.nd x).doc == some 0 && (match (h.nd x).kids with | [k] => (h.nd k).data == (h.nd x).data && (h.nd k).nul == (h.nd x).nul | _ => false) &&
  (h.nd x).nul == ((h.nd x).ns == some xmlnsURI && (h.nd x).data == []))
def treeOk (o : Opt) (D : Dc) (u : Got) (s : B) : Bool :=
  let x := s.h.nd 0
  decide (read s.h 61 (x.kids.filter fun k => (s.h.nd k).ty != 10) = (treeC o (fun _ => false) none D.before).app (treeC o (onlyE D.decls) none D.after)) &&
  decide (u.ents = entsOf o D.decls ∧ u.nots = notsOf D.decls) &&
  (match D.dt, x.doctype with
    | none, none => true
    | some d, some n => x.kids.contains n && decide ((s.h.nd n).ty = 10 ∧ (s.h.nd n).name = (nssplit d.name).2 ∧ (s.h.nd n).pub = d.pub ∧ (s.h.nd n).sys = d.sys ∧ (s.h.nd n).sub = D.sub ∧ (s.h.nd n).doc = some 0)
    | _, _ => false) &&
  decide (x.ver = D.decl.bind (·.1) ∧ x.enc = D.decl.bind (·.2.1)) && (x.kids.all fun k => decide ((s.h.nd k).parent = some 0)) && attsT s.h
/-- What `Ready` says of a builder, as far as a test can see it -/
def readyT (s : B) : Bool := !s.live && s.doc != 0 && s.cur == some s.doc && decide (s.h.nd s.doc = { ty := 9, name := cs "#document" }) && decide (s.info = [] ∧ s.ents = [] ∧ s.nots = [] ∧ s.nsq = []) && !s.cd
def passes (p : Opt → List Ev → List XEv → B → Except E Got × B) (o : Opt) (D : Dc) (twice : Bool) : Bool := match p o D.evs D.xevs (new o h0) with
  | (.ok u, s) => !twice && u.doc == 0 && treeOk o D u s && readyT s
  | (.error _, _) => twice
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b => match a, b with
  | .ok a, .ok b => if h : a = b then .isTrue (by rw [h]) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (by rw [h]) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse fun h => by cases h
  | .error _, .ok _ => .isFalse fun h => by cases h
theorem law_passes {p : Opt → List Ev → List XEv → B → Except E Got × B} (L : DocLaw p) (o : Opt) (D : Dc) (hf : o.flt = none) (m : Misc D.before) (k : CtOk o D.after)
    (hs : ((treeC o (fun _ => false) none D.before).app (treeC o (onlyE D.decls) none D.after)).size ≤ 60) : (¬Twice D.decls → passes p o D false = true) ∧ (Twice D.decls → passes p o D true = true) := by
  obtain ⟨N1, N2, N3, N4, N5⟩ := newLaw_proven o h0 good_h0
  obtain ⟨L1, L2⟩ := L o D (new o h0) hf N1 m k
  have tn : (new o h0).h.top = 1 := N3
  have dz : (new o h0).doc = 0 := N2
  rw [show o.used (new o h0) = o by unfold Opt.used; rw [if_neg (by rw [N5]; decide)]] at L1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, s, e, Bt, C⟩ := L1 h
    obtain ⟨l1, l2, dn, k1, d1, d2, n1, t1⟩ := Bt.tree
    rw [tn, N2] at d1 d2; rw [N2] at k1 n1 t1
    have f := lk_f (lk_norm n1)
    have hdt : (s.h.nd 0).doctype = dn := congrArg Nd.doctype n1
    have hv : (s.h.nd 0).ver = D.decl.bind (·.1) := congrArg Nd.ver n1
    have he : (s.h.nd 0).enc = D.decl.bind (·.2.1) := congrArg Nd.enc n1
    have k1 : (s.h.nd 0).kids = l1 ++ dn.toList ++ l2 := k1
    have t10 : ∀ {l : List Nat} {t : Tr}, Desc s.h (IsD h0.top) 1 s.doc l t → (∀ x ∈ l, (s.h.nd x).ty = 10 → leafName 10 (s.h.nd x).name) := by
      intro l t D; induction D with
      | nil => intro x hx; cases hx
      | el c r la k n c1 c2 c3 c4 A K _ _ i2 => intro x hx h; rcases List.mem_cons.1 hx with rfl | hx; rw [c3] at h; cases h; exact i2 x hx h
      | leaf c r n c1 c2 c3 c4 _ i2 => intro x hx h; rcases List.mem_cons.1 hx with rfl | hx; rw [h] at c3; exact c3; exact i2 x hx h
    have flt : ∀ {l : List Nat} {t : Tr}, Desc s.h (IsD h0.top) 1 s.doc l t → l.filter (fun k => (s.h.nd k).ty != 10) = l := by
      intro l t D
      refine List.filter_eq_self.2 fun x hx => ?_
      by_cases h : (s.h.nd x).ty = 10
      · have h1 := t10 D x hx h
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ <;> cases h
      · simpa using h
    have dk : ∀ n, dn = some n → ∃ d, D.dt = some d ∧ lk (s.h.nd n) = lk { dtNode d 0 with sub := D.sub } := fun n hn => by
      subst hn
      cases hd : D.dt with
      | none => rw [hd] at t1; exact t1.elim
      | some d => rw [hd] at t1; exact ⟨d, rfl, t1.2.2⟩
    have ks : (s.h.nd 0).kids.filter (fun k => (s.h.nd k).ty != 10) = l1 ++ l2 := by
      rw [k1, List.filter_append, List.filter_append, flt d1, flt d2]
      cases dn with
      | none => simp
      | some n => obtain ⟨d, _, h2⟩ := dk n rfl; have := (lk_f h2).1; simp [show (s.h.nd n).ty = 10 from this]
    have E := treeC_eq (o := o) (onlyE_ok Bt.info)
    have E0 := treeC_eq (o := o) (I := []) (E := fun _ => false) fun q => by unfold ElemOnly; simp [getInfo]
    have rd : read s.h 61 (l1 ++ l2) = (treeC o (fun _ => false) none D.before).app (treeC o (onlyE D.decls) none D.after) := by
      rw [E0] at d1; rw [E] at d2
      exact read_ok (d1.app d2) 60 hs
    unfold passes; rw [e]
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true]
    have tp := Bt.top
    refine ⟨⟨by rw [Bt.doc, N2]; rfl, ?_⟩, ?_⟩
    rotate_left
    · unfold readyT
      have R := C.ready
      have ne : s.doc ≠ 0 := by omega
      simp only [R.live, R.cur, R.doc, R.info, R.ents.1, R.ents.2, R.nsq, R.cd]; simp [ne]
    unfold treeOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨by rw [ks]; exact rd, Bt.ents, Bt.nots⟩, ?_⟩, hv, he⟩, fun x hx => Bt.good.par.down 0 x (by rw [show (s.h.nd 0).ty = 9 from f.1]; decide) hx⟩, ?_⟩
    rotate_left
    · unfold attsT; rw [List.all_eq_true]
      intro x hx
      have hx := List.mem_range.1 hx
      by_cases h2 : (s.h.nd x).ty = 2
      · have x0 : x ≠ 0 := by rintro rfl; rw [show (s.h.nd 0).ty = 9 from f.1] at h2; cases h2
        obtain ⟨a1, ⟨k, q1, _, _, _, _, q2, q3, _⟩, a3⟩ := Bt.atts x (by omega) hx h2
        rw [dz] at a1
        rw [a1, q1]; dsimp only; rw [q2, q3]
        have : (s.h.nd x).nul = ((s.h.nd x).ns == some xmlnsURI && (s.h.nd x).data == []) := by
          rw [Bool.eq_iff_iff, a3]; simp
        rw [← this]; simp
      · simp [h2]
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
        have sb : (s.h.nd n).sub = D.sub := congrArg Nd.sub g
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [k1]; simp, f.1, f.2.1, pb, sy, sb, f.2.2.2.2.2.2.1⟩
  · obtain ⟨s, e, _⟩ := L2 h
    unfold passes; rw [e]

/-! ### Two documents -/
def nm (s : String) : Nm := .plain (cs s)
/-- `<?xml ..?><!--m--><!DOCTYPE p:r PUBLIC "x" "y" [<!ELEMENT r (a, b)><!ELEMENT a ANY><!ENTITY e "v"><!ENTITY % h "w"><!NOTATION n SYSTEM "s">]>`, and then
    `<r xmlns:p="u" p:i="1" j="2"> <a xmlns=""> t<!--c-->u<?t d?><![CDATA[v]]></a> <b/></r>`, with the CDATA section in two pieces -/
def docX : Dc :=
  { decl := some (some (cs "1.0"), some (cs "utf-8"), 1), before := .com (cs "m") .nil,
    dt := some ⟨cs "p:r", some (cs "y"), some (cs "x"), some [.elem (cs "r") 6, .elem (cs "a") 2, .ent { name := cs "e", pub := none, sys := none, value := some (cs "v") } false, .ent { name := cs "h", pub := none, sys := none, value := some (cs "w") } true, .nota { name := cs "n", pub := none, sys := some (cs "s") }], [cs "z\r", cs "\ny\rx"]⟩,
    after := .el (nm "r") [(some (cs "p"), some (cs "u"))] [(.qual (cs "u") (cs "i") (some (cs "p")), cs "1"), (nm "j", cs "2")]
      (.text (cs " ") (.el (nm "a") [(none, none)] [] (.text (cs " t") (.com (cs "c") (.text (cs "u") (.pi (cs "t") (cs "d") (.cdata [cs "v", cs "w"] .nil))))) (.text (cs " ") (.el (nm "b") [] [] .nil .nil)))) .nil }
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
  have no : ∀ {α : Type} {P : α → Prop}, ∀ x ∈ ([] : List α), P x := fun x h => by cases h
  have one : ∀ {α : Type} {P : α → Prop} {a : α}, P a → ∀ x ∈ [a], P x := fun h x hx => by rw [List.mem_singleton.1 hx]; exact h
  refine ⟨pl "r" (by decide), ?_, ?_, one (by decide), ?_, ?_, ?_, ⟨pl "a" (by decide), no, one (fun p h => by cases h), one (by decide), no, by unfold atsOf; rw [h1, h2]; decide +kernel, by unfold atsOf; rw [h1, h2]; decide +kernel, trivial, pl "b" (by decide), no, no, no, no, em.1, em.2, trivial, trivial⟩, trivial⟩
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h1, by decide, by decide, by decide, fun q h => by cases h; decide⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact pl "j" (by decide)
      · cases ha
  · intro d hd p hp; rcases List.mem_cons.1 hd with rfl | hd
    · cases hp; decide
    · cases hd
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · decide
    · rw [List.mem_singleton.1 ha]; decide
  · unfold atsOf; rw [h1, h2]; decide +kernel
  · unfold atsOf; rw [h1, h2]; decide +kernel
/-- A builder that does something else for these calls is not one of the law. -/
theorem wrongX {p : Opt → List Ev → List XEv → B → Except E Got × B} (h : passes p optX docX false = false) : ¬DocLaw p := fun L => by
  have := (law_passes L optX docX rfl trivial (ctOkX _ rfl rfl) (by decide +kernel)).1 docX_once
  rw [h] at this; cases this
theorem wrongY {p : Opt → List Ev → List XEv → B → Except E Got × B} (h : passes p optY docX false = false) : ¬DocLaw p := fun L => by
  have := (law_passes L optY docX rfl trivial (ctOkX _ rfl rfl) (by decide +kernel)).1 docX_once
  rw [h] at this; cases this
/-- The test is one that the real builder passes. -/
theorem parse_passes : passes parseString optX docX false = true ∧ passes parseString optY docX false = true := by decide +kernel
/-- The builder with another step -/
def runW (st : Opt → Ev → B → S) (o : Opt) : List Ev → B → S
  | [], s => Xb.ok s
  | e :: r, s => andThen (st o e s) (runW st o r)
def parseW (st : Opt → Ev → B → S) (o : Opt) (evs : List Ev) (xs : List XEv) (s : B) : Except E Got × B :=
  match andThen (runW st o evs (getParser o s)) (setupSubset xs) with
  | (.ok (), s) => finish o s
  | (.error e, s) => if e = escape then finish o s else (.error e, s)
/-- comments are left out always -/
theorem xb_wrong1 : ¬DocLaw fun o => parseString { o with comments := false } := wrongX (by decide +kernel)
/-- a CDATA section is text -/
theorem xb_wrong2 : ¬DocLaw fun o => parseString { o with cdata := false } := wrongX (by decide +kernel)
/-- no attribute for a namespace declaration -/
theorem xb_wrong3 : ¬DocLaw fun o => parseString { o with nsDecls := false } := wrongX (by decide +kernel)
/-- white text stays always -/
theorem xb_wrong4 : ¬DocLaw fun o => parseString { o with white := true } := wrongX (by decide +kernel)
/-- entities are listed always -/
theorem xb_wrong5 : ¬DocLaw fun o => parseString { o with entities := true } := wrongX (by decide +kernel)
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
theorem xb_wrong13 : ¬DocLaw fun o l _ => parseString o l [.start] := wrongX (by decide +kernel)
/-- the document does not know its DOCTYPE -/
theorem xb_wrong14 : ¬DocLaw fun o l y s => match parseString o l y s with | (r, t) => (r, { t with h := t.h.upd s.doc fun x => { x with doctype := none } }) := wrongX (by decide +kernel)
/-- the comments inside the DOCTYPE come into the document -/
theorem xb_wrong15 : ¬DocLaw (parseW fun o e s => match e with | .endDt => andThen (on o e s) fun s => on o (.com (cs "in")) s | _ => on o e s) := wrongX (by decide +kernel)
/-- Two ELEMENT declarations for one name: the second one counts, or the first one -/
def docT : Dc := { decl := none, before := .nil, dt := some ⟨cs "a", none, none, some [.elem (cs "a") 2, .elem (cs "a") 1], []⟩, after := .el (nm "a") [] [] .nil .nil }
theorem docT_ok (o : Opt) : CtOk o docT.after := ⟨fun _ => by decide, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), by unfold atsOf; simp, by unfold atsOf; simp, trivial, trivial⟩
theorem wrongT {p : Opt → List Ev → List XEv → B → Except E Got × B} (h : passes p {} docT true = false) : ¬DocLaw p := fun L => by
  have := (law_passes L {} docT rfl trivial (docT_ok _) (by decide +kernel)).2 ⟨cs "a", by decide +kernel⟩
  rw [h] at this; cases this
theorem xb_wrong16 : ¬DocLaw (parseW fun o e s => match e with | .elDecl n t => Xb.ok { s with info := setInfo n { ((getInfo n s.info).getD {}) with model := some t } s.info } | _ => on o e s) := wrongT (by decide +kernel)
theorem xb_wrong17 : ¬DocLaw (parseW fun o e s => match e with | .elDecl n t => (.ok (), (on o e s).2) | _ => on o e s) := wrongT (by decide +kernel)
/-- the text of the subset keeps its line ends -/
theorem xb_wrong18 : ¬DocLaw fun o l y s => match parseString o l y s with
    | (r, t) => match (t.h.nd s.doc).doctype with
      | some n => (r, { t with h := t.h.upd n fun x => { x with sub := some (y.flatMap fun | .default t => t | _ => []) } })
      | none => (r, t) := wrongX (by decide +kernel)
/-- the attributes do not get the document (`a.ownerDocument = self.document` is left out) -/
theorem xb_wrong19 : ¬DocLaw (parseW fun o e s => match on o e s with | (r, t) => (r, { t with h := ⟨fun j => if (t.h.nd j).ty = 2 then { t.h.nd j with doc := none } else t.h.nd j, t.h.top⟩ })) := wrongX (by decide +kernel)
/-- `xmlns=""` gives an attribute with the value "" -/
theorem xb_wrong20 : ¬DocLaw (parseW fun o e s => match e with | .nsDecl p none => on o (.nsDecl p (some [])) s | _ => on o e s) := wrongX (by decide +kernel)
/-- the Text below an attribute stays empty -/
theorem xb_wrong21 : ¬DocLaw (parseW fun o e s => match on o e s with | (r, t) => (r, { t with h := ⟨fun j => match (t.h.nd j).ty with | 3 => if (t.h.nd j).parent = none then { t.h.nd j with data := [] } else t.h.nd j | _ => t.h.nd j, t.h.top⟩ })) := wrongX (by decide +kernel)
/-- no reset at the end: the builder goes on in the old document -/
theorem xb_wrong22 : ¬DocLaw fun o l y s => match andThen (run o l (getParser o s)) (setupSubset y) with | (.ok (), s) => (.ok (got s), { s with live := false }) | (.error e, s) => (.error e, s) := wrongX (by decide +kernel)
/-- the parser stays -/
theorem xb_wrong23 : ¬DocLaw fun o l y s => match parseString o l y s with | (r, t) => (r, { t with live := true }) := wrongX (by decide +kernel)
/-- `getParser` sets `_finish_end_element` back, so that a used builder is as a new one -/
theorem xb_wrong24 : ¬DocLaw fun o l y s => parseString o l y { s with finE := false } := fun L => by
  have R := (newLaw_proven optX h0 good_h0).1
  obtain ⟨u, t, e, _, C⟩ := (L optX docX { new optX h0 with finE := true } rfl ⟨R.live, R.doc, R.lt, R.good, R.cur, R.info, R.ents, R.cd, R.nsq⟩ trivial (ctOkX _ rfl rfl)).1 docX_once
  have h1 := C.stay rfl
  have h2 : (parseString optX docX.evs docX.xevs { new optX h0 with finE := false }).2.finE = false := by decide +kernel
  have e : parseString optX docX.evs docX.xevs { new optX h0 with finE := false } = (.ok u, t) := e
  rw [e] at h2; rw [h1] at h2; cases h2

/-! ### reset -/
/-- A builder in use: an element is open in the document 0, a CDATA section too; the DTD said something, and a declaration waits. -/
def usedB : B := { h := ⟨fun j => if j = 0 then { ty := 9, name := cs "#document", kids := [1] } else if j = 1 then { ty := 1, name := cs "a", parent := some 0, doc := some 0 } else {}, 2⟩, doc := 0, cur := some 1, info := [(cs "a", {})], cd := true, nsq := [(none, some (cs "u"))], finE := true, live := true }
/-- nothing is done when there is a document -/
theorem reset_wrong1 : ¬ResetLaw (fun _ s => if s.cur = none then reset {} s else s) initNs := fun L => by have := (L.2 {} usedB).1; revert this; decide
/-- the table of the DTD stays -/
theorem reset_wrong2 : ¬ResetLaw (fun o s => { reset o s with info := s.info }) initNs := fun L => by have := (L.2 {} usedB).2.2.2.2.2.1; revert this; decide
/-- the CDATA section stays open -/
theorem reset_wrong3 : ¬ResetLaw (fun o s => { reset o s with cd := s.cd }) initNs := fun L => by have := (L.2 {} usedB).2.2.2.2.2.2.2.2.1; revert this; decide
/-- the current node stays -/
theorem reset_wrong4 : ¬ResetLaw (fun o s => { reset o s with cur := s.cur }) initNs := fun L => by have := (L.2 {} usedB).2.1; revert this; decide
/-- `_finish_end_element` is the method again -/
theorem reset_wrong5 : ¬ResetLaw (fun o s => { reset o s with finE := false }) initNs := fun L => by have := congrArg B.finE (L.2 {} usedB).2.2.2.2.2.2.2.2.2.2.2; revert this; decide
/-- `_initNamespaces` is not called by the reset of ExpatBuilderNS -/
theorem reset_wrong6 : ¬ResetLaw (fun _ s => reset0 s) initNs := fun L => by have := (L.2 {} usedB).2.2.2.2.2.2.2.2.2.1 rfl; revert this; decide
/-- `_initNamespaces` keeps a list that is there -/
theorem init_wrong1 : ¬ResetLaw reset (fun s => s) := fun L => by have := (L.1 usedB).1; revert this; decide
/-- it closes the CDATA section too -/
theorem init_wrong2 : ¬ResetLaw reset (fun s => { s with nsq := [], cd := false }) := fun L => by have := congrArg B.cd (L.1 usedB).2; revert this; decide
/-- `_finish_end_element` is `id` for each new builder -/
theorem new_wrong1 : ¬NewLaw fun o h => { new o h with finE := true } := fun L => by have := (L {} h0 good_h0).2.2.2.2; revert this; decide
/-- a new builder has no document yet -/
theorem new_wrong2 : ¬NewLaw fun _ h => { h := h, doc := 0, cur := none } := fun L => by have := (L {} h0 good_h0).2.2.1; revert this; decide

/-! ### A parse that is stopped -/
/-- `<r><!--x-->` and a filter that answers FILTER_INTERRUPT, or raises -/
def stopO (a : Act) : Opt := { flt := some ⟨0xFFFFFFFF, fun _ _ => a, fun _ _ => a⟩ }
theorem stopT {p} (L : StopLaw p) (a : Act) (x : E) (h : ((on (stopO a) (.com (cs "x")) (on (stopO a) (.start (cs "r") []) (getParser (stopO a) (new (stopO a) h0))).2).1 = .error x)) :
    let s2 := (on (stopO a) (.com (cs "x")) (on (stopO a) (.start (cs "r") []) (getParser (stopO a) (new (stopO a) h0))).2).2
    (x = escape → ∃ t, p (stopO a) [.start (cs "r") [], .com (cs "x"), .stop (cs "r")] [.start] (new (stopO a) h0) = (.ok ⟨s2.doc, s2.info, s2.ents, s2.nots⟩, t) ∧ Let s2 t) ∧
    (x ≠ escape → p (stopO a) [.start (cs "r") [], .com (cs "x"), .stop (cs "r")] [.start] (new (stopO a) h0) = (.error x, s2)) := by
  intro s2
  refine L (stopO a) [.start (cs "r") []] [.stop (cs "r")] (.com (cs "x")) [.start] (new (stopO a) h0) (on (stopO a) (.start (cs "r") []) (getParser (stopO a) (new (stopO a) h0))).2 s2 x ?_ (Prod.ext h rfl)
  rfl
/-- there is no `except ParseEscape` -/
theorem stop_wrong1 : ¬StopLaw fun o l y s => match andThen (run o l (getParser o s)) (setupSubset y) with | (.ok (), s) => finish o s | (.error e, s) => (.error e, s) := fun L => by
  obtain ⟨t, e, _⟩ := (stopT L (.ret 4) escape (by decide +kernel)).1 rfl
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok _ => true | .error _ => false) e
  revert this; dsimp only; decide +kernel
/-- the new document is given back, after the reset -/
theorem stop_wrong2 : ¬StopLaw fun o l y s => match parseString o l y s with | (.ok r, t) => (.ok { r with doc := t.doc }, t) | r => r := fun L => by
  obtain ⟨t, e, _⟩ := (stopT L (.ret 4) escape (by decide +kernel)).1 rfl
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok r => r.doc | .error _ => 0) e
  revert this; dsimp only; decide +kernel
/-- any exception ends in a document -/
theorem stop_wrong3 : ¬StopLaw fun o l y s => match andThen (run o l (getParser o s)) (setupSubset y) with | (.ok (), s) => finish o s | (.error _, s) => finish o s := fun L => by
  have e := (stopT L (.exc (err "KeyError" "boom")) (err "KeyError" "boom") (by decide +kernel)).2 (by decide)
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok _ => true | .error _ => false) e
  revert this; dsimp only; decide +kernel
/-- there is a reset before the exception goes on -/
theorem stop_wrong4 : ¬StopLaw fun o l y s => match parseString o l y s with | (.error e, t) => (.error e, { reset o t with live := false }) | r => r := fun L => by
  have e := (stopT L (.exc (err "KeyError" "boom")) (err "KeyError" "boom") (by decide +kernel)).2 (by decide)
  have := congrArg (fun r : Except E Got × B => r.2.live) e
  revert this; dsimp only; decide +kernel

/-! ### The extractor -/
/-- the line ends stay -/
theorem extract_wrong1 : ¬ExtractLaw fun l x => match runX l (false, x) with | (_, (_, .parts t)) => (.ok (), .text t.flatten) | _ => match extract l x with | (r, .text t) => (r, .text (if t = [10] then [13] else t)) | r => r := fun L => by have := (L .none [[13]] []).1; revert this; decide
/-- a single \r stays -/
theorem extract_wrong2 : ¬ExtractLaw fun l x => match l with | [.startDt true, .default t, .endDt] => (.ok (), .text (crlf t)) | _ => extract l x := fun L => by have := (L .none [[13]] []).1; revert this; decide
/-- \r\n in two pieces is two line ends -/
theorem extract_wrong3 : ¬ExtractLaw fun l x => match l with | [.startDt true, .default t, .default u, .endDt] => (.ok (), .text (lineEnds t ++ lineEnds u)) | _ => extract l x := fun L => by have := (L .none [[13], [10]] []).1; revert this; decide
/-- without brackets the subset is the empty text -/
theorem extract_wrong4 : ¬ExtractLaw fun l x => match l with | .startDt false :: _ => (.ok (), .text []) | _ => extract l x := fun L => by have := (L .none [] []).2.1; revert this; decide
end PyLean.TextLibs.Dom.Xb
