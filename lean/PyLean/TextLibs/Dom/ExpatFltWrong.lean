import PyLean.TextLibs.Dom.ExpatWrong
import PyLean.TextLibs.Dom.DocClone

/-! Wrong filters: functions that the laws of ExpatFlt.lean and ExpatInfo.lean exclude; and what is not true of the real builder -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- `<r><a>t<!--c--></a></r>` as nodes 0 to 4 -/
def hL : List Nd := [{ ty := 9, name := cs "#document", kids := [1] }, { ty := 1, name := cs "r", parent := some 0, doc := some 0, kids := [2] },
  { ty := 1, name := cs "a", parent := some 1, doc := some 0, kids := [3, 4] }, { ty := 3, name := cs "#text", data := cs "t", parent := some 2, next := some 4, doc := some 0 },
  { ty := 8, name := cs "#comment", data := cs "c", parent := some 2, prev := some 3, doc := some 0 }]
theorem goodL : Good (heap hL) := good_heap hL (by decide +kernel)
def sL : B := { h := heap hL, doc := 0, cur := some 1, first := false }
def oF (f : Flt) : Opt := { ns := false, flt := some f }
/-- The answer is what the filter gives, for a filter that sees all types. -/
def verdictOf (w : String) : Act → Verdict
  | .exc e => .stop e
  | .ret v => if v = 1 then .keep else if v = 2 then .drop else if v = 3 then .skip else if v = 4 then .stop escape else .stop (illegal w v)
theorem says_eq {w : String} {a : Act} {v : Verdict} (h : Says w a v) : verdictOf w a = v := by
  cases h with
  | long v h h2 => unfold verdictOf; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), illegal_long h2]
  | other v h h2 => unfold verdictOf; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), illegal_short h2]
  | _ => rfl
def judge1 (f : Flt) (w : String) (m : H → Nat → Act) (h : H) (n : Nat) : Verdict := if f.show_.testBit ((h.nd n).ty - 1) = true then verdictOf w (m h n) else .keep
theorem judged_eq {f : Flt} {w : String} {m : H → Nat → Act} {h : H} {n : Nat} {v : Verdict} (j : Judged f w m h n v) : judge1 f w m h n = v := by
  unfold Judged at j; unfold judge1 Shown at *
  split at j
  · next h => rw [if_pos h]; exact says_eq j
  · next h => rw [if_neg h]; exact j.symm
def errIs (r : Except E α) (o : Option E) : Bool := match r, o with | .ok _, none => true | .error e, some x => decide (e = x) | _, _ => false
def all : Nat := 0xFFFFFFFF
def always (v : Int) : Flt := ⟨all, fun _ _ => .ret v, fun _ _ => .ret v⟩

/-! ### startContainer -/
def startT (p : Flt → Nat → H → Except E Int) (f : Flt) (n : Nat) : Bool := match p f n (heap hL), (judge1 f "startContainer" f.start (heap hL) n).code with
  | .ok a, .ok b => a == b | .error a, .error b => decide (a = b) | _, _ => false
theorem startT_ok {p : Flt → Nat → H → Except E Int} (f : Flt) (n : Nat) (h : startT p f n = false) : ¬StartLaw p := fun L => by
  obtain ⟨v, j, e⟩ := L f n (heap hL)
  unfold startT at h; rw [e, judged_eq j] at h
  cases v <;> simp [Verdict.code] at h
/-- whatToShow is not looked at -/
theorem start_wrong1 : ¬StartLaw fun f => ctlStart { f with show_ := all } := startT_ok ⟨4, fun _ _ => .ret 2, fun _ _ => .ret 2⟩ 2 (by decide +kernel)
/-- no check of the answer -/
theorem start_wrong2 : ¬StartLaw fun f n h => match f.start h n with | .ret v => if v = 4 then .error escape else if f.show_ &&& mask (h.nd n).ty ≠ 0 then .ok v else .ok 1 | .exc e => .error e := startT_ok (always 7) 2 (by decide +kernel)
/-- interrupt is an illegal answer as well -/
theorem start_wrong3 : ¬StartLaw fun f n h => if f.show_ &&& mask (h.nd n).ty ≠ 0 then match f.start h n with | .ret v => if v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 then .error (illegal "startContainer" v) else .ok v | .exc e => .error e else .ok 1 := startT_ok (always 4) 2 (by decide +kernel)

def huge : Int := 10 ^ 4300
theorem huge_long : Long huge := by unfold huge; decide +kernel
theorem huge_says {w : String} {v : Verdict} (h : Says w (.ret huge) v) : v = .stop ⟨"ValueError", [.s (cs limitMsg)]⟩ := by
  rw [← says_eq h]; unfold verdictOf; dsimp only
  rw [if_neg (by unfold huge; decide +kernel), if_neg (by unfold huge; decide +kernel), if_neg (by unfold huge; decide +kernel), if_neg (by unfold huge; decide +kernel), illegal_long huge_long]
theorem huge_text (t : String) : err "ValueError" ("startContainer() returned illegal value: " ++ t) ≠ ⟨"ValueError", [.s (cs limitMsg)]⟩ ∧ err "ValueError" ("acceptNode() returned illegal value: " ++ t) ≠ ⟨"ValueError", [.s (cs limitMsg)]⟩ := by
  constructor <;> (intro h; have h := congrArg E.args h; simp [err, cs, limitMsg] at h)
/-- a number of any length is written into the text -/
theorem start_wrong4 : ¬StartLaw fun f n h => match f.start h n with | .ret v => if v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 ∧ f.show_ = all then .error (err "ValueError" ("startContainer() returned illegal value: " ++ toString v)) else ctlStart f n h | _ => ctlStart f n h := fun L => by
  obtain ⟨v, j, e⟩ := L (always huge) 2 (heap hL)
  have j : Says "startContainer" (.ret huge) v := by unfold Judged at j; rw [if_pos (by decide +kernel)] at j; exact j
  rw [huge_says j] at e; dsimp only [always] at e
  rw [if_pos (by unfold huge; decide +kernel)] at e
  exact (huge_text _).1 (Except.error.inj e)

/-! ### acceptNode -/
def acceptT (p : Flt → Nat → H → R Int) (f : Flt) : Bool :=
  let (r, g) := p f 2 (heap hL)
  let ks := (g.nd 1).kids == [2] && (g.nd 2).kids == [3, 4]
  match judge1 f "acceptNode" f.acc (heap hL) 2, r with
  | .keep, .ok v => v == 1 && ks
  | .drop, .ok v => v == 2 && ks
  | .skip, .ok v => v == 2 && (g.nd 1).kids == [2, 3, 4] && (g.nd 2).kids == [] && (g.nd 3).parent == some 1 && (g.nd 4).next == none
  | .stop e, .error x => decide (x = e) && ks
  | _, _ => false
theorem acceptT_ok {p : Flt → Nat → H → R Int} (f : Flt) (h : acceptT p f = false) : ¬AcceptLaw p := fun L => by
  obtain ⟨v, j, e⟩ := L f 2 1 (heap hL) goodL.par goodL.links rfl rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
  unfold acceptT at h; rw [judged_eq j] at h
  have k1 : ((heap hL).nd 1).kids = [2] := rfl
  have k2 : ((heap hL).nd 2).kids = [3, 4] := rfl
  cases v with
  | keep => dsimp only at e; rw [e] at h; revert h; decide +kernel
  | drop => dsimp only at e; rw [e] at h; revert h; decide +kernel
  | stop x => dsimp only at e; rw [e] at h; simp [k1, k2] at h
  | skip =>
    obtain ⟨g, e, M⟩ := e
    have h4 : (g.nd 4).next = none := by
      have := M.links.chain 1 (by rw [M.rest.ty]; decide)
      rw [M.kp, k1, k2] at this
      exact this.2.2.2.2.2.1
    rw [e] at h
    simp [M.kn, M.kp, M.parent, k1, k2, h4] at h
/-- a node that is skipped is left out with all that is in it -/
theorem accept_wrong1 : ¬AcceptLaw fun f n h => ctlAccept { f with acc := fun h n => match f.acc h n with | .ret 3 => .ret 2 | a => a } n h := acceptT_ok (always 3) (by decide +kernel)
/-- the children come in the other order -/
theorem accept_wrong2 : ¬AcceptLaw fun f n h => match f.acc h n with
    | .ret 3 => bnd (moveAll 2 1 [4, 3] h) fun _ h => (.ok 2, h)
    | _ => ctlAccept f n h := acceptT_ok (always 3) (by decide +kernel)
/-- skip is given back as it is -/
theorem accept_wrong3 : ¬AcceptLaw fun f n h => match ctlAccept f n h, f.acc h n with | (.ok _, g), .ret 3 => (.ok 3, g) | r, _ => r := acceptT_ok (always 3) (by decide +kernel)
/-- interrupt is taken for reject -/
theorem accept_wrong4 : ¬AcceptLaw fun f n h => match ctlAccept f n h, f.acc h n with | (.error _, g), .ret 4 => (.ok 2, g) | r, _ => r := acceptT_ok (always 4) (by decide +kernel)

/-- a number of any length is written into the text -/
theorem accept_wrong5 : ¬AcceptLaw fun f n h => match f.acc h n with | .ret v => if v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 ∧ f.show_ = all then (.error (err "ValueError" ("acceptNode() returned illegal value: " ++ toString v)), h) else ctlAccept f n h | _ => ctlAccept f n h := fun L => by
  obtain ⟨v, j, e⟩ := L (always huge) 2 1 (heap hL) goodL.par goodL.links rfl rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
  have j : Says "acceptNode" (.ret huge) v := by unfold Judged at j; rw [if_pos (by decide +kernel)] at j; exact j
  rw [huge_says j] at e; dsimp only [always] at e
  rw [if_pos (by unfold huge; decide +kernel)] at e
  exact (huge_text _).2 (Except.error.inj (Prod.mk.inj e).1)

/-! ### Comments and processing instructions -/
def leafT (p : Opt → Ev → B → S) (f : Flt) (v : Verdict) : Bool :=
  let (r, s) := p (oF f) (.com (cs "x")) sL
  match v with
  | .keep => errIs r none && (s.h.nd 1).kids == [2, 5]
  | .drop | .skip => errIs r none && (s.h.nd 1).kids == [2]
  | .stop e => errIs r (some e) && (s.h.nd 1).kids == [2, 5]
/-- The filter sees the comment in its place: the type and the parent are what it looks at here. -/
def seesPlace (v w : Int) : Flt := ⟨all, fun _ _ => .ret 1, fun h n => if (h.nd n).parent = some 1 then .ret v else .ret w⟩
theorem leafT_ok {p : Opt → Ev → B → S} (v w : Int) (h : leafT p (seesPlace v w) (verdictOf "acceptNode" (.ret v)) = false) : ¬LeafLaw p := fun L => by
  obtain ⟨g, u, A, j, e⟩ := L (oF (seesPlace v w)) (seesPlace v w) sL 1 (.com (cs "x")) { ty := 8, name := cs "#comment", data := cs "x", doc := some 0 } rfl rfl (by decide) goodL (.inl rfl) (by decide +kernel) (.inl ⟨_, rfl, rfl, rfl⟩)
  have pn : (g.nd 5).parent = some 1 := A.parent
  have tn : (g.nd 5).ty = 8 := (lk_f (A.lk_ 5 (by decide))).1
  have kn : (g.nd 1).kids = [2, 5] := A.kids
  have ju : verdictOf "acceptNode" (.ret v) = u := by
    have := judged_eq j
    unfold judge1 at this
    rw [show ((g.nd (sL.h).top).ty) = 8 from tn, if_pos (by exact (by decide : all.testBit 7 = true))] at this
    rw [← this]; unfold seesPlace; dsimp only; rw [show (g.nd (sL.h).top).parent = some 1 from pn, if_pos rfl]
  unfold leafT at h; rw [ju] at h
  cases u with
  | keep => dsimp only at e; rw [e] at h; simp [errIs, kn] at h
  | stop x => dsimp only at e; rw [e] at h; simp [errIs, kn] at h
  | drop =>
    obtain ⟨k, e, T, P, hk⟩ := e
    rcases hk 1 with q | q
    · rw [e] at h; simp [errIs, q] at h; exact h rfl
    · cases q
  | skip =>
    obtain ⟨k, e, T, P, hk⟩ := e
    rcases hk 1 with q | q
    · rw [e] at h; simp [errIs, q] at h; exact h rfl
    · cases q
/-- the filter is asked before the comment is in its place -/
theorem leaf_wrong1 : ¬LeafLaw fun o e s => match o.flt with
    | some f => on { o with flt := some { f with acc := fun h n => f.acc (h.sParent n none) n } } e s
    | none => on o e s := leafT_ok 2 1 (by decide +kernel)
/-- the filter is not asked -/
theorem leaf_wrong2 : ¬LeafLaw fun o => on { o with flt := none } := leafT_ok 2 1 (by decide +kernel)
/-- skip keeps the comment -/
theorem leaf_wrong3 : ¬LeafLaw fun o e s => match o.flt with
    | some f => on { o with flt := some { f with acc := fun h n => match f.acc h n with | .ret 3 => .ret 1 | a => a } } e s
    | none => on o e s := leafT_ok 3 1 (by decide +kernel)
/-- the comment goes when the filter interrupts -/
theorem leaf_wrong4 : ¬LeafLaw fun o e s => match on o e s with | (.error x, _) => (.error x, s) | r => r := leafT_ok 4 1 (by decide +kernel)

/-! ### Entities and notations -/
/-- A document with a DOCTYPE, whose declarations are being read -/
def hD : List Nd := [{ ty := 9, name := cs "#document", kids := [1], doctype := some 1 }, { ty := 10, name := cs "r", parent := some 0, doc := some 0 }]
def sD : B := { h := heap hD, doc := 0, cur := some 0, endDt := true, com := false, pi := false }
def eV : Decl := { name := cs "e", pub := none, sys := none, value := some (cs "v") }
def declT (p : Opt → Ev → B → S) (l : B → List Decl) (ev : Ev) (d : Decl) (f : Flt) (out : Option E) (listed : Bool) : Bool :=
  let (r, s) := p (oF f) ev sD
  errIs r out && l s == (if listed then [d] else [])
def attrErr (a : String) : E := ⟨"AttributeError", [.s (cs ("'NoneType' object has no attribute '" ++ a ++ "'"))]⟩
theorem always_judged {v : Int} {w : String} {h : H} {n : Nat} {u : Verdict} (hn : (h.nd n).ty = 6 ∨ (h.nd n).ty = 12 ∨ (h.nd n).ty = 1) (j : Judged (always v) w (always v).acc h n u) : u = verdictOf w (.ret v) := by
  rw [← judged_eq j]; unfold judge1
  rcases hn with hn | hn | hn <;> rw [hn]
  · rw [if_pos (by exact (by decide : all.testBit 5 = true))]; rfl
  · rw [if_pos (by exact (by decide : all.testBit 11 = true))]; rfl
  · rw [if_pos (by exact (by decide : all.testBit 0 = true))]; rfl
theorem entT_ok {p : Opt → Ev → B → S} (v : Int) (out : Option E) (listed : Bool)
    (hv : (match verdictOf "acceptNode" (.ret v) with | .keep => (none, true) | .drop => (none, false) | .skip => (some (attrErr "appendChild"), true) | .stop e => (some e, true)) = (out, listed))
    (h : declT p B.ents (.entity (cs "e") false (some (cs "v")) none none none) eV (always v) out listed = false) : ¬EntFltLaw p := fun L => by
  obtain ⟨g, u, M, j, e⟩ := L (oF (always v)) (always v) sD eV rfl rfl rfl rfl
  have ju := always_judged (.inl (by rw [M.node])) j
  rw [← ju] at hv
  unfold declT at h
  have e : p (oF (always v)) (.entity (cs "e") false (some (cs "v")) none none none) sD = _ := e
  rw [e] at h
  cases u with
  | keep => simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv; simp [errIs, sD] at h
  | drop => simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv; simp [errIs, sD] at h
  | stop x => simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv; simp [errIs, sD] at h
  | skip =>
    simp only [Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
    dsimp only at h; rw [if_neg (show ¬eV.value = none by decide)] at h
    simp [errIs, sD] at h; revert h; decide +kernel
/-- the filter is not asked -/
theorem ent_wrong1 : ¬EntFltLaw fun o => on { o with flt := none } := entT_ok 2 _ _ rfl (by decide +kernel)
/-- as for notations: what the filter accepts goes -/
theorem ent_wrong2 : ¬EntFltLaw fun o e s => match o.flt with
    | some f => on { o with flt := some { f with acc := fun h n => match f.acc h n with | .ret 1 => .ret 2 | .ret 2 => .ret 1 | a => a } } e s
    | none => on o e s := entT_ok 1 _ _ rfl (by decide +kernel)
/-- an internal entity that is skipped is just left out -/
theorem ent_wrong3 : ¬EntFltLaw fun o e s => match o.flt with
    | some f => on { o with flt := some { f with acc := fun h n => match f.acc h n with | .ret 3 => .ret 2 | a => a } } e s
    | none => on o e s := entT_ok 3 _ _ rfl (by decide +kernel)
/-- A notation that the filter accepts is in the list, and one that it rejects is not. It is the other way round (:321-325). -/
def NotationsKept (p : Opt → Ev → B → S) : Prop := ∀ (o : Opt) (f : Flt) (s : B) (n : T) (sys pub : Option T), o.flt = some f → s.nota = true → hasDt s = true → (∀ h k, f.acc h k = .ret 1) → ∃ g, p o (.notation n sys pub) s = (.ok (), { s with h := g, nots := s.nots ++ [{ name := n, sys := sys, pub := pub }] })
theorem notationsKept_refuted : ¬NotationsKept on := fun L => by
  obtain ⟨g, e⟩ := L (oF (always 1)) (always 1) sD (cs "n") none none rfl rfl rfl fun _ _ => rfl
  have h1 : (on (oF (always 1)) (.notation (cs "n") none none) sD).2.nots = [] := by decide +kernel
  rw [e] at h1; cases h1
/-- the notations as they should be -/
theorem nota_wrong1 : ¬NotaFltLaw fun o e s => match o.flt with
    | some f => on { o with flt := some { f with acc := fun h n => match f.acc h n with | .ret 1 => .ret 2 | .ret 2 => .ret 1 | a => a } } e s
    | none => on o e s := fun L => by
  obtain ⟨g, u, M, j, e⟩ := L (oF (always 1)) (always 1) sD (cs "n") none none rfl rfl rfl
  have ju := always_judged (.inr (.inl (by rw [M.node]))) j
  rw [show verdictOf "acceptNode" (.ret 1) = .keep from rfl] at ju; subst ju
  have e : _ = sD.nots.length := congrArg (fun r : S => r.2.nots.length) e
  revert e; dsimp only; decide +kernel
/-- the filter is not asked -/
theorem nota_wrong2 : ¬NotaFltLaw fun o => on { o with flt := none } := fun L => by
  obtain ⟨g, u, M, j, e⟩ := L (oF (always 1)) (always 1) sD (cs "n") none none rfl rfl rfl
  have ju := always_judged (.inr (.inl (by rw [M.node]))) j
  rw [show verdictOf "acceptNode" (.ret 1) = .keep from rfl] at ju; subst ju
  have e : _ = sD.nots.length := congrArg (fun r : S => r.2.nots.length) e
  revert e; dsimp only; decide +kernel

/-! ### Elements, and the Rejecter -/
/-- With a filter that rejects every start, an element inside the document element is not in the tree. With namespaces it is: `Namespaces.start_element_handler` does not call `_finish_start_element`. -/
def StartAsked (p : Opt → List Ev → List XEv → B → Except E Got × B) : Prop := ∀ (b : Bool) (n : T), 32 ∉ n → 58 ∉ n → let o : Opt := { ns := b, flt := some ⟨all, fun _ _ => .ret 2, fun _ _ => .ret 1⟩ }
  ((p o [.start (cs "r") [], .start n [], .stop n, .stop (cs "r")] [.start] (new o h0)).2.h.nd 1).kids = []
theorem startAsked_refuted : ¬StartAsked parseString := fun L => by
  have := L true (cs "a") (by decide) (by decide)
  revert this; decide +kernel
/-- Without namespaces it is so for this name. -/
theorem startAsked_plain : let o : Opt := { ns := false, flt := some ⟨all, fun _ _ => .ret 2, fun _ _ => .ret 1⟩ }
  ((parseString o [.start (cs "r") [], .start (cs "a") [], .stop (cs "a"), .stop (cs "r")] [.start] (new o h0)).2.h.nd 1).kids = [] := by decide +kernel
def rejT (p : Opt → List Ev → B → S) (o : Opt) (t : Ct) : Bool := match p o (events t ++ [.stop (cs "a")]) (rejecting sL 0) with
  | (.ok (), s) => s.crut == [] && s.pi && (s.com == o.comments) && s.chars && (s.cds == o.cdata) && (s.h.nd 1).kids == [2] && s.h.top == 5
  | _ => false
def ctR : Ct := .el (nm "b") [] [] (.text (cs "x") .nil) (.com (cs "y") (.pi (cs "t") (cs "d") .nil))
theorem rejT_ok {p : Opt → List Ev → B → S} (h : rejT p { ns := false } ctR = false) : ¬RejectLaw p := fun L => by
  have := L { ns := false } ctR (cs "a") sL rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold rejT at h; rw [this] at h; revert h; decide +kernel
def onlyW (st : Opt → Ev → B → S) (o : Opt) (l : List Ev) (s : B) : S := runW st o l s
/-- the first end tag ends it -/
theorem reject_wrong1 : ¬RejectLaw (runW fun o e s => match e with | .start _ _ => Xb.ok s | _ => on o e s) := rejT_ok (by decide +kernel)
/-- the comments do not come back -/
theorem reject_wrong2 : ¬RejectLaw fun o l s => match run o l s with | (r, t) => (r, { t with com := false }) := rejT_ok (by decide +kernel)
/-- the comments inside come into the document -/
theorem reject_wrong3 : ¬RejectLaw (runW fun o e s => match e with | .com d => onCom o d s | _ => on o e s) := rejT_ok (by decide +kernel)

theorem elemDet {v : Int} {w : String} {u : Verdict} {h : H} (hn : (h.nd 2).ty = 1) (j : Judged (always v) w (fun _ _ => .ret v) h 2 u) : u = verdictOf w (.ret v) := by
  have : Judged (always v) w (always v).acc h 2 u := j
  exact always_judged (.inr (.inr hn)) this
def oneT (r : S) (out : Option E) (ks : List Nat) : Bool := errIs r.1 out && (r.2.h.nd 1).kids == ks && r.2.crut == []
def crutT (r : S) (k : Bool) : Bool := r.2.crut == [(k, 0)] && r.2.cur == some 1 && r.2.pi == k
/-- What the law of the start tag says for `<a>` in `<r>`, and for `<r>` itself -/
def startElT (p : Opt → Nat → B → S) : Bool := oneT (p (oF (always 1)) 2 sL) none [2] && oneT (p (oF (always 4)) 2 sL) (some escape) [2] && oneT (p (oF (always 2)) 1 sL) none [2] && crutT (p (oF (always 2)) 2 sL) false && crutT (p (oF (always 3)) 2 sL) true
theorem startEl_ok {p : Opt → Nat → B → S} (h : startElT p = false) : ¬ElemStartLaw p := fun L => by
  have hd : docElem sL.h sL.doc ≠ some 2 := by decide +kernel
  have go := fun v : Int => (L (oF (always v)) (always v) sL 2 rfl).2 hd 1 goodL rfl rfl (by decide +kernel)
  obtain ⟨u1, j1, e1⟩ := go 1; obtain ⟨u2, j2, e2⟩ := go 2; obtain ⟨u3, j3, e3⟩ := go 3; obtain ⟨u4, j4, e4⟩ := go 4
  have w1 : u1 = .keep := elemDet (by rfl) j1
  have w2 : u2 = .drop := elemDet (by rfl) j2
  have w3 : u3 = .skip := elemDet (by rfl) j3
  have w4 : u4 = .stop escape := elemDet (by rfl) j4
  subst w1 w2 w3 w4
  have t : startElT p = true := by
    unfold startElT
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨by dsimp only at e1; rw [e1]; decide +kernel, by dsimp only at e4; rw [e4]; decide +kernel⟩, by rw [(L (oF (always 2)) (always 2) sL 1 rfl).1 (by decide +kernel)]; decide +kernel⟩, ?_⟩, ?_⟩
    · obtain ⟨k, k', R, _, h⟩ := e2
      rw [h]; split <;> rfl
    · obtain ⟨k, k', R, _, h⟩ := e3
      rw [h]; split <;> rfl
  rw [h] at t; cases t
/-- the document element is asked for too -/
theorem startEl_wrong1 : ¬ElemStartLaw fun o e s => finStart o e { s with doc := 4 } := startEl_ok (by decide +kernel)
/-- an element that is skipped goes with what is in it -/
theorem startEl_wrong2 : ¬ElemStartLaw fun o e s => match o.flt with
    | some f => finStart { o with flt := some { f with start := fun h n => match f.start h n with | .ret 3 => .ret 2 | a => a } } e s
    | none => finStart o e s := startEl_ok (by decide +kernel)
/-- the current node stays the element that has gone -/
theorem startEl_wrong3 : ¬ElemStartLaw fun o e s => match finStart o e s with | (r, t) => (r, { t with cur := s.cur.map (· + 1) }) := startEl_ok (by decide +kernel)
/-- the texts and comments in an element that is left out still come -/
theorem startEl_wrong4 : ¬ElemStartLaw fun o e s => match finStart o e s with | (r, t) => (r, { t with pi := s.pi, com := s.com, chars := s.chars, cds := s.cds }) := startEl_ok (by decide +kernel)
/-- the end tag, for `<a>` in `<r>` when it is kept or the filter interrupts, and for `<r>`; and with a DTD that gives `<a>` element content, for `<a><!--c--> </a>` -/
def endElT (p : Opt → Nat → B → S) : Bool := oneT (p (oF (always 1)) 2 sL) none [2] && oneT (p (oF (always 4)) 2 sL) (some escape) [2] && oneT (p (oF (always 2)) 1 { sL with cur := some 0 }) none [2] &&
  (let s := (p { oF (always 1) with white := false } 2 sW).2; (s.h.nd 2).kids == [4] && (s.h.nd 1).kids == [2])
where sW : B := { sL with h := heap (hL.set 3 { ty := 3, name := cs "#text", data := cs " ", parent := some 2, next := some 4, doc := some 0 }), info := [(cs "a", { model := some 6 })] }
theorem goodW : Good endElT.sW.h := good_heap (hL.set 3 { ty := 3, name := cs "#text", data := cs " ", parent := some 2, next := some 4, doc := some 0 }) (by decide +kernel)
theorem endEl_ok {p : Opt → Nat → B → S} (h : endElT p = false) : ¬ElemEndLaw p := fun L => by
  have hd : docElem sL.h sL.doc ≠ some 2 := by decide +kernel
  have kid : ∀ k ∈ (sL.h.nd 2).kids, (sL.h.nd k).ty ∈ childTypes 1 ∧ (sL.h.nd k).ty ≠ 11 := by decide +kernel
  have same : ∀ {o : Opt} {g : H} {e : Nat}, o.white = true → Whites o [] sL.h g e → (g.nd e).kids = (sL.h.nd e).kids := fun hw W => by
    rcases W.kids with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h
    · rw [hw] at h; cases h
  have go := fun v : Int => L (oF (always v)) (always v) sL 2 rfl rfl goodL rfl (by decide +kernel)
  have k1 : ∀ {o : Opt} {g : H}, Whites o [] sL.h g 2 → (g.nd 1).kids = [2] := fun W => (lk_f (W.lk_ 1 (by decide))).2.2.2.2.2.2.2.1
  have ty : ∀ {o : Opt} {g : H}, Whites o [] sL.h g 2 → (g.nd 2).ty = 1 := fun W => (lk_f (lk_norm W.self)).1
  have t : endElT p = true := by
    unfold endElT
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨g, W, _, w⟩ := go 1
      obtain ⟨u, j, e⟩ := w hd 1 rfl rfl rfl (by decide +kernel) (by decide) (by decide +kernel) kid
      have : u = .keep := elemDet (ty W) j
      subst this; dsimp only at e; rw [e]; simp [oneT, errIs, k1 W, sL]
    · obtain ⟨g, W, _, w⟩ := go 4
      obtain ⟨u, j, e⟩ := w hd 1 rfl rfl rfl (by decide +kernel) (by decide) (by decide +kernel) kid
      have : u = .stop escape := elemDet (ty W) j
      subst this; dsimp only at e; rw [e]; simp [oneT, errIs, k1 W, sL]
    · obtain ⟨g, W, w, _⟩ := L (oF (always 2)) (always 2) { sL with cur := some 0 } 1 rfl rfl goodL rfl (by decide +kernel)
      have k2 : (g.nd 1).kids = [2] := by rcases W.kids with ⟨h, _⟩ | ⟨_, h, _⟩; exact h; cases h
      rw [w (by decide +kernel) (by decide)]; simp [oneT, errIs, k2, sL]
    · obtain ⟨g, W, _, w⟩ := L { oF (always 1) with white := false } (always 1) endElT.sW 2 rfl rfl goodW rfl (by decide +kernel)
      obtain ⟨u, j, e⟩ := w (by decide +kernel) 1 rfl rfl rfl (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      have : u = .keep := elemDet ((lk_f (lk_norm W.self)).1) j
      subst this; dsimp only at e; rw [e]
      have a : (g.nd 1).kids = [2] := (lk_f (W.lk_ 1 (by decide))).2.2.2.2.2.2.2.1
      have b : (g.nd 2).kids = [4] := by
        rcases W.kids with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd ⟨rfl, _, 6, rfl, rfl, by decide, by decide⟩ h
        · rw [h]; decide +kernel
      simp [a, b]
  rw [h] at t; cases t
/-- the filter is not asked -/
theorem endEl_wrong1 : ¬ElemEndLaw fun o => finEnd { o with flt := none } := endEl_ok (by decide +kernel)
/-- the document element is asked for too -/
theorem endEl_wrong2 : ¬ElemEndLaw fun o e s => finEnd o e { s with doc := 4 } := endEl_ok (by decide +kernel)
/-- the white text stays when there is a filter -/
theorem endEl_wrong3 : ¬ElemEndLaw fun o => finEnd { o with white := true } := endEl_ok (by decide +kernel)
/-- interrupt takes the element away -/
theorem endEl_wrong4 : ¬ElemEndLaw fun o e s => match o.flt with
    | some f => finEnd { o with flt := some { f with acc := fun h n => match f.acc h n with | .ret 4 => .ret 2 | a => a } } e s
    | none => finEnd o e s := endEl_ok (by decide +kernel)

/-! ### The DOCTYPE -/
def dX : Dtd := ⟨cs "r", none, none, some [], []⟩
def s9 : B := { h := heap [{ ty := 9, name := cs "#document" }], doc := 0, cur := some 0 }
def dtT (p : Opt → Ev → B → S) (v : Int) (dt : Option Nat) (ent : Bool) (out : Option E) : Bool :=
  let (r, s) := p (oF (always v)) (.startDt (cs "r") none none true) s9
  errIs r out && (s.h.nd 0).doctype == dt && (s.h.nd 0).kids == dt.toList && s.ent == ent && s.nota == ent
theorem dtT_ok {p : Opt → Ev → B → S} (v : Int) (dt : Option Nat) (ent : Bool) (out : Option E)
    (hv : (match verdictOf "acceptNode" (.ret v) with | .keep => (some 1, true, none) | .drop | .skip => (none, false, none) | .stop e => (some 1, true, some e)) = (dt, ent, out)) (h : dtT p v dt ent out = false) : ¬DtFltLaw p := fun L => by
  obtain ⟨g, u, A, e⟩ := L (oF (always v)) (always v) s9 dX rfl (by decide) (good_heap _ (by decide +kernel)) rfl (by decide +kernel)
  obtain ⟨j, e⟩ := e
  have kn : (g.nd 0).kids = [1] := A.kids
  have tn : (g.nd 1).ty = 10 := (lk_f (A.lk_ 1 (by decide))).1
  have ju := judged_eq j
  unfold judge1 at ju
  rw [show ((g.upd s9.doc fun x => { x with doctype := some s9.h.top }).nd s9.h.top).ty = 10 from tn, if_pos (by exact (by decide : all.testBit 9 = true))] at ju
  have ju : verdictOf "acceptNode" (.ret v) = u := ju
  rw [ju] at hv
  unfold dtT at h
  have e : p (oF (always v)) (.startDt (cs "r") none none true) s9 = _ := e
  rw [e] at h
  cases u <;> simp only [Prod.mk.injEq] at hv <;> obtain ⟨rfl, rfl, rfl⟩ := hv <;> simp [errIs, dtOpen, dX, s9, upd_nd, kn, heap] at h
/-- the filter is not asked -/
theorem dt_wrong1 : ¬DtFltLaw fun o => on { o with flt := none } := dtT_ok 2 _ _ _ rfl (by decide +kernel)
/-- the entities of a DOCTYPE that has gone still come -/
theorem dt_wrong2 : ¬DtFltLaw fun o e s => match on o e s with | (r, t) => (r, { t with ent := s.ent, nota := s.nota }) := dtT_ok 2 _ _ _ rfl (by decide +kernel)
/-- skip keeps the DOCTYPE -/
theorem dt_wrong3 : ¬DtFltLaw fun o e s => match o.flt with
    | some f => on { o with flt := some { f with acc := fun h n => match f.acc h n with | .ret 3 => .ret 1 | a => a } } e s
    | none => on o e s := dtT_ok 3 _ _ _ rfl (by decide +kernel)

/-! ### The questions to an ElementInfo -/
def iX : EI := ⟨{ attrs := [(cs "x", cs "ID", none, true), (cs "x", cs "CDATA", none, false), (cs "y", cs "(a|b)", none, false), (cs "z", cs "NOTATION(n)", none, false)], model := some 6 }, cs "a"⟩
theorem declX : Declared (cs "x") iX.info.attrs (some (cs "ID")) := .first [] _ _ _ _ rfl fun _ h => by cases h
theorem declY : Declared (cs "y") iX.info.attrs (some (cs "(a|b)")) := .first [(cs "x", cs "ID", none, true), (cs "x", cs "CDATA", none, false)] [(cs "z", cs "NOTATION(n)", none, false)] _ _ _ rfl (by decide)
theorem declZ : Declared (cs "z") iX.info.attrs (some (cs "NOTATION(n)")) := .first [(cs "x", cs "ID", none, true), (cs "x", cs "CDATA", none, false), (cs "y", cs "(a|b)", none, false)] [] _ _ _ rfl (by decide)
def okIs (r : Except E Ty) (t : Option Ty) : Bool := match r, t with | .ok a, some b => a == b | .error _, none => true | _, _ => false
theorem info_wrong {gt gn id_ idn} (h : okIs (gt iX (cs "x")) (some (some (cs "id"))) = false ∨ okIs (gt iX (cs "y")) (some (some (cs "enumeration"))) = false ∨ okIs (gt iX (cs "z")) none = false ∨ id_ iX (.name (cs "x")) = false ∨ id_ iX (.name (cs "y")) = true ∨ idn iX none (cs "a") none (cs "x") = true) : ¬AttrTypeLaw gt gn id_ idn := fun L => by
  obtain ⟨_, x⟩ := L iX (cs "x"); obtain ⟨_, y⟩ := L iX (cs "y"); obtain ⟨_, z⟩ := L iX (cs "z")
  have x := x _ declX; have y := y _ declY; have z := z _ declZ
  rcases h with h | h | h | h | h | h
  · rw [(x.2.1 _ rfl).2.1 (cs "id") (by decide)] at h; revert h; decide
  · rw [(y.2.1 _ rfl).2.2.1 (cs "a|b)") (by decide)] at h; revert h; decide
  · rw [(z.2.1 _ rfl).2.2.2 (cs "(n)") (by decide)] at h; revert h; decide
  · rw [(x.2.1 _ rfl).1.2 rfl] at h; cases h
  · exact absurd ((y.2.1 _ rfl).1.1 h) (by decide)
  · rw [(x.2.2 none (cs "a") none).2] at h; cases h
/-- the last declaration counts -/
theorem info_wrong1 : ¬AttrTypeLaw (fun i a => attrType a i.info.attrs.reverse) EI.getAttributeTypeNS EI.isId EI.isIdNS := info_wrong (.inl (by decide +kernel))
/-- a notation type has no type -/
theorem info_wrong2 : ¬AttrTypeLaw (fun i a => match i.getAttributeType a with | .error _ => .ok none | r => r) EI.getAttributeTypeNS EI.isId EI.isIdNS := info_wrong (.inr (.inr (.inl (by decide +kernel))))
/-- any declared attribute is an id -/
theorem info_wrong3 : ¬AttrTypeLaw EI.getAttributeType EI.getAttributeTypeNS (fun i a => match a with | .name a => i.info.attrs.any fun p => p.1 == a | _ => false) EI.isIdNS := info_wrong (.inr (.inr (.inr (.inr (.inl (by decide +kernel))))))
/-- `isIdNS` looks at the local name -/
theorem info_wrong4 : ¬AttrTypeLaw EI.getAttributeType EI.getAttributeTypeNS EI.isId (fun i _ _ _ a => i.isId (.name a)) := info_wrong (.inr (.inr (.inr (.inr (.inr (by decide +kernel))))))
/-- EMPTY is no element content -/
theorem elem_wrong1 : ¬InfoLaw (fun i => i.isElementContent && !i.isEmpty) EI.isEmpty EI.init EI.getstate EI.setstate := fun L => by
  have := (L.1 ⟨{ attrs := [], model := some 1 }, []⟩).1.2 ⟨1, rfl, by decide, by decide⟩
  revert this; decide
/-- without a declaration, any content -/
theorem elem_wrong2 : ¬InfoLaw (fun i => i.info.model != some 2 && i.info.model != some 3) EI.isEmpty EI.init EI.getstate EI.setstate := fun L => by
  obtain ⟨t, h, _⟩ := (L.1 ⟨{ attrs := [], model := none }, []⟩).1.1 (by decide)
  cases h
/-- a new state does not take the tag name over -/
theorem elem_wrong3 : ¬InfoLaw EI.isElementContent EI.isEmpty EI.init EI.getstate (fun j s => { EI.setstate j s with tag := j.tag }) := fun L => by
  have := L.2.2.1 ⟨{ attrs := [], model := none }, [1]⟩ ⟨{ attrs := [], model := none }, [2]⟩
  revert this; decide

/-! ### `_parse_ns_name` -/
/-- `u n p` -/
def nsT (p : T → Except E (T × T × Option T × T)) : Bool :=
  (match p (cs "u n p") with | .ok r => r == (cs "u", cs "n", some (cs "p"), cs "p:n") | .error _ => false) && (match p (cs "u n") with | .ok r => r == (cs "u", cs "n", none, cs "n") | .error _ => false)
theorem nsT_ok {p : T → Except E (T × T × Option T × T)} (h : nsT p = false) : ¬NsNameLaw p := fun L => by
  have a := (L [cs "u", cs "n", cs "p"] (by decide) (by decide)).2.1 _ _ _ rfl
  have b := (L [cs "u", cs "n"] (by decide) (by decide)).1 _ _ rfl
  unfold nsT at h
  rw [show cs "u n p" = spaced [cs "u", cs "n", cs "p"] from rfl, show cs "u n" = spaced [cs "u", cs "n"] from rfl, a, b] at h
  revert h; decide
/-- the prefix is taken for the local name -/
theorem ns_wrong1 : ¬NsNameLaw fun n => (nsName n).map fun (u, l, p, q) => match p with | some x => (u, x, some l, q) | none => (u, l, p, q) := nsT_ok (by decide +kernel)
/-- the name is the local name always -/
theorem ns_wrong2 : ¬NsNameLaw fun n => (nsName n).map fun (u, l, p, _) => (u, l, p, l) := nsT_ok (by decide +kernel)
/-- no prefix is the empty text -/
theorem ns_wrong3 : ¬NsNameLaw fun n => (nsName n).map fun (u, l, p, q) => (u, l, some (p.getD []), q) := nsT_ok (by decide +kernel)

/-! ### `_getDeclarations` -/
/-- `<!NOTATION n SYSTEM "s">` and an unparsed entity -/
def dN : Decl := { name := cs "n", pub := none, sys := some (cs "s") }
def dE : Decl := { name := cs "e", pub := none, sys := some (cs "f"), nota := some (cs "n") }
def declText : T := cs "<!NOTATION n SYSTEM \"s\">\n  <!ENTITY e SYSTEM \"f\" NOTATION n>"
theorem declText_ok {p : Ctx → Except E T} (h : (match p (.node (some ([dE], [dN]))) with | .ok t => t == declText | .error _ => false) = false) : ¬DeclTextLaw p := fun L => by
  rcases L.2.2 [dE] [dN] with ⟨⟨d, hd, b⟩, _⟩ | ⟨a, b, A, B, e⟩
  · rcases List.mem_cons.1 hd with rfl | hd
    · rcases b.2.1 with h | h <;> revert h <;> decide
    · cases hd
  · rw [e] at h
    cases A with | cons a1 a2 => ?_
    cases a2; cases B with | cons b1 b2 => ?_
    cases b2
    cases a1 with
    | pub p h1 h2 => cases h1
    | sys _ =>
      cases b1 with
      | pub p n h1 h2 => cases h1
      | value v n _ h1 => rcases h1 with h1 | h1 <;> revert h1 <;> decide
      | sys y n _ h1 _ h2 =>
        cases h1
        rcases h2 with ⟨h2, _⟩ | ⟨m, h2, _, rfl⟩
        · rcases h2 with h2 | h2 <;> revert h2 <;> decide
        · cases h2; revert h; decide +kernel
/-- the entities come first -/
theorem decl_wrong1 : ¬DeclTextLaw fun c => match c with | .node (some (e, n)) => (match entLoop e [], notaLoop n [] with | .ok a, b => .ok (a ++ cs "\n  " ++ b) | .error x, _ => .error x) | c => getDeclarations c := declText_ok (by decide +kernel)
/-- the notation of an entity is left out -/
theorem decl_wrong2 : ¬DeclTextLaw fun c => match c with | .node (some (e, n)) => getDeclarations (.node (some (e.map fun d => { d with nota := none }, n))) | c => getDeclarations c := declText_ok (by decide +kernel)
/-- the notations are left out -/
theorem decl_wrong3 : ¬DeclTextLaw fun c => match c with | .node (some (e, _)) => getDeclarations (.node (some (e, []))) | c => getDeclarations c := declText_ok (by decide +kernel)

/-! ### What is not so -/
/-- Every document is built. Not with two ELEMENT declarations for one name. -/
def AllBuilt (p : Opt → List Ev → List XEv → B → Except E Got × B) : Prop := ∀ (o : Opt) (D : Dc), o.flt = none → Misc D.before → CtOk o D.after → ∃ r, (p o D.evs D.xevs (new o h0)).1 = .ok r
theorem allBuilt_refuted : ¬AllBuilt parseString := fun L => by
  obtain ⟨n, h⟩ := L {} docT rfl trivial (docT_ok _)
  obtain ⟨s, e, _⟩ := (docLaw_proven {} docT (new {} h0) rfl (newLaw_proven {} h0 good_h0).1 trivial (docT_ok _)).2 ⟨cs "a", by decide +kernel⟩
  rw [e] at h; cases h
/-- A filter may answer skip for any node: the builder goes on. Not for an entity with a value. -/
def SkipWorks (p : Opt → Ev → B → S) : Prop := ∀ (s : B) (d : Decl), s.ent = true → hasDt s = true → (p (oF (always 3)) (.entity d.name false d.value d.sys d.pub d.nota) s).1 = .ok ()
theorem skipWorks_refuted : ¬SkipWorks on := fun L => by
  have := L sD eV rfl rfl
  have h : errIs (on (oF (always 3)) (.entity eV.name false eV.value eV.sys eV.pub eV.nota) sD).1 none = false := by decide +kernel
  rw [this] at h; cases h
/-- The declarations can be asked for with any context. Not with the Document. -/
def AnyContext (p : Ctx → Except E T) : Prop := ∀ c, (∀ e n, c = .node (some (e, n)) → e = []) → ∃ t, p c = .ok t
theorem anyContext_refuted : ¬AnyContext getDeclarations := fun L => by
  obtain ⟨t, h⟩ := L .document fun _ _ h => by cases h
  cases h

/-- A builder that has been used gives what a new one gives. Not with whitespace_in_element_content off, after a document without a DTD: the white text stays. -/
def ReusedSame (p : Opt → List Ev → List XEv → B → Except E Got × B) : Prop := ∀ (o : Opt) (D₁ D : Dc), o.flt = none → Misc D₁.before → CtOk o D₁.after → ¬Twice D₁.decls → Misc D.before → CtOk o D.after → ¬Twice D.decls →
  let s := (p o D₁.evs D₁.xevs (new o h0)).2
  ∃ r t, p o D.evs D.xevs s = (.ok r, t) ∧ DocBuilt o D s t r
/-- `<r/>`, and `<!DOCTYPE r [<!ELEMENT r EMPTY>]><r> </r>` -/
def docP : Dc := { decl := none, before := .nil, dt := none, after := .el (nm "r") [] [] .nil .nil }
def docW : Dc := { decl := none, before := .nil, dt := some ⟨cs "r", none, none, some [.elem (cs "r") 1], [cs "<!ELEMENT r EMPTY>"]⟩, after := .el (nm "r") [] [] (.text (cs " ") .nil) .nil }
theorem reusedSame_refuted : ¬ReusedSame parseString := fun L => by
  have k1 : CtOk optX docP.after := ⟨fun _ => by decide, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), by decide +kernel, by decide +kernel, trivial, trivial⟩
  have k2 : CtOk optX docW.after := ⟨fun _ => by decide, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), by decide +kernel, by decide +kernel, trivial, trivial⟩
  have n1 : ¬Twice docP.decls := fun ⟨q, h⟩ => by simp [docP, Dc.decls, modelsFor] at h
  have n2 : ¬Twice docW.decls := fun ⟨q, h⟩ => by by_cases e : cs "r" = q <;> simp [docW, Dc.decls, modelsFor, e] at h
  obtain ⟨r, t, e, Q⟩ := L optX docP docW rfl trivial k1 n1 trivial k2 n2
  obtain ⟨l1, l2, dn, q1, q2, q3, _, q5⟩ := Q.tree
  have q2 : Desc _ _ _ _ l1 .nil := q2
  cases q2
  cases dn with
  | none => exact q5.elim
  | some n =>
    rw [treeC_eq (onlyE_ok Q.info), show treeC optX (onlyE docW.decls) none docW.after = .el (cs "r") none none [] .nil .nil by decide +kernel] at q3
    have h1 := read_ok q3 3 (by decide)
    have h2 : l2 = (t.h.nd (parseString optX docP.evs docP.xevs (new optX h0)).2.doc).kids.drop 1 := by rw [q1]; rfl
    have h3 : t = (parseString optX docW.evs docW.xevs (parseString optX docP.evs docP.xevs (new optX h0)).2).2 := (congrArg Prod.snd e).symm
    rw [h2, h3] at h1
    revert h1; decide +kernel

/-! ### The start tag with a filter -/
/-- `<r>` is open: the Document 0 and the element 1 -/
def sE : B := { h := heap [{ ty := 9, name := cs "#document", kids := [1] }, { ty := 1, name := cs "r", parent := some 0, doc := some 0 }], doc := 0, cur := some 1, first := false }
theorem okE (v : Int) : Ok 2 (oF (always v)) sE 1 :=
  ⟨rfl, by decide, good_heap _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), fun x h1 h2 => by have : x < 2 := h2; omega⟩
abbrev PE := Opt → T → List (T × T) → B → S
/-- `<a i="v">` in `<r>` -/
theorem elT {p : PE} (L : ElStartLaw p) (v : Int) : ∃ s1, Enter 2 (oF (always v)) sE s1 1 (.plain (cs "a")) [(cs "i", cs "v", none, none, false)] ∧ ∃ u, u = verdictOf "startContainer" (.ret v) ∧ match u with
    | .keep => p (oF (always v)) (cs "a") [(cs "i", cs "v")] sE = (.ok (), s1)
    | .stop x => p (oF (always v)) (cs "a") [(cs "i", cs "v")] sE = (.error x, s1)
    | _ => True := by
  obtain ⟨s1, E1, e1, _, h⟩ := L 2 (oF (always v)) (always v) sE 1 (.plain (cs "a")) [(.plain (cs "i"), cs "v")] rfl rfl (okE v) (fun h => by cases h) (fun a h => by rw [List.mem_singleton] at h; subst h; exact fun h => by cases h) (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
  have k : (s1.h.nd 0).kids = [1] := by have := E1.pre.lk_ 0 (by decide) (by decide); exact (lk_f this).2.2.2.2.2.2.2.1
  have ty : (s1.h.nd 1).ty = 1 := (lk_f (lk_norm E1.pre.self)).1
  have d : docElem s1.h s1.doc ≠ some 2 := by
    rw [E1.pre.same.doc]; show docElem s1.h 0 ≠ _
    unfold docElem; rw [k]; simp [ty]
  obtain ⟨u, j, r⟩ := h d rfl
  refine ⟨s1, E1, u, always_judged (.inr (.inr E1.ty)) j, ?_⟩
  cases u <;> first | trivial | exact r
/-- the last two lines are missing: the filter is not asked -/
theorem elStart_wrong1 : ¬ElStartLaw fun o n l s => el0 { o with flt := none } n l s := fun L => by
  obtain ⟨s1, _, u, h, r⟩ := elT L 4
  rw [show verdictOf "startContainer" (.ret 4) = .stop escape by rfl] at h; subst h
  have := congrArg Prod.fst r; change _ = Except.error escape at this; revert this; decide +kernel
/-- the attributes are dropped -/
theorem elStart_wrong2 : ¬ElStartLaw fun o n _ s => el0 o n [] s := fun L => by
  obtain ⟨s1, E1, u, h, r⟩ := elT L 1
  rw [show verdictOf "startContainer" (.ret 1) = .keep by rfl] at h; subst h
  obtain ⟨la, a1, a2⟩ := E1.att
  have h1 : attrsOf s1.h 2 = [] := by rw [show s1 = (Except.ok (), s1).2 from rfl, ← r]; decide +kernel
  have h2 : attrsOf s1.h 2 = _ := a1.names_
  rw [h1] at h2
  cases la with
  | nil => cases a2
  | cons a l => cases h2
/-- the current node stays the parent -/
theorem elStart_wrong3 : ¬ElStartLaw fun o n l s => match el0 o n l s with | (r, t) => (r, { t with cur := s.cur }) := fun L => by
  obtain ⟨s1, E1, u, h, r⟩ := elT L 1
  rw [show verdictOf "startContainer" (.ret 1) = .keep by rfl] at h; subst h
  have h1 := E1.ok.cur
  rw [show s1 = (Except.ok (), s1).2 from rfl, ← r] at h1; revert h1; decide +kernel
/-- an exception of the filter is dropped -/
theorem elStart_wrong4 : ¬ElStartLaw fun o n l s => match el0 o n l s with | (_, t) => (.ok (), t) := fun L => by
  obtain ⟨s1, _, u, h, r⟩ := elT L 4
  rw [show verdictOf "startContainer" (.ret 4) = .stop escape by rfl] at h; subst h
  have := congrArg Prod.fst r; change _ = Except.error escape at this; revert this; decide +kernel

/-! ### `parseString` of the module (:916-924) -/
/-- The heap is what is left; the builder goes. -/
def parseStringM (ns : Bool) (evs : List Ev) (xs : List XEv) (h : H) : Except E Got × H :=
  let (r, s) := if ns = true then parseString { ns := true } evs xs (new { ns := true } h) else parseString { ns := false } evs xs (new { ns := false } h)
  (r, s.h)
/-- With `namespaces` the builder is ExpatBuilderNS, else ExpatBuilder, each new and with the default options: the document of the law, and it is new. -/
def ParseStringLaw (p : Bool → List Ev → List XEv → H → Except E Got × H) : Prop := ∀ (b : Bool) (D : Dc) (h : H), Good h → Misc D.before → CtOk { ns := b } D.after →
  (¬Twice D.decls → ∃ r s t, p b D.evs D.xevs h = (.ok r, t.h) ∧ r.doc = h.top ∧ s.doc = h.top ∧ s.h.top = h.top + 1 ∧ (∀ y < h.top, s.h.nd y = h.nd y) ∧ DocBuilt { ns := b } D s t r) ∧
  (Twice D.decls → ∃ g, p b D.evs D.xevs h = (.error ⟨"AssertionError", []⟩, g) ∧ ∀ y < h.top, norm (g.nd y) = norm (h.nd y))
theorem parseStringLaw_proven : ParseStringLaw parseStringM := fun b D h g m k => by
  obtain ⟨N1, N2, N3, N4, N5⟩ := newLaw_proven { ns := b } h g
  have := docLaw_proven { ns := b } D (new { ns := b } h) rfl N1 m k
  rw [show ({ ns := b } : Opt).used (new { ns := b } h) = { ns := b } by unfold Opt.used; rw [if_neg (by rw [N5]; decide)]] at this
  have e : ∀ x, parseString { ns := b } D.evs D.xevs (new { ns := b } h) = x → parseStringM b D.evs D.xevs h = (x.1, x.2.h) := fun x hx => by rw [← hx]; cases b <;> rfl
  refine ⟨fun nt => ?_, fun tw => ?_⟩
  · obtain ⟨r, t, q1, q2, q3⟩ := this.1 nt
    exact ⟨r, _, t, e _ q1, q2.doc.trans N2, N2, N3, N4, q2⟩
  · obtain ⟨t, q1, _, _, q4⟩ := this.2 tw
    exact ⟨t.h, e _ q1, fun y hy => (q4 y (by omega) (by omega)).trans (by rw [N4 y hy])⟩

/-! ### A URI with a space -/
/-- With namespaces, a start tag in a state without crutches whose name has a URI with a space (four parts or more): ValueError with the name in it. No node is made, and the declarations wait on; only the first start tag still counts as seen. -/
def SpaceLaw (p : Opt → Ev → B → S) : Prop := ∀ (o : Opt) (l : List T) (a : List (T × T)) (s : B), o.ns = true → s.crut = [] → (∀ x ∈ l, 32 ∉ x) → 4 ≤ l.length →
  ∃ t, p o (.start (spaced l) a) s = (.error ⟨"ValueError", [.s (cs "Unsupported syntax: spaces in URIs not supported: " ++ UnicodeObj.unicodeRepr (spaced l))]⟩, t) ∧ t = { s with first := false, finE := t.finE }
theorem spaceLaw_proven : SpaceLaw on := by
  intro o l a s ho hc hl h4
  have m : 32 ∈ spaced l := by
    match l, h4 with
    | x :: y :: r, _ => exact List.mem_append_right _ (.head _)
  have e := (nsNameLaw_proven l hl (by omega)).2.2 h4
  show ∃ t, onStart o (spaced l) a s.crut s = _ ∧ _
  rw [hc]; unfold onStart elBase; dsimp only
  rw [if_pos ho]; unfold elN; rw [if_pos m, e]
  refine ⟨_, rfl, ?_⟩
  cases s with | mk => simp only at hc; subst hc; rename_i f _ _ _ _ _ _ _ _ _ _; dsimp only; split
                       · rfl
                       · rename_i h; simp only [Bool.not_eq_true] at h; subst h; rfl
/-- the name is taken as it is -/
theorem space_wrong1 : ¬SpaceLaw fun o e s => match e with | .start n a => if (nsName n).toOption.isNone then on { o with ns := false } (.start n a) s else on o e s | _ => on o e s := fun L => by
  obtain ⟨t, h, _⟩ := L {} [cs "u", cs "v", cs "w", cs "x"] [] (new {} h0) rfl rfl (by decide) (by decide)
  have := congrArg (fun r : S => r.1.toOption.isNone) h
  revert this; dsimp only; decide +kernel
/-- the element is in the tree before the error -/
theorem space_wrong2 : ¬SpaceLaw fun o e s => match on o e s with | (.error x, t) => (.error x, (onCom o (cs "x") t).2) | r => r := fun L => by
  obtain ⟨t, h, h'⟩ := L {} [cs "u", cs "v", cs "w", cs "x"] [] (new {} h0) rfl rfl (by decide) (by decide)
  have h1 := congrArg (fun r : S => r.2.h.top) h
  have h2 := congrArg (fun r : B => r.h.top) h'
  dsimp only at h1 h2; rw [h2] at h1
  revert h1; decide +kernel

/-! ### Together -/
def FilterHere : Prop := StartLaw ctlStart ∧ AcceptLaw ctlAccept
theorem filterHere : FilterHere := ⟨startLaw_proven, acceptLaw_proven⟩
def ElemFltHere : Prop := ElemStartLaw finStart ∧ ElemEndLaw finEnd ∧ RejectLaw run
theorem elemFltHere : ElemFltHere := ⟨elemStartLaw_proven, elemEndLaw_proven, rejectLaw_proven⟩
def NodeFltHere : Prop := LeafLaw on ∧ DtFltLaw on ∧ EntFltLaw on ∧ NotaFltLaw on
theorem nodeFltHere : NodeFltHere := ⟨leafLaw_proven, dtFltLaw_proven, entFltLaw_proven, notaFltLaw_proven⟩
def InfoHere : Prop := AttrTypeLaw EI.getAttributeType EI.getAttributeTypeNS EI.isId EI.isIdNS ∧ InfoLaw EI.isElementContent EI.isEmpty EI.init EI.getstate EI.setstate
theorem infoHere : InfoHere := ⟨attrTypeLaw_proven, infoLaw_proven⟩
def DocHere : Prop := DocLaw parseString ∧ ParseStringLaw parseStringM ∧ SpaceLaw on ∧ ElStartLaw el0
theorem docHere : DocHere := ⟨docLaw_proven, parseStringLaw_proven, spaceLaw_proven, elStartLaw_proven⟩
def SubsetHere : Prop := ExtractLaw extract
theorem subsetHere : SubsetHere := extractLaw_proven
def LifeHere : Prop := NewLaw new ∧ ResetLaw reset initNs ∧ StopLaw parseString
theorem lifeHere : LifeHere := ⟨newLaw_proven, resetLaw_proven, stopLaw_proven⟩
def ReusedHere : Prop := ReusedSame parseString
theorem reusedHere_refuted : ¬ReusedHere := reusedSame_refuted
def NsNameHere : Prop := NsNameLaw nsName
theorem nsNameHere : NsNameHere := nsNameLaw_proven
def DeclsHere : Prop := DeclTextLaw getDeclarations
theorem declsHere : DeclsHere := declTextLaw_proven
def NotationsHere : Prop := NotationsKept on
theorem notationsHere_refuted : ¬NotationsHere := notationsKept_refuted
def StartAskedHere : Prop := StartAsked parseString
theorem startAskedHere_refuted : ¬StartAskedHere := startAsked_refuted
def AllBuiltHere : Prop := AllBuilt parseString
theorem allBuiltHere_refuted : ¬AllBuiltHere := allBuilt_refuted
def SkipHere : Prop := SkipWorks on
theorem skipHere_refuted : ¬SkipHere := skipWorks_refuted
def ContextHere : Prop := AnyContext getDeclarations
theorem contextHere_refuted : ¬ContextHere := anyContext_refuted
def TypeHere : Prop := TypeKnown EI.getAttributeType
theorem typeHere_refuted : ¬TypeHere := typeKnown_refuted
end PyLean.TextLibs.Dom.Xb
