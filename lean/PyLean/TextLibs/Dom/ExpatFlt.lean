import PyLean.TextLibs.Dom.ExpatDoc

/-!
What the user's filter does to the builder: each handler that shows a node to the filter, for each answer, on the heap; and the Rejecter, which stands in for the handlers inside an element that is left out.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### The answers -/
/-- What is to be done with the node: keep it, leave it out, leave it out but not what is below it, or raise -/
inductive Verdict | keep | drop | skip | stop (e : E)
  deriving DecidableEq
/-- The bit for this node type is set in `whatToShow`. -/
abbrev Shown (f : Flt) (ty : Nat) : Prop := f.show_.testBit (ty - 1) = true
/-- The table of the answers of the method `w` -/
inductive Says (w : String) : Act → Verdict → Prop
  | accept : Says w (.ret 1) .keep
  | reject : Says w (.ret 2) .drop
  | skip : Says w (.ret 3) .skip
  | interrupt : Says w (.ret 4) (.stop escape)
  | long (v : Int) : v < 1 ∨ 4 < v → Long v → Says w (.ret v) (.stop ⟨"ValueError", [.s (cs limitMsg)]⟩)
  | other (v : Int) : v < 1 ∨ 4 < v → ¬Long v → Says w (.ret v) (.stop ⟨"ValueError", [.s (cs (w ++ "() returned illegal value: " ++ toString v))]⟩)
  | raises (e : E) : Says w (.exc e) (.stop e)
/-- The verdict on n: a node that is not to be shown is kept, and the method is not asked. -/
def Judged (f : Flt) (w : String) (m : H → Nat → Act) (h : H) (n : Nat) (v : Verdict) : Prop := if Shown f (h.nd n).ty then Says w (m h n) v else v = .keep

theorem mask_iff (f : Flt) (ty : Nat) : f.show_ &&& mask ty ≠ 0 ↔ Shown f ty := by
  unfold Shown mask
  generalize ty - 1 = i
  cases h : f.show_.testBit i with
  | true =>
    refine ⟨fun _ => rfl, fun _ h0 => ?_⟩
    have := congrArg (fun x : Nat => x.testBit i) h0
    simp [Nat.testBit_and, h, Nat.testBit_two_pow] at this
  | false =>
    refine ⟨fun h0 => absurd (Nat.eq_of_testBit_eq fun j => ?_) h0, fun h => by cases h⟩
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj; simp [h]
    · simp [hj]
theorem illegal_long {w : String} {v : Int} (h : Long v) : illegal w v = ⟨"ValueError", [.s (cs limitMsg)]⟩ := if_pos h
theorem illegal_short {w : String} {v : Int} (h : ¬Long v) : illegal w v = ⟨"ValueError", [.s (cs (w ++ "() returned illegal value: " ++ toString v))]⟩ := if_neg h
theorem says_total (w : String) : ∀ a, ∃ v, Says w a v
  | .exc e => ⟨_, .raises e⟩
  | .ret v => by
    by_cases h1 : v = 1; · subst h1; exact ⟨_, .accept⟩
    by_cases h2 : v = 2; · subst h2; exact ⟨_, .reject⟩
    by_cases h3 : v = 3; · subst h3; exact ⟨_, .skip⟩
    by_cases h4 : v = 4; · subst h4; exact ⟨_, .interrupt⟩
    by_cases h5 : Long v
    · exact ⟨_, .long v (by omega) h5⟩
    · exact ⟨_, .other v (by omega) h5⟩
/-- `startContainer` of the controller gives 1, 2 or 3 for the three verdicts, or raises. -/
def Verdict.code : Verdict → Except E Int | .keep => .ok 1 | .drop => .ok 2 | .skip => .ok 3 | .stop e => .error e
def StartLaw (p : Flt → Nat → H → Except E Int) : Prop := ∀ (f : Flt) (n : Nat) (h : H), ∃ v, Judged f "startContainer" f.start h n v ∧ p f n h = v.code
theorem startLaw_proven : StartLaw ctlStart := by
  intro f n h
  unfold ctlStart Judged
  by_cases hs : Shown f (h.nd n).ty
  · simp only [if_pos hs, if_pos ((mask_iff f _).2 hs)]
    generalize f.start h n = a
    obtain ⟨v, hv⟩ := says_total "startContainer" a
    refine ⟨v, hv, ?_⟩
    cases hv with
    | long v h1 h2 =>
      dsimp only
      rw [if_neg (by omega), if_pos (by omega), illegal_long h2]; try rfl
    | other v h1 h2 =>
      dsimp only
      rw [if_neg (by omega), if_pos (by omega), illegal_short h2]; try rfl
    | _ => first | rfl | simp [Verdict.code]
  · simp only [if_neg hs, if_neg fun h1 => hs ((mask_iff f _).1 h1)]
    exact ⟨.keep, by trivial, by first | rfl | trivial⟩

/-! ### The children of a node that is skipped -/
/-- From h to g the nodes l, which were the last children of n, are now the last children of p; nothing else is another. -/
structure Moved (h g : H) (n p : Nat) : Prop where
  par : Par g
  links : Links g
  kn : (g.nd n).kids = []
  kp : (g.nd p).kids = (h.nd p).kids ++ (h.nd n).kids
  kids : ∀ q, q ≠ n → q ≠ p → (g.nd q).kids = (h.nd q).kids
  parent : ∀ k, (g.nd k).parent = if k ∈ (h.nd n).kids then some p else (h.nd k).parent
  rest : Rest h g
theorem rest_trans {a b c : H} (x : Rest a b) (y : Rest b c) : Rest a c := x.trans y
theorem moveAll_ok (n p : Nat) (np : n ≠ p) : ∀ (l : List Nat) (h : H), Par h → Links h → (h.nd n).kids = l → (h.nd n).ty = 1 → (h.nd p).ty = 1 → p ∉ l → (∀ k ∈ l, (h.nd k).ty ∈ childTypes 1 ∧ (h.nd k).ty ≠ 11) →
    ∃ g, moveAll 2 p l h = (.ok (), g) ∧ Moved h g n p
  | [], h, P, L, hl, _, _, _, _ => ⟨h, rfl, P, L, hl, by rw [hl]; simp, fun _ _ _ => rfl, fun k => by rw [hl]; simp, .refl _⟩
  | k :: r, h, P, L, hl, tn, tp, hp, ht => by
    have hk := ht k (.head _)
    have kp : k ≠ p := fun e => hp (by simp [e])
    have pk : (h.nd k).parent = some n := P.down n k (by rw [tn]; decide) (by rw [hl]; simp)
    have nd := P.nodup n (by rw [tn]; decide)
    rw [hl, List.nodup_cons] at nd
    obtain ⟨g, e1, Q⟩ := ((appendLaw_proven h 1 p k P hk.2).2.1 (by unfold Parent; first | exact .inl tp | simp [tp]) (by rw [tp]; exact hk.1)).1
    have W : ∀ q, without h k q = if q = n then r else (h.nd q).kids := fun q => by
      unfold without; rw [pk]
      by_cases hq : q = n
      · subst hq; rw [if_pos rfl, if_pos rfl, hl]; simp
      · rw [if_neg (fun e => hq (Option.some.inj e).symm), if_neg hq]
    have L1 : Links g := Q.links L (fun ⟨q, hq, t9, _⟩ => by rw [pk] at hq; cases hq; rw [tn] at t9; cases t9) (by rw [tp]; decide)
    have k1 : (g.nd n).kids = r := by rw [Q.lists n, if_neg np, W, if_pos rfl]
    have k2 : (g.nd p).kids = (h.nd p).kids ++ [k] := by rw [Q.lists p, if_pos rfl, W, if_neg (Ne.symm np)]
    obtain ⟨g', e2, M⟩ := moveAll_ok n p np r g Q.par L1 k1 (by rw [Q.rest.ty]; exact tn) (by rw [Q.rest.ty]; exact tp) (fun hm => hp (by simp [hm])) (fun x hx => by rw [Q.rest.ty]; exact ht x (.tail _ hx))
    refine ⟨g', by unfold moveAll; rw [e1, bnd_ok]; exact e2, M.par, M.links, M.kn, by rw [M.kp, k1, k2, hl]; simp, fun q h1 h2 => by rw [M.kids q h1 h2, Q.lists q, if_neg h2, W, if_neg h1], fun x => ?_, Q.rest.trans M.rest⟩
    rw [M.parent, k1, Q.parent, hl]
    by_cases h1 : x = k
    · subst h1; simp [nd.1]
    · simp [h1]
/-- `acceptNode` of the controller for an element n below the element p. Keep: 1, and nothing changes. Leave out: 2, and nothing changes. Skip: 2, and the children of n have gone, in their order, to the end of p's children, behind n itself. Raise: that, and nothing changes. -/
def AcceptLaw (p : Flt → Nat → H → R Int) : Prop := ∀ (f : Flt) (n q : Nat) (h : H), Par h → Links h → (h.nd n).ty = 1 → (h.nd q).ty = 1 → (h.nd n).parent = some q → n ≠ q → q ∉ (h.nd n).kids → (∀ k ∈ (h.nd n).kids, (h.nd k).ty ∈ childTypes 1 ∧ (h.nd k).ty ≠ 11) →
  ∃ v, Judged f "acceptNode" f.acc h n v ∧ match v with
    | .keep => p f n h = (.ok 1, h)
    | .drop => p f n h = (.ok 2, h)
    | .skip => ∃ g, p f n h = (.ok 2, g) ∧ Moved h g n q
    | .stop e => p f n h = (.error e, h)
theorem acceptLaw_proven : AcceptLaw ctlAccept := by
  intro f n q h P L tn tq pn nq qk ht
  unfold ctlAccept Judged
  by_cases hs : Shown f (h.nd n).ty
  · simp only [if_pos hs, if_pos ((mask_iff f _).2 hs)]
    generalize f.acc h n = a
    obtain ⟨v, hv⟩ := says_total "acceptNode" a
    refine ⟨v, hv, ?_⟩
    cases hv with
    | long v h1 h2 =>
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), illegal_long h2]; try rfl
    | other v h1 h2 =>
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), illegal_short h2]; try rfl
    | skip =>
      dsimp only
      rw [if_neg (by decide), if_pos rfl]
      cases hk : (h.nd n).kids with
      | nil => exact ⟨h, rfl, P, L, hk, by rw [hk]; simp, fun _ _ _ => rfl, fun k => by rw [hk]; simp, .refl _⟩
      | cons k r =>
        rw [pn]
        obtain ⟨g, e, M⟩ := moveAll_ok n q nq _ h P L rfl tn tq qk ht
        rw [hk] at e
        exact ⟨g, by dsimp only; rw [e, bnd_ok], M⟩
    | _ => first | rfl | simp
  · simp only [if_neg hs, if_neg fun h1 => hs ((mask_iff f _).1 h1)]
    exact ⟨.keep, by trivial, by first | rfl | trivial⟩

/-! ### Nodes without children: comments, processing instructions, the doctype, entities and notations -/
theorem accept_leaf (f : Flt) (n : Nat) (h : H) (hk : (h.nd n).kids = []) : ∃ v, Judged f "acceptNode" f.acc h n v ∧ ctlAccept f n h = (match v with | .keep => .ok 1 | .drop => .ok 2 | .skip => .ok 2 | .stop e => .error e, h) := by
  unfold ctlAccept Judged
  by_cases hs : Shown f (h.nd n).ty
  · simp only [if_pos hs, if_pos ((mask_iff f _).2 hs)]
    generalize f.acc h n = a
    obtain ⟨v, hv⟩ := says_total "acceptNode" a
    refine ⟨v, hv, ?_⟩
    cases hv with
    | long v h1 h2 =>
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), illegal_long h2]; try rfl
    | other v h1 h2 =>
      dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), illegal_short h2]; try rfl
    | skip => dsimp only; rw [if_neg (by decide), if_pos rfl, hk]
    | _ => first | rfl | simp
  · simp only [if_neg hs, if_neg fun h1 => hs ((mask_iff f _).1 h1)]
    exact ⟨.keep, by trivial, by first | rfl | trivial⟩
/-- A comment or processing instruction, X, when the handler is set and there is a filter: X is a new node, it is put at the end of the current node c, and then the filter is asked, with X in its place. Keep: it stays. Leave out or skip: it is taken away again (`Taken`), and the lists of children are what they were. Raise: that, and X stays where it is. Nothing but the heap changes in the builder. -/
def LeafLaw (p : Opt → Ev → B → S) : Prop := ∀ (o : Opt) (f : Flt) (s : B) (c : Nat) (ev : Ev) (X : Nd), o.flt = some f → s.cur = some c → c < s.h.top → Good s.h → (s.h.nd c).ty = 1 ∨ (s.h.nd c).ty = 9 ∨ (s.h.nd c).ty = 11 → c ∉ (s.h.nd c).kids →
  (∃ d, ev = .com d ∧ s.com = true ∧ X = { ty := 8, name := cs "#comment", data := d, doc := some s.doc }) ∨ (∃ t d, ev = .pi t d ∧ s.pi = true ∧ X = { ty := 7, name := t, data := d, doc := some s.doc }) →
  ∃ g v, Appended (alloc X s.h).2 g c s.h.top ∧ Judged f "acceptNode" f.acc g s.h.top v ∧ match v with
    | .keep => p o ev s = (.ok (), { s with h := g })
    | .drop | .skip => ∃ k, p o ev s = (.ok (), { s with h := k }) ∧ Taken g k s.h.top ∧ Par k ∧ (∀ q, (k.nd q).kids = (s.h.nd q).kids ∨ q = s.h.top)
    | .stop e => p o ev s = (.error e, { s with h := g })
theorem leafLaw_proven : LeafLaw on := by
  intro o f s c ev X hf hc lt G tc cc hX
  have cl : childTypes (s.h.nd c).ty ≠ [] := by rcases tc with h | h | h <;> rw [h] <;> decide
  have c2 : (s.h.nd c).ty ≠ 2 := by rcases tc with h | h | h <;> rw [h] <;> decide
  have x0 : X.kids = [] ∧ X.parent = none ∧ X.prev = none ∧ X.next = none := by rcases hX with ⟨d, _, _, h⟩ | ⟨t, d, _, _, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have oc : (alloc X s.h).2.nd c = s.h.nd c := if_neg (by omega)
  have nx : (alloc X s.h).2.nd s.h.top = X := if_pos rfl
  have A : Appended (alloc X s.h).2 (appendRaw c s.h.top (alloc X s.h).2) c s.h.top := app_good (G.alloc X x0.1 x0.2) (show c < s.h.top + 1 by omega) (Nat.lt_succ_self _) (by omega) (by rw [oc]; exact c2) (by rw [oc]; exact cc) (by rw [oc]; exact cl) (by rw [nx]; exact x0.2.1)
  have e1 : on o ev s = judge o s.h.top { s with h := appendRaw c s.h.top (alloc X s.h).2 } := by
    rcases hX with ⟨d, h1, h2, h3⟩ | ⟨t, d, h1, h2, h3⟩
    · subst h1 h3
      show (if s.com = true then onCom o d s else _) = _
      rw [if_pos h2]; unfold onCom createComment withDoc
      show andThen (put s.h.top { s with h := (alloc _ s.h).2.upd s.h.top _ }) _ = _
      rw [upd_alloc, put_eq hc, andThen_ok]; rfl
    · subst h1 h3
      show (if s.pi = true then onPi o t d s else _) = _
      rw [if_pos h2]; unfold onPi createProcessingInstruction withDoc
      show andThen (put s.h.top { s with h := (alloc _ s.h).2.upd s.h.top _ }) _ = _
      rw [upd_alloc, put_eq hc, andThen_ok]; rfl
  generalize appendRaw c s.h.top (alloc X s.h).2 = g at A e1
  have kn : (g.nd s.h.top).kids = [] := by have := (lk_f (A.lk_ s.h.top (by omega))).2.2.2.2.2.2.2.1; rw [this, nx]; exact x0.1
  obtain ⟨v, h1, h2⟩ := accept_leaf f s.h.top g kn
  refine ⟨g, v, A, h1, ?_⟩
  have gone : (match (ctlAccept f s.h.top g) with | (.ok v, h) => v = 2 ∧ h = g | _ => False) → ∃ k, on o ev s = (.ok (), { s with h := k }) ∧ Taken g k s.h.top ∧ Par k ∧ (∀ q, (k.nd q).kids = (s.h.nd q).kids ∨ q = s.h.top) := by
    intro h3
    obtain ⟨k, e2, T, _⟩ := leave_ok s.h.top g A.good.par
    unfold leave at e2; rw [A.parent] at e2; dsimp only at e2
    refine ⟨k, ?_, T, T.par A.good.par, fun q => ?_⟩
    · rw [e1]; unfold judge; rw [hf]; dsimp only
      generalize ctlAccept f s.h.top g = r at h3 ⊢
      obtain ⟨r, r'⟩ := r
      cases r with
      | error e => exact h3.elim
      | ok w =>
        obtain ⟨rfl, rfl⟩ := h3
        dsimp only; rw [if_pos rfl, hc]; dsimp only
        generalize removeChild c s.h.top r' = z at e2 ⊢
        obtain ⟨z, z'⟩ := z
        cases z with
        | error e => cases e2
        | ok w => have := (Prod.mk.inj e2).2; subst this; rw [← hc]; rfl
    · by_cases hq : q = s.h.top
      · exact .inr hq
      · refine .inl ?_
        rw [T.kids]; unfold without; rw [A.parent]
        by_cases h4 : q = c
        · subst h4; rw [if_pos rfl, A.kids, oc]
          have : s.h.top ∉ (s.h.nd q).kids := fun hm => by have := (G.low q).1 _ hm; omega
          rw [List.erase_append_right _ this]; simp
        · rw [if_neg (fun e => h4 (Option.some.inj e).symm)]
          have := (lk_f (A.lk_ q h4)).2.2.2.2.2.2.2.1
          rw [this]; show (if q = s.h.top then X else s.h.nd q).kids = _; rw [if_neg hq]
  cases v with
  | keep => dsimp only at h2 ⊢; rw [e1]; unfold judge; rw [hf]; dsimp only; rw [h2]; rfl
  | drop => exact gone (by rw [h2]; exact ⟨rfl, rfl⟩)
  | skip => exact gone (by rw [h2]; exact ⟨rfl, rfl⟩)
  | stop e => dsimp only at h2 ⊢; rw [e1]; unfold judge; rw [hf]; dsimp only; rw [h2]; rfl

/-- The DOCTYPE with a filter. The DocumentType is put into the document and made its `doctype` (heap g), and then the filter is asked. Keep: as without a filter. Leave out or skip: the document has no doctype and not that last child, and the handlers for entities and notations go. Raise: that, and the DocumentType stays. -/
def dtOpen (sub : Bool) (s : B) : B := if sub = true then { s with com := false, pi := false, endDt := true, ents := [], nots := [] } else s
def DtFltLaw (p : Opt → Ev → B → S) : Prop := ∀ (o : Opt) (f : Flt) (s : B) (d : Dtd), o.flt = some f → s.doc < s.h.top → Good s.h → (s.h.nd s.doc).ty = 9 → s.doc ∉ (s.h.nd s.doc).kids →
  ∃ g0 v, Appended (alloc (dtNode d s.doc) s.h).2 g0 s.doc s.h.top ∧
    let g := g0.upd s.doc fun x => { x with doctype := some s.h.top }
    Judged f "acceptNode" f.acc g s.h.top v ∧ p o (.startDt d.name d.sys d.pub d.sub.isSome) s = match v with
      | .keep => (.ok (), dtOpen d.sub.isSome { s with h := g })
      | .drop | .skip => (.ok (), dtOpen d.sub.isSome { s with h := g.upd s.doc fun x => { x with doctype := none, kids := x.kids.dropLast }, ent := false, nota := false })
      | .stop e => (.error e, { s with h := g })
theorem dtFltLaw_proven : DtFltLaw on := by
  intro o f s d hf lt G ty cc
  have oc : (alloc (dtNode d s.doc) s.h).2.nd s.doc = s.h.nd s.doc := if_neg (by omega)
  have nx : (alloc (dtNode d s.doc) s.h).2.nd s.h.top = dtNode d s.doc := if_pos rfl
  have A : Appended (alloc (dtNode d s.doc) s.h).2 (appendRaw s.doc s.h.top (alloc (dtNode d s.doc) s.h).2) s.doc s.h.top := app_good (G.alloc _ rfl ⟨rfl, rfl, rfl⟩) (show s.doc < s.h.top + 1 by omega) (Nat.lt_succ_self _) (by omega) (by rw [oc, ty]; decide) (by rw [oc]; exact cc) (by rw [oc, ty]; decide) (by rw [nx]; rfl)
  have kn : (((appendRaw s.doc s.h.top (alloc (dtNode d s.doc) s.h).2).upd s.doc fun x => { x with doctype := some s.h.top }).nd s.h.top).kids = [] := by
    have := (lk_f (A.lk_ s.h.top (by omega))).2.2.2.2.2.2.2.1
    rw [upd_nd, if_neg (by omega), this, nx]; rfl
  obtain ⟨v, h1, h2⟩ := accept_leaf f s.h.top _ kn
  refine ⟨_, v, A, h1, ?_⟩
  show onStartDt o _ _ _ _ s = _
  unfold onStartDt
  dsimp only [createDocumentType]
  simp only [show ∀ x, (alloc x s.h).1 = s.h.top from fun _ => rfl, upd_alloc, hf]
  unfold dtNode at h2 ⊢
  simp only [h2]
  unfold dtOpen
  cases v <;> cases d.sub <;> rfl
/-- An entity or notation as the filter sees it: a node that is new, without parent, below which is the text of an internal entity -/
structure DeclMade (h g : H) (ty : Nat) (d : Decl) (doc : Nat) : Prop where
  node : g.nd h.top = { ty := ty, name := d.name, pub := d.pub, sys := d.sys, doc := some doc, kids := if d.value = none then [] else [h.top + 1] }
  text : ∀ v, d.value = some v → g.nd (h.top + 1) = { ty := 3, name := cs "#text", data := v, doc := some doc }
  old : ∀ y < h.top, g.nd y = h.nd y
theorem declNode_ok (ty : Nat) (d : Decl) (doc : Nat) (h : H) : (declNode ty d doc h).1 = h.top ∧ DeclMade h (declNode ty d doc h).2 ty d doc := by
  unfold declNode
  cases hv : d.value with
  | none => exact ⟨rfl, by simp [hv, alloc], fun v h => (by rw [hv] at h; cases h), fun y hy => if_neg (by omega)⟩
  | some v =>
    refine ⟨rfl, ?_, fun w h => ?_, fun y hy => ?_⟩
    · simp [hv, alloc, createTextNode, newText, withDoc, H.sData, H.sKids, upd_nd]
    · rw [hv] at h; cases h
      simp [alloc, createTextNode, newText, withDoc, H.sData, H.sKids, upd_nd]
    · have h1 : y ≠ h.top := by omega
      have h2 : y ≠ h.top + 1 := by omega
      simp [alloc, createTextNode, newText, withDoc, H.sData, H.sKids, upd_nd, h1, h2]
/-- A general entity with a filter, inside a DOCTYPE that is kept. Keep: it is listed. Leave out: it is not. Skip: as leave out when it is external; an internal one has a child and no parent, and that is an AttributeError. When something is raised, the entity stays in the list. -/
def EntFltLaw (p : Opt → Ev → B → S) : Prop := ∀ (o : Opt) (f : Flt) (s : B) (d : Decl), o.flt = some f → o.entities = true → s.ent = true → hasDt s = true →
  ∃ g v, DeclMade s.h g 6 d s.doc ∧ Judged f "acceptNode" f.acc g s.h.top v ∧ p o (.entity d.name false d.value d.sys d.pub d.nota) s = match v with
    | .keep => (.ok (), { s with h := g, ents := s.ents ++ [d] })
    | .drop => (.ok (), { s with h := g })
    | .skip => if d.value = none then (.ok (), { s with h := g }) else (.error ⟨"AttributeError", [.s (cs "'NoneType' object has no attribute 'appendChild'")]⟩, { s with h := g, ents := s.ents ++ [d] })
    | .stop e => (.error e, { s with h := g, ents := s.ents ++ [d] })
theorem accept_any (f : Flt) (n : Nat) (h : H) (hp : (h.nd n).parent = none) : ∃ v, Judged f "acceptNode" f.acc h n v ∧ ctlAccept f n h = (match v with | .keep => .ok 1 | .drop => .ok 2 | .skip => if (h.nd n).kids = [] then .ok 2 else .error (noneHas "appendChild") | .stop e => .error e, h) := by
  by_cases hk : (h.nd n).kids = []
  · obtain ⟨v, h1, h2⟩ := accept_leaf f n h hk
    exact ⟨v, h1, by rw [h2]; cases v <;> simp [hk]⟩
  · unfold ctlAccept Judged
    by_cases hs : Shown f (h.nd n).ty
    · simp only [if_pos hs, if_pos ((mask_iff f _).2 hs)]
      generalize f.acc h n = a
      obtain ⟨v, hv⟩ := says_total "acceptNode" a
      refine ⟨v, hv, ?_⟩
      cases hv with
      | long v h1 h2 =>
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), illegal_long h2]; try rfl
      | other v h1 h2 =>
        dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), illegal_short h2]; try rfl
      | skip =>
        dsimp only; rw [if_neg (by decide), if_pos rfl, hp, if_neg hk]
        cases q : (h.nd n).kids with
        | nil => exact absurd q hk
        | cons a l => rfl
      | _ => first | rfl | simp
    · simp only [if_neg hs, if_neg fun h1 => hs ((mask_iff f _).1 h1)]
      exact ⟨.keep, by trivial, rfl⟩
theorem entFltLaw_proven : EntFltLaw on := by
  intro o f s d hf he hs hd
  obtain ⟨n1, M⟩ := declNode_ok 6 d s.doc s.h
  obtain ⟨v, h1, h2⟩ := accept_any f s.h.top (declNode 6 d s.doc s.h).2 (by rw [M.node])
  refine ⟨_, v, M, h1, ?_⟩
  show (if s.ent = true then onEntity o d false s else _) = _
  rw [if_pos hs]; unfold onEntity; rw [if_neg (by simp [he]), if_neg (by simp [hd]), hf]
  dsimp only; rw [n1, h2, M.node]
  cases v <;> try rfl
  cases hv : d.value <;> rfl
/-- A notation with a filter, inside a DOCTYPE that is kept. It is the other way round: a notation that the filter accepts, or is not shown, is taken out of the list, and one that it rejects or skips stays. -/
def NotaFltLaw (p : Opt → Ev → B → S) : Prop := ∀ (o : Opt) (f : Flt) (s : B) (n : T) (sys pub : Option T), o.flt = some f → s.nota = true → hasDt s = true →
  let d : Decl := { name := n, sys := sys, pub := pub }
  ∃ g v, DeclMade s.h g 12 d s.doc ∧ Judged f "acceptNode" f.acc g s.h.top v ∧ p o (.notation n sys pub) s = match v with
    | .keep => (.ok (), { s with h := g })
    | .drop | .skip => (.ok (), { s with h := g, nots := s.nots ++ [d] })
    | .stop e => (.error e, { s with h := g, nots := s.nots ++ [d] })
theorem notaFltLaw_proven : NotaFltLaw on := by
  intro o f s n sys pub hf hs hd d
  obtain ⟨n1, M⟩ := declNode_ok 12 d s.doc s.h
  obtain ⟨v, h1, h2⟩ := accept_leaf f s.h.top (declNode 12 d s.doc s.h).2 (by rw [M.node]; rfl)
  refine ⟨_, v, M, h1, ?_⟩
  show (if s.nota = true then onNotation o ⟨n, pub, sys, none, none⟩ s else _) = _
  rw [if_pos hs]; unfold onNotation; rw [if_neg (by simp [hd]), hf]
  dsimp only
  show (match ctlAccept f (declNode 12 d s.doc s.h).1 (declNode 12 d s.doc s.h).2 with | (.error x, h) => _ | (.ok v, h) => _) = _
  rw [n1, h2]
  cases v <;> rfl

/-! ### Elements -/
theorem Moved.good {h g : H} {n p : Nat} (M : Moved h g n p) (G : Good h) (hn : n < h.top) (hp : p < h.top) : Good g := by
  refine ⟨M.par, ⟨fun q _ => M.links.chain q, M.links.free, M.links.noAttr⟩, fun x => ⟨fun k hk => ?_, fun q hq => ?_⟩, fun x hx => ?_⟩
  · rw [M.rest.1]
    by_cases h1 : x = n
    · subst h1; rw [M.kn] at hk; cases hk
    · by_cases h2 : x = p
      · subst h2; rw [M.kp] at hk; rcases List.mem_append.1 hk with h | h; exact (G.low _).1 k h; exact (G.low _).1 k h
      · rw [M.kids x h1 h2] at hk; exact (G.low _).1 k hk
  · rw [M.rest.1]; rw [M.parent] at hq
    split at hq
    · cases hq; exact hp
    · exact (G.low x).2 q hq
  · rw [M.rest.1] at hx
    have f := G.free x hx
    have : x ∉ (h.nd n).kids := fun hm => by have := (G.low n).1 x hm; omega
    exact ⟨by rw [M.parent, if_neg this]; exact f.1, by rw [M.kids x (by omega) (by omega)]; exact f.2⟩
/-- The element e is taken out of the children of c (heap k), and then `unlink` runs on it. -/
def Out (h : H) (c e : Nat) (r : H → S) (res : S) : Prop := ∃ k k', Removed h k c e ∧ unlink (k.top + 1) e k = k' ∧ res = match k' with | (.ok (), k'') => r k'' | (.error x, k'') => ((.error x, (r k'').2))
/-- `_finish_start_element` with a filter, for the element e that is new below the element c. The document element is not asked for. Else the filter is asked. Keep: nothing. Leave out or skip: c is the current node again, a Rejecter or a Skipper takes the calls for what is in the element, and e is taken out and unlinked. Raise: that, and nothing changes. -/
def ElemStartLaw (p : Opt → Nat → B → S) : Prop := ∀ (o : Opt) (f : Flt) (s : B) (e : Nat), o.flt = some f →
  (docElem s.h s.doc = some e → p o e s = (.ok (), s)) ∧
  (docElem s.h s.doc ≠ some e → ∀ c, Good s.h → (s.h.nd e).parent = some c → (s.h.nd c).ty = 1 → c ∉ (s.h.nd c).kids → ∃ v, Judged f "startContainer" f.start s.h e v ∧ match v with
    | .keep => p o e s = (.ok (), s)
    | .drop => Out s.h c e (fun k => (.ok (), { s with h := k, cur := some c, crut := (false, 0) :: s.crut, pi := false, com := false, chars := false, cds := false })) (p o e s)
    | .skip => Out s.h c e (fun k => (.ok (), { s with h := k, cur := some c, crut := (true, 0) :: s.crut })) (p o e s)
    | .stop x => p o e s = (.error x, s))
theorem elemStartLaw_proven : ElemStartLaw finStart := by
  intro o f s e hf
  refine ⟨fun h => by unfold finStart; rw [hf]; dsimp only; rw [if_pos h]; rfl, fun h c G pe tc cc => ?_⟩
  have he : e ∈ (s.h.nd c).kids := G.par.up c e pe
  obtain ⟨v, h1, h2⟩ := startLaw_proven f e s.h
  obtain ⟨k, r1, R⟩ := remove_good G tc he cc
  refine ⟨v, h1, ?_⟩
  cases v with
  | keep => unfold finStart; rw [hf]; dsimp only; rw [if_neg h, h2]; rfl
  | stop x => unfold finStart; rw [hf]; dsimp only; rw [if_neg h, h2]; rfl
  | drop =>
    refine ⟨k, _, R, rfl, ?_⟩
    unfold finStart; rw [hf]; dsimp only; rw [if_neg h, h2]; dsimp only [Verdict.code]
    rw [if_neg (by decide), if_pos rfl]; dsimp only; rw [pe]; dsimp only
    rw [r1]
    show lift (unlink (k.top + 1) e k) _ = _
    generalize unlink (k.top + 1) e k = z
    obtain ⟨z, z'⟩ := z
    cases z <;> rfl
  | skip =>
    refine ⟨k, _, R, rfl, ?_⟩
    unfold finStart; rw [hf]; dsimp only; rw [if_neg h, h2]; dsimp only [Verdict.code]
    rw [if_neg (by decide), if_neg (by decide)]; dsimp only; rw [pe]; dsimp only
    rw [r1]
    show lift (unlink (k.top + 1) e k) _ = _
    generalize unlink (k.top + 1) e k = z
    obtain ⟨z, z'⟩ := z
    cases z <;> rfl
/-- The white text of e has gone if the DTD and the option say so (heap g); nothing else has changed. -/
structure Whites (o : Opt) (I : List (T × Info)) (h g : H) (e : Nat) : Prop where
  good : Good g
  top : g.top = h.top
  kids : (g.nd e).kids = (h.nd e).kids ∧ ¬(o.white = false ∧ ElemOnly I (h.nd e).name) ∨ (g.nd e).kids = (h.nd e).kids.filter (fun k => !white h k) ∧ o.white = false ∧ ElemOnly I (h.nd e).name
  lk_ : ∀ y, y ≠ e → lk (g.nd y) = lk (h.nd y)
  far : ∀ y, y ≠ e → y ∉ (h.nd e).kids → norm (g.nd y) = norm (h.nd y)
  self : norm { g.nd e with kids := [] } = norm { h.nd e with kids := [] }
/-- `_finish_end_element` with a filter, for the element e below the element c, when c is the current node again. First the white text goes (heap g), then the filter is asked, but not for the document element. Keep: nothing more. Leave out: e is taken out of c and unlinked. Skip: the children of e go to the end of c (heap m), and then e, which has none now, is taken out and unlinked. Raise: that, after the white text. -/
def ElemEndLaw (p : Opt → Nat → B → S) : Prop := ∀ (o : Opt) (f : Flt) (s : B) (e : Nat), o.flt = some f → s.finE = false → Good s.h → (s.h.nd e).ty = 1 → e ∉ (s.h.nd e).kids →
  ∃ g, Whites o s.info s.h g e ∧ (docElem s.h s.doc = some e → s.doc ≠ e → p o e s = (.ok (), { s with h := g })) ∧
  (docElem s.h s.doc ≠ some e → ∀ c, s.cur = some c → (s.h.nd e).parent = some c → (s.h.nd c).ty = 1 → c ∉ (s.h.nd c).kids → e ≠ c → c ∉ (s.h.nd e).kids → (∀ k ∈ (s.h.nd e).kids, (s.h.nd k).ty ∈ childTypes 1 ∧ (s.h.nd k).ty ≠ 11) →
  ∃ v, Judged f "acceptNode" f.acc g e v ∧ match v with
    | .keep => p o e s = (.ok (), { s with h := g })
    | .drop => Out g c e (fun k => (.ok (), { s with h := k })) (p o e s)
    | .skip => ∃ m, Moved g m e c ∧ Out m c e (fun k => (.ok (), { s with h := k })) (p o e s)
    | .stop x => p o e s = (.error x, { s with h := g }))
theorem docElem_far {h g : H} {d : Nat} (hd : (g.nd d).kids = (h.nd d).kids) (ht : ∀ k, (g.nd k).ty = (h.nd k).ty) : docElem g d = docElem h d := by
  unfold docElem; rw [hd]; congr 1; funext k; rw [ht]
theorem elemEndLaw_proven : ElemEndLaw finEnd := by
  intro o f s e hf hE G te ee
  obtain ⟨g, w1, W⟩ : ∃ g, (match getInfo (s.h.nd e).name s.info with | some i => lift (dropWhite o e i s.h) s | none => Xb.ok s) = Xb.ok { s with h := g } ∧ Whites o s.info s.h g e := by
    have keep : ¬(o.white = false ∧ ElemOnly s.info (s.h.nd e).name) → Whites o s.info s.h s.h e := fun h => ⟨G, rfl, .inl ⟨rfl, h⟩, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
    cases hi : getInfo (s.h.nd e).name s.info with
    | none => exact ⟨s.h, rfl, keep fun ⟨_, i, m, h1, _⟩ => by rw [hi] at h1; cases h1⟩
    | some i =>
      dsimp only
      by_cases hw : o.white = true ∨ i.elContent = false
      · refine ⟨s.h, by unfold dropWhite; rw [if_pos hw]; rfl, keep ?_⟩
        rintro ⟨h0, i', m, h1, h2, h3, h4⟩
        rw [hi] at h1; cases h1
        rcases hw with hw | hw
        · rw [h0] at hw; cases hw
        · unfold Info.elContent at hw; rw [h2] at hw; simp [h3, h4] at hw
      · have kn : (s.h.nd e).kids.Nodup := G.par.nodup e (by rw [te]; decide)
        obtain ⟨g, f1, f2, f3, f4, f5, f6, f7⟩ := dropAll_ok e ((s.h.nd e).kids.filter fun k => white s.h k) s.h G te ee (kn.filter _) (fun x hx => (List.mem_filter.1 hx).1)
        have e3 : dropWhite o e i s.h = (.ok (), g) := by unfold dropWhite; rw [if_neg hw]; exact f1
        refine ⟨g, lift_ok e3 s, f2, f3, .inr ⟨?_, ?_⟩, f5, f6, f7⟩
        · rw [f4]
          refine List.filter_congr fun x hx => ?_
          congr 1
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]; simp [hx]
        · rw [not_or] at hw
          refine ⟨by simpa using hw.1, i, ?_⟩
          have h2 := hw.2; unfold Info.elContent at h2
          cases hm : i.model with
          | none => rw [hm] at h2; simp at h2
          | some m => rw [hm] at h2; simp at h2; exact ⟨m, hi, rfl, h2⟩
  have tg : ∀ k, (g.nd k).ty = (s.h.nd k).ty := fun k => by
    by_cases h : k = e
    · subst h; exact (lk_f (lk_norm W.self)).1
    · exact (lk_f (W.lk_ k h)).1
  refine ⟨g, W, fun hde hdoc => ?_, fun hde c hc pe tc cc ec ce ht => ?_⟩
  · unfold finEnd; rw [if_neg (by rw [hE]; decide)]
    show andThen (match getInfo (s.h.nd e).name s.info with | some i => lift (dropWhite o e i s.h) s | none => Xb.ok s) _ = _
    rw [w1, andThen_ok, hf]; dsimp only
    rw [if_pos (by rw [docElem_far (lk_f (W.lk_ s.doc hdoc)).2.2.2.2.2.2.2.1 tg]; exact hde)]; rfl
  have fe := norm_f W.self
  have kc : (g.nd c).kids = (s.h.nd c).kids := (lk_f (W.lk_ c (Ne.symm ec))).2.2.2.2.2.2.2.1
  have sub : ∀ k ∈ (g.nd e).kids, k ∈ (s.h.nd e).kids := fun k hk => by
    rcases W.kids with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hk; exact hk
    · rw [h] at hk; exact (List.mem_filter.1 hk).1
  have pg : (g.nd e).parent = some c := Eq.trans fe.1 pe
  have dg : docElem g s.doc ≠ some e := by
    by_cases hdoc : s.doc = e
    · -- the element is the document: it is a child of the document element then, or not; its children do not include itself
      intro hh
      have := List.mem_of_find?_eq_some (show ((g.nd s.doc).kids.find? _) = some e from hh)
      rw [hdoc] at this; exact ee (sub _ this)
    · rw [docElem_far (lk_f (W.lk_ s.doc hdoc)).2.2.2.2.2.2.2.1 tg]; exact hde
  have E : finEnd o e s = match ctlAccept f e g with
      | (.error x, h) => fail x { s with h := h }
      | (.ok v, h) => if v ≠ 2 then Xb.ok { s with h := h } else andThen (lift (removeChild c e h) { s with h := h }) fun s => lift (unlink (s.h.top + 1) e s.h) s := by
    unfold finEnd; rw [if_neg (by rw [hE]; decide)]
    show andThen (match getInfo (s.h.nd e).name s.info with | some i => lift (dropWhite o e i s.h) s | none => Xb.ok s) _ = _
    rw [w1, andThen_ok, hf]; dsimp only; rw [if_neg dg]
    generalize ctlAccept f e g = r
    obtain ⟨r, r'⟩ := r
    cases r with
    | error x => rfl
    | ok v => dsimp only; rw [hc]
  obtain ⟨v, h1, h2⟩ := acceptLaw_proven f e c g W.good.par W.good.links (by rw [tg]; exact te) (by rw [tg]; exact tc) pg ec (fun h => ce (sub _ h)) (fun k hk => by rw [tg]; exact ht k (sub k hk))
  refine ⟨v, h1, ?_⟩
  have out : ∀ m : H, Good m → (m.nd c).ty = 1 → e ∈ (m.nd c).kids → c ∉ (m.nd c).kids → ctlAccept f e g = (.ok 2, m) → Out m c e (fun k => (.ok (), { s with h := k })) (finEnd o e s) := by
    intro m Gm t1 t2 t3 t4
    obtain ⟨k, r1, R⟩ := remove_good Gm t1 t2 t3
    refine ⟨k, _, R, rfl, ?_⟩
    rw [E, t4]; dsimp only; rw [if_neg (by simp), r1]
    show lift (unlink (k.top + 1) e k) _ = _
    generalize unlink (k.top + 1) e k = z
    obtain ⟨z, z'⟩ := z
    cases z <;> rfl
  have eg : e ∈ (g.nd c).kids := by rw [kc]; exact G.par.up c e pe
  cases v with
  | keep => dsimp only at h2 ⊢; rw [E, h2]; rfl
  | stop x => dsimp only at h2 ⊢; rw [E, h2]; rfl
  | drop => exact out g W.good (by rw [tg]; exact tc) eg (by rw [kc]; exact cc) h2
  | skip =>
    obtain ⟨m, m1, M⟩ := h2
    have lt1 : c < g.top := (W.good.low e).2 c pg
    have lt2 : e < g.top := (W.good.low c).1 e eg
    refine ⟨m, M, out m (M.good W.good lt2 lt1) (by rw [M.rest.ty, tg]; exact tc) (by rw [M.kp]; exact List.mem_append_left _ eg) (by
      rw [M.kp]; intro h; rcases List.mem_append.1 h with h | h
      · rw [kc] at h; exact cc h
      · exact ce (sub _ h)) m1⟩

/-! ### The Rejecter -/
/-- The handlers that are set outside an element that is left out, when no DOCTYPE is open: those of `install` -/
structure Installed (o : Opt) (s : B) : Prop where
  pi : s.pi = true
  com : s.com = o.comments
  chars : s.chars = true
  cds : s.cds = o.cdata
  ent : s.ent = o.entities
  nota : s.nota = true
/-- The state when a Rejecter of level n has just been put in place -/
def rejecting (s : B) (n : Nat) : B := { s with crut := (false, n) :: s.crut, pi := false, com := false, chars := false, cds := false }
theorem reject_run {o : Opt} (hn : o.ns = false) : ∀ (t : Ct) (r : List Ev) (s : B) (n : Nat), run o (events t ++ r) (rejecting s n) = run o r (rejecting s n) := by
  intro t
  induction t with
  | nil => intro r s n; rfl
  | text d q ih => intro r s n; show run o (.text d :: (events q ++ r)) _ = _; rw [run_cons o _ _ (s1 := rejecting s n) rfl, ih]
  | com d q ih => intro r s n; show run o (.com d :: (events q ++ r)) _ = _; rw [run_cons o _ _ (s1 := rejecting s n) rfl, ih]
  | pi t d q ih => intro r s n; show run o (.pi t d :: (events q ++ r)) _ = _; rw [run_cons o _ _ (s1 := rejecting s n) rfl, ih]
  | cdata ds q ih =>
    intro r s n
    have h : ∀ (ds : List T) (r : List Ev), run o (ds.map .text ++ r) (rejecting s n) = run o r (rejecting s n) := by
      intro ds; induction ds with
      | nil => intro r; rfl
      | cons d ds ih => intro r; rw [List.map_cons, List.cons_append, run_cons o _ _ (s1 := rejecting s n) rfl, ih]
    show run o (.cdOn :: ((ds.map .text ++ .cdOff :: events q) ++ r)) _ = _
    rw [run_cons o _ _ (s1 := rejecting s n) rfl, List.append_assoc, h]
    show run o (.cdOff :: (events q ++ r)) _ = _
    rw [run_cons o _ _ (s1 := rejecting s n) rfl, ih]
  | el nm ds as k q ik ih =>
    intro r s n
    have e0 : events (.el nm ds as k q) ++ r = ds.map (fun p => Ev.nsDecl p.1 p.2) ++ .start nm.raw (as.map fun a => (a.1.raw, a.2)) :: (events k ++ .stop nm.raw :: (events q ++ r)) := by simp [events]
    rw [e0, run_decls, if_neg (by rw [hn]; simp), run_cons o _ _ (s1 := rejecting s (n + 1)) rfl, ik, run_cons o _ _ (s1 := rejecting s n) rfl, ih]
/-- An element whose start the filter has rejected: all calls up to its end tag do nothing, and the end tag sets the handlers of `install` again and puts the handlers for elements back. -/
def RejectLaw (p : Opt → List Ev → B → S) : Prop := ∀ (o : Opt) (t : Ct) (n : T) (s : B), o.ns = false → Installed o s → p o (events t ++ [.stop n]) (rejecting s 0) = (.ok (), s)
theorem rejectLaw_proven : RejectLaw run := by
  intro o t n s hn I
  rw [reject_run hn]
  refine run_cons o _ _ ?_
  show Xb.ok { rejecting s 0 with crut := s.crut, pi := true, com := o.comments, chars := true, cds := o.cdata, ent := o.entities, nota := true } = _
  unfold rejecting
  rw [← I.pi, ← I.com, ← I.cds, ← I.ent]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := I
  congr 1
  apply B.ext' <;> first | rfl | exact h3.symm | exact h6.symm | (dsimp only; rw [h1, h3]) | (dsimp only; rw [h1, h6]) | (dsimp only; rw [h1])

/-! ### The start tag as a whole -/
/-- What `_finish_start_element` has done for the element e below c, as `ElemStartLaw` says it -/
def Finished (f : Flt) (s : B) (c e : Nat) (res : S) : Prop := ∃ v, Judged f "startContainer" f.start s.h e v ∧ match v with
    | .keep => res = (.ok (), s)
    | .drop => Out s.h c e (fun k => (.ok (), { s with h := k, cur := some c, crut := (false, 0) :: s.crut, pi := false, com := false, chars := false, cds := false })) res
    | .skip => Out s.h c e (fun k => (.ok (), { s with h := k, cur := some c, crut := (true, 0) :: s.crut })) res
    | .stop x => res = (.error x, s)
/-- `start_element_handler` without namespaces, for a builder with a filter that is between two calls, below c. First the element is made, as without a filter: it is the last child of c and the current node, with its name and all its attributes. For the document element that is all. Else, below an element c, `_finish_start_element` runs for it, and the filter sees it with its attributes: keep, leave out, skip, or an exception, as in `ElemStartLaw`. -/
def ElStartLaw (p : Opt → T → List (T × T) → B → S) : Prop := ∀ (lw : Nat) (o : Opt) (f : Flt) (s : B) (c : Nat) (n : Nm) (as : List (Nm × T)), o.flt = some f → o.ns = false → Ok lw o s c → n.Ok false → (∀ a ∈ as, a.1.Ok false) →
  ((atsOf o [] as).map (·.1)).Nodup → ((atsOf o [] as).map fun a => (a.2.2.1, afterColon a.1)).Nodup → let e := s.h.top; let res := p o n.raw (as.map fun a => (a.1.raw, a.2)) s
  ∃ s1, Enter lw o s s1 c n (atsOf o [] as) ∧ s1 = { s with h := s1.h, cur := some e } ∧
    (docElem s1.h s1.doc = some e → res = (.ok (), s1)) ∧ (docElem s1.h s1.doc ≠ some e → (s.h.nd c).ty = 1 → Finished f s1 c e res)
theorem elStartLaw_proven : ElStartLaw el0 := by
  intro lw o f s c n as hf hns' K hn ha N1 N2 e res
  have eA : atsOf o [] as = (as.map rc0).map Rc.atr := by
    unfold atsOf; rw [if_neg (fun h => by rw [hns'] at h; cases h.1), List.nil_append, List.map_map]
    refine List.map_congr_left fun a ha' => ?_
    have := ha a ha'
    obtain ⟨n, v⟩ := a
    cases n with
    | plain n => rfl
    | qual u l p => exact absurd this.1 (by decide)
  have k2 : (atsOf o [] as).map (fun a => ((a.2.2.1, some (afterColon a.1)) : Key)) = ((atsOf o [] as).map fun a => (a.2.2.1, afterColon a.1)).map fun k => (k.1, some k.2) := by rw [List.map_map]; rfl
  have N3 : ((atsOf o [] as).map (fun a => ((a.2.2.1, some (afterColon a.1)) : Key))).Nodup := by
    rw [k2]; exact List.Pairwise.map _ (fun a b h e => h (by injection e with e1 e2; injection e2 with e2; exact Prod.ext e1 e2)) N2
  have names := N1; rw [eA] at names N3
  rw [List.map_map] at names N3
  have names : ((as.map rc0).map Rc.q).Nodup := names
  have keys : ((as.map rc0).map Rc.key).Nodup := N3
  obtain ⟨g, g1, En⟩ := enter_ok K n (as.map rc0) (attrs0 s.doc s.h.top (as.map fun a => (a.1.raw, a.2))) _ eA.symm N1 N2 s.first [] s.finE K.fin
    (by
      intro h G lt ty dc em At
      obtain ⟨h1, l1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := adds_ok lw (F0 s.doc s.h.top) s.doc s.h.top (as.map rc0) [] h (fun r hr => ⟨⟨F0_adds _ _ _, by
        obtain ⟨d, d1, d2⟩ := List.mem_map.1 hr; subst d2; exact fair_some (r := rc0 d) (by show (none : Option T) ≠ _; simp)⟩, by
        obtain ⟨d, d1, d2⟩ := List.mem_map.1 hr; subst d2; rfl⟩) G lt ty dc em At names keys (fun _ _ _ hb => by cases hb)
      rw [attrs0_eq _ _ _ _ ha, a1]
      exact ⟨h1, _, rfl, a2, a3, a4, by simpa using a5, by rw [eA]; simpa using a6, a7, a8⟩)
  have hp : n.raw = n.q ∧ n.ns = none ∧ n.pre = none := by
    cases n with
    | plain n => exact ⟨rfl, rfl, rfl⟩
    | qual u l p => exact absurd hn.1 (by decide)
  have hs : ({ s with h := g, cur := some s.h.top, first := s.first, nsq := [], finE := s.finE } : B) = { s with h := g, cur := some s.h.top } := by have := K.nsq; cases s; simp only at this; subst this; rfl
  rw [hs] at En
  have key : res = if docElem g s.doc = some s.h.top then Xb.ok { s with h := g, cur := some s.h.top } else finStart o s.h.top { s with h := g, cur := some s.h.top } := by
    show el0 o _ _ s = _
    unfold el0; dsimp only [createElement, withDoc, newElement]
    have : ∀ x : Nd, (alloc x s.h).1 = s.h.top := fun x => rfl
    simp only [this]
    have : ∀ (x : Nd) f, (alloc x s.h).2.upd s.h.top f = (alloc (f x) s.h).2 := fun x f => upd_alloc x s.h f
    simp only [this]
    rw [put_eq K.cur, andThen_ok]
    dsimp only
    rw [hp.2.1, hp.2.2, ← hp.1] at g1
    rw [lift_ok g1, andThen_ok]
  refine ⟨_, En, rfl, fun h => by rw [key]; exact if_pos h, fun h tc => ?_⟩
  rw [key, if_neg h]
  refine (elemStartLaw_proven o f _ s.h.top hf).2 h c En.ok.good En.parent ?_ ?_
  · have := (lk_f (lk_norm En.pre.self)).1; exact Eq.trans this tc
  · rw [En.kc]; intro hm; rcases List.mem_append.1 hm with h | h
    · exact K.cc h
    · have := K.lt; rw [List.mem_singleton] at h; omega
end PyLean.TextLibs.Dom.Xb
