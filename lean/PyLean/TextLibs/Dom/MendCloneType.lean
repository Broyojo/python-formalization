import PyLean.TextLibs.Dom.MendClone
import PyLean.TextLibs.Dom.Refute

/-! What `DocumentType.cloneNode` and the DocumentType branch of `_clone_node` make -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Easy

/-- The calls for the pairs (source, copy) of l, in this order -/
def callsFor (op : Nat) (ud : Nat → UD) (l : List (Nat × Nat)) : List Call := l.flatMap fun p => due op p.1 p.2 ((ud p.1).getD [])
def seqOf (e : Bool) (x : X) : Nat → List Nat := if e then x.ents else x.nots
/-- The loop has made one node for each of l, in this order. -/
structure Subs (x y : X) (op : Nat) (e : Bool) (own : Option Nat) (c : Nat) (l : List Nat) : Prop where
  top : y.h.top = x.h.top + l.length
  old : ∀ k < x.h.top, y.h.nd k = x.h.nd k
  new : ∀ i n, l[i]? = some n → y.h.nd (x.h.top + i) = subOf e own (x.h.nd n)
  mine : seqOf e y c = seqOf e x c ++ List.range' x.h.top l.length
  rest : ∀ j ≠ c, seqOf e y j = seqOf e x j
  other : seqOf (!e) y = seqOf (!e) x
  log : y.log = x.log ++ callsFor op x.ud (l.zip (List.range' x.h.top l.length))
  ud : y.ud = x.ud
theorem subLoop_ok (op : Nat) (e : Bool) (own : Option Nat) (c : Nat) : ∀ (l : List Nat) (x : X), (∀ n ∈ l, n < x.h.top) → ∃ y, subLoop quiet op e own c l x = (.ok (), y) ∧ Subs x y op e own c l := by
  intro l; induction l with
  | nil => intro x _; exact ⟨x, rfl, rfl, fun _ _ => rfl, fun i n h => by simp at h, by simp, fun _ _ => rfl, rfl, by simp [callsFor], rfl⟩
  | cons n r ih =>
    intro x hl
    let h1 := (alloc (subOf e own (x.h.nd n)) x.h).2
    let x1 : X := { (({ x with h := h1 } : X).add e c x.h.top) with log := x.log ++ due op n x.h.top ((x.ud n).getD []) }
    have t1 : x1.h = h1 := by show (X.add _ e c x.h.top).h = h1; unfold X.add; split <;> rfl
    have u1 : x1.ud = x.ud := by show (X.add _ e c x.h.top).ud = _; unfold X.add; split <;> rfl
    have s1 : seqOf e x1 = fun j => if j = c then seqOf e x c ++ [x.h.top] else seqOf e x j := by
      show seqOf e (X.add _ e c x.h.top) = _; cases e <;> rfl
    have s2 : seqOf (!e) x1 = seqOf (!e) x := by show seqOf (!e) (X.add _ e c x.h.top) = _; cases e <;> rfl
    have n1 : ∀ k, h1.nd k = if k = x.h.top then subOf e own (x.h.nd n) else x.h.nd k := fun k => rfl
    have tp : h1.top = x.h.top + 1 := rfl
    have old1 : ∀ k < x.h.top, h1.nd k = x.h.nd k := fun k hk => by rw [n1, if_neg (by omega)]
    obtain ⟨y, e1, S⟩ := ih x1 (fun k hk => by rw [t1, tp]; have := hl k (.tail _ hk); omega)
    have E : subLoop quiet op e own c (n :: r) x = subLoop quiet op e own c r x1 := by
      show bndX (handX quiet op n x.h.top _) _ = _
      rw [hand_quiet]; simp only [bndX_ok]
      have u2 : (({ x with h := h1 } : X).add e c x.h.top).ud = x.ud := by unfold X.add; split <;> rfl
      have l2 : (({ x with h := h1 } : X).add e c x.h.top).log = x.log := by unfold X.add; split <;> rfl
      show subLoop quiet op e own c r { (({ x with h := h1 } : X).add e c x.h.top) with log := (({ x with h := h1 } : X).add e c x.h.top).log ++ due op n x.h.top (((({ x with h := h1 } : X).add e c x.h.top).ud n).getD []) } = _
      rw [u2, l2]
    have St := S.top; have So := S.old; have Sn := S.new; have Sm := S.mine; have Sr := S.rest; have Sl := S.log
    rw [t1, tp] at St So Sm Sl; rw [t1] at Sn; rw [tp] at Sn
    refine ⟨y, E.trans e1, by rw [St]; simp; omega, fun k hk => by rw [So k (by omega), old1 k hk], fun i m hi => ?_, ?_, fun j hj => ?_, S.other.trans s2, ?_, S.ud.trans u1⟩
    · cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rw [Nat.add_zero, So _ (by omega), n1, if_pos rfl]
      | succ i =>
        have hi : r[i]? = some m := by simpa using hi
        have := Sn i m hi
        rw [show x.h.top + (i + 1) = x.h.top + 1 + i by omega, this, old1 m (hl m (.tail _ (List.mem_of_getElem? hi)))]
    · rw [Sm, s1]; simp only [if_true]; simp [List.range'_succ]
    · rw [Sr j hj, s1]; simp only [if_neg hj]
    · rw [Sl, u1]; show (x.log ++ due op n x.h.top ((x.ud n).getD [])) ++ _ = _
      simp [callsFor, List.range'_succ, List.append_assoc]

/-- y is x with a copy c of the DocumentType s: the node `u`, and if deep one new Notation for each of s, then one new Entity for each, in their order, with the names, the ids and (Entity) notationName, actualEncoding, encoding and version, and `own` as their ownerDocument. The lists of c have just these. The calls are for the notations, then for the entities, then for s itself. All else is as it was. -/
structure TypeCopy (x y : X) (s c op : Nat) (own : Option Nat) (u : Nd) (deep : Bool) : Prop where
  node : y.h.nd c = u
  old : ∀ k < x.h.top, y.h.nd k = x.h.nd k
  top : y.h.top = c + 1 + (if deep = true then (x.nots s).length + (x.ents s).length else 0)
  nots : y.nots c = if deep = true then List.range' (c + 1) (x.nots s).length else []
  ents : y.ents c = if deep = true then List.range' (c + 1 + (x.nots s).length) (x.ents s).length else []
  notation_ : deep = true → ∀ i n, (x.nots s)[i]? = some n → y.h.nd (c + 1 + i) = { ty := 12, name := (x.h.nd n).name, pub := (x.h.nd n).pub, sys := (x.h.nd n).sys, doc := own }
  entity : deep = true → ∀ i n, (x.ents s)[i]? = some n → y.h.nd (c + 1 + (x.nots s).length + i) =
    { ty := 6, name := (x.h.nd n).name, pub := (x.h.nd n).pub, sys := (x.h.nd n).sys, pre := (x.h.nd n).pre, sub := (x.h.nd n).sub, enc := (x.h.nd n).enc, ver := (x.h.nd n).ver, doc := own }
  others : ∀ j ≠ c, y.nots j = x.nots j ∧ y.ents j = x.ents j
  log : y.log = x.log ++ (if deep = true then callsFor op x.ud ((x.nots s).zip (List.range' (c + 1) (x.nots s).length)) ++ callsFor op x.ud ((x.ents s).zip (List.range' (c + 1 + (x.nots s).length) (x.ents s).length)) else []) ++ due op s c ((x.ud s).getD [])
  ud : y.ud = x.ud
/-- The numbers of s, its entities and its notations are taken. -/
def Low (x : X) (s : Nat) : Prop := s < x.h.top ∧ (∀ n ∈ x.nots s, n < x.h.top) ∧ ∀ n ∈ x.ents s, n < x.h.top
/-- `clone = DocumentType(...)`, the two loops and the call for s, as in both methods -/
def typeSteps (fails : Fl) (op : Nat) (own : Option Nat) (s : Nat) (deep : Bool) (u : Nd) (x : X) : RX Nat :=
  let (c, x) := newDt u x
  bndX (if deep = true then bndX (subLoop fails op false own c (x.nots s) x) fun _ x => subLoop fails op true own c (x.ents s) x else (.ok (), x)) fun _ x =>
  bndX (handX fails op s c x) fun _ x => (.ok c, x)
theorem typeSteps_ok (op : Nat) (own : Option Nat) (s : Nat) (deep : Bool) (u : Nd) (x : X) (lo : Low x s) :
    ∃ y, typeSteps quiet op own s deep u x = (.ok x.h.top, y) ∧ TypeCopy x y s x.h.top op own u deep := by
  let x0 : X := (newDt u x).2
  have sc : s ≠ x.h.top := by have := lo.1; omega
  have t0 : x0.h.top = x.h.top + 1 := rfl
  have n0 : ∀ k, x0.h.nd k = if k = x.h.top then u else x.h.nd k := fun _ => rfl
  have nk : ∀ j, x0.nots j = if j = x.h.top then [] else x.nots j := fun _ => rfl
  have ek : ∀ j, x0.ents j = if j = x.h.top then [] else x.ents j := fun _ => rfl
  have nn : x0.nots s = x.nots s := by rw [nk, if_neg sc]
  have en : x0.ents s = x.ents s := by rw [ek, if_neg sc]
  have ol0 : ∀ k < x.h.top, x0.h.nd k = x.h.nd k := fun k hk => by rw [n0, if_neg (by omega)]
  cases deep with
  | false =>
    refine ⟨{ x0 with log := x.log ++ due op s x.h.top ((x.ud s).getD []) }, ?_, ?_⟩
    · show bndX (handX quiet op s x.h.top x0) _ = _; rw [hand_quiet]; rfl
    · exact ⟨by show x0.h.nd _ = _; rw [n0, if_pos rfl], ol0, rfl, by show x0.nots _ = _; rw [nk, if_pos rfl]; rfl, by show x0.ents _ = _; rw [ek, if_pos rfl]; rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun j hj => ⟨by show x0.nots j = _; rw [nk, if_neg hj], by show x0.ents j = _; rw [ek, if_neg hj]⟩, by simp, rfl⟩
  | true =>
    obtain ⟨y1, e1, S1⟩ := subLoop_ok op false own x.h.top (x0.nots s) x0 (fun n hn => by rw [nn] at hn; have := lo.2.1 n hn; omega)
    have o1 : y1.ents = x0.ents := S1.other
    have o2 : y1.nots x.h.top = x0.nots x.h.top ++ List.range' x0.h.top (x0.nots s).length := S1.mine
    have o3 : ∀ j ≠ x.h.top, y1.nots j = x0.nots j := S1.rest
    obtain ⟨y2, e2, S2⟩ := subLoop_ok op true own x.h.top (y1.ents s) y1 (fun n hn => by rw [o1, en] at hn; have := lo.2.2 n hn; have := S1.top; omega)
    have p1 : y2.nots = y1.nots := S2.other
    have p2 : y2.ents x.h.top = y1.ents x.h.top ++ List.range' y1.h.top (y1.ents s).length := S2.mine
    have p3 : ∀ j ≠ x.h.top, y2.ents j = y1.ents j := S2.rest
    have T1 := S1.top; have O1 := S1.old; have N1 := S1.new; have L1 := S1.log; have O2 := S2.old; have N2 := S2.new; have L2 := S2.log; have T2 := S2.top
    rw [nn, t0] at T1 L1; rw [t0] at O1 N1; rw [nn] at N1
    rw [o1, en] at T2 N2 L2 p2; rw [T1] at T2 N2 L2 p2 O2
    rw [ek, if_pos rfl, List.nil_append] at p2
    rw [nk, if_pos rfl, List.nil_append, nn, t0] at o2
    have u2 : y2.ud = x.ud := S2.ud.trans S1.ud
    rw [S1.ud] at L2
    refine ⟨{ y2 with log := y2.log ++ due op s x.h.top ((x.ud s).getD []) }, ?_, ?_⟩
    · show bndX (bndX (subLoop quiet op false own x.h.top (x0.nots s) x0) _) _ = _
      rw [e1]; simp only [bndX_ok]; rw [e2]; simp only [bndX_ok]; rw [hand_quiet, u2]; rfl
    · refine ⟨?_, fun k hk => ?_, ?_, ?_, ?_, fun _ i n hi => ?_, fun _ i n hi => ?_, fun j hj => ⟨?_, ?_⟩, ?_, u2⟩
      · show y2.h.nd _ = _; rw [O2 _ (by omega), O1 _ (by omega), n0, if_pos rfl]
      · show y2.h.nd _ = _; rw [O2 _ (by omega), O1 _ (by omega), ol0 k hk]
      · show y2.h.top = _; rw [T2, if_pos rfl]; omega
      · show y2.nots _ = _; rw [p1, o2, if_pos rfl]
      · show y2.ents _ = _; rw [p2, if_pos rfl]
      · have lt := lo.2.1 n (List.mem_of_getElem? hi)
        have li : i < (x.nots s).length := (List.getElem?_eq_some_iff.1 hi).1
        show y2.h.nd _ = _; rw [O2 _ (by omega), N1 i n hi, ol0 n lt]; rfl
      · have lt := lo.2.2 n (List.mem_of_getElem? hi)
        show y2.h.nd _ = _; rw [N2 i n hi, O1 _ (by omega), ol0 n lt]; rfl
      · show y2.nots j = _; rw [p1, o3 j hj, nk, if_neg hj]
      · show y2.ents j = _; rw [p3 j hj, o1, ek, if_neg hj]
      · show y2.log ++ _ = _; rw [L2, L1, if_pos rfl]; show ((x.log ++ callsFor op x.ud _) ++ _) ++ _ = _
        simp only [List.append_assoc]; rfl

theorem bndX_assoc (r : RX α) (f : α → X → RX β) (g : β → X → RX γ) : bndX (bndX r f) g = bndX r fun a x => bndX (f a x) g := by
  obtain ⟨r, x⟩ := r; cases r <;> rfl
/-- `t.cloneNode(deep)` of a DocumentType t: None, with nothing changed, if it has an ownerDocument; else a new DocumentType with the name alone (no ids, no internalSubset, no ownerDocument), and if deep with copies of the notations and the entities, which have no ownerDocument either. The operation is NODE_CLONED. If a handler raises, `Stops` says what has been called. -/
def TypeCloneLaw (f : Fl → Nat → Bool → X → RX (Option Nat)) : Prop :=
  (∀ s deep, Stops fun q => f q s deep) ∧ ∀ s deep x,
    ((x.h.nd s).doc ≠ none → ∀ q, f q s deep x = (.ok none, x)) ∧
    ((x.h.nd s).doc = none → Low x s → ∃ y, f quiet s deep x = (.ok (some x.h.top), y) ∧ TypeCopy x y s x.h.top 1 none { ty := 10, name := (x.h.nd s).name, noName := (x.h.nd s).noName } deep)
theorem typeCloneLaw_proven : TypeCloneLaw cloneType := by
  refine ⟨cloneType_stops, fun s deep x => ⟨fun hd q => by unfold cloneType; rw [if_neg hd], fun hd lo => ?_⟩⟩
  obtain ⟨y, e, C⟩ := typeSteps_ok 1 none s deep { ty := 10, name := (x.h.nd s).name, noName := (x.h.nd s).noName } x lo
  refine ⟨y, ?_, C⟩
  have : cloneType quiet s deep x = bndX (typeSteps quiet 1 none s deep { ty := 10, name := (x.h.nd s).name, noName := (x.h.nd s).noName } x) fun c x => (.ok (some c), x) := by
    unfold cloneType; rw [if_pos hd]
    unfold typeSteps
    simp only [bndX_assoc]; rfl
  rw [this, e]; rfl

/-- The DocumentType 0 with one notation (1) and one entity (2), whose handler is 5, and data at 0 with the handler 6 -/
def withSubs : X :=
  { h := heap [{ ty := 10, name := cs "a", pub := some (cs "p") }, { ty := 12, name := cs "n", pub := some (cs "q") }, { ty := 6, name := cs "e", pre := some (cs "n"), enc := some (cs "utf-8") }],
    ents := fun j => if j = 0 then [2] else [], nots := fun j => if j = 0 then [1] else [], ud := fun j => if j = 2 then some [(cs "k", 0, some 5)] else if j = 0 then some [(cs "k", 0, some 6)] else none }
theorem withSubs_low : Low withSubs 0 := by refine ⟨by decide, ?_, ?_⟩ <;> · intro n h; cases List.mem_singleton.1 h; decide
theorem sndX_of {α : Type} {x : RX α} {r : Except E α} {g : X} (e : x = (r, g)) : x.2 = g := by rw [e]
/-- a copy without entities and notations -/
theorem typeClone_wrong1 : ¬ TypeCloneLaw fun q s deep x => cloneType q s false x := fun H => by
  obtain ⟨y, e, C⟩ := (H.2 0 true withSubs).2 rfl withSubs_low
  have := sndX_of e; subst this; have := C.ents; revert this; decide
/-- the copy shares the entities of the original -/
theorem typeClone_wrong2 : ¬ TypeCloneLaw fun q s deep x => match cloneType q s false x with | (r, y) => (r, { y with ents := fun j => if j = x.h.top ∧ deep = true then x.ents s else y.ents j }) := fun H => by
  obtain ⟨y, e, C⟩ := (H.2 0 true withSubs).2 rfl withSubs_low
  have := sndX_of e; subst this; have := C.ents; revert this; decide
/-- the ids are copied too -/
theorem typeClone_wrong3 : ¬ TypeCloneLaw fun q s deep x => match cloneType q s deep x with | (r, y) => (r, { y with h := y.h.upd x.h.top fun u => { u with pub := (x.h.nd s).pub } }) := fun H => by
  obtain ⟨y, e, C⟩ := (H.2 0 true withSubs).2 rfl withSubs_low
  have := sndX_of e; subst this; have := C.node; revert this; decide
/-- the handlers are not called for the entities -/
theorem typeClone_wrong4 : ¬ TypeCloneLaw fun q s deep x => match cloneType q s deep { x with ud := fun j => if j = s then x.ud j else none } with | (r, y) => (r, { y with ud := x.ud }) := fun H => by
  obtain ⟨y, e, C⟩ := (H.2 0 true withSubs).2 rfl withSubs_low
  have := sndX_of e; subst this; have := C.log; revert this; decide
/-- a DocumentType of a Document is copied too -/
theorem typeClone_wrong5 : ¬ TypeCloneLaw fun q s deep x => match cloneType q s deep { x with h := x.h.upd s fun u => { u with doc := none } } with | (r, y) => (r, { y with h := y.h.upd s fun u => { u with doc := (x.h.nd s).doc } }) := fun H => by
  have := congrArg (·.1.toOption) ((H.2 0 false { h := heap [{ ty := 10, doc := some 1 }] }).1 (by decide) quiet); revert this; decide
end PyLean.TextLibs.Dom.Mend
