import PyLean.TextLibs.Dom.MendEasy
import PyLean.TextLibs.Dom.Clone

/-! `_clone_node` and `DocumentType.cloneNode` with user data handlers, entities and notations (Lib/xml/dom/minidom.py:1341-1366, 1903-1982) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Easy

/-- The heap with what the other models leave out: `entities._seq` and `notations._seq` of a DocumentType, `_user_data` of each node, and the calls of handlers so far. An Entity has its notationName in `pre` and its actualEncoding in `sub`. -/
structure X where
  h : H
  ents : Nat → List Nat := fun _ => []
  nots : Nat → List Nat := fun _ => []
  ud : Nat → UD := fun _ => none
  log : List Call := []
/-- What a handler does with a call: nothing, or it raises. -/
abbrev Fl := Call → Option E
def quiet : Fl := fun _ => none
abbrev RX (α : Type) := Except E α × X
def bndX (r : RX α) (f : α → X → RX β) : RX β := match r with | (.ok a, x) => f a x | (.error e, x) => (.error e, x)
@[simp] theorem bndX_ok (a : α) (x : X) (f : α → X → RX β) : bndX (.ok a, x) f = f a x := rfl
@[simp] theorem bndX_err (e : E) (x : X) (f : α → X → RX β) : bndX (.error e, x) f = (.error e, x) := rfl
/-- A step that only touches the heap -/
def onH (f : H → R α) (x : X) : RX α := ((f x.h).1, { x with h := (f x.h).2 })
/-- `s._call_user_data_handler(op, s, d)` -/
def handX (fails : Fl) (op s d : Nat) (x : X) : RX Unit := let r := callHandler (fun c u => (fails c, u)) op s d (x.ud s) x.log; (r.1, { x with log := r.2.2 })

/-- `Notation(n.nodeName, n.publicId, n.systemId)`, or an Entity with the four names and then the three other attributes; `own` is the ownerDocument that it gets. -/
def subOf (e : Bool) (own : Option Nat) (n : Nd) : Nd :=
  if e then { ty := 6, name := n.name, pub := n.pub, sys := n.sys, pre := n.pre, sub := n.sub, enc := n.enc, ver := n.ver, doc := own } else { ty := 12, name := n.name, pub := n.pub, sys := n.sys, doc := own }
def X.add (x : X) (e : Bool) (c n : Nat) : X :=
  if e then { x with ents := fun j => if j = c then x.ents c ++ [n] else x.ents j } else { x with nots := fun j => if j = c then x.nots c ++ [n] else x.nots j }
/-- `for n in self.notations._seq: ...` (:1351-1354, :1956-1961) and `for e in self.entities._seq: ...` (:1355-1362, :1962-1971) -/
def subLoop (fails : Fl) (op : Nat) (e : Bool) (own : Option Nat) (c : Nat) : List Nat → X → RX Unit
  | [], x => (.ok (), x)
  | n :: r, x =>
    let (k, h) := alloc (subOf e own (x.h.nd n)) x.h
    bndX (handX fails op n k (({ x with h := h } : X).add e c k)) fun _ x => subLoop fails op e own c r x
/-- `DocumentType(None)` with its name set, with two empty lists -/
def newDt (u : Nd) (x : X) : Nat × X :=
  let (c, h) := alloc u x.h
  (c, { x with h := h, ents := fun j => if j = c then [] else x.ents j, nots := fun j => if j = c then [] else x.nots j })
/-- `DocumentType.cloneNode` (:1341-1366) -/
def cloneType (fails : Fl) (s : Nat) (deep : Bool) (x : X) : RX (Option Nat) :=
  if (x.h.nd s).doc = none then
    let (c, x) := newDt { ty := 10, name := (x.h.nd s).name, noName := (x.h.nd s).noName } x
    bndX (if deep = true then bndX (subLoop fails 1 false none c (x.nots s) x) fun _ x => subLoop fails 1 true none c (x.ents s) x else (.ok (), x)) fun _ x =>
    bndX (handX fails 1 s c x) fun _ x => (.ok (some c), x)
  else (.ok none, x)
/-- `for child in node.childNodes: clone.appendChild(_clone_node(child, deep, newOwnerDocument))` -/
def kidsX (f : Nat → X → RX Nat) (c : Nat) : List Nat → X → RX Unit
  | [], x => (.ok (), x)
  | k :: r, x => bndX (f k x) fun k x => bndX (onH (appendChild 2 c k) x) fun _ x => kidsX f c r x
/-- `_clone_node(node, deep, newOwnerDocument)` (:1903-1982). A Text, a CDATASection, a ProcessingInstruction, a Comment and an Attr are made as in `cloneNode_`, whose branches mirror :1933-1946; so is the last one (:1976). -/
def cloneX (fails : Fl) : Nat → Nat → Bool → Nat → X → RX Nat
  | 0, _, _, _, x => (.error outOfFuel, x)
  | n + 1, s, deep, d, x =>
    if (x.h.nd s).doc = none then (.error (noneHas "isSameNode"), x) else
    let op := if (x.h.nd s).doc = some d then 1 else 2
    match (x.h.nd s).ty with
    | 1 =>
      let (c, h) := createElementNS d (x.h.nd s).ns (x.h.nd s).name x.h
      let h := ensure s h
      bndX (onH (cloneAttrs c ((attrsOf h s).map (·.2))) { x with h := h }) fun _ x =>
      bndX (if deep = true then kidsX (cloneX fails n · deep d) c (x.h.nd s).kids x else (.ok (), x)) fun _ x =>
      bndX (handX fails op s c x) fun _ x => (.ok c, x)
    | 11 =>
      let (c, h) := createDocumentFragment d x.h
      bndX (if deep = true then kidsX (cloneX fails n · deep d) c (h.nd s).kids { x with h := h } else (.ok (), { x with h := h })) fun _ x =>
      bndX (handX fails op s c x) fun _ x => (.ok c, x)
    | 10 =>
      if (x.h.nd s).doc = some d then (.error ⟨"AssertionError", []⟩, x) else
      let (c, x) := newDt { ty := 10, name := (nssplit (x.h.nd s).name).2, pub := (x.h.nd s).pub, sys := (x.h.nd s).sys, doc := some d, noName := decide ((x.h.nd s).name = []) } x
      bndX (if deep = true then bndX (subLoop fails 2 false (some d) c (x.nots s) x) fun _ x => subLoop fails 2 true (some d) c (x.ents s) x else (.ok (), x)) fun _ x =>
      bndX (handX fails 2 s c x) fun _ x => (.ok c, x)
    | _ => bndX (onH (cloneNode_ (n + 1) s deep d) x) fun c x => bndX (handX fails op s c x) fun _ x => (.ok c, x)

/-! ### A handler that raises -/
/-- A method that may call handlers makes, one after the other, the calls L that it makes when none raises. If none of L raises, the result and all it leaves are as then; the exception of the first that raises comes out, and the later calls are not made. -/
def Stops (f : Fl → X → RX α) : Prop := ∀ x, ∃ L, (f quiet x).2.log = x.log ++ L ∧ ∀ fails,
  ((∀ c ∈ L, fails c = none) → f fails x = f quiet x) ∧ ∀ a c b e, L = a ++ c :: b → (∀ y ∈ a, fails y = none) → fails c = some e → ∃ z, f fails x = (.error e, z) ∧ z.log = x.log ++ a ++ [c]
theorem stops_plain (g : X → RX α) (hg : ∀ x, (g x).2.log = x.log) : Stops (fun _ => g) := fun x =>
  ⟨[], by simp [hg], fun _ => ⟨fun _ => rfl, fun a c b e h => by simp at h⟩⟩
theorem stops_bnd {f : Fl → X → RX α} {g : Fl → α → X → RX β} (F : Stops f) (G : ∀ a, Stops fun q => g q a) : Stops fun q x => bndX (f q x) (g q) := by
  intro x
  obtain ⟨L1, l1, p1⟩ := F x
  cases hq : f quiet x with
  | mk r x1 =>
    rw [hq] at l1
    cases r with
    | error e0 =>
      refine ⟨L1, by simp only [hq, bndX_err]; exact l1, fun fails => ⟨fun h => ?_, fun a c b e h1 h2 h3 => ?_⟩⟩
      · simp only [(p1 fails).1 h, hq, bndX_err]
      · obtain ⟨z, z1, z2⟩ := (p1 fails).2 a c b e h1 h2 h3; exact ⟨z, by simp only [z1, bndX_err], z2⟩
    | ok a0 =>
      obtain ⟨L2, l2, p2⟩ := G a0 x1
      simp only at l1
      refine ⟨L1 ++ L2, by simp only [hq, bndX_ok]; rw [l2, l1, List.append_assoc], fun fails => ⟨fun h => ?_, fun a c b e h1 h2 h3 => ?_⟩⟩
      · simp only [(p1 fails).1 fun c hc => h c (by simp [hc]), hq, bndX_ok]
        exact (p2 fails).1 fun c hc => h c (by simp [hc])
      · rcases List.append_eq_append_iff.1 h1 with ⟨a', e1, e2⟩ | ⟨c', e1, e2⟩
        · -- the call is in L2
          have q1 : f fails x = (.ok a0, x1) := by rw [(p1 fails).1 fun c hc => h2 c (by rw [e1]; simp [hc]), hq]
          obtain ⟨z, z1, z2⟩ := (p2 fails).2 a' c b e e2 (fun y hy => h2 y (by rw [e1]; simp [hy])) h3
          exact ⟨z, by simp only [q1, bndX_ok]; exact z1, by rw [z2, l1, e1]; simp⟩
        · cases c' with
          | nil =>
            simp only [List.append_nil] at e1; simp only [List.nil_append] at e2
            have q1 : f fails x = (.ok a0, x1) := by rw [(p1 fails).1 fun c hc => h2 c (by rw [← e1]; exact hc), hq]
            obtain ⟨z, z1, z2⟩ := (p2 fails).2 [] c b e e2.symm (fun y hy => by cases hy) h3
            exact ⟨z, by simp only [q1, bndX_ok]; exact z1, by rw [z2, l1, e1]; simp⟩
          | cons c1 c' =>
            simp only [List.cons_append, List.cons.injEq] at e2
            obtain ⟨z, z1, z2⟩ := (p1 fails).2 a c1 c' e e1 h2 (by rw [← e2.1]; exact h3)
            exact ⟨z, by simp only [z1, bndX_err], by rw [z2, e2.1]⟩
theorem udLoop_log (act : Act) (op s d : Nat) : ∀ l u log, (udLoop act op s d l u log).2.2 = log ++ (udLoop act op s d l u []).2.2 := by
  intro l; induction l with
  | nil => intro u log; simp [udLoop]
  | cons y r ih =>
    intro u log; obtain ⟨k, v, w⟩ := y
    cases w with
    | none => simp only [udLoop]; exact ih u log
    | some w =>
      simp only [udLoop]
      cases act ⟨w, op, k, v, s, d⟩ u with
      | mk a u' => cases a with
        | some e => simp
        | none => simp only; rw [ih u' (log ++ _), ih u' ([] ++ _)]; simp
theorem left_still (fails : Fl) (u : UD) (l : List Call) : left (fun c u => (fails c, u)) u l = u := by
  unfold left; induction l with | nil => rfl | cons _ _ ih => simpa using ih
theorem hand_quiet (op s d : Nat) (x : X) : handX quiet op s d x = (.ok (), { x with log := x.log ++ due op s d ((x.ud s).getD []) }) := by
  unfold handX; simp only [((handlerLaw_proven (fun c u => (quiet c, u)) op s d (x.ud s) x.log).1 fun _ _ _ => rfl)]
theorem stops_hand (op s d : Nat) : Stops fun q => handX q op s d := by
  intro x
  refine ⟨due op s d ((x.ud s).getD []), by show (handX quiet op s d x).2.log = _; rw [hand_quiet], fun fails => ⟨fun h => ?_, fun a c b e h1 h2 h3 => ?_⟩⟩
  · show handX fails op s d x = handX quiet op s d x; rw [hand_quiet]; unfold handX
    simp only [((handlerLaw_proven (fun c u => (fails c, u)) op s d (x.ud s) x.log).1 fun i c hc => h c (List.mem_of_getElem? hc))]
  · have g : (due op s d ((x.ud s).getD []))[a.length]? = some c := by rw [h1]; simp
    have := (handlerLaw_proven (fun c u => (fails c, u)) op s d (x.ud s) x.log).2 a.length c e g (fun j hj c' hc' => h2 c' (by
      rw [h1, List.getElem?_append_left hj] at hc'; exact List.mem_of_getElem? hc')) h3
    refine ⟨{ x with log := x.log ++ a ++ [c] }, ?_, rfl⟩
    unfold handX; simp only [this]
    have t : (due op s d ((x.ud s).getD [])).take (a.length + 1) = a ++ [c] := by rw [h1]; simp [List.take_append, List.take_of_length_le]
    rw [t, List.append_assoc]
theorem stops_pure (g : X → RX α) (hg : ∀ x, (g x).2.log = x.log) : Stops fun _ => g := stops_plain g hg
theorem stops_sub (op : Nat) (e : Bool) (own : Option Nat) (c : Nat) : ∀ l, Stops fun q => subLoop q op e own c l
  | [] => stops_pure _ fun _ => rfl
  | n :: r => by
    intro x
    have := (stops_bnd (f := fun q => handX q op n x.h.top) (g := fun q (_ : Unit) x => subLoop q op e own c r x) (stops_hand op n _) fun _ => stops_sub op e own c r) ((({ x with h := (alloc (subOf e own (x.h.nd n)) x.h).2 } : X)).add e c x.h.top)
    have l : ((({ x with h := (alloc (subOf e own (x.h.nd n)) x.h).2 } : X)).add e c x.h.top).log = x.log := by unfold X.add; split <;> rfl
    rw [l] at this; exact this
theorem stops_if (b : Bool) {f g : Fl → X → RX α} (F : Stops f) (G : Stops g) : Stops fun q x => if b = true then f q x else g q x := by cases b <;> assumption
theorem stops_at {f : Fl → X → RX α} (F : Stops f) (t : X → X) (ht : ∀ x, (t x).log = x.log) : Stops fun q x => f q (t x) := fun x => by have := F (t x); rwa [ht] at this
theorem stops_dep {f : Fl → X → RX α} (F : ∀ x, ∃ g : Fl → X → RX α, Stops g ∧ ∀ q, f q x = g q x) : Stops f := fun x => by
  obtain ⟨g, G, e⟩ := F x; simp only [e]; exact G x
/-- The end of each: the call for the node itself -/
theorem stops_last {f : Fl → X → RX Unit} (F : Stops f) (op s c : Nat) (v : α) : Stops fun q x => bndX (f q x) fun _ x => bndX (handX q op s c x) fun _ x => ((.ok v, x) : RX α) :=
  stops_bnd F fun _ => stops_bnd (g := fun _ (_ : Unit) x => ((.ok v, x) : RX α)) (stops_hand op s c) fun _ => stops_pure _ fun _ => rfl
theorem stops_subs (op : Nat) (own : Option Nat) (s c : Nat) (deep : Bool) :
    Stops fun q x => if deep = true then bndX (subLoop q op false own c (x.nots s) x) fun _ x => subLoop q op true own c (x.ents s) x else ((.ok (), x) : RX Unit) :=
  stops_if deep (stops_bnd (stops_dep fun x => ⟨_, stops_sub op false own c (x.nots s), fun _ => rfl⟩) fun _ => stops_dep fun x => ⟨_, stops_sub op true own c (x.ents s), fun _ => rfl⟩) (stops_pure _ fun _ => rfl)
theorem cloneType_stops (s : Nat) (deep : Bool) : Stops fun q => cloneType q s deep := by
  refine stops_dep fun x => ?_
  by_cases hd : (x.h.nd s).doc = none
  · refine ⟨fun q y => (fun q x' => bndX (if deep = true then bndX (subLoop q 1 false none x.h.top (x'.nots s) x') fun _ z => subLoop q 1 true none x.h.top (z.ents s) z else (.ok (), x')) fun _ x' =>
      bndX (handX q 1 s x.h.top x') fun _ x' => (.ok (some x.h.top), x')) q (newDt { ty := 10, name := (x.h.nd s).name, noName := (x.h.nd s).noName } y).2, ?_, fun q => by unfold cloneType; rw [if_pos hd]; rfl⟩
    exact stops_at (stops_last (stops_subs 1 none s x.h.top deep) 1 s x.h.top _) _ fun _ => rfl
  · exact ⟨fun _ x => (.ok none, x), stops_pure _ fun _ => rfl, fun q => by unfold cloneType; rw [if_neg hd]⟩
theorem stops_kids {f : Fl → Nat → X → RX Nat} (F : ∀ k, Stops fun q => f q k) (c : Nat) : ∀ l, Stops fun q => kidsX (f q) c l
  | [] => stops_pure _ fun _ => rfl
  | k :: r => stops_bnd (F k) fun a => stops_bnd (g := fun q (_ : Nat) x => kidsX (f q) c r x) (stops_pure _ fun _ => rfl) fun _ => stops_kids F c r
/-- The branches that make one node -/
theorem cloneX_plain (q : Fl) {n s : Nat} {deep : Bool} {d : Nat} {x : X} (hd : ¬ (x.h.nd s).doc = none) (t1 : ¬ (x.h.nd s).ty = 1) (t11 : ¬ (x.h.nd s).ty = 11) (t10 : ¬ (x.h.nd s).ty = 10) :
    cloneX q (n + 1) s deep d x = bndX (onH (cloneNode_ (n + 1) s deep d) x) fun c x' => bndX (handX q (if (x.h.nd s).doc = some d then 1 else 2) s c x') fun _ x' => (.ok c, x') := by
  unfold cloneX; rw [if_neg hd]; split <;> split <;> first | contradiction | rfl
theorem cloneX_stops : ∀ (n s : Nat) (deep : Bool) (d : Nat), Stops fun q => cloneX q n s deep d
  | 0, _, _, _ => stops_pure _ fun _ => rfl
  | n + 1, s, deep, d => by
    refine stops_dep fun x => ?_
    by_cases hd : (x.h.nd s).doc = none
    · exact ⟨fun _ x => (.error (noneHas "isSameNode"), x), stops_pure _ fun _ => rfl, fun q => by unfold cloneX; rw [if_pos hd]⟩
    have K : ∀ c, Stops fun q x => if deep = true then kidsX (cloneX q n · deep d) c (x.h.nd s).kids x else ((.ok (), x) : RX Unit) := fun c =>
      stops_if deep (stops_dep fun x => ⟨_, stops_kids (f := fun q k => cloneX q n k deep d) (fun k => cloneX_stops n k deep d) c (x.h.nd s).kids, fun _ => rfl⟩) (stops_pure _ fun _ => rfl)
    by_cases t1 : (x.h.nd s).ty = 1
    · refine ⟨fun q y => (fun q x' => bndX ((fun _ => onH (cloneAttrs x.h.top ((attrsOf (ensure s (createElementNS d (x.h.nd s).ns (x.h.nd s).name x.h).2) s).map (·.2)))) q x') fun _ x' =>
          bndX (if deep = true then kidsX (cloneX q n · deep d) x.h.top (x'.h.nd s).kids x' else (.ok (), x')) fun _ x' => bndX (handX q (if (x.h.nd s).doc = some d then 1 else 2) s x.h.top x') fun _ x' => (.ok x.h.top, x')) q
          { y with h := ensure s (createElementNS d (x.h.nd s).ns (x.h.nd s).name y.h).2 }, ?_, fun q => by unfold cloneX; rw [if_neg hd]; simp only [t1]; rfl⟩
      exact stops_at (stops_bnd (stops_pure _ fun _ => rfl) fun _ => stops_last (K _) _ s _ _) _ fun _ => rfl
    by_cases t11 : (x.h.nd s).ty = 11
    · refine ⟨fun q y => (fun q x' => bndX (if deep = true then kidsX (cloneX q n · deep d) x.h.top (x'.h.nd s).kids x' else (.ok (), x')) fun _ x' => bndX (handX q (if (x.h.nd s).doc = some d then 1 else 2) s x.h.top x') fun _ x' => (.ok x.h.top, x')) q
          { y with h := (createDocumentFragment d y.h).2 }, ?_, fun q => by unfold cloneX; rw [if_neg hd]; simp only [t11]; rfl⟩
      exact stops_at (stops_last (K _) _ s _ _) _ fun _ => rfl
    by_cases t10 : (x.h.nd s).ty = 10
    · by_cases h2 : (x.h.nd s).doc = some d
      · exact ⟨fun _ x => (.error ⟨"AssertionError", []⟩, x), stops_pure _ fun _ => rfl, fun q => by unfold cloneX; rw [if_neg hd]; simp only [t10, if_pos h2]⟩
      · refine ⟨fun q y => (fun q x' => bndX (if deep = true then bndX (subLoop q 2 false (some d) x.h.top (x'.nots s) x') fun _ z => subLoop q 2 true (some d) x.h.top (z.ents s) z else (.ok (), x')) fun _ x' =>
          bndX (handX q 2 s x.h.top x') fun _ x' => (.ok x.h.top, x')) q (newDt { ty := 10, name := (nssplit (x.h.nd s).name).2, pub := (x.h.nd s).pub, sys := (x.h.nd s).sys, doc := some d, noName := decide ((x.h.nd s).name = []) } y).2, ?_, fun q => by unfold cloneX; rw [if_neg hd]; simp only [t10, if_neg h2]; rfl⟩
        exact stops_at (stops_last (stops_subs 2 (some d) s x.h.top deep) 2 s x.h.top _) _ fun _ => rfl
    · refine ⟨fun q => fun y => bndX ((fun _ => onH (cloneNode_ (n + 1) s deep d)) q y) fun c y => bndX (handX q (if (x.h.nd s).doc = some d then 1 else 2) s c y) fun _ y => (.ok c, y), ?_, fun q => cloneX_plain q hd t1 t11 t10⟩
      exact stops_bnd (stops_pure _ fun _ => rfl) fun c => stops_bnd (g := fun _ (_ : Unit) x => ((.ok c, x) : RX Nat)) (stops_hand _ s c) fun _ => stops_pure _ fun _ => rfl
end PyLean.TextLibs.Dom.Mend
