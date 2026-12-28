import PyLean.TextLibs.Dom.More
import PyLean.TextLibs.Dom.Easy

/-! User data handlers with all that they are called with, `TypeInfo.__repr__`, `createDocumentType`, `createTextNode` and `createCDATASection` for any object, `Document.isSupported` (Lib/xml/dom/minidom.py), each law with wrong functions that it excludes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Easy

/-! ### `Node._call_user_data_handler` (:258-262) -/
/-- `handler.handle(operation, key, data, src, dst)`; objects are numbers. -/
structure Call where
  h : Nat
  op : Nat
  key : T
  data : Nat
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr
abbrev Ent := T × Nat × Option Nat
/-- What the handlers do: raise or not, and leave the `_user_data` of the node as they like. -/
abbrev Act := Call → UD → Option E × UD
abbrev Ran := Except E Unit × UD × List Call
def udLoop (act : Act) (op src dst : Nat) : List Ent → UD → List Call → Ran
  | [], u, log => (.ok (), u, log)
  | (_, _, none) :: r, u, log => udLoop act op src dst r u log
  | (k, d, some h) :: r, u, log => match act ⟨h, op, k, d, src, dst⟩ u with
    | (some e, u) => (.error e, u, log ++ [⟨h, op, k, d, src, dst⟩])
    | (none, u) => udLoop act op src dst r u (log ++ [⟨h, op, k, d, src, dst⟩])
/-- The loop runs over a copy of the items: `list(self._user_data.items())`. -/
def callHandler (act : Act) (op src dst : Nat) (u : UD) (log : List Call) : Ran := match u with
  | none => (.ok (), u, log)
  | some l => udLoop act op src dst l u log

/-- The calls that are due: one for each entry with a handler, in the order of the dict -/
def due (op src dst : Nat) (l : List Ent) : List Call := l.filterMap fun e => e.2.2.map fun h => ⟨h, op, e.1, e.2.1, src, dst⟩
/-- `_user_data` after these calls -/
def left (act : Act) (u : UD) (l : List Call) : UD := l.foldl (fun u c => (act c u).2) u
/-- Every entry that has a handler when the method begins gets one call with (operation, key, data, src, dst), in the order of the dict, whatever the handlers do with the user data of the node meanwhile. If the call number i is the first that raises, its exception comes out and the later ones are not made. -/
def HandlerLaw (f : Act → Nat → Nat → Nat → UD → List Call → Ran) : Prop := ∀ act op src dst u log, let cs := due op src dst (u.getD [])
  ((∀ i c, cs[i]? = some c → (act c (left act u (cs.take i))).1 = none) → f act op src dst u log = (.ok (), left act u cs, log ++ cs)) ∧
  ∀ i c e, cs[i]? = some c → (∀ j < i, ∀ c', cs[j]? = some c' → (act c' (left act u (cs.take j))).1 = none) → (act c (left act u (cs.take i))).1 = some e →
    f act op src dst u log = (.error e, left act u (cs.take (i + 1)), log ++ cs.take (i + 1))
theorem udLoop_ok (act : Act) (op src dst : Nat) : ∀ (l : List Ent) (u : UD) (log : List Call), let cs := due op src dst l
    ((∀ i c, cs[i]? = some c → (act c (left act u (cs.take i))).1 = none) → udLoop act op src dst l u log = (.ok (), left act u cs, log ++ cs)) ∧
    ∀ i c e, cs[i]? = some c → (∀ j < i, ∀ c', cs[j]? = some c' → (act c' (left act u (cs.take j))).1 = none) → (act c (left act u (cs.take i))).1 = some e →
      udLoop act op src dst l u log = (.error e, left act u (cs.take (i + 1)), log ++ cs.take (i + 1)) := by
  intro l
  induction l with
  | nil => intro u log; exact ⟨fun _ => by simp [udLoop, due, left], fun i c e h => by simp [due] at h⟩
  | cons x r ih =>
    intro u log
    obtain ⟨k, d, hd⟩ := x
    cases hd with
    | none =>
      have : due op src dst ((k, d, none) :: r) = due op src dst r := by simp [due]
      simp only [this, udLoop]; exact ih u log
    | some h =>
      have q : due op src dst ((k, d, some h) :: r) = ⟨h, op, k, d, src, dst⟩ :: due op src dst r := by simp [due]
      simp only [q, udLoop]
      cases ha : act ⟨h, op, k, d, src, dst⟩ u with
      | mk a u' =>
        have hl : ∀ m : List Call, left act u (⟨h, op, k, d, src, dst⟩ :: m) = left act u' m := fun m => by simp [left, ha]
        cases a with
        | some e' =>
          refine ⟨fun H => ?_, fun i c e hc H he => ?_⟩
          · have := H 0 _ rfl; simp [left, ha] at this
          · cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
              simp only [List.take_zero, left, List.foldl_nil, ha, Option.some.injEq] at he; subst he
              simp [left, ha]
            | succ i => have := H 0 (by omega) _ rfl; simp [left, ha] at this
        | none =>
          obtain ⟨i1, i2⟩ := ih u' (log ++ [⟨h, op, k, d, src, dst⟩])
          refine ⟨fun H => ?_, fun i c e hc H he => ?_⟩
          · have := i1 fun i c hc => by have := H (i + 1) c (by simpa using hc); simpa [hl] using this
            simp only [this, hl, List.append_assoc, List.cons_append, List.nil_append]
          · cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
              simp [left, ha] at he
            | succ i =>
              have := i2 i c e (by simpa using hc) (fun j hj c' hc' => by have := H (j + 1) (by omega) c' (by simpa using hc'); simpa [hl] using this) (by simpa [hl] using he)
              simp only [this, List.take_succ_cons, hl, List.append_assoc, List.cons_append, List.nil_append]
theorem handlerLaw_proven : HandlerLaw callHandler := by
  intro act op src dst u log
  cases u with
  | none => exact ⟨fun _ => by simp [callHandler, due, left], fun i c e h => by simp [due] at h⟩
  | some l => exact udLoop_ok act op src dst l (some l) log
def quietAct : Act := fun _ u => (none, u)
/-- src and dst exchanged -/
theorem handler_wrong1 : ¬ HandlerLaw fun act op src dst => callHandler act op dst src := fun H => by
  have := congrArg (fun r => r.2.2) ((H quietAct 1 7 8 (some [([], 0, some 5)]) []).1 (fun _ _ _ => rfl)); revert this; decide
/-- a loop over the dict as it is now: a handler that empties it ends the calls -/
def liveHandler (act : Act) (op src dst : Nat) (u : UD) (log : List Call) : Ran := match u with
  | some (x :: r) => match udLoop act op src dst [x] u log with
    | (.ok _, some [], log) => (.ok (), some [], log)
    | (.ok _, u, log) => udLoop act op src dst r u log
    | z => z
  | _ => (.ok (), u, log)
theorem handler_wrong2 : ¬ HandlerLaw liveHandler := fun H => by
  have := congrArg (fun r => r.2.2) ((H (fun _ _ => (none, some [])) 1 7 8 (some [([], 0, some 5), ([1], 0, some 6)]) []).1 (fun _ _ _ => rfl)); revert this; decide
/-- the exception of a handler is swallowed -/
theorem handler_wrong3 : ¬ HandlerLaw fun act => callHandler fun c u => (none, (act c u).2) := fun H => by
  have := congrArg (fun r => r.2.2) ((H (fun _ u => (some notFound, u)) 1 7 8 (some [([], 0, some 5), ([1], 0, some 6)]) []).2 0 _ notFound rfl (fun j hj => absurd hj (by omega)) rfl); revert this; decide
/-- only the first entry -/
theorem handler_wrong4 : ¬ HandlerLaw fun act op src dst u log => callHandler act op src dst (u.map (List.take 1)) log := fun H => by
  have := congrArg (fun r => r.2.2) ((H quietAct 1 7 8 (some [([], 0, some 5), ([1], 0, some 6)]) []).1 (fun _ _ _ => rfl)); revert this; decide

/-! ### `TypeInfo.__repr__` (:662-667) -/
/-- `%r` of a text or None -/
def pr (quote : T → T) : Option T → T | none => cs "None" | some t => quote t
def infoRepr (quote : T → T) (cls : T) (ns name : Option T) : T :=
  if full ns = true then cs "<" ++ cls ++ cs " " ++ pr quote name ++ cs " (from " ++ pr quote ns ++ cs ")>"
  else cs "<" ++ cls ++ cs " " ++ pr quote name ++ cs ">"
/-- The class (TypeInfo or the name of a subclass), the name, which is None for `_no_type`, and the namespace if it is neither None nor empty -/
def InfoReprLaw (f : (T → T) → T → Option T → Option T → T) : Prop := ∀ quote cls,
  f quote cls none none = cs "<" ++ cls ++ cs " None>" ∧ f quote cls (some []) none = cs "<" ++ cls ++ cs " None>" ∧
  (∀ n, f quote cls none (some n) = cs "<" ++ cls ++ cs " " ++ quote n ++ cs ">" ∧ f quote cls (some []) (some n) = cs "<" ++ cls ++ cs " " ++ quote n ++ cs ">") ∧
  ∀ u, u ≠ [] → f quote cls (some u) none = cs "<" ++ cls ++ cs " None (from " ++ quote u ++ cs ")>" ∧
    ∀ n, f quote cls (some u) (some n) = cs "<" ++ cls ++ cs " " ++ quote n ++ cs " (from " ++ quote u ++ cs ")>"
theorem infoReprLaw_proven : InfoReprLaw infoRepr := by
  intro quote cls
  refine ⟨?_, ?_, fun n => ⟨rfl, rfl⟩, fun u hu => ?_⟩
  · show cs "<" ++ cls ++ cs " " ++ cs "None" ++ cs ">" = _
    simp only [List.append_assoc]; rfl
  · show cs "<" ++ cls ++ cs " " ++ cs "None" ++ cs ">" = _
    simp only [List.append_assoc]; rfl
  · cases u with
    | nil => exact absurd rfl hu
    | cons c r =>
      refine ⟨?_, fun n => rfl⟩
      show cs "<" ++ cls ++ cs " " ++ cs "None" ++ cs " (from " ++ quote (c :: r) ++ cs ")>" = _
      simp only [List.append_assoc]; rfl
/-- None is written as the empty text -/
theorem info_wrong1 : ¬ InfoReprLaw fun q c ns n => infoRepr q c ns (some (n.getD [])) := fun H => absurd (H id []).1 (by decide)
/-- an empty namespace is written -/
theorem info_wrong2 : ¬ InfoReprLaw fun q c ns n => match ns with | some u => cs "<" ++ c ++ cs " " ++ pr q n ++ cs " (from " ++ q u ++ cs ")>" | none => infoRepr q c ns n := fun H => absurd (H id []).2.1 (by decide)
/-- name and namespace exchanged -/
theorem info_wrong3 : ¬ InfoReprLaw fun q c ns n => infoRepr q c n ns := fun H => absurd ((H id []).2.2.1 [65]).1 (by decide)

/-! ### `DOMImplementation.createDocumentType` (:1492-1496), `DocumentType.__init__` (:1330-1336) -/
/-- The attributes of a DocumentType. The ids may be any objects. -/
structure DocT (P : Type) where
  name : Option T := none
  nodeName : Option T := none
  pub : Option P := none
  sys : Option P := none
  sub : Option T := none
  entities : List Nat := []
  notations : List Nat := []
  doc : Option Nat := none
  parent : Option Nat := none
  prev : Option Nat := none
  next : Option Nat := none
  deriving DecidableEq, Repr
def dtInit (P : Type) (q : Option T) : DocT P :=
  let x : DocT P := {}
  let x := if full q = true then { x with name := some (nssplit (q.getD [])).2 } else x
  { x with nodeName := x.name }
def mkDoctype {P : Type} (q : Option T) (pub sys : Option P) : DocT P :=
  let x := dtInit P q
  let x := { x with pub := pub }
  { x with sys := sys }
/-- name and nodeName are None for None and for the empty text, else what is behind the first colon, or the whole; the ids are the arguments; every other attribute has its default. -/
def DoctypeLaw (f : Option T → Option Nat → Option Nat → DocT Nat) : Prop := ∀ pub sys,
  f none pub sys = { pub := pub, sys := sys } ∧ f (some []) pub sys = { pub := pub, sys := sys } ∧
  (∀ q, q ≠ [] → 58 ∉ q → f (some q) pub sys = { name := some q, nodeName := some q, pub := pub, sys := sys }) ∧
  ∀ a b, 58 ∉ a → f (some (a ++ 58 :: b)) pub sys = { name := some b, nodeName := some b, pub := pub, sys := sys }
theorem doctypeLaw_proven : DoctypeLaw mkDoctype := by
  intro pub sys
  refine ⟨rfl, rfl, fun q h1 h2 => ?_, fun a b h => ?_⟩
  · have f1 : full (some q) = true := by cases q with | nil => exact absurd rfl h1 | cons _ _ => rfl
    unfold mkDoctype dtInit; simp only [f1, if_true, Option.getD_some, (splitLaw_proven q).1 h2]
  · have f1 : full (some (a ++ 58 :: b)) = true := by cases a <;> rfl
    unfold mkDoctype dtInit; simp only [f1, if_true, Option.getD_some, (splitLaw_proven []).2 a b h]
/-- the empty text stays the empty text -/
theorem doctype_wrong1 : ¬ DoctypeLaw fun q p s => { mkDoctype q p s with name := q.map fun q => (nssplit q).2, nodeName := q.map fun q => (nssplit q).2 } := fun H => absurd (H none none).2.1 (by decide)
/-- nodeName keeps the prefix -/
theorem doctype_wrong2 : ¬ DoctypeLaw fun q p s => { mkDoctype q p s with nodeName := if full q then q else none } := fun H => absurd ((H none none).2.2.2 [65] [66] (by decide)) (by decide)
/-- the two ids exchanged -/
theorem doctype_wrong3 : ¬ DoctypeLaw fun q p s => mkDoctype q s p := fun H => absurd (H (some 1) none).1 (by decide)

/-! ### `Document.createTextNode` (:1697-1703), `createCDATASection` (:1705-1711) for any object -/
def notText : E := err "TypeError" "node contents must be a string"
def createTextOf (d : Nat) (data : T ⊕ Nat) (h : H) : R Nat := match data with
  | .inr _ => (.error notText, h)
  | .inl s =>
    let (t, h) := newText 3 h
    let h := h.sData t s
    (.ok t, h.upd t fun x => { x with doc := some d })
def createCDATAOf (d : Nat) (data : T ⊕ Nat) (h : H) : R Nat := match data with
  | .inr _ => (.error notText, h)
  | .inl s =>
    let (c, h) := newText 4 h
    let h := h.sData c s
    (.ok c, h.upd c fun x => { x with doc := some d })
/-- A text makes one node, `h.top`, of the class with that text, whose ownerDocument is d and which is in no tree; no other node changes. Any other object (a number stands for it) raises TypeError and nothing is made. -/
def TextOfLaw (ty : Nat) (name : T) (f : Nat → T ⊕ Nat → H → R Nat) : Prop := ∀ d (h : H),
  (∀ o, f d (.inr o) h = (.error (err "TypeError" "node contents must be a string"), h)) ∧
  ∀ t, ∃ h', f d (.inl t) h = (.ok h.top, h') ∧ h'.top = h.top + 1 ∧ (∀ x, x ≠ h.top → h'.nd x = h.nd x) ∧ h'.nd h.top = { ty := ty, name := name, data := t, doc := some d }
theorem textOf_ok (ty d : Nat) (t : T) (h : H) : ∃ h', (match newText ty h with | (c, h) => ((.ok c, (h.sData c t).upd c fun x => { x with doc := some d }) : R Nat)) = (.ok h.top, h') ∧ h'.top = h.top + 1 ∧ (∀ x, x ≠ h.top → h'.nd x = h.nd x) ∧
    h'.nd h.top = { ty := ty, name := if ty = 3 then cs "#text" else cs "#cdata-section", data := t, doc := some d } := by
  refine ⟨_, rfl, rfl, fun x hx => ?_, ?_⟩
  · simp [H.sData, upd_nd, alloc, hx]
  · simp [H.sData, upd_nd, alloc]
theorem textOfLaw_proven : TextOfLaw 3 (cs "#text") createTextOf ∧ TextOfLaw 4 (cs "#cdata-section") createCDATAOf :=
  ⟨fun d h => ⟨fun _ => rfl, fun t => textOf_ok 3 d t h⟩, fun d h => ⟨fun _ => rfl, fun t => textOf_ok 4 d t h⟩⟩
def noNodes : H := ⟨fun _ => {}, 0⟩
/-- the node is made before the check -/
theorem textOf_wrong1 : ¬ TextOfLaw 3 (cs "#text") fun d x h => match x with | .inr _ => (.error notText, (newText 3 h).2) | _ => createTextOf d x h := fun H => by
  have := congrArg (fun r => r.2.top) ((H 0 noNodes).1 0); revert this; decide
/-- an object that is no text is taken as an empty one -/
theorem textOf_wrong2 : ¬ TextOfLaw 3 (cs "#text") fun d x h => createTextOf d (.inl (match x with | .inl t => t | _ => [])) h := fun H => by
  have := congrArg (fun r => r.2.top) ((H 0 noNodes).1 0); revert this; decide
/-- no ownerDocument -/
theorem textOf_wrong3 : ¬ TextOfLaw 3 (cs "#text") fun d x h => match x with | .inl t => (match newText 3 h with | (c, h) => (.ok c, h.sData c t)) | .inr _ => createTextOf d x h := fun H => by
  obtain ⟨h', e, _, _, q⟩ := (H 0 noNodes).2 []
  have := congrArg (fun r => (r.2.nd 0).doc) e
  rw [show noNodes.top = 0 from rfl] at q; simp only [q] at this; revert this; decide
/-- a CDATA section made as a Text -/
theorem textOf_wrong4 : ¬ TextOfLaw 4 (cs "#cdata-section") createTextOf := fun H => by
  obtain ⟨h', e, _, _, q⟩ := (H 0 noNodes).2 []
  have := congrArg (fun r => (r.2.nd 0).ty) e
  rw [show noNodes.top = 0 from rfl] at q; simp only [q] at this; revert this; decide

/-! ### `Document.isSupported` (:1820-1821) -/
/-- `own` is the ownerDocument of the Document, None for every Document: it is not looked at. `impl` is `self.implementation.hasFeature`. -/
def docSupported (impl : T → Option T → Except E Bool) (own : Option Nat) (f : T) (v : Option T) : Except E Bool := impl f v
/-- With the implementation of minidom the result is a bool, never an exception, though the ownerDocument is None: True for Core and XML in 1.0 and 2.0 and LS-Load in 3.0, each also without a version (None or the empty text). With another implementation it is what that one's hasFeature gives or raises for the two arguments. -/
def DocSupportedLaw (f : (T → Option T → Except E Bool) → Option Nat → T → Option T → Except E Bool) : Prop :=
  (∀ impl own x v, f impl own x v = impl x v) ∧
  ∀ lower x v, ∃ b, f (fun x v => .ok (hasFeature lower x v)) none x v = .ok b ∧
    (b = true ↔ (lower x = cs "core" ∨ lower x = cs "xml") ∧ (v = none ∨ v = some [] ∨ v = some (cs "1.0") ∨ v = some (cs "2.0")) ∨ lower x = cs "ls-load" ∧ (v = none ∨ v = some [] ∨ v = some (cs "3.0")))
theorem docSupportedLaw_proven : DocSupportedLaw docSupported := ⟨fun _ _ _ _ => rfl, fun lower x v => ⟨_, rfl, hasFeature_iff lower x v⟩⟩
/-- the method that it would inherit from Node, which asks the ownerDocument -/
theorem docSupported_wrong1 : ¬ DocSupportedLaw fun impl own x v => match own with | none => .error (noneHas "implementation") | some _ => impl x v := fun H => by
  obtain ⟨b, e, _⟩ := H.2 id [] none; cases e
/-- the version is not passed on -/
theorem docSupported_wrong2 : ¬ DocSupportedLaw fun impl _ x _ => impl x none := fun H => by
  have := congrArg Except.toOption (H.1 (fun _ v => .ok v.isSome) none [] (some [])); revert this; decide
/-- what the implementation raises becomes False -/
theorem docSupported_wrong3 : ¬ DocSupportedLaw fun impl _ x v => match impl x v with | .error _ => .ok false | r => r := fun H => by
  have := congrArg Except.toOption (H.1 (fun _ _ => .error notFound) none [] none); revert this; decide
end PyLean.TextLibs.Dom.Mend
