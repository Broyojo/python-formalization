import PyLean.TextLibs.Dom.Misc

/-! What one expects of minidom and what it does not do: each statement here is refuted by one small heap. -/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

def heap (l : List Nd) : H := ⟨fun i => l[i]?.getD {}, l.length⟩

/-- The element 0 with one attribute p:a of the namespace ns, value 1 -/
def one_ (ns pre : Option T) : H := heap [{ ty := 1, name := cs "r", attrs := some [(cs "p:a", 1)], attrsNS := some [((ns, some (cs "a")), 1)] },
  { ty := 2, name := cs "p:a", ns := ns, pre := pre, data := cs "1", kids := [2], owner := some 0 }, { ty := 3, name := cs "#text", data := cs "1" }]
theorem one_has (ns pre : Option T) : Has (one_ ns pre) 0 [1] := by
  refine ⟨rfl, .inl ⟨rfl, rfl⟩, by simp, by simp, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun n d hd => ?_⟩
  · cases List.mem_singleton.1 ha; rfl
  · cases List.mem_singleton.1 ha; refine ⟨rfl, fun t ht => ?_⟩
    have : t = 2 := List.mem_singleton.1 ht
    subst this; rfl
  · cases List.mem_singleton.1 ha; intro h; cases h
  · match n, hd with
    | 0, h => cases h
    | 1, h => cases h
    | 2, h => cases h
    | n + 3, h => cases h
/-- After `e.setAttributeNS(ns, q, v)`, `e.getAttribute(q)` is v. -/
def LastNameWins : Prop := ∀ (h h' : H) (e : Nat) (l : List Nat) (ns : Option T) (q v : T), Has h e l → setAttributeNS e ns q v h = (.ok (), h') → getAttribute e q h' = v
theorem lastNameWins_refuted : ¬ LastNameWins := by
  intro H
  have := H (one_ (some (cs "u")) (some (cs "p"))) (setAttributeNS 0 (some (cs "u")) (cs "q:a") (cs "2") (one_ (some (cs "u")) (some (cs "p")))).2 0 [1] (some (cs "u")) (cs "q:a") (cs "2") (one_has _ _) rfl
  revert this; decide
/-- `e.setAttribute(q, w)` leaves an attribute with another name as it is. -/
def OtherNameStays : Prop := ∀ (h h' : H) (e : Nat) (l : List Nat) (n q w : T), Has h e l → n ≠ q → setAttribute e q w h = (.ok (), h') → getAttribute e n h' = getAttribute e n h
theorem otherNameStays_refuted : ¬ OtherNameStays := by
  intro H
  have := H (one_ none none) (setAttribute 0 (cs "q:a") (cs "2") (one_ none none)).2 0 [1] (cs "p:a") (cs "q:a") (cs "2") (one_has _ _) (by decide) rfl
  revert this; decide

/-- Two elements, each with an attribute k -/
def two : H := heap [{ ty := 1, name := cs "a", attrs := some [(cs "k", 1)], attrsNS := some [((none, some (cs "k")), 1)] }, { ty := 2, name := cs "k", data := cs "1", kids := [2], owner := some 0 }, { ty := 3, name := cs "#text", data := cs "1" },
  { ty := 1, name := cs "b", attrs := some [(cs "k", 4)], attrsNS := some [((none, some (cs "k")), 4)] }, { ty := 2, name := cs "k", data := cs "2", kids := [5], owner := some 3 }, { ty := 3, name := cs "#text", data := cs "2" }]
/-- `e.removeAttributeNode(a)` for an attribute of another element raises NotFoundErr and changes nothing. -/
def ForeignRefused : Prop := ∀ (h : H) (e a : Nat), (h.nd e).ty = 1 → (h.nd a).ty = 2 → (∃ o, (h.nd a).owner = some o ∧ o ≠ e) → removeAttributeNode e (some a) h = (.error notFound, h)
theorem foreignRefused_refuted : ¬ ForeignRefused := by
  intro H
  have := congrArg (fun r => (r.2.nd 3).attrs) (H two 0 4 (by decide) (by decide) ⟨3, by decide, by decide⟩)
  revert this; decide
/-- When `e.removeAttributeNode(a)` returns a, no element owns it. -/
def RemovedIsFree : Prop := ∀ (h h' : H) (e a : Nat), (h.nd e).ty = 1 → (h.nd a).ty = 2 → (h.nd a).owner = some e → removeAttributeNode e (some a) h = (.ok a, h') → (h'.nd a).owner = none
theorem removedIsFree_refuted : ¬ RemovedIsFree := by
  intro H
  have := H two (removeAttributeNode 0 (some 1) two).2 0 1 (by decide) (by decide) (by decide) rfl
  revert this; decide

/-- A document with the children 1, 2, 3 -/
def three : H := heap [{ ty := 9, name := cs "#document", kids := [1, 2, 3] }, { ty := 8, name := cs "#comment", parent := some 0, next := some 2, doc := some 0 },
  { ty := 8, name := cs "#comment", parent := some 0, prev := some 1, next := some 3, doc := some 0 }, { ty := 1, name := cs "r", parent := some 0, prev := some 2, doc := some 0 }]
/-- `d.removeChild(c)` of a Document leaves its children linked with each other. -/
def DocLinksStay : Prop := ∀ (h h' : H) (d c : Nat), (h.nd d).ty = 9 → Chain h none (h.nd d).kids none → c ∈ (h.nd d).kids → removeChild d c h = (.ok c, h') → Chain h' none (h'.nd d).kids none
theorem docLinksStay_refuted : ¬ DocLinksStay := by
  intro H
  have := H three (removeChild 0 2 three).2 0 2 (by decide) (by simp [three, heap, Chain]) (by decide) rfl
  have t : (((removeChild 0 2 three).2.nd 1).next) = some 3 := this.2.1
  revert t; decide
/-- The copy that `d.cloneNode(True)` makes of a Document has its children linked with each other, as d has. -/
def CopyLinked : Prop := ∀ (h h' : H) (n d c : Nat), (h.nd d).ty = 9 → Chain h none (h.nd d).kids none → cloneNode n d true h = (.ok (some c), h') → Chain h' none (h'.nd c).kids none
theorem copyLinked_refuted : ¬ CopyLinked := by
  intro H
  have := H three (cloneNode 3 0 true three).2 3 0 4 (by decide) (by simp [three, heap, Chain]) rfl
  have e : (((cloneNode 3 0 true three).2.nd 4).kids) = [5, 6, 7] := by decide
  rw [e] at this
  have t : (((cloneNode 3 0 true three).2.nd 5).next) = some 6 := this.2.1
  revert t; decide

/-- When `p.insertBefore(c, r)` raises, c is where it was. -/
def FailedInsertKeeps : Prop := ∀ (h h' : H) (n p c : Nat) (r : Option Nat) (e : E), insertBefore n p c r h = (.error e, h') → (h'.nd c).parent = (h.nd c).parent
/-- `<r><a/><b/></r>`: the elements 0, 1 and 2 -/
def small : H := heap [{ ty := 1, name := cs "r", kids := [1, 2] }, { ty := 1, name := cs "a", parent := some 0, next := some 2 }, { ty := 1, name := cs "b", parent := some 0, prev := some 1 }]
theorem failedInsertKeeps_refuted : ¬ FailedInsertKeeps := by
  intro H
  have := H small (insertBefore 2 2 1 (some 0) small).2 2 2 1 (some 0) notFound rfl
  revert this; decide
end PyLean.TextLibs.Dom
