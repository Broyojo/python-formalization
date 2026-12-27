import PyLean.TextLibs.Et.LawBase
import PyLean.TextLibs.EtreePathProps

/-! `findall`, `find` and `findtext` with a plain tag, through the model of ElementPath in TextLibs/EtreePath.lean -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Etree (Elem PlainTag findallPy findPy findtextPy)

/-- A tree in the words of the model of ElementPath, which knows tags, texts and children; None and `''` as text are the same here. -/
def toE : N → Elem | .mk tag text _ _ kids => .mk tag (some text) (toEs kids)
where toEs : List N → List Elem | [] => [] | x :: r => toE x :: toEs r
theorem toEs_eq (l : List N) : toE.toEs l = l.map toE := by induction l with | nil => rfl | cons x r ih => rw [toE.toEs, ih]; rfl
theorem kids_toE (t : N) : (toE t).kids = t.kids.map toE := by cases t; rw [toE, Elem.kids, toEs_eq]; rfl
theorem tag_toE (t : N) : (toE t).tag = t.tag := by cases t; rfl
theorem filter_toE (p : T) (l : List N) : (l.map toE).filter (·.tag == p) = (l.filter fun k => k.tag == p).map toE := by
  induction l with
  | nil => rfl
  | cons x r ih => rw [List.map_cons, List.filter_cons, List.filter_cons, tag_toE, ih]; split <;> rfl
/-- The children of `t` with the tag `p`, in their order -/
def N.named (t : N) (p : T) : List N := t.kids.filter fun k => k.tag == p
/-- For any tree `t` and any nonempty tag `p` without white space and without the characters `/[]()@!=.*:{}` and quotes, and no namespaces: if the step `ElementPath.findall` (`find`, `findtext`) gives what the model of ElementPath gives, then `t.findall(p)` is the list of the children with the tag `p` in their order, `t.find(p)` the first of them or None, and `t.findtext(p, d)` its text or `d`. -/
def FindLaw : Prop := ∀ {U : Type} (W : World U Z) (t : N) (p d : T) (s s' : U), PlainTag p → W.none = .none →
  (∀ r : List N, findallPy (toE t) p [] = some (.ok (r.map toE)) → W.call "ElementPath.findall(_, _, _)" [.node t, .str p, .none] s = (.ok (.list (r.map .node)), s')) →
  (∀ r : Option N, findPy (toE t) p [] = some (.ok (r.map toE)) → W.call "ElementPath.find(_, _, _)" [.node t, .str p, .none] s = (.ok (match r with | some k => .node k | none => .none), s')) →
  (∀ r : T, findtextPy (toE t) p (some d) [] = some (.ok (some r)) → W.call "ElementPath.findtext(_, _, _, _)" [.node t, .str p, .str d, .none] s = (.ok (.str r), s')) →
  elemFindall W (.node t, .str p, none) s = (.ok (.list ((t.named p).map .node)), s') ∧
  elemFind W (.node t, .str p, none) s = (.ok (match (t.named p).head? with | some k => .node k | none => .none), s') ∧
  elemFindtext W (.node t, .str p, some (.str d), none) s = (.ok (.str (match (t.named p).head? with | some k => k.text | none => d)), s')
theorem findLaw_proven : FindLaw := by
  intro U W t p d s s' hp hW h1 h2 h3
  have hi := Etree.iterfind_plain p hp
  have hr : Etree.runSels [.child p] ([toE t], none) = some (((t.named p).map toE), none) := by
    simp only [Etree.runSels, Etree.runSel, List.flatMap_cons, List.flatMap_nil, List.append_nil, kids_toE, filter_toE]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold elemFindall elemPath; dsimp only [Option.getD]; rw [hW]
    exact h1 _ (by unfold findallPy; rw [hi]; dsimp only; rw [hr]; rfl)
  · unfold elemFind elemPath; dsimp only [Option.getD]; rw [hW]
    refine h2 _ ?_
    unfold findPy; rw [hi]; dsimp only; rw [hr]
    cases t.named p <;> rfl
  · unfold elemFindtext; dsimp only [Option.getD]; rw [hW]
    refine h3 _ ?_
    unfold findtextPy; rw [hi]; dsimp only; rw [hr]
    rcases t.named p with _ | ⟨⟨_, _, _, _, _⟩, _⟩ <;> rfl
end PyLean.TextLibs.Et
