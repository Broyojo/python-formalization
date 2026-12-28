import PyLean.TextLibs.Dom.Easy

/-! The constructor of DocumentType, the two helpers that make an Entity and a Notation, and the codes of the DOM exceptions -/

namespace PyLean.TextLibs.Dom.Easy

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- The attributes that the class of an Entity or Notation gives, all None (:1380-1389, :1422-1424; Node :55-60) -/
def blank : O := fun _ => .none
/-- `Document._create_entity` (:1745-1748) and `_create_notation` (:1750-1753) of the document d: the new object -/
def createEntity (d name p s notation_ : V) : Except E V × O := match Entity_init name p s notation_ blank with | (r, o) => (r, o.set "ownerDocument" d)
def createNotation (d name p s : V) : Except E V × O := match Notation_init name p s blank with | (r, o) => (r, o.set "ownerDocument" d)
/-- `DocumentType.__init__` (:1330-1336) for a text or None; the two maps are new objects. `name` is None in the class. -/
def DocumentType_init (q : Option T) : M := 
  let o := (blank.set "entities" (.new "ReadOnlySequentialNamedNodeMap")).set "notations" (.new "ReadOnlySequentialNamedNodeMap")
  let o := if full q = true then o.set "name" (.str (nssplit (q.getD [])).2) else o
  (.ok .none, o.set "nodeName" (o "name"))
/-- The classes of __init__.py:76-122 in their order; the code of each (:44-59) is its place, from 1. -/
def errClasses : List String := ["IndexSizeErr", "DomstringSizeErr", "HierarchyRequestErr", "WrongDocumentErr", "InvalidCharacterErr", "NoDataAllowedErr", "NoModificationAllowedErr", "NotFoundErr", "NotSupportedErr", "InuseAttributeErr",
  "InvalidStateErr", "SyntaxErr", "InvalidModificationErr", "NamespaceErr", "InvalidAccessErr", "ValidationErr"]
def classCode (cls : String) : Option Nat := (errClasses.idxOf? cls).map (· + 1)
/-- `DOMException._get_code` (__init__.py:72-73): `self.code`; `own` is a code that the object got itself -/
def getCode (cls : String) (own : Option Nat) : Except E Nat := match own with
  | some c => .ok c
  | none => match classCode cls with | some c => .ok c | none => .error (err "AttributeError" ("'" ++ cls ++ "' object has no attribute 'code'"))
/-- `doc._create_entity(name, p, s, n)` and `doc._create_notation(name, p, s)`: the arguments, whatever they are, stand in the attributes of these names of a new node, whose ownerDocument is doc and whose other attributes are None (an Entity has an empty list of children); a DocumentType has the part of its name behind the first colon as name and nodeName, or None for None and the empty text, and two empty maps. -/
def MakeLaw : Prop :=
  (∀ d name p s n : V, (createEntity d name p s n).1 = .ok .none ∧ (∀ m, (createEntity d name p s n).2 m =
      if m = "nodeName" then name else if m = "publicId" then p else if m = "systemId" then s else if m = "notationName" then n else if m = "ownerDocument" then d else if m = "childNodes" then .list [] else .none) ∧
    (createNotation d name p s).1 = .ok .none ∧ ∀ m, (createNotation d name p s).2 m = if m = "nodeName" then name else if m = "publicId" then p else if m = "systemId" then s else if m = "ownerDocument" then d else .none) ∧
  (∀ q : Option T, (DocumentType_init q).1 = .ok .none ∧ (DocumentType_init q).2 "entities" = .new "ReadOnlySequentialNamedNodeMap" ∧ (DocumentType_init q).2 "notations" = .new "ReadOnlySequentialNamedNodeMap" ∧
    ((q = none ∨ q = some []) → (DocumentType_init q).2 "name" = .none ∧ (DocumentType_init q).2 "nodeName" = .none) ∧
    (∀ t, q = some t → t ≠ [] → 58 ∉ t → (DocumentType_init q).2 "name" = .str t ∧ (DocumentType_init q).2 "nodeName" = .str t) ∧
    (∀ a b, q = some (a ++ 58 :: b) → 58 ∉ a → (DocumentType_init q).2 "name" = .str b ∧ (DocumentType_init q).2 "nodeName" = .str b))
theorem split_at (a b : T) (h : 58 ∉ a) : (nssplit (a ++ 58 :: b)).2 = b := by
  unfold nssplit; rw [if_pos (by simp)]
  induction a with
  | nil => simp
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h
    have : c ≠ 58 := Ne.symm h.1
    simp only [List.cons_append, List.dropWhile_cons]; simp only [ne_eq, this, not_false_eq_true, decide_true, if_true]; exact ih h.2
theorem makeLaw_proven : MakeLaw := by
  refine ⟨fun d name p s n => ⟨rfl, fun m => ?_, rfl, fun m => ?_⟩, fun q => ⟨rfl, ?_, ?_, fun h => ?_, fun t h h1 h2 => ?_, fun a b h h1 => ?_⟩⟩
  · by_cases h1 : m = "nodeName" <;> by_cases h2 : m = "publicId" <;> by_cases h3 : m = "systemId" <;> by_cases h4 : m = "notationName" <;> by_cases h5 : m = "ownerDocument" <;> by_cases h6 : m = "childNodes" <;>
      simp_all [createEntity, Entity_init, Identified_init, ret, O.set, blank]
  · by_cases h1 : m = "nodeName" <;> by_cases h2 : m = "publicId" <;> by_cases h3 : m = "systemId" <;> by_cases h5 : m = "ownerDocument" <;>
      simp_all [createNotation, Notation_init, Identified_init, ret, O.set, blank]
  · unfold DocumentType_init; simp only []; split <;> simp [O.set]
  · unfold DocumentType_init; simp only []; split <;> simp [O.set]
  · rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · subst h
    have f : full (some t) = true := by cases t with | nil => exact absurd rfl h1 | cons _ _ => rfl
    have n : nssplit t = (none, t) := by unfold nssplit; rw [if_neg h2]
    unfold DocumentType_init; simp [f, n, O.set]
  · subst h
    have f : full (some (a ++ 58 :: b)) = true := by cases a <;> rfl
    unfold DocumentType_init; simp only [f, if_true, Option.getD_some, split_at a b h1]; simp [O.set]
/-- `e._get_code()`: the code that the object has itself, else that of its class, which are 1 to 16 in the order of the DOM recommendation; a subclass without one raises AttributeError. -/
def CodeLaw : Prop := (∀ cls c, getCode cls (some c) = .ok c) ∧
  (∀ p ∈ [("IndexSizeErr", 1), ("DomstringSizeErr", 2), ("HierarchyRequestErr", 3), ("WrongDocumentErr", 4), ("InvalidCharacterErr", 5), ("NoDataAllowedErr", 6), ("NoModificationAllowedErr", 7), ("NotFoundErr", 8), ("NotSupportedErr", 9),
    ("InuseAttributeErr", 10), ("InvalidStateErr", 11), ("SyntaxErr", 12), ("InvalidModificationErr", 13), ("NamespaceErr", 14), ("InvalidAccessErr", 15), ("ValidationErr", 16)], getCode p.1 none = .ok p.2) ∧
  ∀ cls, cls ∉ errClasses → getCode cls none = .error (err "AttributeError" ("'" ++ cls ++ "' object has no attribute 'code'"))
theorem codeLaw_proven : CodeLaw := by
  refine ⟨fun _ _ => rfl, fun p hp => ?_, fun cls h => ?_⟩
  · repeat (rcases List.mem_cons.1 hp with rfl | hp; · rfl)
    cases hp
  · have : errClasses.idxOf? cls = none := by rw [List.idxOf?_eq_none_iff]; exact h
    unfold getCode classCode; simp only [this]; rfl
end PyLean.TextLibs.Dom.Easy
