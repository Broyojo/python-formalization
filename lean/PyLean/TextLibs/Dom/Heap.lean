import PyLean.UnicodeObj
import PyLean.CoreLibs.Cli.Steps

/-!
The nodes of Lib/xml/dom/minidom.py as objects in a heap.

A node is a number; `H.nd` has its attributes. Texts are lists of code points. The address in a
`repr` is written `@n` for node n. An operation gives a value or an exception and the heap that it
leaves, also when it raises halfway.
-/

namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

abbrev T := List Nat

/-- The argument of an exception: a text, or the pair that is a key of `_attrsNS` -/
inductive Arg | s (t : T) | p (a b : Option T)
  deriving DecidableEq, Repr
/-- An exception: its class and its arguments -/
structure E where
  cls : String
  args : List Arg := []
  deriving DecidableEq, Repr
def err (c : String) (m : String) : E := ⟨c, [.s (cs m)]⟩

/-- `(namespaceURI, localName)`, a key of `_attrsNS` -/
abbrev Key := Option T × Option T

/-- The attributes of a node. `loc` is `_localName`: `none` if it was never set. `cache`, `stack`, `count`, `doctype` are those of a Document (`_id_cache`, `_id_search_stack`, `_magic_id_count`), `owner`, `isId`, `spec` those of an Attr (`ownerElement`, `_is_id`, `specified`), `magic` is `_magic_id_nodes` of an Element; `pub`, `sys`, `sub` are publicId, systemId and internalSubset, `enc`, `ver`, `alone` are encoding, version and standalone of a Document. `noName`: the name of a DocumentType is None (then `name` is empty). -/
structure Nd where
  ty : Nat := 0
  name : T := []
  data : T := []
  ns : Option T := none
  pre : Option T := none
  loc : Option (Option T) := none
  parent : Option Nat := none
  prev : Option Nat := none
  next : Option Nat := none
  doc : Option Nat := none
  kids : List Nat := []
  attrs : Option (List (T × Nat)) := none
  attrsNS : Option (List (Key × Nat)) := none
  magic : Int := 0
  owner : Option Nat := none
  isId : Bool := false
  spec : Bool := false
  cache : List (T × Nat) := []
  stack : Option (List Nat) := none
  count : Int := 0
  doctype : Option Nat := none
  pub : Option T := none
  sys : Option T := none
  sub : Option T := none
  enc : Option T := none
  ver : Option T := none
  alone : Option Bool := none
  noName : Bool := false
  /-- The value of an Attr, or the data of the Text below it, is None (`data` is empty then); only expatbuilder makes such a node -/
  nul : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The heap: the nodes, and the number that the next new node gets -/
structure H where
  nd : Nat → Nd
  top : Nat

abbrev R (α : Type) := Except E α × H
def bnd (r : R α) (f : α → H → R β) : R β := match r with
  | (.ok a, h) => f a h
  | (.error e, h) => (.error e, h)
@[simp] theorem bnd_ok (a : α) (h : H) (f : α → H → R β) : bnd (.ok a, h) f = f a h := rfl
@[simp] theorem bnd_err (e : E) (h : H) (f : α → H → R β) : bnd (.error e, h) f = (.error e, h) := rfl

def H.upd (h : H) (i : Nat) (f : Nd → Nd) : H := { h with nd := fun j => if j = i then f (h.nd j) else h.nd j }
@[simp] theorem upd_top (h : H) (i : Nat) (f : Nd → Nd) : (h.upd i f).top = h.top := rfl
theorem upd_nd (h : H) (i j : Nat) (f : Nd → Nd) : (h.upd i f).nd j = if j = i then f (h.nd j) else h.nd j := rfl

/-! ### Assignments to the attributes that hold the tree together -/
def H.sParent (h : H) (i : Nat) (v : Option Nat) : H := h.upd i fun x => { x with parent := v }
def H.sPrev (h : H) (i : Nat) (v : Option Nat) : H := h.upd i fun x => { x with prev := v }
def H.sNext (h : H) (i : Nat) (v : Option Nat) : H := h.upd i fun x => { x with next := v }
def H.sKids (h : H) (i : Nat) (v : List Nat) : H := h.upd i fun x => { x with kids := v }
/-- `if o is not None: o.previousSibling = v`, and the same for nextSibling -/
def H.oPrev (h : H) (o : Option Nat) (v : Option Nat) : H := match o with | some n => h.sPrev n v | none => h
def H.oNext (h : H) (o : Option Nat) (v : Option Nat) : H := match o with | some n => h.sNext n v | none => h
/-- `d._id_cache.clear(); d._id_search_stack = None` -/
def H.sClear (h : H) (i : Nat) : H := h.upd i fun x => { x with cache := [], stack := none }

/-- `_clear_id_cache(node)` (Lib/xml/dom/minidom.py:1552-1558) -/
def clearId (n : Nat) (h : H) : H :=
  if (h.nd n).ty = 9 then h.sClear n
  else match (h.nd n).doc with
    | some d => h.sClear d
    | none => h

/-- `if b: _clear_id_cache(node)` -/
def clearIf (b : Bool) (n : Nat) (h : H) : H := if b then clearId n h else h

/-- `_child_node_types` of the class of a node type (:345-351, :365, :687-692, :1563-1564) -/
def childTypes : Nat → List Nat
  | 11 => [1, 3, 4, 5, 7, 8, 12]
  | 2 => [3, 5]
  | 1 => [1, 7, 8, 3, 4, 5]
  | 9 => [1, 7, 8, 10]
  | _ => []
/-- `_nodeTypes_with_children` (:30-31) -/
def withKids (t : Nat) : Bool := t == 1 || t == 5

/-- The class of a node type -/
def className : Nat → String
  | 1 => "Element" | 2 => "Attr" | 3 => "Text" | 4 => "CDATASection" | 6 => "Entity" | 7 => "ProcessingInstruction"
  | 8 => "Comment" | 9 => "Document" | 10 => "DocumentType" | 11 => "DocumentFragment" | 12 => "Notation" | _ => "Node"
def addr (n : Nat) : T := cs "@" ++ cs (toString n)
/-- `CharacterData.__repr__` (:1052-1059) -/
def cdRepr (cls : String) (data : T) : T :=
  cs "<DOM " ++ cs cls ++ cs " node \"" ++ UnicodeObj.unicodeRepr (data.take 10) ++ (if data.length > 10 then cs "..." else []) ++ cs "\">"
/-- `repr(node)`: `Element.__repr__` (:882-883), `CharacterData.__repr__`, and that of `object` for the others -/
def rep (h : H) (n : Nat) : T :=
  let x := h.nd n
  if x.ty = 1 then cs "<DOM Element: " ++ x.name ++ cs " at " ++ addr n ++ cs ">"
  else if x.ty = 3 ∨ x.ty = 4 ∨ x.ty = 8 then cdRepr (className x.ty) x.data
  else cs "<xml.dom.minidom." ++ cs (className x.ty) ++ cs " object at " ++ addr n ++ cs ">"
def notFound : E := ⟨"NotFoundErr", []⟩
/-- `HierarchyRequestErr("%s cannot be child of %s" % (repr(node), repr(self)))` -/
def cannot (h : H) (c p : Nat) : E := ⟨"HierarchyRequestErr", [.s (rep h c ++ cs " cannot be child of " ++ rep h p)]⟩

end PyLean.TextLibs.Dom
