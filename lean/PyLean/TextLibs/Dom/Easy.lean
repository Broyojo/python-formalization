import PyLean.TextLibs.Dom.Node

/-! The small bodies of Lib/xml/dom/minidom.py and minicompat.py. An object is a table of its attributes; a method gives its outcome and the object that it leaves. -/

namespace PyLean.TextLibs.Dom.Easy

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- A value: None, True or False, a text, a list, a tuple, an empty dict, a new node of a type with the attributes that matter here, or any other object by its identity -/
inductive V | none | bool (b : Bool) | int (n : Int) | str (t : T) | list (l : List V) | tuple (l : List V) | dict | new (cls : String) | obj (n : Nat)
  deriving Repr, Inhabited
/-- The attributes of an object by their names -/
abbrev O := String → V
def O.set (o : O) (n : String) (v : V) : O := fun m => if m = n then v else o m
def O.sets (o : O) : List (String × V) → O
  | [] => o
  | (n, v) :: r => (o.set n v).sets r
abbrev M := Except E V × O
def ret (v : V) (o : O) : M := (.ok v, o)
def exc (c m : String) (o : O) : M := (.error (err c m), o)

/-! ### Getters and setters -/
def Node_get_childNodes (o : O) : M := ret (o "childNodes") o
def Attr_get_specified (o : O) : M := ret (o "specified") o
def Attr_get_name (o : O) : M := ret (o "_name") o
def Attr_get_value (o : O) : M := ret (o "_value") o
def Attr_get_prefix (o : O) : M := ret (o "_prefix") o
def TypeInfo_get_name (o : O) : M := ret (o "name") o
def TypeInfo_get_namespace (o : O) : M := ret (o "namespace") o
def Element_get_tagName (o : O) : M := ret (o "tagName") o
def PI_get_nodeValue (o : O) : M := ret (o "data") o
def PI_get_nodeName (o : O) : M := ret (o "target") o
def CharacterData_get_data (o : O) : M := ret (o "_data") o
def Identified_get_publicId (o : O) : M := ret (o "publicId") o
def Identified_get_systemId (o : O) : M := ret (o "systemId") o
def DocumentType_get_internalSubset (o : O) : M := ret (o "internalSubset") o
def Entity_get_actualEncoding (o : O) : M := ret (o "actualEncoding") o
def Entity_get_encoding (o : O) : M := ret (o "encoding") o
def Entity_get_version (o : O) : M := ret (o "version") o
def Document_get_actualEncoding (o : O) : M := ret (o "actualEncoding") o
def Document_get_doctype (o : O) : M := ret (o "doctype") o
def Document_get_documentURI (o : O) : M := ret (o "documentURI") o
def Document_get_encoding (o : O) : M := ret (o "encoding") o
def Document_get_errorHandler (o : O) : M := ret (o "errorHandler") o
def Document_get_standalone (o : O) : M := ret (o "standalone") o
def Document_get_strictErrorChecking (o : O) : M := ret (o "strictErrorChecking") o
def Document_get_version (o : O) : M := ret (o "version") o
def PI_set_nodeValue (v : V) (o : O) : M := ret .none (o.set "data" v)
def PI_set_nodeName (v : V) (o : O) : M := ret .none (o.set "target" v)
def CharacterData_set_data (v : V) (o : O) : M := ret .none (o.set "_data" v)

/-- Each getter gives the value of one attribute and changes nothing. The names are the functions of the source. -/
def getters : List (String × (O → M) × String) := [
  ("Node._get_childNodes", Node_get_childNodes, "childNodes"), ("Attr._get_specified", Attr_get_specified, "specified"), ("Attr._get_name", Attr_get_name, "_name"),
  ("Attr._get_value", Attr_get_value, "_value"), ("Attr._get_prefix", Attr_get_prefix, "_prefix"), ("TypeInfo._get_name", TypeInfo_get_name, "name"), ("TypeInfo._get_namespace", TypeInfo_get_namespace, "namespace"),
  ("Element._get_tagName", Element_get_tagName, "tagName"), ("ProcessingInstruction._get_nodeValue", PI_get_nodeValue, "data"), ("ProcessingInstruction._get_nodeName", PI_get_nodeName, "target"),
  ("CharacterData._get_data", CharacterData_get_data, "_data"), ("Identified._get_publicId", Identified_get_publicId, "publicId"), ("Identified._get_systemId", Identified_get_systemId, "systemId"),
  ("DocumentType._get_internalSubset", DocumentType_get_internalSubset, "internalSubset"), ("Entity._get_actualEncoding", Entity_get_actualEncoding, "actualEncoding"), ("Entity._get_encoding", Entity_get_encoding, "encoding"),
  ("Entity._get_version", Entity_get_version, "version"), ("Document._get_actualEncoding", Document_get_actualEncoding, "actualEncoding"), ("Document._get_doctype", Document_get_doctype, "doctype"),
  ("Document._get_documentURI", Document_get_documentURI, "documentURI"), ("Document._get_encoding", Document_get_encoding, "encoding"), ("Document._get_errorHandler", Document_get_errorHandler, "errorHandler"),
  ("Document._get_standalone", Document_get_standalone, "standalone"), ("Document._get_strictErrorChecking", Document_get_strictErrorChecking, "strictErrorChecking"), ("Document._get_version", Document_get_version, "version")]
def setters : List (String × (V → O → M) × String) := [
  ("ProcessingInstruction._set_nodeValue", PI_set_nodeValue, "data"), ("ProcessingInstruction._set_nodeName", PI_set_nodeName, "target"), ("CharacterData._set_data", CharacterData_set_data, "_data")]
def GettersLaw : Prop := ∀ (o : O) (v : V),
  Node_get_childNodes o = (.ok (o "childNodes"), o) ∧ Attr_get_specified o = (.ok (o "specified"), o) ∧ Attr_get_name o = (.ok (o "_name"), o) ∧ Attr_get_value o = (.ok (o "_value"), o) ∧
  Attr_get_prefix o = (.ok (o "_prefix"), o) ∧ TypeInfo_get_name o = (.ok (o "name"), o) ∧ TypeInfo_get_namespace o = (.ok (o "namespace"), o) ∧ Element_get_tagName o = (.ok (o "tagName"), o) ∧
  PI_get_nodeValue o = (.ok (o "data"), o) ∧ PI_get_nodeName o = (.ok (o "target"), o) ∧ CharacterData_get_data o = (.ok (o "_data"), o) ∧ Identified_get_publicId o = (.ok (o "publicId"), o) ∧
  Identified_get_systemId o = (.ok (o "systemId"), o) ∧ DocumentType_get_internalSubset o = (.ok (o "internalSubset"), o) ∧ Entity_get_actualEncoding o = (.ok (o "actualEncoding"), o) ∧
  Entity_get_encoding o = (.ok (o "encoding"), o) ∧ Entity_get_version o = (.ok (o "version"), o) ∧ Document_get_actualEncoding o = (.ok (o "actualEncoding"), o) ∧ Document_get_doctype o = (.ok (o "doctype"), o) ∧
  Document_get_documentURI o = (.ok (o "documentURI"), o) ∧ Document_get_encoding o = (.ok (o "encoding"), o) ∧ Document_get_errorHandler o = (.ok (o "errorHandler"), o) ∧ Document_get_standalone o = (.ok (o "standalone"), o) ∧
  Document_get_strictErrorChecking o = (.ok (o "strictErrorChecking"), o) ∧ Document_get_version o = (.ok (o "version"), o) ∧
  PI_set_nodeValue v o = (.ok .none, fun m => if m = "data" then v else o m) ∧ PI_set_nodeName v o = (.ok .none, fun m => if m = "target" then v else o m) ∧
  CharacterData_set_data v o = (.ok .none, fun m => if m = "_data" then v else o m)
theorem gettersLaw_proven : GettersLaw := fun _ _ => by repeat' constructor

/-! ### Constructors and the state for pickle: what they assign, in order -/
def TypeInfo_init (ns name : V) (o : O) : M := ret .none ((o.set "namespace" ns).set "name" name)
def PI_init (target data : V) (o : O) : M := ret .none ((o.set "target" target).set "data" data)
def RO_init (seq : V) (o : O) : M := ret .none (o.set "_seq" seq)
def ElementInfo_init (name : V) (o : O) : M := ret .none (o.set "tagName" name)
def Identified_init (p s : V) (o : O) : M := ret .none ((o.set "publicId" p).set "systemId" s)
def Notation_init (name p s : V) (o : O) : M := match Identified_init p s (o.set "nodeName" name) with | (_, o) => ret .none o
def Entity_init (name p s notation_ : V) (o : O) : M := match Identified_init p s (((o.set "nodeName" name).set "notationName" notation_).set "childNodes" (.list [])) with | (_, o) => ret .none o
def Fragment_init (o : O) : M := ret .none (o.set "childNodes" (.list []))
/-- `Node.__init__` is `object.__init__`, which does nothing. -/
def CharacterData_init (o : O) : M := ret .none (((((o.set "ownerDocument" .none).set "parentNode" .none).set "previousSibling" .none).set "nextSibling" .none).set "_data" (.str []))
def Comment_init (data : V) (o : O) : M := match CharacterData_init o with | (_, o) => ret .none (o.set "_data" data)
def Map_init (a b e : V) (o : O) : M := ret .none (((o.set "_attrs" a).set "_attrsNS" b).set "_ownerElement" e)
def Document_init (o : O) : M := ret .none ((((((o.set "doctype" .none).set "childNodes" (.list [])).set "_elem_info" .dict).set "_id_cache" .dict)).set "_id_search_stack" .none)
def Element_init (tag ns pre : V) (o : O) : M := ret .none (((((((((((o.set "ownerDocument" .none).set "parentNode" .none).set "tagName" tag).set "nodeName" tag).set "prefix" pre).set "namespaceURI" ns).set "childNodes" (.list [])).set "nextSibling" .none).set "previousSibling" .none).set "_attrs" .none).set "_attrsNS" .none)
def Attr_init (q ns loc pre : V) (o : O) : M :=
  let o := (((((o.set "ownerElement" .none).set "ownerDocument" .none).set "_name" q).set "namespaceURI" ns).set "_prefix" pre)
  let o := match loc with | .none => o | v => o.set "_localName" v
  ret .none (o.set "childNodes" (.list [.new "Text"]))
def Map_getstate (o : O) : M := ret (.tuple [o "_attrs", o "_attrsNS", o "_ownerElement"]) o
def Map_setstate (a b e : V) (o : O) : M := ret .none (((o.set "_attrs" a).set "_attrsNS" b).set "_ownerElement" e)
def RO_getstate (o : O) : M := ret (.list [o "_seq"]) o
def RO_setstate (seq : V) (o : O) : M := ret .none (o.set "_seq" seq)
def ElementInfo_getstate (o : O) : M := ret (o "tagName") o
def ElementInfo_setstate (s : V) (o : O) : M := ret .none (o.set "tagName" s)
/-- The result is None and the object has just these attributes set; the others are as before. -/
def Sets (r : M) (o : O) (l : List (String × V)) : Prop := r.1 = .ok .none ∧ (∀ p ∈ l, r.2 p.1 = p.2) ∧ ∀ m, m ∉ l.map (·.1) → r.2 m = o m
def InitLaw : Prop := ∀ (o : O) (a b c d : V),
  Sets (TypeInfo_init a b o) o [("namespace", a), ("name", b)] ∧ Sets (PI_init a b o) o [("target", a), ("data", b)] ∧ Sets (RO_init a o) o [("_seq", a)] ∧ Sets (ElementInfo_init a o) o [("tagName", a)] ∧
  Sets (Identified_init a b o) o [("publicId", a), ("systemId", b)] ∧ Sets (Notation_init a b c o) o [("nodeName", a), ("publicId", b), ("systemId", c)] ∧
  Sets (Entity_init a b c d o) o [("nodeName", a), ("publicId", b), ("systemId", c), ("notationName", d), ("childNodes", .list [])] ∧ Sets (Fragment_init o) o [("childNodes", .list [])] ∧
  Sets (CharacterData_init o) o [("ownerDocument", .none), ("parentNode", .none), ("previousSibling", .none), ("nextSibling", .none), ("_data", .str [])] ∧
  Sets (Comment_init a o) o [("ownerDocument", .none), ("parentNode", .none), ("previousSibling", .none), ("nextSibling", .none), ("_data", a)] ∧
  Sets (Map_init a b c o) o [("_attrs", a), ("_attrsNS", b), ("_ownerElement", c)] ∧
  Sets (Document_init o) o [("doctype", .none), ("childNodes", .list []), ("_elem_info", .dict), ("_id_cache", .dict), ("_id_search_stack", .none)] ∧
  Sets (Element_init a b c o) o [("ownerDocument", .none), ("parentNode", .none), ("tagName", a), ("nodeName", a), ("namespaceURI", b), ("prefix", c), ("childNodes", .list []), ("nextSibling", .none), ("previousSibling", .none), ("_attrs", .none), ("_attrsNS", .none)] ∧
  Sets (Attr_init a b c d o) o ([("ownerElement", .none), ("ownerDocument", .none), ("_name", a), ("namespaceURI", b), ("_prefix", d), ("childNodes", .list [.new "Text"])] ++ (match c with | .none => [] | v => [("_localName", v)])) ∧
  Map_getstate o = (.ok (.tuple [o "_attrs", o "_attrsNS", o "_ownerElement"]), o) ∧ Sets (Map_setstate a b c o) o [("_attrs", a), ("_attrsNS", b), ("_ownerElement", c)] ∧
  RO_getstate o = (.ok (.list [o "_seq"]), o) ∧ Sets (RO_setstate a o) o [("_seq", a)] ∧ ElementInfo_getstate o = (.ok (o "tagName"), o) ∧ Sets (ElementInfo_setstate a o) o [("tagName", a)]
theorem initLaw_proven : InitLaw := by
  intro o a b c d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
  all_goals first
    | (refine ⟨rfl, ?_, ?_⟩
       · simp [TypeInfo_init, PI_init, RO_init, ElementInfo_init, Identified_init, Notation_init, Entity_init, Fragment_init, CharacterData_init, Comment_init, Map_init, Document_init, Element_init, Map_setstate, RO_setstate, ElementInfo_setstate, ret, O.set]
       · intro m hm
         simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
         simp [TypeInfo_init, PI_init, RO_init, ElementInfo_init, Identified_init, Notation_init, Entity_init, Fragment_init, CharacterData_init, Comment_init, Map_init, Document_init, Element_init, Map_setstate, RO_setstate, ElementInfo_setstate, ret, O.set, hm])
    | (cases c <;> refine ⟨rfl, ?_, ?_⟩ <;> first
        | (simp [Attr_init, ret, O.set]; done)
        | (intro m hm
           simp only [List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
           simp [Attr_init, ret, O.set, hm]))

/-! ### Bodies that are constant -/
def Node_bool (o : O) : M := ret (.bool true) o
def Node_get_localName (o : O) : M := ret .none o
def Childless_get_firstChild (o : O) : M := ret .none o
def Childless_get_lastChild (o : O) : M := ret .none o
def Childless_hasChildNodes (o : O) : M := ret (.bool false) o
def noType : V := .obj 0
def ElementInfo_getAttributeType (_ : V) (o : O) : M := ret noType o
def ElementInfo_getAttributeTypeNS (_ _ : V) (o : O) : M := ret noType o
def ElementInfo_isElementContent (o : O) : M := ret (.bool false) o
def ElementInfo_isEmpty (o : O) : M := ret (.bool false) o
def ElementInfo_isId (_ : V) (o : O) : M := ret (.bool false) o
def ElementInfo_isIdNS (_ _ : V) (o : O) : M := ret (.bool false) o
def readOnly (o : O) : M := exc "NoModificationAllowedErr" "NamedNodeMap instance is read-only" o
def RO_removeNamedItem (_ : V) (o : O) : M := readOnly o
def RO_removeNamedItemNS (_ _ : V) (o : O) : M := readOnly o
def RO_setNamedItem (_ : V) (o : O) : M := readOnly o
def RO_setNamedItemNS (_ : V) (o : O) : M := readOnly o
def NodeList_set_length (_ : V) (o : O) : M := exc "NoModificationAllowedErr" "attempt to modify read-only attribute 'length'" o
def EmptyNodeList_set_length (_ : V) (o : O) : M := exc "NoModificationAllowedErr" "attempt to modify read-only attribute 'length'" o
def EmptyNodeList_item (_ : V) (o : O) : M := ret .none o
def EmptyNodeList_get_length (o : O) : M := ret (.int 0) o
def Node_enter (self : Nat) (o : O) : M := ret (.obj self) o
def ConstLaw : Prop := ∀ (o : O) (a b : V) (self : Nat),
  Node_bool o = (.ok (.bool true), o) ∧ Node_get_localName o = (.ok .none, o) ∧ Childless_get_firstChild o = (.ok .none, o) ∧ Childless_get_lastChild o = (.ok .none, o) ∧ Childless_hasChildNodes o = (.ok (.bool false), o) ∧
  ElementInfo_getAttributeType a o = (.ok noType, o) ∧ ElementInfo_getAttributeTypeNS a b o = (.ok noType, o) ∧ ElementInfo_isElementContent o = (.ok (.bool false), o) ∧ ElementInfo_isEmpty o = (.ok (.bool false), o) ∧
  ElementInfo_isId a o = (.ok (.bool false), o) ∧ ElementInfo_isIdNS a b o = (.ok (.bool false), o) ∧
  RO_removeNamedItem a o = (.error (err "NoModificationAllowedErr" "NamedNodeMap instance is read-only"), o) ∧ RO_removeNamedItemNS a b o = (.error (err "NoModificationAllowedErr" "NamedNodeMap instance is read-only"), o) ∧
  RO_setNamedItem a o = (.error (err "NoModificationAllowedErr" "NamedNodeMap instance is read-only"), o) ∧ RO_setNamedItemNS a o = (.error (err "NoModificationAllowedErr" "NamedNodeMap instance is read-only"), o) ∧
  NodeList_set_length a o = (.error (err "NoModificationAllowedErr" "attempt to modify read-only attribute 'length'"), o) ∧ EmptyNodeList_set_length a o = (.error (err "NoModificationAllowedErr" "attempt to modify read-only attribute 'length'"), o) ∧
  EmptyNodeList_item a o = (.ok .none, o) ∧ EmptyNodeList_get_length o = (.ok (.int 0), o) ∧ Node_enter self o = (.ok (.obj self), o)
theorem constLaw_proven : ConstLaw := fun _ _ _ _ => by repeat' constructor

/-! ### Small bodies with branches -/
/-- `Node.hasChildNodes`, `_get_firstChild`, `_get_lastChild` (:71-83) for a list of children -/
def hasChildNodes (l : List Nat) : Bool := !l.isEmpty
def firstChild (l : List Nat) : Option Nat := if l ≠ [] then l[0]? else none
def lastChild (l : List Nat) : Option Nat := if l ≠ [] then l[l.length - 1]? else none
/-- `NodeList.item` (minicompat.py:53-55), `_get_length`, `__setstate__`; `EmptyNodeList.__add__`, `__radd__` -/
def listItem (l : List Nat) (i : Int) : Option Nat := if 0 ≤ i ∧ i < l.length then l[i.toNat]? else none
def listLength (l : List Nat) : Nat := l.length
def listSetstate (_ : List Nat) (s : Option (List Nat)) : List Nat := match s with | none => [] | some s => s
def emptyAdd (other : List Nat) : List Nat := [] ++ other
/-- For any list: `item(i)` counts from 0 only; a negative i and one beyond the end give None. -/
def ListLaw : Prop := ∀ (l : List Nat),
  hasChildNodes l = decide (l ≠ []) ∧ (l = [] → firstChild l = none ∧ lastChild l = none) ∧ (∀ x r, l = x :: r → firstChild l = some x) ∧ (∀ r x, l = r ++ [x] → lastChild l = some x) ∧
  (∀ i : Int, i < 0 ∨ i ≥ l.length → listItem l i = none) ∧ (∀ a x b, l = a ++ x :: b → listItem l a.length = some x) ∧
  listLength l = l.length ∧ listSetstate l none = [] ∧ (∀ s, listSetstate l (some s) = s) ∧ emptyAdd l = l
theorem listLaw_proven : ListLaw := by
  intro l
  refine ⟨by cases l <;> rfl, by rintro rfl; exact ⟨rfl, rfl⟩, by rintro x r rfl; rfl, ?_, fun i hi => ?_, ?_, rfl, rfl, fun _ => rfl, rfl⟩
  · rintro r x rfl; unfold lastChild; rw [if_pos (by simp)]; simp
  · unfold listItem; rw [if_neg (by omega)]
  · rintro a x b rfl; unfold listItem; rw [if_pos (by simp; omega)]; simp

/-- `_features` (:1431-1440) and `DOMImplementation.hasFeature` (:1442-1445). `lower` is `str.lower`. -/
def features : List (T × Option T) := [(cs "core", some (cs "1.0")), (cs "core", some (cs "2.0")), (cs "core", none), (cs "xml", some (cs "1.0")), (cs "xml", some (cs "2.0")), (cs "xml", none), (cs "ls-load", some (cs "3.0")), (cs "ls-load", none)]
def hasFeature (lower : T → T) (f : T) (v : Option T) : Bool :=
  let v := if v = some [] then none else v
  features.contains (lower f, v)
/-- `getInterface` of a Node (:224-228) and of the DOMImplementation (:1500-1504), `isSupported` (:212-213, :1820-1821): `doc` says if the node has an ownerDocument. -/
def implInterface (lower : T → T) (self : Nat) (f : T) : Option Nat := if hasFeature lower f none then some self else none
def nodeSupported (lower : T → T) (doc : Bool) (f : T) (v : Option T) : Except E Bool := if doc then .ok (hasFeature lower f v) else .error (noneHas "implementation")
def nodeInterface (lower : T → T) (self : Nat) (doc : Bool) (f : T) : Except E (Option Nat) := match nodeSupported lower doc f none with
  | .ok b => .ok (if b then some self else none)
  | .error e => .error e
/-- Core and XML in the versions 1.0 and 2.0, LS-Load in 3.0, and each of the three without a version (None or the empty text); the name in any case. -/
def FeatureLaw : Prop := ∀ (lower : T → T) (f : T) (v : Option T) (self : Nat),
  (hasFeature lower f v = true ↔ (lower f = cs "core" ∨ lower f = cs "xml") ∧ (v = none ∨ v = some [] ∨ v = some (cs "1.0") ∨ v = some (cs "2.0")) ∨ lower f = cs "ls-load" ∧ (v = none ∨ v = some [] ∨ v = some (cs "3.0"))) ∧
  (implInterface lower self f = if lower f = cs "core" ∨ lower f = cs "xml" ∨ lower f = cs "ls-load" then some self else none) ∧
  nodeSupported lower true f v = .ok (hasFeature lower f v) ∧ nodeInterface lower self true f = .ok (implInterface lower self f) ∧
  nodeSupported lower false f v = .error (err "AttributeError" "'NoneType' object has no attribute 'implementation'") ∧ nodeInterface lower self false f = .error (err "AttributeError" "'NoneType' object has no attribute 'implementation'")
theorem hasFeature_iff (lower : T → T) (f : T) (v : Option T) : hasFeature lower f v = true ↔ (lower f = cs "core" ∨ lower f = cs "xml") ∧ (v = none ∨ v = some [] ∨ v = some (cs "1.0") ∨ v = some (cs "2.0")) ∨ lower f = cs "ls-load" ∧ (v = none ∨ v = some [] ∨ v = some (cs "3.0")) := by
  have n1 : cs "1.0" ≠ [] := by decide
  have n2 : cs "2.0" ≠ [] := by decide
  have n3 : cs "3.0" ≠ [] := by decide
  unfold hasFeature features
  simp only [List.contains_iff_mem, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  by_cases h : v = some []
  · subst h; simp; constructor
    · rintro (h | h | h) <;> simp [h]
    · rintro ((h | h) | h) <;> simp [h]
  · simp only [if_neg h]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;> simp [a, b]
    · rintro (⟨a | a, b | b | b | b⟩ | ⟨a, b | b | b⟩) <;> first | exact absurd b h | simp [a, b]
theorem featureLaw_proven : FeatureLaw := by
  intro lower f v self
  refine ⟨hasFeature_iff lower f v, ?_, rfl, ?_, rfl, rfl⟩
  · unfold implInterface
    have := hasFeature_iff lower f none
    by_cases h : lower f = cs "core" ∨ lower f = cs "xml" ∨ lower f = cs "ls-load"
    · rw [if_pos h, if_pos (this.2 (by rcases h with h | h | h <;> simp [h]))]
    · simp only [not_or] at h
      have k1 : ¬ hasFeature lower f none = true := fun hh => by rcases this.1 hh with ⟨a | a, _⟩ | ⟨a, _⟩ <;> simp [a] at h
      have k2 : ¬ (lower f = cs "core" ∨ lower f = cs "xml" ∨ lower f = cs "ls-load") := by simp [h]
      rw [if_neg k1, if_neg k2]
  · unfold nodeInterface nodeSupported implInterface; rfl

/-- `_nssplit` (:1985-1990) -/
def SplitLaw : Prop := ∀ q : T, (58 ∉ q → nssplit q = (none, q)) ∧ (∀ p l, 58 ∉ p → nssplit (p ++ 58 :: l) = (some p, l))
theorem splitLaw_proven : SplitLaw := by
  intro q
  refine ⟨fun h => by unfold nssplit; rw [if_neg h], fun p l h => ?_⟩
  have a : ∀ x ∈ p, (decide (x ≠ 58)) = true := fun x hx => by simp; rintro rfl; exact h hx
  unfold nssplit; rw [if_pos (by simp), List.takeWhile_append_of_pos a, List.dropWhile_append_of_pos a]; simp

/-! ### `NamedNodeMap` comparisons (:543-562): the map has an id and the identity of its `_attrs`; `other` may have none, which reads as None. -/
def cmp (id attrs : Nat) (id' : Nat) (attrs' : Option Nat) : Int :=
  if some attrs = attrs' then 0 else (if id > id' then 1 else 0) - (if id < id' then 1 else 0)
def mapEq (id a id' : Nat) (a' : Option Nat) : Bool := cmp id a id' a' == 0
def mapGe (id a id' : Nat) (a' : Option Nat) : Bool := cmp id a id' a' ≥ 0
def mapGt (id a id' : Nat) (a' : Option Nat) : Bool := cmp id a id' a' > 0
def mapLe (id a id' : Nat) (a' : Option Nat) : Bool := cmp id a id' a' ≤ 0
def mapLt (id a id' : Nat) (a' : Option Nat) : Bool := cmp id a id' a' < 0
/-- Two maps of one element are equal, and one of maps of different elements is less, by their ids. Different objects have different ids. -/
def CompareLaw : Prop := ∀ (id a id' : Nat) (a' : Option Nat), (id = id' → a' = some a) →
  (mapEq id a id' a' = decide (a' = some a)) ∧ mapLt id a id' a' = decide (a' ≠ some a ∧ id < id') ∧ mapGt id a id' a' = decide (a' ≠ some a ∧ id > id') ∧
  mapLe id a id' a' = decide (a' = some a ∨ id < id') ∧ mapGe id a id' a' = decide (a' = some a ∨ id > id')
theorem compareLaw_proven : CompareLaw := by
  intro id a id' a' h
  unfold mapEq mapLt mapGt mapLe mapGe cmp
  by_cases h1 : a' = some a
  · subst h1; simp
  · have h2 : id ≠ id' := fun hh => h1 (h hh)
    rw [if_neg (Ne.symm h1)]
    rcases Nat.lt_or_gt_of_ne h2 with h3 | h3
    · have : ¬ id > id' := by omega
      simp [h1, h3, this]
    · have : ¬ id < id' := by omega
      simp [h1, h3, this]

/-! ### `ReadOnlySequentialNamedNodeMap` (:1241-1301), over the entries as (nodeName, namespaceURI, localName) -/
abbrev Ent := T × Option T × Option T
def roGet (name : T) : List Ent → Nat → Option Nat
  | [], _ => none
  | n :: r, i => if n.1 = name then some i else roGet name r (i + 1)
def roGetNS (ns loc : Option T) : List Ent → Nat → Option Nat
  | [], _ => none
  | n :: r, i => if n.2.1 = ns ∧ n.2.2 = loc then some i else roGetNS ns loc r (i + 1)
def roLen (s : List Ent) : Nat := s.length
def roItem (s : List Ent) (i : Int) : Option Nat := if i < 0 then none else if i < s.length then some i.toNat else none
def roIndex (s : List Ent) (k : T ⊕ Key) : Except E Nat := match (match k with | .inl n => roGet n s 0 | .inr k => roGetNS k.1 k.2 s 0) with
  | none => .error (match k with | .inl n => keyErr n | .inr k => keyErrNS k)
  | some i => .ok i
/-- The first entry with the name or the pair, by its place; None if there is none, and KeyError with `[...]`. -/
def RoLaw : Prop := ∀ (s : List Ent),
  (∀ n, (∀ e ∈ s, e.1 ≠ n) → roGet n s 0 = none ∧ roIndex s (.inl n) = .error ⟨"KeyError", [.s n]⟩) ∧
  (∀ a e b, s = a ++ e :: b → (∀ x ∈ a, x.1 ≠ e.1) → roGet e.1 s 0 = some a.length ∧ roIndex s (.inl e.1) = .ok a.length) ∧
  (∀ ns l, (∀ e ∈ s, e.2 ≠ (ns, l)) → roGetNS ns l s 0 = none ∧ roIndex s (.inr (ns, l)) = .error ⟨"KeyError", [.p ns l]⟩) ∧
  (∀ a e b, s = a ++ e :: b → (∀ x ∈ a, x.2 ≠ e.2) → roGetNS e.2.1 e.2.2 s 0 = some a.length ∧ roIndex s (.inr e.2) = .ok a.length) ∧
  roLen s = s.length ∧ (∀ i : Int, i < 0 ∨ i ≥ s.length → roItem s i = none) ∧ ∀ i : Nat, i < s.length → roItem s i = some i
theorem roGet_none (n : T) (s : List Ent) (i : Nat) (h : ∀ e ∈ s, e.1 ≠ n) : roGet n s i = none := by
  induction s generalizing i with
  | nil => rfl
  | cons x r ih => unfold roGet; rw [if_neg (h x (.head _)), ih _ fun e he => h e (.tail _ he)]
theorem roGet_some (e : Ent) (a b : List Ent) (i : Nat) (h : ∀ x ∈ a, x.1 ≠ e.1) : roGet e.1 (a ++ e :: b) i = some (i + a.length) := by
  induction a generalizing i with
  | nil => simp [roGet]
  | cons x r ih => rw [List.cons_append]; unfold roGet; rw [if_neg (h x (.head _)), ih _ fun e he => h e (.tail _ he)]; simp; omega
theorem roGetNS_none (ns l : Option T) (s : List Ent) (i : Nat) (h : ∀ e ∈ s, e.2 ≠ (ns, l)) : roGetNS ns l s i = none := by
  induction s generalizing i with
  | nil => rfl
  | cons x r ih => unfold roGetNS; rw [if_neg (fun hh => h x (.head _) (Prod.ext hh.1 hh.2)), ih _ fun e he => h e (.tail _ he)]
theorem roGetNS_some (e : Ent) (a b : List Ent) (i : Nat) (h : ∀ x ∈ a, x.2 ≠ e.2) : roGetNS e.2.1 e.2.2 (a ++ e :: b) i = some (i + a.length) := by
  induction a generalizing i with
  | nil => simp [roGetNS]
  | cons x r ih => rw [List.cons_append]; unfold roGetNS; rw [if_neg (fun hh => h x (.head _) (Prod.ext hh.1 hh.2)), ih _ fun e he => h e (.tail _ he)]; simp; omega
theorem roLaw_proven : RoLaw := by
  intro s
  refine ⟨fun n h => ?_, ?_, fun ns l h => ?_, ?_, rfl, fun i h => ?_, fun i h => ?_⟩
  · have := roGet_none n s 0 h; unfold roIndex; simp only [this]; exact ⟨trivial, rfl⟩
  · rintro a e b rfl h; have := roGet_some e a b 0 h; rw [Nat.zero_add] at this; unfold roIndex; simp only [this]; exact ⟨trivial, trivial⟩
  · have := roGetNS_none ns l s 0 h; unfold roIndex; simp only [this]; exact ⟨trivial, rfl⟩
  · rintro a e b rfl h; have := roGetNS_some e a b 0 h; rw [Nat.zero_add] at this; unfold roIndex; simp only [this]; exact ⟨trivial, trivial⟩
  · unfold roItem; split
    · rfl
    · rw [if_neg (by omega)]
  · unfold roItem; rw [if_neg (by omega), if_pos (by omega)]; simp

/-! ### User data (:234-262) of a node: no dict, or the entries in their order. Data and handlers are objects; `none` is None. -/
abbrev UD := Option (List (T × Nat × Option Nat))
def udGet (k : T) : List (T × Nat × Option Nat) → Option (Nat × Option Nat)
  | [] => none
  | (n, v) :: r => if n = k then some v else udGet k r
def udPut (k : T) (v : Nat × Option Nat) : List (T × Nat × Option Nat) → List (T × Nat × Option Nat)
  | [] => [(k, v)]
  | (n, w) :: r => if n = k then (n, v) :: r else (n, w) :: udPut k v r
def udDel (k : T) : List (T × Nat × Option Nat) → List (T × Nat × Option Nat)
  | [] => []
  | (n, w) :: r => if n = k then r else (n, w) :: udDel k r
def getUserData (k : T) (u : UD) : Option Nat := match u with | none => none | some d => (udGet k d).map (·.1)
/-- The data that a dict holds is never None, so `old is not None` says that the key was there. -/
def setUserData (k : T) (data handler : Option Nat) (u : UD) : Option Nat × UD :=
  let d := u.getD []
  let old := (udGet k d).map (·.1)
  match data with
  | none => (old, some (if old.isSome then udDel k d else d))
  | some v => (old, some (udPut k (v, handler) d))
/-- The calls `handler.handle(operation, key, data, src, dst)`, in their order, until one raises (`fails` says which handler does); operation, src and dst are the arguments as they came. -/
def callHandlers (fails : Nat → Bool) : List (T × Nat × Option Nat) → List (Nat × T × Nat) → Option Nat × List (Nat × T × Nat)
  | [], l => (none, l)
  | (k, d, some h) :: r, l => if fails h then (some h, l ++ [(h, k, d)]) else callHandlers fails r (l ++ [(h, k, d)])
  | (_, _, none) :: r, l => callHandlers fails r l
def callUserData (fails : Nat → Bool) (u : UD) : Option Nat × List (Nat × T × Nat) := match u with | none => (none, []) | some d => callHandlers fails d []
/-- The keys of the dict are different. -/
def UdOk (u : UD) : Prop := ((u.getD []).map (·.1)).Nodup
/-- What was set is got; the other keys keep their data; the result is the old data. Data None takes the key out, and its handler is not looked at. When the node is cloned, imported, renamed or deleted, the handlers of the entries that have one are called once each, in the order in which the keys came first, up to and with the first that raises. -/
def UserDataLaw : Prop := ∀ (k : T) (data handler : Option Nat) (u : UD), UdOk u →
  (setUserData k data handler u).1 = getUserData k u ∧ UdOk (setUserData k data handler u).2 ∧
  (∀ j, getUserData j (setUserData k data handler u).2 = if j = k then data else getUserData j u) ∧
  (data = none → (setUserData k data handler u).2 = some ((u.getD []).filter fun e => e.1 ≠ k)) ∧
  (∀ v, data = some v → k ∉ (u.getD []).map (·.1) → (setUserData k data handler u).2 = some (u.getD [] ++ [(k, v, handler)])) ∧
  (∀ v a w b, data = some v → u = some (a ++ (k, w) :: b) → (setUserData k data handler u).2 = some (a ++ (k, v, handler) :: b)) ∧
  (∀ fails, let calls := (u.getD []).filterMap fun e => e.2.2.map fun h => (h, e.1, e.2.1)
    ((∀ c ∈ calls, fails c.1 = false) → callUserData fails u = (none, calls)) ∧
    ∀ a c b, calls = a ++ c :: b → (∀ x ∈ a, fails x.1 = false) → fails c.1 = true → callUserData fails u = (some c.1, a ++ [c]))
theorem udGet_none {k : T} {d : List (T × Nat × Option Nat)} (h : k ∉ d.map (·.1)) : udGet k d = none := by
  induction d with
  | nil => rfl
  | cons x r ih => obtain ⟨n, w⟩ := x; simp only [List.map_cons, List.mem_cons, not_or] at h; unfold udGet; rw [if_neg (Ne.symm h.1), ih h.2]
theorem udGet_some {k : T} {d : List (T × Nat × Option Nat)} (h : k ∈ d.map (·.1)) : (udGet k d).isSome := by
  induction d with
  | nil => cases h
  | cons x r ih => obtain ⟨n, w⟩ := x; unfold udGet; split
                   · rfl
                   · next hn => simp only [List.map_cons, List.mem_cons] at h; exact ih (h.resolve_left fun hh => hn hh.symm)
theorem udDel_eq {k : T} {d : List (T × Nat × Option Nat)} (nd : (d.map (·.1)).Nodup) : udDel k d = d.filter fun e => e.1 ≠ k := by
  induction d with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨n, w⟩ := x; simp only [List.map_cons, List.nodup_cons] at nd
    unfold udDel; by_cases hn : n = k
    · subst hn; rw [if_pos rfl, List.filter_cons]; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      symm; rw [List.filter_eq_self]; intro e he; simp; rintro rfl; exact nd.1 (List.mem_map_of_mem he)
    · rw [if_neg hn, List.filter_cons]; simp only [ne_eq, hn, not_false_eq_true, decide_true, if_true]; rw [ih nd.2]
theorem udGet_filter (j k : T) (d : List (T × Nat × Option Nat)) : udGet j (d.filter fun e => e.1 ≠ k) = if j = k then none else udGet j d := by
  induction d with
  | nil => simp [udGet]
  | cons x r ih =>
    obtain ⟨n, w⟩ := x
    by_cases hn : n = k
    · subst hn; simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [ih]; by_cases hj : j = n
      · simp [hj]
      · rw [if_neg hj, if_neg hj]; conv => rhs; unfold udGet
        rw [if_neg (Ne.symm hj)]
    · simp only [List.filter_cons, ne_eq, hn, not_false_eq_true, decide_true, if_true]
      unfold udGet; rw [ih]
      by_cases hj : n = j
      · subst hj; simp [hn]
      · rw [if_neg hj, if_neg hj]
theorem udPut_new {k : T} {v : Nat × Option Nat} {d : List (T × Nat × Option Nat)} (h : k ∉ d.map (·.1)) : udPut k v d = d ++ [(k, v)] := by
  induction d with
  | nil => rfl
  | cons x r ih => obtain ⟨n, w⟩ := x; simp only [List.map_cons, List.mem_cons, not_or] at h; unfold udPut; rw [if_neg (Ne.symm h.1), ih h.2]; rfl
theorem udPut_keys {k : T} {v : Nat × Option Nat} {d : List (T × Nat × Option Nat)} (h : k ∈ d.map (·.1)) : (udPut k v d).map (·.1) = d.map (·.1) := by
  induction d with
  | nil => cases h
  | cons x r ih => obtain ⟨n, w⟩ := x; unfold udPut; split
                   · rfl
                   · next hn => simp only [List.map_cons, List.mem_cons] at h ⊢; rw [ih (h.resolve_left fun hh => hn hh.symm)]
theorem udGet_put (j k : T) (v : Nat × Option Nat) (d : List (T × Nat × Option Nat)) : udGet j (udPut k v d) = if j = k then some v else udGet j d := by
  induction d with
  | nil => simp only [udPut, udGet]; by_cases h : k = j
           · simp [h]
           · simp [h, Ne.symm h]
  | cons x r ih =>
    obtain ⟨n, w⟩ := x; unfold udPut; split
    · next hn => subst hn; unfold udGet; by_cases h : n = j
                 · simp [h]
                 · simp [h, Ne.symm h]
    · next hn => unfold udGet; rw [ih]; by_cases h : n = j
                 · subst h; simp [hn]
                 · simp [h]
theorem callHandlers_ok (fails : Nat → Bool) (d : List (T × Nat × Option Nat)) (l : List (Nat × T × Nat)) :
    let calls := d.filterMap fun e => e.2.2.map fun h => (h, e.1, e.2.1)
    ((∀ c ∈ calls, fails c.1 = false) → callHandlers fails d l = (none, l ++ calls)) ∧
    ∀ a c b, calls = a ++ c :: b → (∀ x ∈ a, fails x.1 = false) → fails c.1 = true → callHandlers fails d l = (some c.1, l ++ a ++ [c]) := by
  induction d generalizing l with
  | nil => exact ⟨fun _ => by simp [callHandlers], fun a c b h => by simp at h⟩
  | cons x r ih =>
    obtain ⟨k, d, h⟩ := x
    cases h with
    | none => simpa [callHandlers] using ih l
    | some h =>
      simp only [List.filterMap_cons, Option.map_some]
      constructor
      · intro hf
        have := (ih (l ++ [(h, k, d)])).1 fun c hc => hf c (.tail _ hc)
        unfold callHandlers; rw [if_neg (by rw [hf _ (.head _)]; simp), this]; simp
      · intro a c b hc ha hf
        cases a with
        | nil => simp only [List.nil_append, List.cons.injEq] at hc; rw [← hc.1] at hf ⊢; unfold callHandlers; rw [if_pos hf]; simp
        | cons y a =>
          simp only [List.cons_append, List.cons.injEq] at hc
          have := (ih (l ++ [(h, k, d)])).2 a c b hc.2 (fun x hx => ha x (.tail _ hx)) hf
          have h0 := ha y (.head _)
          rw [← hc.1] at h0 ⊢
          unfold callHandlers; rw [if_neg (by rw [h0]; simp), this]; simp
theorem userDataLaw_proven : UserDataLaw := by
  intro k data handler u hu
  have g : ∀ j, getUserData j u = (udGet j (u.getD [])).map (·.1) := fun j => by cases u <;> rfl
  have del : setUserData k none handler u = (getUserData k u, some ((u.getD []).filter fun e => e.1 ≠ k)) := by
    unfold setUserData; simp only [← g]
    by_cases h : k ∈ (u.getD []).map (·.1)
    · have := udGet_some h
      rw [if_pos (by rw [g]; simpa using this), udDel_eq hu]
    · rw [if_neg (by rw [g, udGet_none h]; simp)]
      congr 2; symm; rw [List.filter_eq_self]; intro e he; simp; rintro rfl; exact h (List.mem_map_of_mem he)
  have put : ∀ v, setUserData k (some v) handler u = (getUserData k u, some (udPut k (v, handler) (u.getD []))) := fun v => by unfold setUserData; simp only [← g]
  refine ⟨?_, ?_, fun j => ?_, ?_, ?_, ?_, fun fails => ?_⟩
  · cases data with
    | none => rw [del]
    | some v => rw [put]
  · cases data with
    | none => rw [del]; exact List.Nodup.sublist ((List.filter_sublist).map _) hu
    | some v =>
      rw [put]; unfold UdOk; simp only [Option.getD_some]
      by_cases h : k ∈ (u.getD []).map (·.1)
      · rw [udPut_keys h]; exact hu
      · rw [udPut_new h, List.map_append, List.nodup_append]; exact ⟨hu, by simp, by rintro x hx y hy rfl; simp at hy; exact h (hy ▸ hx)⟩
  · cases data with
    | none => rw [del]; show (udGet j _).map _ = _; rw [udGet_filter, g]; split <;> rfl
    | some v => rw [put]; show (udGet j _).map _ = _; rw [udGet_put, g]; split <;> rfl
  · rintro rfl; rw [del]
  · rintro v rfl h; rw [put, udPut_new h]
  · rintro v a w b rfl rfl
    rw [put]; congr 1; simp only [Option.getD_some]
    have : k ∉ a.map (·.1) := by
      unfold UdOk at hu; simp only [Option.getD_some, List.map_append, List.map_cons, List.nodup_append, List.mem_cons] at hu
      exact fun hm => hu.2.2 k hm k (.inl rfl) rfl
    clear del put g hu
    induction a with
    | nil => simp [udPut]
    | cons x a ih => obtain ⟨n, z⟩ := x; simp only [List.map_cons, List.mem_cons, not_or] at this
                     rw [List.cons_append]; unfold udPut; rw [if_neg (Ne.symm this.1)]; have j := ih this.2; simp only [Option.some.injEq] at j; rw [j]; rfl
  · have := callHandlers_ok fails (u.getD []) []
    have e : callUserData fails u = callHandlers fails (u.getD []) [] := by cases u <;> rfl
    simpa [e] using this

/-! ### Element infos (:451-479, :1179-1189, :1596-1601): `info` is what `_elem_info` has for a key, by namespaceURI and localName or by the tagName -/
/-- An ElementInfo of a DOM builder: its answers, which are fixed functions of the arguments -/
structure Info where
  isId : T → Bool
  isIdNS : T → Option T → Bool
  attrType : T → Nat
  attrTypeNS : T → Option T → Nat
  content : Bool
abbrev Infos := T ⊕ (T × Option T) → Option Info
def elemInfo (h : H) (i : Infos) (e : Nat) : Option Info := match (h.nd e).ns with
  | some (c :: r) => i (.inr (c :: r, localName h e))
  | _ => i (.inl (h.nd e).name)
def getIsId (h : H) (i : Infos) (a : Nat) : Bool :=
  if (h.nd a).isId = true then true else
  match (h.nd a).doc, (h.nd a).owner with
  | some _, some e => match elemInfo h i e with
    | none => false
    | some x => match (h.nd a).ns with | some (c :: r) => x.isIdNS (c :: r) (localName h a) | _ => x.isId (h.nd a).name
  | _, _ => false
/-- `none` is `_no_type`. -/
def getSchemaType (h : H) (i : Infos) (a : Nat) : Option Nat :=
  match (h.nd a).doc, (h.nd a).owner with
  | some _, some e => match elemInfo h i e with
    | none => none
    | some x => some (match (h.nd a).ns with | some (c :: r) => x.attrTypeNS (c :: r) (localName h a) | _ => x.attrType (h.nd a).name)
  | _, _ => none
def isWs (c : Nat) : Bool := c == 32 || c == 9 || c == 13 || c == 10
/-- The number bounds the way up. A Text without a document fails if it stands in an element. -/
def isWhitespace (fuel : Nat) (h : H) (i : Infos) (n : Nat) : Except E Bool :=
  if ((h.nd n).data.dropWhile isWs) ≠ [] then .ok false else
  match above 1 h fuel n with
  | none => .ok false
  | some e => match (h.nd n).doc with
    | none => .error (noneHas "_get_elem_info")
    | some _ => match elemInfo h i e with
      | none => .ok false
      | some x => .ok x.content
/-- The way from n to its ancestor e: parent after parent, none of type t between them -/
inductive Up (h : H) (t : Nat) : Nat → Nat → Prop
  | here (n e : Nat) : (h.nd n).parent = some e → (h.nd e).ty = t → Up h t n e
  | up (n p e : Nat) : (h.nd n).parent = some p → (h.nd p).ty ≠ t → Up h t p e → Up h t n e
/-- No ancestor of n has the type t. -/
inductive NoUp (h : H) (t : Nat) : Nat → Prop
  | top (n : Nat) : (h.nd n).parent = none → NoUp h t n
  | up (n p : Nat) : (h.nd n).parent = some p → (h.nd p).ty ≠ t → NoUp h t p → NoUp h t n
/-- An attribute is an id if it was declared so by a call, or if it has a document and an element whose ElementInfo says so, with the pair for a namespace that is not empty, else with the name; its type is that of the ElementInfo or `_no_type`. `_get_containing_element` (t = 1) and `_get_containing_entref` (t = 5) give the nearest ancestor of the type. A Text is element white space if its characters all are, and the ElementInfo of the nearest element above says that there is element content. -/
def InfoLaw : Prop := ∀ (h : H) (i : Infos) (a : Nat),
  (∀ e, (∀ c r, (h.nd e).ns ≠ some (c :: r)) → elemInfo h i e = i (.inl (h.nd e).name)) ∧ (∀ e u, (h.nd e).ns = some u → u ≠ [] → elemInfo h i e = i (.inr (u, localName h e))) ∧
  ((h.nd a).isId = true → getIsId h i a = true) ∧
  ((h.nd a).doc = none ∨ (h.nd a).owner = none ∨ (∃ e, (h.nd a).owner = some e ∧ elemInfo h i e = none) → getIsId h i a = (h.nd a).isId ∧ getSchemaType h i a = none) ∧
  (∀ d e x, (h.nd a).doc = some d → (h.nd a).owner = some e → elemInfo h i e = some x →
    ((∀ c r, (h.nd a).ns ≠ some (c :: r)) → getIsId h i a = ((h.nd a).isId || x.isId (h.nd a).name) ∧ getSchemaType h i a = some (x.attrType (h.nd a).name)) ∧
    ∀ u, (h.nd a).ns = some u → u ≠ [] → getIsId h i a = ((h.nd a).isId || x.isIdNS u (localName h a)) ∧ getSchemaType h i a = some (x.attrTypeNS u (localName h a))) ∧
  (∀ t e, Up h t a e → ∃ n0, ∀ n, n0 ≤ n → above t h n a = some e) ∧ (∀ t, NoUp h t a → ∀ n, above t h n a = none) ∧
  ((∃ c ∈ (h.nd a).data, isWs c = false) → ∀ n, isWhitespace n h i a = .ok false) ∧
  ((∀ c ∈ (h.nd a).data, isWs c = true) → (NoUp h 1 a → ∀ n, isWhitespace n h i a = .ok false) ∧
    ∀ e, Up h 1 a e → ∃ n0, ∀ n, n0 ≤ n → isWhitespace n h i a = match (h.nd a).doc with
      | none => .error (err "AttributeError" "'NoneType' object has no attribute '_get_elem_info'")
      | some _ => .ok (match elemInfo h i e with | some x => x.content | none => false))
theorem up_above {h : H} {t a e : Nat} (u : Up h t a e) : ∃ n0, ∀ n, n0 ≤ n → above t h n a = some e := by
  induction u with
  | here n e h1 h2 => exact ⟨1, fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
                                               simp [above, h1, h2]⟩
  | up n p e h1 h2 _ ih => obtain ⟨n0, i⟩ := ih
                           exact ⟨n0 + 1, fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
                                                         simp only [above, h1, if_neg h2]; exact i k (by omega)⟩
theorem noUp_above {h : H} {t a : Nat} (u : NoUp h t a) : ∀ n, above t h n a = none := by
  induction u with
  | top n h1 => intro m; cases m <;> simp [above, h1]
  | up n p h1 h2 _ ih => intro m; cases m with
    | zero => rfl
    | succ m => simp only [above, h1, if_neg h2]; exact ih m
theorem dropWs (t : T) : (∃ c ∈ t, isWs c = false) ↔ t.dropWhile isWs ≠ [] := by
  induction t with
  | nil => simp
  | cons x r ih =>
    rw [List.dropWhile_cons]
    cases hx : isWs x
    · simp [hx]
    · simp only [if_true, ← ih, List.mem_cons]
      constructor
      · rintro ⟨c, rfl | hc, h1⟩
        · rw [hx] at h1; cases h1
        · exact ⟨c, hc, h1⟩
      · rintro ⟨c, hc, h1⟩; exact ⟨c, .inr hc, h1⟩
theorem infoLaw_proven : InfoLaw := by
  intro h i a
  refine ⟨fun e he => ?_, fun e u he hu => ?_, fun hi => ?_, fun hh => ?_, fun d e x h1 h2 h3 => ⟨fun hn => ?_, fun u hu hne => ?_⟩, fun t e u => up_above u, fun t u => noUp_above u, fun hc n => ?_, fun hc => ⟨fun u n => ?_, fun e u => ?_⟩⟩
  · unfold elemInfo; split
    · next hh => exact absurd hh (he _ _)
    · rfl
  · unfold elemInfo; rw [he]; cases u with
    | nil => exact absurd rfl hu
    | cons c r => rfl
  · unfold getIsId; rw [if_pos hi]
  · unfold getIsId getSchemaType
    rcases hh with hh | hh | ⟨e, h1, h2⟩
    · rw [hh]; cases (h.nd a).isId <;> simp
    · rw [hh]; cases (h.nd a).doc <;> cases (h.nd a).isId <;> simp
    · rw [h1]; cases (h.nd a).doc <;> cases (h.nd a).isId <;> simp [h2]
  · unfold getIsId getSchemaType; simp only [h1, h2, h3]
    cases hns : (h.nd a).ns with
    | none => cases (h.nd a).isId <;> simp
    | some u => cases u with
      | nil => cases (h.nd a).isId <;> simp
      | cons c r => exact absurd hns (hn c r)
  · unfold getIsId getSchemaType; simp only [h1, h2, h3, hu]
    cases u with
    | nil => exact absurd rfl hne
    | cons c r => cases (h.nd a).isId <;> simp
  · unfold isWhitespace; rw [if_pos ((dropWs _).1 hc)]
  · have : ¬ ((h.nd a).data.dropWhile isWs ≠ []) := fun hh => by obtain ⟨c, h1, h2⟩ := (dropWs _).2 hh; rw [hc c h1] at h2; cases h2
    unfold isWhitespace; rw [if_neg this, noUp_above u]
  · have : ¬ ((h.nd a).data.dropWhile isWs ≠ []) := fun hh => by obtain ⟨c, h1, h2⟩ := (dropWs _).2 hh; rw [hc c h1] at h2; cases h2
    obtain ⟨n0, j⟩ := up_above u
    refine ⟨n0, fun n hn => ?_⟩
    unfold isWhitespace; rw [if_neg this, j n hn]
    cases (h.nd a).doc with
    | none => rfl
    | some d => simp only []; cases elemInfo h i e <;> rfl
end PyLean.TextLibs.Dom.Easy
