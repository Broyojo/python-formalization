import PyLean.Registry
import PyLean.TextLibs.Dom.MendEasy
import PyLean.TextLibs.Dom.MendAttr
import PyLean.TextLibs.Dom.MendWrite
import PyLean.TextLibs.Dom.MendCloneNode
import PyLean.TextLibs.Dom.MendDtd

/-! Entries of xml.dom.minidom that pin user data handlers, attributes by key, writexml, `_clone_node` and getElementById; the difftest is textlibs_dom_mend.py. -/

set_option maxRecDepth 100000
namespace PyLean.TextLibs

namespace Dom.Mend
def TextOfLaws : Prop := TextOfLaw 3 (CoreLibs.Cli.cs "#text") createTextOf ∧ TextOfLaw 4 (CoreLibs.Cli.cs "#cdata-section") createCDATAOf
def SetItemLaws : Prop := SetItemLaw setNamedItem ∧ SetItemLaw setNamedItemNS
def RemoveKeyLaws : Prop := RemoveKeyLaw nameOf removeByName ∧ RemoveKeyLaw keyOf removeByPair
def HandlerLawHere : Prop := HandlerLaw callHandler
def InfoReprLawHere : Prop := InfoReprLaw infoRepr
def DoctypeLawHere : Prop := DoctypeLaw mkDoctype
def DocSupportedLawHere : Prop := DocSupportedLaw docSupported
def PutAttrLawHere : Prop := PutAttrLaw putAttr
def OtherPrefixLawHere : Prop := OtherPrefixLaw setAttributeNS
def DtdLawHere : Prop := DtdLaw setAttributeNSI
def DocWriteLawHere : Prop := DocWriteLaw writeDoc
def TypeCloneLawHere : Prop := TypeCloneLaw cloneType
def CloneNodeLawHere : Prop := CloneNodeLaw cloneX
def ByIdLawHere : Prop := ByIdLaw getById
theorem handlerLawHere : HandlerLawHere := handlerLaw_proven
theorem infoReprLawHere : InfoReprLawHere := infoReprLaw_proven
theorem doctypeLawHere : DoctypeLawHere := doctypeLaw_proven
theorem textOfLaws : TextOfLaws := textOfLaw_proven
theorem docSupportedLawHere : DocSupportedLawHere := docSupportedLaw_proven
theorem putAttrLawHere : PutAttrLawHere := putAttrLaw_proven
theorem setItemLaws : SetItemLaws := setItemLaw_proven
theorem otherPrefixLawHere : OtherPrefixLawHere := otherPrefixLaw_proven
theorem dtdLawHere : DtdLawHere := dtdLaw_proven
theorem removeKeyLaws : RemoveKeyLaws := removeKeyLaw_proven
theorem docWriteLawHere : DocWriteLawHere := docWriteLaw_proven
theorem typeCloneLawHere : TypeCloneLawHere := typeCloneLaw_proven
theorem cloneNodeLawHere : CloneNodeLawHere := cloneNodeLaw_proven
theorem byIdLawHere : ByIdLawHere := byIdLaw_proven
end Dom.Mend

open PyLean PyLean.Registry

def domMendEntries : List Entry := [
  { id := "dom-user-data-calls", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Node._call_user_data_handler"]
    statement := "n._call_user_data_handler(op, src, dst) calls h.handle(op, key, data, src, dst) once for each entry of the user data of n that has a handler h, in the order of the dict as it was before the first call, whatever the handlers do to the user data of n meanwhile. A node without user data, or without handlers, gets no call. The exception of a handler comes out; the calls behind it are not made, and what the handlers did before stays. The result is None."
    source := "Lib/xml/dom/minidom.py:258-262; Lib/xml/dom/__init__.py (UserDataHandler)", status := .proven
    prop := ``Dom.Mend.HandlerLawHere, thm := some ``Dom.Mend.handlerLawHere
    notes := "The handlers are any function of the call and of the user data of n, to a result or an exception and new user data; what they do to other objects is not in the model, and the order of the calls says where it comes. Wrong functions refuted in Lean (MendEasy.lean): src and dst exchanged; a loop over the live dict; the exception swallowed; only the first entry. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-type-info-text", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["TypeInfo.__repr__"]
    statement := "repr of a TypeInfo: '<C n>' if the namespace is None or empty, else '<C n (from u)>', where C is the name of the class (of a subclass, too), and n and u are the reprs of the name and of the namespace; the name None, as in _no_type, gives None."
    source := "Lib/xml/dom/minidom.py:662-667", status := .proven
    prop := ``Dom.Mend.InfoReprLawHere, thm := some ``Dom.Mend.infoReprLawHere
    notes := "Name and namespace are texts or None, and repr of a text is a parameter: any function. Wrong functions refuted in Lean (MendEasy.lean): None as the empty text; an empty namespace written; the two exchanged. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-create-doctype", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["DOMImplementation.createDocumentType"]
    statement := "createDocumentType(q, pub, sys) makes a DocumentType whose name and nodeName are both None for q = None and q = '', else q, or what is behind the first colon if q has one. publicId and systemId are the two arguments, any objects, as they are. entities and notations are empty, and internalSubset, ownerDocument, parentNode and the siblings are None."
    source := "Lib/xml/dom/minidom.py:1492-1496, 1322-1336; Doc/library/xml.dom.rst (DOMImplementation.createDocumentType)", status := .proven
    prop := ``Dom.Mend.DoctypeLawHere, thm := some ``Dom.Mend.doctypeLawHere
    notes := "q is a text or None. No name is refused: createDocumentType checks nothing. Wrong functions refuted in Lean (MendEasy.lean): '' as the name for ''; nodeName with the prefix; the ids exchanged. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-create-text", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Document.createTextNode", "Document.createCDATASection"]
    statement := "d.createTextNode(x) and d.createCDATASection(x): for a str x a new Text or CDATASection with this data, whose ownerDocument is d and which has no parent; nothing else changes. For every other object, None and bytes too, TypeError('node contents must be a string'), and no node is made."
    source := "Lib/xml/dom/minidom.py:1697-1711; Doc/library/xml.dom.rst (Document.createTextNode)", status := .proven
    prop := ``Dom.Mend.TextOfLaws, thm := some ``Dom.Mend.textOfLaws
    notes := "A str is a list of characters; an object of another type is a number, as only its type is looked at. Wrong functions refuted in Lean (MendEasy.lean): the node made before the test; another object taken as ''; no ownerDocument; a Text for a CDATASection. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-document-supported", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Document.isSupported"]
    statement := "d.isSupported(feature, version) for a Document d is what d.implementation.hasFeature(feature, version) gives or raises, with the two arguments as they are. With the implementation of minidom it is a bool and no exception, though d.ownerDocument is None: True exactly for 'core' and 'xml', in any case, with None, '', '1.0' or '2.0', and for 'ls-load' with None, '' or '3.0'."
    source := "Lib/xml/dom/minidom.py:1820-1821, 1432-1445; Doc/library/xml.dom.rst (DOMImplementation.hasFeature)", status := .proven
    prop := ``Dom.Mend.DocSupportedLawHere, thm := some ``Dom.Mend.docSupportedLawHere
    notes := "The feature is a text and the version a text or None; str.lower is a parameter. Wrong functions refuted in Lean (MendEasy.lean): Node.isSupported, which asks ownerDocument and would raise here; the version not passed on; an exception of the implementation made False. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-put-attribute", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["_set_attribute_node"]
    statement := "_set_attribute_node(e, a): _attrs has a under its name and _attrsNS has it under (namespaceURI, localName), in the place of the key if it was there and at the end if not, with every other entry as it was; a.ownerElement is e; the id cache of the document of e is empty and its search begins anew. An Element without dicts gets the two of them. Nothing else of any node changes."
    source := "Lib/xml/dom/minidom.py:954-963", status := .proven
    prop := ``Dom.Mend.PutAttrLawHere, thm := some ``Dom.Mend.putAttrLawHere
    notes := "e is an Element and a an Attr; if e has no _attrs then _attrsNS is empty too. The comment in the source about creating the cached property is about ownerElement. Wrong functions refuted in Lean (MendAttr.lean): the cache not cleared (the note of the earlier review); the stack of the search left; _attrsNS forgotten; ownerElement forgotten. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-map-set-node", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["NamedNodeMap.setNamedItem", "NamedNodeMap.setNamedItemNS"]
    statement := "m.setNamedItem(a) and m.setNamedItemNS(a) are the same: for a node that is no Attr, HierarchyRequestErr('<a> cannot be child of <m>') and nothing changes. For an Attr the result is the attribute that the element had under the name of a, or None. That one is unlinked, and a is put into the two dicts, its ownerElement is the element, and the id cache of the document is empty."
    source := "Lib/xml/dom/minidom.py:622-636; Doc/library/xml.dom.rst (NamedNodeMap Objects)", status := .proven
    prop := ``Dom.Mend.SetItemLaws, thm := some ``Dom.Mend.setItemLaws
    notes := "The namespace pair is not looked at, though a DOM asks it of setNamedItemNS: the attribute that had the pair of a under another name stays in _attrs. m is the attributes of an Element. Wrong functions refuted in Lean (MendAttr.lean): the old one found by its pair; the result None; every node let in; the old one not unlinked. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-set-other-prefix", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Element.setAttributeNS"]
    statement := "e.setAttributeNS(ns, q, v) if e has an attribute a with (ns, local name of q) and another prefix than that of q: a keeps its place in both dicts, and in _attrs its old name as the key; the node gets the value v (and so does its Text), the prefix and the name q, and nothing else changes but the id cache, which is empty. A prefix 'xmlns' for another namespace than the one of XML namespaces raises NamespaceErr after the value was set, with the prefix and the name as before. If a has no Text, a new value raises IndexError."
    source := "Lib/xml/dom/minidom.py:773-788, 417-430, 395-398, 405-410", status := .proven
    prop := ``Dom.Mend.OtherPrefixLawHere, thm := some ``Dom.Mend.otherPrefixLawHere
    notes := "The attributes of e are as in dom-get-attribute. A new attribute is in dom-set-attribute, one with the same prefix in dom-change-attribute, and that getAttribute does not find the new name is refuted in dom-last-name-wins. For a document without declarations of a DTD for e; with them see dom-set-declared. Wrong functions refuted in Lean (MendAttr.lean): the prefix and the name left; the key of _attrs changed; the prefix tested before the value is set; a new attribute. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-set-declared", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Element.setAttributeNS", "Attr._get_isId"]
    statement := "In a document whose DTD has an ATTLIST for the element e, e.setAttributeNS(ns, q, v) for an attribute a of e with a namespace and a value other than v sets the value, in a and in its Text, and then raises TypeError(\"ElementInfo.isIdNS() missing 2 required positional arguments: 'auri' and 'aname'\"); prefix and name stay. Without such a declaration it is dom-set-other-prefix."
    source := "Lib/xml/dom/minidom.py:783-785, 451-465; Lib/xml/dom/expatbuilder.py:108-110", status := .proven
    prop := ``Dom.Mend.DtdLawHere, thm := some ``Dom.Mend.dtdLawHere
    notes := "Attr.isId calls info.isIdNS with two arguments, and the ElementInfo of the parser wants four. a is not an ID by setIdAttribute; then the info is not asked. For an attribute without a namespace isId is what the DTD says; that is in the mirrored body and in the difftest, not in this law. Wrong functions refuted in Lean (MendDtd.lean): the infos not asked; asked before the value is set; asked after the name is changed. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-remove-by-key", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Element.removeAttribute", "Element.removeAttributeNS"]
    statement := "e.removeAttribute(name) and e.removeAttributeNS(uri, local): without an attribute of this name, or of this pair, NotFoundErr without arguments, and nothing changes, not even the id cache, also when e never had an attribute. Else exactly this attribute leaves both dicts, the others stay in their order, the node is unlinked as in dom-remove-attribute, and the result is None."
    source := "Lib/xml/dom/minidom.py:821-837; Doc/library/xml.dom.rst (Element.removeAttribute)", status := .proven
    prop := ``Dom.Mend.RemoveKeyLaws, thm := some ``Dom.Mend.removeKeyLaws
    notes := "The attributes of e are as in dom-get-attribute. The test of _attrsNS for None, and the KeyError that becomes NotFoundErr, are in the body. The documentation says of removeAttribute that NotFoundErr is raised if there is no matching attribute. Wrong functions refuted in Lean (MendAttr.lean): a name that is not there passed over, as in browsers; the cache emptied before the look-up; KeyError coming out; the local name alone. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-document-write", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Document.writexml"]
    statement := "d.writexml(w, indent, addindent, newl, encoding, standalone) writes '<?xml version=\"1.0\" ' with encoding=\"...\" if encoding is neither None nor empty and standalone=\"yes\" or \"no\" if standalone is not None, separated by a blank, and '?>', and newl, without indent; then each child with indent, addindent and newl as its class writes itself: Elements at any depth, a DocumentType with its ids and its internalSubset, Comments, ProcessingInstructions. If a node has a text that it may not have (']]>' in a CDATASection, '--' in a Comment), what is before it is written and its ValueError comes out. A DocumentType with the name None (createDocumentType(None, ...) and createDocumentType('', ...) make one) writes '<!DOCTYPE ' and then TypeError(\"string argument expected, got 'NoneType'\") comes out. No node changes."
    source := "Lib/xml/dom/minidom.py:1830-1842; Doc/library/xml.dom.minidom.rst (Node.writexml)", status := .proven
    prop := ``Dom.Mend.DocWriteLawHere, thm := some ``Dom.Mend.docWriteLawHere
    notes := "The out of a tree is a function of the tree and the three texts (out in MendWrite.lean), written with no writer and no heap; every text is allowed for indent, addindent and newl. An Element without attributes may get two empty dicts. standalone is a bool or None and encoding a text or None, which is written without quoting; the writer is a StringIO, which fails only for None. The attributes of an Element are written with the keys of _attrs. Wrong functions refuted in Lean (MendWrite.lean): the children without indentation; the declaration indented; the DocumentType left out; standalone=False taken as not given; a child that raises passed over; the name None written as an empty one; the TypeError before '<!DOCTYPE '. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-doctype-clone", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["DocumentType.cloneNode"]
    statement := "t.cloneNode(deep) of a DocumentType: None if it has an ownerDocument, and nothing changes. Else a new DocumentType with the name of t and no more: no ids, no internalSubset, no ownerDocument; with deep it has a copy of each notation (name, ids) and of each entity (name, ids, notationName, actualEncoding, encoding, version), in their order and without ownerDocument, and else none. The user data handlers of a notation or an entity are called with NODE_CLONED, itself and its copy, when the copy is in its list, notations first; those of t last. If a handler raises, the exception comes out and no other is called."
    source := "Lib/xml/dom/minidom.py:1341-1366; Doc/library/xml.dom.rst (Node.cloneNode)", status := .proven
    prop := ``Dom.Mend.TypeCloneLawHere, thm := some ``Dom.Mend.typeCloneLawHere
    notes := "A handler gives nothing or raises; one that changes the nodes is out of the model. That the ids are lost is what the source does. Wrong functions refuted in Lean (MendCloneType.lean): no entities and notations; the lists of the original shared; the ids copied; no handlers for the entities; a DocumentType of a Document copied. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-clone-node", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["_clone_node"]
    statement := "_clone_node(s, deep, d) for each class of node. Without ownerDocument: AttributeError(\"'NoneType' object has no attribute 'isSameNode'\"). An Entity, a Notation, any other class: NotSupportedErr('Cannot clone node ' + repr(s)). An Element, a Text, a CDATASection, a ProcessingInstruction, a Comment: a new tree with the same names, namespaces, attributes and data that belongs to d, with all that is below if deep. A DocumentFragment: a new one, with copies of its children in their order if deep, else empty. An Attr: a new Attr without owner, with the name, the namespace and the value, and one Text, specified. A DocumentType of d itself: AssertionError; of another document: a new one with the last part of the name, the ids, and if deep copies of notations and entities that belong to d. The old nodes do not change. The handlers of each copied node are called with the node and its copy, after those of the nodes below it and siblings from left to right, with NODE_CLONED if the node belongs to d and NODE_IMPORTED if not (always for notations and entities). If a handler raises, its exception comes out and no other handler is called."
    source := "Lib/xml/dom/minidom.py:1903-1982; Doc/library/xml.dom.rst (Node.cloneNode)", status := .proven
    prop := ``Dom.Mend.CloneNodeLawHere, thm := some ``Dom.Mend.cloneNodeLawHere
    notes := "The tree s is finite, its links are consistent, each node has an ownerDocument, and the attributes of an Element are as in dom-get-attribute. The names of a copy are made from the qualified name, as createElementNS does. A handler gives nothing or raises. What is made before a handler raises is not described. Wrong functions refuted in Lean (MendCloneNode.lean): a DocumentFragment without its children; no handler called; NODE_CLONED always; src and dst exchanged; specified copied; a DocumentType of d copied; entities without ownerDocument. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-get-by-id", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Document.getElementById"]
    statement := "d.getElementById(v) for a document with a documentElement, whatever searches have gone before: an Element of the tree that has an attribute with the value v that is an ID, by setIdAttribute or by the DTD, if there is one, and None if and only if there is none. Only the id cache and the stack of the search change, and the next search can go on from them. If d has no documentElement, but IDs have been declared or set, the first call raises AttributeError(\"'NoneType' object has no attribute 'childNodes'\") and the next ones give None."
    source := "Lib/xml/dom/minidom.py:1755-1811, 1596-1601; Doc/library/xml.dom.rst (Document.getElementById)", status := .proven
    prop := ``Dom.Mend.ByIdLawHere, thm := some ``Dom.Mend.byIdLawHere
    notes := "The state from which the search starts is described (State in MendFind.lean): the stack None and the cache empty, as each change of the tree leaves it, or what an earlier search left, and the law gives it back. _magic_id_nodes counts the attributes that setIdAttribute made IDs, and _magic_id_count is 0 only if there are none. For an Element that the DTD speaks of: no attribute with a namespace (dom-id-no-error), at most one declared ID, and no ID of both kinds (dom-declared-id-found). Which of two Elements with the same ID comes out depends on earlier searches in 3.15 (python/cpython#161110). Wrong functions refuted in Lean (MendFindWrong.lean): only the documentElement looked at; each attribute named id an ID; the DTD not looked at; None at once without a DTD; None for a document without documentElement. Compared with CPython 3.15.2 by difftest/textlibs_dom_mend.py." },
  { id := "dom-id-no-error", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Document.getElementById", "Attr._get_isId"]
    statement := "In a document with a documentElement, getElementById raises nothing."
    source := "Lib/xml/dom/minidom.py:1784-1789; Lib/xml/dom/expatbuilder.py:108-110; Doc/library/xml.dom.rst (Document.getElementById)", status := .refuted, bug := some "textlibs-minidom-isidns-arguments"
    prop := ``Dom.Mend.NoIdError, thm := some ``Dom.Mend.noIdError_refuted
    notes := "False: if the DTD has an ATTLIST for an Element and the Element has an attribute with a namespace, and xmlns:p=\"...\" is one, the call isIdNS(uri, local) raises TypeError, as ElementInfo.isIdNS wants four arguments. True is dom-get-by-id. Attr.isId and with it setAttributeNS (dom-set-declared) raise it too." },
  { id := "dom-declared-id-found", pyFile := "Lib/xml/dom/minidom.py", pyFns := ["Document.getElementById"]
    statement := "getElementById finds an Element by the attribute that its DTD declares as an ID."
    source := "Lib/xml/dom/minidom.py:1784-1802; Doc/library/xml.dom.rst (Document.getElementById)", status := .refuted, bug := some "textlibs-minidom-declared-id-missed"
    prop := ``Dom.Mend.DeclaredFound, thm := some ``Dom.Mend.declaredFound_refuted
    notes := "False: if setIdAttribute has made another attribute of the Element an ID and that one stands before the declared one, the loop ends at it, since _magic_id_nodes is 1 and only IDs of its kind are counted. True is dom-get-by-id, for Elements that have IDs of one kind." }
]

end PyLean.TextLibs
