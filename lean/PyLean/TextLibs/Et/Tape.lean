import PyLean.TextLibs.Op.Tape
import PyLean.TextLibs.Et.C14n
import PyLean.TextLibs.Et.Elem
import PyLean.TextLibs.Et.Write

/-! A world that takes every answer from a tape, also those about texts, numbers and tuples, and the functions of Lib/xml/etree/ElementTree.py by their names, for the difftest and for telling wrong functions apart. Only what the bodies compute themselves is known: `is`, the truth and the text of None, bools, ints and texts, and the items of a tuple of the right length. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- ParseError is a SyntaxError; that, UnboundLocalError and AssertionError are here only Exceptions. -/
def isExcE (c : String) (v : V) : Bool :=
  match v with
  | .pr (.at _ t) _ =>
    if t = cs "ParseError" then c == "ParseError" || c == "SyntaxError" || up 8 c "Exception"
    else if t = cs "SyntaxError" then c == "SyntaxError" || up 8 c "Exception"
    else if t = cs "AssertionError" || t = cs "UnboundLocalError" then up 8 c "Exception"
    else if t = cs "IndexError" then c == "IndexError" || up 8 c "LookupError"
    else isExcV c v
  | _ => false
def partsV : V → List V | .pr _ l => l.unlist | _ => []
def unpackV (n : Nat) (v : V) : M St V (List V) := if v = tupV (partsV v) ∧ (partsV v).length = n then return partsV v else do return partsV (← op "unpack" [v]).o
def eW : World St V := { tW with
  isExc := isExcE
  attr := fun n o => do return (← op ("." ++ n) [o]).o
  call := fun n a => do return (← op n a).o
  num := fun n a => do return (← op n a).i
  test := fun n a => do return (← op n a).b
  pair := fun v => do let l ← unpackV 2 v; return (l.getD 0 default, l.getD 1 default)
  triple := fun v => do let l ← unpackV 3 v; return (l.getD 0 default, l.getD 1 default, l.getD 2 default) }

def fuel : Nat := 200
/-- With the arguments of the case, `.at 12 []` for one that is left out -/
def tableIn (W : World St V) (fn : String) (a : List V) : Option (M St V V) :=
  let v (i : Nat) : V := a.getD i (.at 0 [])
  let o (i : Nat) : Option V := if a.getD i (.at 12 []) = .at 12 [] then none else some (v i)
  let u (m : M St V Unit) : M St V V := do m; return .at 0 []
  match fn with
  | "iselement" => isElement W (v 0)
  | "Element.__init__" => u (elemInit W (v 0, v 1, o 2, v 3))
  | "Element.__repr__" => elemRepr W (v 0)
  | "Element.makeelement" => makeElement W (v 0, v 1, v 2)
  | "Element.__copy__" => elemCopy W (v 0)
  | "Element.__len__" => elemLen W (v 0)
  | "Element.__bool__" => elemBool W (v 0)
  | "Element.__getitem__" => elemGetItem W (v 0, v 1)
  | "Element.__setitem__" => u (elemSetItem W fuel (v 0, v 1, v 2))
  | "Element.__delitem__" => u (elemDelItem W (v 0, v 1))
  | "Element.append" => u (elemAppend W (v 0, v 1))
  | "Element.extend" => u (elemExtend W fuel (v 0, v 1))
  | "Element.insert" => u (elemInsert W (v 0, v 1, v 2))
  | "Element._assert_is_element" => u (assertElem W (v 0, v 1))
  | "Element.remove" => u (elemRemove W (v 0, v 1))
  | "Element.find" => elemFind W (v 0, v 1, o 2)
  | "Element.findtext" => elemFindtext W (v 0, v 1, o 2, o 3)
  | "Element.findall" => elemFindall W (v 0, v 1, o 2)
  | "Element.iterfind" => elemIterfind W (v 0, v 1, o 2)
  | "Element.clear" => u (elemClear W (v 0))
  | "Element.get" => elemGet W (v 0, v 1, o 2)
  | "Element.set" => u (elemSet W (v 0, v 1, v 2))
  | "Element.keys" => elemKeys W (v 0)
  | "Element.items" => elemItems W (v 0)
  | "Element.iter" => u (elemIter W fuel (v 0, o 1))
  | "Element.itertext" => u (elemItertext W fuel (v 0))
  | "SubElement" => subElement W (v 0, v 1, o 2, v 3)
  | "Comment" => comment W (o 0)
  | "ProcessingInstruction" => procInst W (v 0, o 1)
  | "QName.__init__" => u (qnameInit W (v 0, v 1, o 2))
  | "QName.__str__" => qnameStr W (v 0)
  | "QName.__repr__" => qnameRepr W (v 0)
  | "QName.__hash__" => qnameHash W (v 0)
  | "QName.__le__" => qnameCmp W "_ <= _" (v 0, v 1)
  | "QName.__lt__" => qnameCmp W "_ < _" (v 0, v 1)
  | "QName.__ge__" => qnameCmp W "_ >= _" (v 0, v 1)
  | "QName.__gt__" => qnameCmp W "_ > _" (v 0, v 1)
  | "QName.__eq__" => qnameCmp W "_ == _" (v 0, v 1)
  | "ElementTree.__init__" => u (treeInit W (v 0, o 1, o 2))
  | "ElementTree.getroot" => getRoot W (v 0)
  | "ElementTree._setroot" => u (setRoot W (v 0, v 1))
  | "ElementTree.parse" => treeParse W fuel (v 0, v 1, o 2)
  | "ElementTree.iter" => treeIter W (v 0, o 1)
  | "ElementTree.find" => treeFind W (v 0, v 1, o 2)
  | "ElementTree.findtext" => treeFindtext W (v 0, v 1, o 2, o 3)
  | "ElementTree.findall" => treeFindall W (v 0, v 1, o 2)
  | "ElementTree.iterfind" => treeIterfind W (v 0, v 1, o 2)
  | "ElementTree.write" => u (treeWrite W (v 0, v 1, ⟨o 2, o 3, o 4, o 5, o 6⟩))
  | "ElementTree.write_c14n" => writeC14n W (v 0, v 1)
  | "_get_writer" => u (getWriter W (v 0, v 1))
  | "_namespaces" => namespacesOf W fuel (v 0, o 1)
  | "_serialize_xml" => u (serializeXml W fuel (v 0, v 1, v 2, v 3, v 4, v 5))
  | "_serialize_html" => u (serializeHtml W fuel (v 0, v 1, v 2, v 3, v 4))
  | "_serialize_text" => u (serializeText W fuel (v 0, v 1))
  | "register_namespace" => u (registerNamespace W fuel (v 0, v 1))
  | "_raise_serialization_error" => u (serializationError W (v 0))
  | "_escape_cdata" => escapeCdata W (v 0)
  | "_escape_attrib" => escapeAttrib W (v 0)
  | "_escape_attrib_html" => escapeAttribHtml W (v 0)
  | "tostring" => toString W (v 0, ⟨o 1, o 3, o 4, o 2, o 5⟩)
  | "_ListDataStream.__init__" => u (listInit W (v 0, v 1))
  | "_ListDataStream.writable" | "_ListDataStream.seekable" => listTrue W (v 0)
  | "_ListDataStream.write" => u (listWrite W (v 0, v 1))
  | "_ListDataStream.tell" => listTell W (v 0)
  | "tostringlist" => toStringList W (v 0, ⟨o 1, o 3, o 4, o 2, o 5⟩)
  | "dump" => u (dump W (v 0))
  | "indent" => u (indent W fuel (v 0, o 1, o 2))
  | "parse" => parseFile W (v 0, o 1)
  | "iterparse" => iterparse W (v 0, o 1, o 2)
  | "iterparse.iterator" => u (iterparseRun W fuel (v 0, v 1))
  | "iterparse.close" => u (iterparseClose W (v 0, v 1))
  | "iterparse.__del__" => u (iterparseDel W (v 0, v 1))
  | "XMLPullParser.__init__" => u (pullInit W (v 0, o 1, o 2))
  | "XMLPullParser.feed" => u (pullFeed W (v 0, v 1))
  | "XMLPullParser._close_and_return_root" => pullRoot W (v 0)
  | "XMLPullParser.close" => u (pullClose W (v 0))
  | "XMLPullParser.read_events" => u (readEvents W fuel (v 0))
  | "XMLPullParser.flush" => u (pullFlush W (v 0))
  | "XML" => parseText W (v 0, o 1)
  | "XMLID" => parseIds W fuel (v 0, o 1)
  | "fromstringlist" => parseList W fuel (v 0, o 1)
  | "TreeBuilder.__init__" => u (buildInit W (v 0, ⟨o 1, o 2, o 3, o 4, o 5⟩))
  | "TreeBuilder.close" => buildClose W (v 0)
  | "TreeBuilder._flush" => u (buildFlush W (v 0))
  | "TreeBuilder.data" => u (buildData W (v 0, v 1))
  | "TreeBuilder.start" => buildStart W (v 0, v 1, v 2)
  | "TreeBuilder.end" => buildEnd W (v 0, v 1)
  | "TreeBuilder.comment" => buildComment W (v 0, v 1)
  | "TreeBuilder.pi" => buildPi W (v 0, v 1, o 2)
  | "TreeBuilder._handle_single" => handleSingle W (v 0, v 1, v 2, v 3)
  | "XMLParser.__init__" => u (parserInit W (v 0, o 1, o 2))
  | "handler start" => u (onStart W (v 0, v 1, v 2, v 3, v 4))
  | "handler end" => u (onEnd W (v 0, v 1, v 2, v 3))
  | "handler start-ns" => u (onStartNs W (v 0, v 1, v 2, v 3, v 4))
  | "handler start-ns alone" => u (onStartNs0 W (v 0, v 1, v 2, v 3))
  | "handler end-ns" => u (onEnd W (v 0, v 1, v 2, v 3))
  | "handler end-ns alone" => u (onEndNs0 W (v 0, v 1, v 2))
  | "handler comment" => u (onComment W (v 0, v 1, v 2, v 3))
  | "handler pi" => u (onPi W (v 0, v 1, v 2, v 3, v 4))
  | "XMLParser._setevents" => u (setEvents W fuel (v 0, v 1, v 2))
  | "XMLParser._raiseerror" => u (raiseError W (v 0, v 1))
  | "XMLParser._fixname" => fixName W (v 0, v 1)
  | "XMLParser._start_ns" => startNs W (v 0, v 1, v 2)
  | "XMLParser._end_ns" => endNs W (v 0, v 1)
  | "XMLParser._start" => parserStart W (v 0, v 1, v 2)
  | "XMLParser._end" => parserEnd W (v 0, v 1)
  | "XMLParser._default" => u (parserDefault W (v 0, v 1))
  | "XMLParser._start_doctype" => u (startDoctype W (v 0, v 1, v 2, v 3, v 4))
  | "XMLParser.feed" => u (parserFeed W (v 0, v 1))
  | "XMLParser.close" => parserClose W (v 0)
  | "XMLParser.flush" => u (parserFlush W (v 0))
  | "canonicalize" => canonicalize W (o 0, o 1, o 2, v 3)
  | "C14NWriterTarget.__init__" => u (c14nInit W (v 0, v 1, ⟨o 2, o 3, o 4, o 5, o 6, o 7, o 8⟩))
  | "C14NWriterTarget._iter_namespaces" => u (iterNamespaces W fuel (v 0, v 1, o 2))
  | "C14NWriterTarget._resolve_prefix_name" => resolvePrefix W fuel (v 0, v 1)
  | "C14NWriterTarget._qname" => c14nQname W fuel (v 0, v 1, o 2)
  | "C14NWriterTarget.data" => u (c14nData W (v 0, v 1))
  | "C14NWriterTarget._flush" => u (c14nFlush W (v 0, o 1))
  | "C14NWriterTarget.start_ns" => u (c14nStartNs W (v 0, v 1, v 2))
  | "C14NWriterTarget.start" => u (c14nStart W (v 0, v 1, v 2))
  | "C14NWriterTarget._start" => u (c14nStartTag W fuel (v 0, v 1, v 2, v 3, o 4))
  | "C14NWriterTarget.end" => u (c14nEnd W (v 0, v 1))
  | "C14NWriterTarget.comment" => u (c14nComment W (v 0, v 1))
  | "C14NWriterTarget.pi" => u (c14nPi W (v 0, v 1, v 2))
  | "_escape_cdata_c14n" => escapeCdataC14n W (v 0)
  | "_escape_attrib_c14n" => escapeAttribC14n W (v 0)
  | "__getattr__" => moduleAttr W (v 0)
  | _ => none
end PyLean.TextLibs.Et
