import PyLean.TextLibs.Sv.Diff
import PyLean.TextLibs.Sx.ReaderWrong
import PyLean.TextLibs.Sx.Xml

/-! `sx.` difftest cases, see difftest/textlibs_sax.py; as Sv/Diff.lean. The op is the name of the function in the inventory. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def must : Except X V := missing "This method must be implemented!"
/-- The constant bodies that give or raise something; the empty ones are all else. -/
def fixedRows : List (String × Except X V) := [("XMLReader.parse", must), ("IncrementalParser.feed", must), ("IncrementalParser.close", must), ("IncrementalParser.reset", must), ("IncrementalParser.prepareParser", missing "prepareParser must be overridden!"),
  ("XMLReader.setLocale", noLocale), ("Locator.getColumnNumber", minusOne), ("Locator.getLineNumber", minusOne), ("AttributesImpl.getType", cdata), ("SAXException.__getitem__", noItem)]
def fieldRows : List (String × String × String) := [("SAXException.getMessage", "SAXException", "_msg"), ("SAXException.getException", "SAXException", "_exception"), ("SAXException.__str__", "SAXException", "_msg"),
  ("SAXParseException.getColumnNumber", "SAXParseException", "_colnum"), ("SAXParseException.getLineNumber", "SAXParseException", "_linenum"), ("SAXParseException.getSystemId", "SAXParseException", "_systemId"),
  ("XMLReader.getContentHandler", "XMLReader", "_cont_handler"), ("XMLReader.getDTDHandler", "XMLReader", "_dtd_handler"), ("XMLReader.getEntityResolver", "XMLReader", "_ent_handler"), ("XMLReader.getErrorHandler", "XMLReader", "_err_handler"),
  ("InputSource.getPublicId", "InputSource", "_InputSource__public_id"), ("InputSource.getSystemId", "InputSource", "_InputSource__system_id"), ("InputSource.getEncoding", "InputSource", "_InputSource__encoding"), ("InputSource.getByteStream", "InputSource", "_InputSource__bytefile"),
  ("InputSource.getCharacterStream", "InputSource", "_InputSource__charfile"), ("XMLFilterBase.getParent", "XMLFilterBase", "_parent")]
def setRows : List (String × String) := [("ContentHandler.setDocumentLocator", "_locator"), ("XMLReader.setContentHandler", "_cont_handler"), ("XMLReader.setDTDHandler", "_dtd_handler"), ("XMLReader.setEntityResolver", "_ent_handler"), ("XMLReader.setErrorHandler", "_err_handler"),
  ("InputSource.setPublicId", "_InputSource__public_id"), ("InputSource.setSystemId", "_InputSource__system_id"), ("InputSource.setEncoding", "_InputSource__encoding"), ("InputSource.setByteStream", "_InputSource__bytefile"), ("InputSource.setCharacterStream", "_InputSource__charfile"), ("XMLFilterBase.setParent", "_parent"), ("AttributesImpl.__init__", "_attrs")]
def rop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let ai := "AttributesImpl"
  let an := "AttributesNSImpl"
  match s, args, l with
  | "ErrorHandler.error", [e], _ | "ErrorHandler.fatalError", [e], _ => return raiseIt e
  | "ErrorHandler.warning", [e], _ => return warn e
  | "ContentHandler.__init__", _, _ => return locatorInit
  | "EntityResolver.resolveEntity", [a, b], _ => return resolve a b
  | "__getattr__", [n], _ => return moduleAttr "xml.sax.handler" "2.0beta" n
  | "SAXException.__init__", [m], [e] => return saxInitA m e
  | "SAXParseException.__init__", [m, e, l], _ => return parseInit m e l
  | "SAXParseException.getPublicId", l, _ => return give "SAXParseException" "_locator" "getPublicId" l
  | "SAXParseException.__str__", _, _ => return parseStr
  | "XMLReader.__init__", _, _ => return readerInit
  | "XMLReader.getFeature", [n], _ | "XMLReader.setFeature", [n, _], _ => return unknown "Feature" n
  | "XMLReader.getProperty", [n], _ | "XMLReader.setProperty", [n, _], _ => return unknown "Property" n
  | "IncrementalParser.__init__", _, [b] => return incrInitA b
  | "IncrementalParser.parse", [v], _ => return incrParse "IncrementalParser" 60 v
  | "_test", _, _ => return testAll
  | "InputSource.__init__", _, [a] => return sourceA a
  | "AttributesImpl.getLength", _, _ | "AttributesImpl.__len__", _, _ => return asks ai "_attrs" "len" []
  | "AttributesImpl.getValue", l, _ | "AttributesImpl.getValueByQName", l, _ | "AttributesImpl.__getitem__", l, _ => return asks ai "_attrs" "[]" l
  | "AttributesImpl.getNameByQName", [n], _ | "AttributesImpl.getQNameByName", [n], _ => return sameName ai n
  | "AttributesImpl.getNames", _, _ | "AttributesImpl.getQNames", _, _ | "AttributesImpl.keys", _, _ => return listed ai "_attrs" "keys"
  | "AttributesImpl.items", _, _ => return listed ai "_attrs" "items"
  | "AttributesImpl.values", _, _ => return listed ai "_attrs" "values"
  | "AttributesImpl.__contains__", [n], _ => return among ai n
  | "AttributesImpl.get", [n], [a] => return getAt n a
  | "AttributesImpl.copy", _, _ => return copied ai ["_attrs"]
  | "AttributesNSImpl.__init__", [a, q], _ => return nsInit a q
  | "AttributesNSImpl.getValueByQName", [n], _ => return valueByQ 60 n
  | "AttributesNSImpl.getNameByQName", [n], _ => return nameByQ 60 n
  | "AttributesNSImpl.getQNameByName", l, _ => return asks an "_qnames" "[]" l
  | "AttributesNSImpl.getQNames", _, _ => return listed an "_qnames" "values"
  | "AttributesNSImpl.copy", _, _ => return copied an ["_attrs", "_qnames"]
  | "XMLFilterBase.__init__", _, [p] => return filterInitA p
  | "XMLFilterBase.parse", [v], _ => return filterParse v
  | "__dict_replace", [t, d], _ => return dictReplace 60 t d
  | "escape", [d], [e] => return escapeE 60 (dflt e (dictV [])) d
  | "unescape", [d], [e] => return unescapeE 60 (dflt e (dictV [])) d
  | "quoteattr", [d], [e] => return quoteE 60 (dflt e (dictV [])) d
  | "_gettextwriter", [o, e], _ => return textWriter o e
  | "_wrapper.__getattr__", [o, n], _ => return wrapperAttr o n
  | "prepare_input_source", [x], [b] => return prepare x (dflt b (st ""))
  | "XMLGenerator.__init__", _, [o, e, k] => return xmlInit (dflt o .none) (dflt e (st "iso-8859-1")) (dflt k (.bool false))
  | "XMLGenerator._qname", [n], _ => return qname n
  | "XMLGenerator._finish_pending_start_element", _, [e] => return finishTag (dflt e (.bool false))
  | "XMLGenerator.startDocument", _, _ => return startDoc
  | "XMLGenerator.endDocument", _, _ => return endDoc
  | "XMLGenerator.startPrefixMapping", [p, u], _ => return startPrefix p u
  | "XMLGenerator.endPrefixMapping", [p], _ => return endPrefix p
  | "XMLGenerator.startElement", [n, a], _ => return startElement 60 n a
  | "XMLGenerator.endElement", [n], _ => return endElement n
  | "XMLGenerator.startElementNS", [n, q, a], _ => return startElementNS 60 n q a
  | "XMLGenerator.endElementNS", [n, q], _ => return endElementNS n q
  | "XMLGenerator.characters", [c], _ => return characters c
  | "XMLGenerator.ignorableWhitespace", [c], _ => return whitespace c
  | "XMLGenerator.processingInstruction", [t, d], _ => return instruction t d
  | _, _, _ =>
    if let some r := fixedRows.lookup s then return fixed r args
    if let some (c, n) := fieldRows.lookup s then return field c n
    if let (some n, [v]) := (setRows.lookup s, args) then return setsA ("self." ++ n) v
    if let some x := passRows.find? (fun x => "XMLFilterBase." ++ x.2.1 == s) then return pass "XMLFilterBase" x.1 x.2.1 args
    if let some x := giveRows.find? (fun x => "XMLFilterBase." ++ x.2.1 == s) then return give "XMLFilterBase" x.1 x.2.1 args
    if ["ContentHandler.", "DTDHandler.", "LexicalHandler.", "Locator."].any (s.startsWith ·) then return fixed nothing args
    throw s
def run (_ : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← rop j (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx
