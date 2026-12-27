import PyLean.TextLibs.Et.Base

/-!
Lib/xml/etree/ElementTree.py:517-1227, CPython 3.15.2: the class ElementTree, the serializers with their helpers, tostring, tostringlist, dump, indent and parse. See Et/Base.lean for the words. The dicts `qnames` and `namespaces` are objects of the outside, as the serializers get them from others. The list of indentations of `indent`, which nobody else sees, is a list of
the model.
-/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now failF)
open PyLean.TextLibs.Op (fmt over oneOf)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-! ### ElementTree -/

/-- Lib/xml/etree/ElementTree.py:529-535 -/
def treeInit : O × Option O × Option O → M U O Unit := fun (self, element, file) => do
  let element := element.getD W.none
  let file := file.getD W.none
  let ok ← if W.isNone element = true then pure true else W.test "iselement(_)" [element]
  if ok = false then notElem W element else
  W.setattr "_root" self element
  if (← W.truth file) = true then do_ W "_.parse(_)" [self, file]
/-- Lib/xml/etree/ElementTree.py:537-539 -/
def getRoot : O → M U O O := fun self => W.attr "_root" self
/-- Lib/xml/etree/ElementTree.py:541-551 -/
def setRoot : O × O → M U O Unit := fun (self, element) => do
  if (← W.test "iselement(_)" [element]) = false then notElem W element else W.setattr "_root" self element
/-- `while data := source.read(65536): parser.feed(data)` -/
def feedAll (n : Nat) (source parser : O) : M U O Unit := whileX W (fun _ => do
  let data ← W.call "_.read(_)" [source, W.int 65536]
  if (← W.truth data) = true then do
    do_ W "_.feed(_)" [parser, data]
    return .inl ()
  else return .inr ()) n ()
/-- Lib/xml/etree/ElementTree.py:553-585 -/
def treeParse (n : Nat) : O × O × Option O → M U O O := fun (self, source, parser) => do
  let parser := parser.getD W.none
  let keep (r : O) : M U O O := do
    W.setattr "_root" self r
    W.attr "_root" self
  let feed (source parser : O) : M U O O := do
    feedAll W n source parser
    keep (← W.call "_.close()" [parser])
  let body (source : O) : M U O O := do
    if W.isNone parser = true then
      let parser ← W.call "XMLParser()" []
      if (← W.test "hasattr(_, '_parse_whole')" [parser]) = true then keep (← W.call "_._parse_whole(_)" [parser, source])
      else feed source parser
    else feed source parser
  if (← W.test "hasattr(_, 'read')" [source]) = true then body source else do
    let source ← W.call "open(_, _)" [source, W.s "rb"]
    finallyX (body source) (do_ W "_.close()" [source])
/-- Lib/xml/etree/ElementTree.py:587-598 -/
def treeIter : O × Option O → M U O O := fun (self, tag) => do W.call "_.iter(_)" [← W.attr "_root" self, tag.getD W.none]
/-- `if path[:1] == "/": path = "." + path; warnings.warn(...)`: Lib/xml/etree/ElementTree.py:613-620, 636-643, 659-666 and 681-688 -/
def dotPath (path : O) : M U O O := do
  if (← isText W (← W.call "_[:1]" [path]) "/") = true then
    let path ← add W (W.s ".") path
    do_ W "warnings.warn(_, _, stacklevel=_)" [← fmt W "This search is broken in 1.3 and earlier, and will be fixed in a future version.  If you rely on the current behaviour, change it to %r" path, W.glob "FutureWarning", W.int 2]
    return path
  else return path
/-- `self._root.<name>(path, namespaces)`: Lib/xml/etree/ElementTree.py:600-621, 646-667 and 669-689 -/
def treePath (name : String) : O × O × Option O → M U O O := fun (self, path, ns) => do
  let path ← dotPath W path
  W.call name [← W.attr "_root" self, path, ns.getD W.none]
def treeFind : O × O × Option O → M U O O := treePath W "_.find(_, _)"
def treeFindall : O × O × Option O → M U O O := treePath W "_.findall(_, _)"
def treeIterfind : O × O × Option O → M U O O := treePath W "_.iterfind(_, _)"
/-- Lib/xml/etree/ElementTree.py:623-644 -/
def treeFindtext : O × O × Option O × Option O → M U O O := fun (self, path, dflt, ns) => do
  let path ← dotPath W path
  W.call "_.findtext(_, _, _)" [← W.attr "_root" self, path, dflt.getD W.none, ns.getD W.none]
/-- The arguments of `write` after the file -/
structure WriteArgs (O : Type) where
  encoding : Option O := none
  decl : Option O := none
  dflt : Option O := none
  method : Option O := none
  short : Option O := none
/-- `method == "xml" and (xml_declaration or (xml_declaration is None and encoding.lower() != "unicode" and declared_encoding.lower() not in ("utf-8", "us-ascii")))`: Lib/xml/etree/ElementTree.py:734-737 -/
def wantsDecl (method decl encoding declared : O) : M U O Bool := do
  if (← isText W method "xml") = false then return false
  else if (← W.truth decl) = true then return true
  else if W.isNone decl = false then return false
  else if (← W.test "_ != _" [← W.call "_.lower()" [encoding], W.s "unicode"]) = false then return false
  else return !(← oneOf W (← W.call "_.lower()" [declared]) ["utf-8", "us-ascii"])
/-- The method to use, Lib/xml/etree/ElementTree.py:724-727 -/
def methodOf (method : O) : M U O O := do
  if (← W.truth method) = false then return W.s "xml"
  else if (← W.test "_ in _serialize" [method]) = false then failF W "ValueError" "unknown method %r" method
  else return method
/-- The encoding to use, Lib/xml/etree/ElementTree.py:728-732 -/
def encodingOf (method encoding : O) : M U O O := do
  if (← W.truth encoding) = true then return encoding
  else if (← isText W method "c14n") = true then return W.s "utf-8" else return W.s "us-ascii"
/-- Lib/xml/etree/ElementTree.py:691-746 -/
def treeWrite : O × O × WriteArgs O → M U O Unit := fun (self, file, a) => do
  let decl := a.decl.getD W.none
  if W.isNone (← W.attr "_root" self) = true then fail W "TypeError" (cs "ElementTree not initialized") else
  let method ← methodOf W (a.method.getD W.none)
  let encoding ← encodingOf W method (a.encoding.getD W.none)
  withX W (← W.call "_get_writer(_, _)" [file, encoding]) fun x => do
    let (write, declared) ← W.pair x
    if (← wantsDecl W method decl encoding declared) = true then
      writeTo W write (W.str (cs "<?xml version='1.0' encoding='" ++ (← W.text declared) ++ cs "'?>\n"))
    if (← isText W method "text") = true then do_ W "_serialize_text(_, _)" [write, ← W.attr "_root" self]
    else do
      let (qnames, namespaces) ← W.pair (← W.call "_namespaces(_, _)" [← W.attr "_root" self, a.dflt.getD W.none])
      let serialize ← W.call "_serialize[_]" [method]
      do_ W "_(_, _, _, _, short_empty_elements=_)" [serialize, write, ← W.attr "_root" self, qnames, namespaces, a.short.getD (W.bool true)]
/-- Lib/xml/etree/ElementTree.py:748-750 -/
def writeC14n : O × O → M U O O := fun (self, file) => W.call "_.write(_, method=_)" [self, file, W.s "c14n"]

/-! ### Serialization -/

/-- `yield file.write, encoding` -/
def yieldWriter (file encoding : O) : M U O Unit := do yield_ W (W.tup [← W.attr "write" file, encoding])
/-- The binary file under the TextIOWrapper: Lib/xml/etree/ElementTree.py:776-795 -/
def binaryFile (f write stack : O) : M U O O := do
  if (← W.test "isinstance(_, io.BufferedIOBase)" [f]) = true then return f
  else if (← W.test "isinstance(_, io.RawIOBase)" [f]) = true then do
    let file ← W.call "io.BufferedWriter(_)" [f]
    do_ W "_.callback(_)" [stack, ← W.attr "detach" file]
    return file
  else do
    let file ← W.call "io.BufferedIOBase()" []
    W.setattr "writable" file (W.glob "lambda: True")
    W.setattr "write" file write
    tryX (do
      W.setattr "seekable" file (← W.attr "seekable" f)
      W.setattr "tell" file (← W.attr "tell" f)) (on W "AttributeError" fun _ => pure ())
    return file
/-- Lib/xml/etree/ElementTree.py:755-803 -/
def getWriter : O × O → M U O Unit := fun (f, encoding) => do
  let write ← tryX (do return some (← W.attr "write" f)) (on W "AttributeError" fun _ => pure none)
  let unicode ← isText W (← W.call "_.lower()" [encoding]) "unicode"
  match write with
  | none =>
    let encoding := if unicode = true then W.s "utf-8" else encoding
    withX W (← W.call "open(_, _, encoding=_, errors=_)" [f, W.s "w", encoding, W.s "xmlcharrefreplace"]) fun file => yieldWriter W file encoding
  | some write =>
    if unicode = true then
      let e ← W.call "getattr(_, 'encoding', None)" [f]
      yield_ W (W.tup [write, if (← W.truth e) = true then e else W.s "utf-8"])
    else do
      withX W (← W.call "contextlib.ExitStack()" []) fun stack => do
        let file ← binaryFile W f write stack
        let file ← W.call "io.TextIOWrapper(_, encoding=_, errors=_, newline=_)" [file, encoding, W.s "xmlcharrefreplace", W.s "\n"]
        do_ W "_.callback(_)" [stack, ← W.attr "detach" file]
        yieldWriter W file encoding
/-- The prefix for a URI: that of `namespaces`, else that of `_namespace_map`, else `ns<n>` for `n` namespaces so far; Lib/xml/etree/ElementTree.py:821-827 -/
def prefixOf (namespaces uri : O) : M U O O := do
  let p ← W.call "_.get(_)" [namespaces, uri]
  if W.isNone p = false then return p else do
    let p ← W.call "_.get(_)" [W.glob "_namespace_map", uri]
    let p ← if W.isNone p = true then fmt W "ns%d" (W.int (← W.num "len(_)" [namespaces])) else pure p
    if (← W.test "_ != _" [p, W.s "xml"]) = true then do_ W "_[_] = _" [namespaces, uri, p]
    return p
/-- `add_qname`, Lib/xml/etree/ElementTree.py:816-841 -/
def addQname (qnames namespaces dflt qname : O) : M U O Unit :=
  tryX (do
    if (← isText W (← W.call "_[:1]" [qname]) "{") = true then
      let (uri, tag) ← W.pair (← W.call "_.rsplit(_, _)" [← W.call "_[1:]" [qname], W.s "}", W.int 1])
      let p ← prefixOf W namespaces uri
      if (← W.truth p) = true then
        let a ← W.text p
        let b ← W.text tag
        do_ W "_[_] = _" [qnames, qname, W.str (a ++ cs ":" ++ b)]
      else do_ W "_[_] = _" [qnames, qname, tag]
    else if (← W.truth dflt) = true then fail W "ValueError" (cs "cannot use non-qualified names with default_namespace option")
    else do_ W "_[_] = _" [qnames, qname, qname]) (on W "TypeError" fun _ => do_ W "_raise_serialization_error(_)" [qname])
/-- `if x not in qnames: add_qname(x)`, where `x` is asked for twice if it is an attribute `text` -/
def addNew (qnames namespaces dflt : O) (x : M U O O) : M U O Unit := do
  if (← isIn W (← x) qnames) = false then addQname W qnames namespaces dflt (← x)
/-- One element of the loop, Lib/xml/etree/ElementTree.py:845-863 -/
def oneElem (n : Nat) (qnames namespaces dflt elem : O) : M U O Unit := do
  let new := addNew W qnames namespaces dflt
  let tag ← W.attr "tag" elem
  if (← W.test "isinstance(_, QName)" [tag]) = true then new (W.attr "text" tag)
  else if (← W.test "isinstance(_, str)" [tag]) = true then new (pure tag)
  else if (W.isNone tag || W.same tag (W.glob "Comment") || W.same tag (W.glob "ProcessingInstruction")) = false then do_ W "_raise_serialization_error(_)" [tag]
  over W n (← W.call "_.items()" [elem]) () fun _ x => do
    let (key, value) ← W.pair x
    let key ← if (← W.test "isinstance(_, QName)" [key]) = true then W.attr "text" key else pure key
    new (pure key)
    if (← W.test "isinstance(_, QName)" [value]) = true then new (W.attr "text" value)
  let text ← W.attr "text" elem
  if (← W.test "isinstance(_, QName)" [text]) = true then new (W.attr "text" text)
/-- Lib/xml/etree/ElementTree.py:805-864 -/
def namespacesOf (n : Nat) : O × Option O → M U O O := fun (elem, dflt) => do
  let dflt := dflt.getD W.none
  let qnames ← W.call "{None: None}" []
  let namespaces ← W.call "{}" []
  if (← W.truth dflt) = true then do_ W "_[_] = _" [namespaces, dflt, W.s ""]
  over W n (← W.call "_.iter()" [elem]) () fun _ e => oneElem W n qnames namespaces dflt e
  return W.tup [qnames, namespaces]
/-- The namespace declarations, Lib/xml/etree/ElementTree.py:886-894 and 941-949 -/
def writeNs (n : Nat) (write namespaces : O) : M U O Unit := do
  over W n (← W.call "sorted(_, key=lambda x: x[1])" [← W.call "_.items()" [namespaces]]) () fun _ x => do
    let (v, k) ← W.pair x
    let k ← if (← W.truth k) = true then add W (W.s ":") k else pure k
    let a ← W.text k
    let b ← W.text (← W.call "_escape_attrib(_)" [v])
    writeTo W write (W.str (cs " xmlns" ++ a ++ cs "=\"" ++ b ++ cs "\""))
/-- `if items or namespaces:` with the declarations and one pass `attr` for each attribute -/
def writeAttrs (n : Nat) (write namespaces elem : O) (attr : O → M U O Unit) : M U O Unit := do
  let items ← W.call "list(_)" [← W.call "_.items()" [elem]]
  let any ← if (← W.truth items) = true then pure true else W.truth namespaces
  if any = true then
    if (← W.truth namespaces) = true then writeNs W n write namespaces
    over W n items () fun _ x => attr x
/-- `if elem.tail: write(_escape_cdata(elem.tail))` -/
def writeTail (write elem : O) : M U O Unit := do
  if (← W.truth (← W.attr "tail" elem)) = true then writeTo W write (← W.call "_escape_cdata(_)" [← W.attr "tail" elem])
/-- A comment or processing instruction, or else `other`: Lib/xml/etree/ElementTree.py:868-873, 913-914 and 924-929, 973-974 -/
def writeNode (write elem : O) (other : O → O → M U O Unit) : M U O Unit := do
  let tag ← W.attr "tag" elem
  let text ← W.attr "text" elem
  if W.same tag (W.glob "Comment") = true then writeTo W write (← fmt W "<!--%s-->" text)
  else if W.same tag (W.glob "ProcessingInstruction") = true then writeTo W write (← fmt W "<?%s?>" text)
  else other tag text
  writeTail W write elem
/-- One attribute, Lib/xml/etree/ElementTree.py:895-902 -/
def xmlAttr (write qnames x : O) : M U O Unit := do
  let (k, v) ← W.pair x
  let k ← if (← W.test "isinstance(_, QName)" [k]) = true then W.attr "text" k else pure k
  let v ← if (← W.test "isinstance(_, QName)" [v]) = true then do idx W qnames (← W.attr "text" v) else W.call "_escape_attrib(_)" [v]
  let a ← W.text (← idx W qnames k)
  let b ← W.text v
  writeTo W write (W.str (cs " " ++ a ++ cs "=\"" ++ b ++ cs "\""))
/-- `write("</" + tag + ">")` -/
def writeEnd (write tag : O) : M U O Unit := do writeTo W write (← add W (← add W (W.s "</") tag) (W.s ">"))
/-- `if text: write(_escape_cdata(text))` -/
def writeText (write text : O) : M U O Unit := do if (← W.truth text) = true then writeTo W write (← W.call "_escape_cdata(_)" [text])
/-- `text or len(elem) or not short_empty_elements` -/
def isLong (text elem short : O) : M U O Bool := do
  if (← W.truth text) = true then return true else if (← W.num "len(_)" [elem]) ≠ 0 then return true else return !(← W.truth short)
/-- Lib/xml/etree/ElementTree.py:866-914 -/
def serializeXml (n : Nat) : O × O × O × O × O × O → M U O Unit := fun (write, elem, qnames, namespaces, short, _) =>
  let kids := over W n elem () fun _ e => do_ W "_serialize_xml(_, _, _, _, short_empty_elements=_)" [write, e, qnames, W.none, short]
  writeNode W write elem fun tag text => do
    let tag ← idx W qnames tag
    if W.isNone tag = true then do
      writeText W write text
      kids
    else do
      writeTo W write (← add W (W.s "<") tag)
      writeAttrs W n write namespaces elem (xmlAttr W write qnames)
      if (← isLong W text elem short) = true then do
        writeTo W write (W.s ">")
        writeText W write text
        kids
        writeEnd W write tag
      else writeTo W write (W.s " />")
/-- One attribute, Lib/xml/etree/ElementTree.py:950-961 -/
def htmlAttr (write qnames x : O) : M U O Unit := do
  let (k, v) ← W.pair x
  let k ← if (← W.test "isinstance(_, QName)" [k]) = true then W.attr "text" k else pure k
  let k ← idx W qnames k
  if W.isNone v = true then writeTo W write (← fmt W " %s" k) else do
    let v ← if (← W.test "isinstance(_, QName)" [v]) = true then do idx W qnames (← W.attr "text" v) else W.call "_escape_attrib_html(_)" [v]
    let a ← W.text k
    let b ← W.text v
    writeTo W write (W.str (cs " " ++ a ++ cs "=\"" ++ b ++ cs "\""))
/-- Lib/xml/etree/ElementTree.py:923-974 -/
def serializeHtml (n : Nat) : O × O × O × O × O → M U O Unit := fun (write, elem, qnames, namespaces, _) =>
  let kids := over W n elem () fun _ e => do_ W "_serialize_html(_, _, _, _)" [write, e, qnames, W.none]
  writeNode W write elem fun tag text => do
    let tag ← idx W qnames tag
    if W.isNone tag = true then do
      writeText W write text
      kids
    else do
      writeTo W write (← add W (W.s "<") tag)
      writeAttrs W n write namespaces elem (htmlAttr W write qnames)
      writeTo W write (W.s ">")
      let ltag ← W.call "_.lower()" [tag]
      if (← W.truth text) = true then
        if (← W.test "_ in _CDATA_CONTENT_ELEMENTS" [ltag]) = true then writeTo W write text
        else writeTo W write (← W.call "_escape_cdata(_)" [text])
      kids
      if (← W.test "_ in HTML_EMPTY" [ltag]) = false then writeEnd W write tag
/-- Lib/xml/etree/ElementTree.py:976-980 -/
def serializeText (n : Nat) : O × O → M U O Unit := fun (write, elem) => do
  over W n (← W.call "_.itertext()" [elem]) () fun _ part => writeTo W write part
  if (← W.truth (← W.attr "tail" elem)) = true then writeTo W write (← W.attr "tail" elem)
/-- Lib/xml/etree/ElementTree.py:991-1008 -/
def registerNamespace (n : Nat) : O × O → M U O Unit := fun (pre, uri) => do
  if (← asks W "re.match(_, _)" [W.s "ns\\d+$", pre]) = true then fail W "ValueError" (cs "Prefix format reserved for internal use") else
  let m := W.glob "_namespace_map"
  over W n (← W.call "list(_)" [← W.call "_.items()" [m]]) () fun _ x => do
    let (k, v) ← W.pair x
    let same ← if (← W.test "_ == _" [k, uri]) = true then pure true else W.test "_ == _" [v, pre]
    if same = true then do_ W "del _[_]" [m, k]
  do_ W "_[_] = _" [m, uri, pre]
/-- Lib/xml/etree/ElementTree.py:1025-1028 -/
def serializationError : O → M U O Unit := fun text => do
  let a ← W.repr text
  let b ← W.text (← typeName W text)
  fail W "TypeError" (cs "cannot serialize " ++ a ++ cs " (type " ++ b ++ cs ")")
/-- For each pair in turn `if c in text: text = text.replace(c, r)`, all in one `try` whose handler for TypeError and AttributeError calls `_raise_serialization_error` with the text as it is then -/
def escapeWith : List (String × String) → O → M U O O
  | [], text => return text
  | (c, r) :: l, text => do
    let x ← tryX (do
        if (← isIn W (W.s c) text) = true then return some (← W.call "_.replace(_, _)" [text, W.s c, W.s r]) else return some text)
      (onAny W ["TypeError", "AttributeError"] fun _ => do do_ W "_raise_serialization_error(_)" [text]; return none)
    match x with
    | some text => escapeWith l text
    | none => return W.none
def cdataPairs : List (String × String) := [("&", "&amp;"), ("<", "&lt;"), (">", "&gt;")]
def attribPairs : List (String × String) := [("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ("\"", "&quot;"), ("\r", "&#13;"), ("\n", "&#10;"), ("\t", "&#09;")]
def htmlPairs : List (String × String) := [("&", "&amp;"), (">", "&gt;"), ("\"", "&quot;")]
/-- Lib/xml/etree/ElementTree.py:1030-1044, 1046-1072 and 1074-1085 -/
def escapeCdata : O → M U O O := escapeWith W cdataPairs
def escapeAttrib : O → M U O O := escapeWith W attribPairs
def escapeAttribHtml : O → M U O O := escapeWith W htmlPairs

/-! ### tostring, tostringlist, dump and indent -/

/-- `ElementTree(element).write(stream, encoding, ...)` -/
def writeInto (element stream : O) (a : WriteArgs O) : M U O Unit := do
  do_ W "_.write(_, _, xml_declaration=_, default_namespace=_, method=_, short_empty_elements=_)" [← W.call "ElementTree(_)" [element], stream, a.encoding.getD W.none, a.decl.getD W.none, a.dflt.getD W.none, a.method.getD W.none, a.short.getD (W.bool true)]
/-- Lib/xml/etree/ElementTree.py:1089-1111 -/
def toString : O × WriteArgs O → M U O O := fun (element, a) => do
  let stream ← if (← isText W (a.encoding.getD W.none) "unicode") = true then W.call "io.StringIO()" [] else W.call "io.BytesIO()" []
  writeInto W element stream a
  W.call "_.getvalue()" [stream]
/-- Lib/xml/etree/ElementTree.py:1115-1116 -/
def listInit : O × O → M U O Unit := fun (self, lst) => W.setattr "lst" self lst
/-- Lib/xml/etree/ElementTree.py:1118-1119 and 1121-1122 -/
def listTrue : O → M U O O := fun _ => return W.bool true
/-- Lib/xml/etree/ElementTree.py:1124-1125 -/
def listWrite : O × O → M U O Unit := fun (self, b) => do do_ W "_.append(_)" [← W.attr "lst" self, b]
/-- Lib/xml/etree/ElementTree.py:1127-1128 -/
def listTell : O → M U O O := fun self => do return W.int (← W.num "len(_)" [← W.attr "lst" self])
/-- Lib/xml/etree/ElementTree.py:1130-1140 -/
def toStringList : O × WriteArgs O → M U O O := fun (element, a) => do
  let lst ← W.call "[]" []
  let stream ← W.call "_ListDataStream(_)" [lst]
  writeInto W element stream a
  return lst
/-- Lib/xml/etree/ElementTree.py:1143-1159 -/
def dump : O → M U O Unit := fun elem => do
  let elem ← if (← W.test "isinstance(_, ElementTree)" [elem]) = true then pure elem else W.call "ElementTree(_)" [elem]
  do_ W "_.write(_, encoding=_)" [elem, ← now W "sys.stdout", W.s "unicode"]
  let tail ← W.attr "tail" (← W.call "_.getroot()" [elem])
  let end_ ← if (← W.truth tail) = false then pure true else W.test "_ != _" [← W.call "_[-1]" [tail], W.s "\n"]
  if end_ = true then do_ W "_.write(_)" [← now W "sys.stdout", W.s "\n"]
/-- `not x.strip(" \t\r\n")` for the attribute `x` of `o`, asked for now -/
def isWhite (name : String) (o : O) : M U O Bool := do return !(← W.truth (← W.call "_.strip(_)" [← W.attr name o, W.s " \t\r\n"]))
/-- `not x or not x.strip(" \t\r\n")` for the attribute `x` of `o` -/
def isBlank (name : String) (o : O) : M U O Bool := do if (← W.truth (← W.attr name o)) = false then return true else isWhite W name o
/-- The indentation of the next level and the list with it, Lib/xml/etree/ElementTree.py:1188-1194 -/
def nextIndent (space : O) (level : Nat) (ind : List O) : M U O (O × List O) :=
  match ind[level + 1]? with
  | some x => return (x, ind)
  | none => do
    let x ← add W (ind.getD level W.none) space
    return (x, ind ++ [x])
/-- After the loop: `child` is its last one. Lib/xml/etree/ElementTree.py:1205-1207 -/
def lastTail (level : Nat) : Option O × List O → M U O (List O)
  | (none, _) => fail W "UnboundLocalError" (cs "cannot access local variable 'child' where it is not associated with a value")
  | (some child, ind) => do
    if (← isWhite W "tail" child) = true then W.setattr "tail" child (ind.getD level W.none)
    return ind
/-- `_indent_children(elem, level)`, Lib/xml/etree/ElementTree.py:1187-1207, with the list `indentations` before and after it; at most `d` calls in one another -/
def indentChildren (n : Nat) (space : O) : Nat → O → Nat → List O → M U O (List O)
  | 0, _, _, _ => raise W.out
  | d + 1, elem, level, ind => do
    let (child_ind, ind) ← nextIndent W space level ind
    if (← isBlank W "text" elem) = true then W.setattr "text" elem child_ind
    let b ← over W n elem ((none : Option O), ind) fun (_, ind) child => do
      let ind ← if (← W.num "len(_)" [child]) ≠ 0 then indentChildren n space d child (level + 1) ind else pure ind
      if (← isBlank W "tail" child) = true then W.setattr "tail" child child_ind
      return (some child, ind)
    lastTail W level b
/-- Lib/xml/etree/ElementTree.py:1162-1209 -/
def indent (n : Nat) : O × Option O × Option O → M U O Unit := fun (tree, space, level) => do
  let level := level.getD (W.int 0)
  let space := space.getD (W.s "  ")
  let tree ← if (← W.test "isinstance(_, ElementTree)" [tree]) = true then W.call "_.getroot()" [tree] else pure tree
  if (← W.test "_ < _" [level, W.int 0]) = true then do
    let t ← W.text level
    fail W "ValueError" (cs "Initial indentation level must be >= 0, got " ++ t)
  else if (← W.num "len(_)" [tree]) = 0 then pure ()
  else do
    let first ← add W (W.s "\n") (← W.call "_ * _" [level, space])
    let _ ← indentChildren W n space n tree 0 [first]
/-- Lib/xml/etree/ElementTree.py:1216-1227 -/
def parseFile : O × Option O → M U O O := fun (source, parser) => do
  let tree ← W.call "ElementTree()" []
  do_ W "_.parse(_, _)" [tree, source, parser.getD W.none]
  return tree
end
end PyLean.TextLibs.Et
