import PyLean.TextLibs.Et.Write

/-!
Lib/xml/etree/ElementTree.py:1230-1746, CPython 3.15.2: iterparse, XMLPullParser, XML, XMLID, fromstringlist, TreeBuilder and XMLParser. See Et/Base.lean for the words. Expat is outside: `parser.Parse(...)` is a step that can do anything, so also call the handlers that were set. The function `iterator` and the class that iterparse makes are objects made by a step from
what they take of it; their bodies are here too, with `close_source`, which they share, read and set by a step.
-/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now nowIs failF onAll)
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `x or y` for a constant `y` -/
def orElse (x y : O) : M U O O := do if (← W.truth x) = true then return x else return y

/-! ### iterparse and XMLPullParser -/

/-- Lib/xml/etree/ElementTree.py:1230-1295 -/
def iterparse : O × Option O × Option O → M U O O := fun (source, events, parser) => do
  let pull ← W.call "XMLPullParser(events=_, _parser=_)" [events.getD W.none, parser.getD W.none]
  let (source, close) ← if (← W.test "hasattr(_, 'read')" [source]) = false then do pure (← W.call "open(_, _)" [source, W.s "rb"], W.bool true) else pure (source, W.bool false)
  let f ← W.call "def iterator" [pull, close]
  let gen ← W.call "_(_)" [f, source]
  let c ← W.call "class IterParseIterator" [gen, source, close]
  let it ← W.call "_()" [c]
  W.setattr "root" it W.none
  do_ W "wr = _" [← W.call "weakref.ref(_)" [it]]
  return it
/-- The generator `iterator`, Lib/xml/etree/ElementTree.py:1257-1273 -/
def iterparseRun (n : Nat) : O × O → M U O Unit := fun (source, pull) =>
  finallyX (do
    whileX W (fun _ => do
      yieldFrom W (← W.call "_.read_events()" [pull])
      let data ← W.call "_.read(_)" [source, W.int 16384]
      if (← W.truth data) = false then return .inr () else do
        do_ W "_.feed(_)" [pull, data]
        return .inl ()) n ()
    let root ← W.call "_._close_and_return_root()" [pull]
    yieldFrom W (← W.call "_.read_events()" [pull])
    let it ← W.call "wr()" []
    if W.isNone it = false then W.setattr "root" it root)
  (do if (← nowIs W "close_source") = true then do_ W "_.close()" [source])
/-- `close` of the iterator, Lib/xml/etree/ElementTree.py:1279-1284 -/
def iterparseClose : O × O → M U O Unit := fun (source, gen) => do
  if (← nowIs W "close_source") = true then
    do_ W "_.close()" [source]
    do_ W "close_source = _" [W.bool false]
  do_ W "_.close()" [gen]
/-- `__del__` of the iterator, Lib/xml/etree/ElementTree.py:1286-1291 -/
def iterparseDel : O × O → M U O Unit := fun (source, warn) => do
  if (← nowIs W "close_source") = true then
    finallyX (do
      let n ← W.repr (← W.attr "name" source)
      do_ W "_(_, _, stacklevel=_)" [warn, W.str (cs "unclosed iterparse iterator " ++ n), W.glob "ResourceWarning", W.int 2]) (do_ W "_.close()" [source])
/-- `XMLParser(target=TreeBuilder())` -/
def newParser : M U O O := do W.call "XMLParser(target=_)" [← W.call "TreeBuilder()" []]
/-- `parser or XMLParser(target=TreeBuilder())` -/
def parserOr (parser : O) : M U O O := do if (← W.truth parser) = true then return parser else newParser W
/-- Lib/xml/etree/ElementTree.py:1300-1310 -/
def pullInit : O × Option O × Option O → M U O Unit := fun (self, events, parser) => do
  let events := events.getD W.none
  W.setattr "_events_queue" self (← W.call "collections.deque()" [])
  W.setattr "_parser" self (← parserOr W (parser.getD W.none))
  let events := if W.isNone events = true then W.tup [W.s "end"] else events
  let p ← W.attr "_parser" self
  do_ W "_._setevents(_, _)" [p, ← W.attr "_events_queue" self, events]
/-- Lib/xml/etree/ElementTree.py:1312-1320 -/
def pullFeed : O × O → M U O Unit := fun (self, data) => do
  if W.isNone (← W.attr "_parser" self) = true then fail W "ValueError" (cs "feed() called after end of stream")
  else if (← W.truth data) = true then
    tryX (do do_ W "_.feed(_)" [← W.attr "_parser" self, data]) (on W "SyntaxError" fun e => do do_ W "_.append(_)" [← W.attr "_events_queue" self, e])
/-- Lib/xml/etree/ElementTree.py:1322-1326 -/
def pullRoot : O → M U O O := fun self => do
  let root ← W.call "_.close()" [← W.attr "_parser" self]
  W.setattr "_parser" self W.none
  return root
/-- Lib/xml/etree/ElementTree.py:1328-1334 -/
def pullClose : O → M U O Unit := fun self => do_ W "_._close_and_return_root()" [self]
/-- Lib/xml/etree/ElementTree.py:1336-1348 -/
def readEvents (n : Nat) : O → M U O Unit := fun self => do
  let events ← W.attr "_events_queue" self
  whileX W (fun _ => do
    if (← W.truth events) = false then return .inr () else do
      let event ← W.call "_.popleft()" [events]
      if (← W.test "isinstance(_, Exception)" [event]) = true then raise event else do
        yield_ W event
        return .inl ()) n ()
/-- Lib/xml/etree/ElementTree.py:1350-1353 -/
def pullFlush : O → M U O Unit := fun self => do
  if W.isNone (← W.attr "_parser" self) = true then fail W "ValueError" (cs "flush() called after end of stream")
  else do_ W "_.flush()" [← W.attr "_parser" self]
/-- Lib/xml/etree/ElementTree.py:1356-1370 -/
def parseText : O × Option O → M U O O := fun (text, parser) => do
  let parser ← parserOr W (parser.getD W.none)
  do_ W "_.feed(_)" [parser, text]
  W.call "_.close()" [parser]
/-- Lib/xml/etree/ElementTree.py:1373-1392 -/
def parseIds (n : Nat) : O × Option O → M U O O := fun (text, parser) => do
  let tree ← parseText W (text, parser)
  let ids ← W.call "{}" []
  over W n (← W.call "_.iter()" [tree]) () fun _ elem => do
    let id ← W.call "_.get(_)" [elem, W.s "id"]
    if (← W.truth id) = true then do_ W "_[_] = _" [ids, id, elem]
  return W.tup [tree, ids]
/-- Lib/xml/etree/ElementTree.py:1397-1410 -/
def parseList (n : Nat) : O × Option O → M U O O := fun (sequence, parser) => do
  let parser ← parserOr W (parser.getD W.none)
  over W n sequence () fun _ text => do_ W "_.feed(_)" [parser, text]
  W.call "_.close()" [parser]

/-! ### TreeBuilder -/

/-- The keywords of `TreeBuilder` -/
structure BuildArgs (O : Type) where
  factory : Option O := none
  commentF : Option O := none
  piF : Option O := none
  comments : Option O := none
  pis : Option O := none
/-- `self.<name> = f`, for None the standard one -/
def setFactory (name : String) (self : O) (f : Option O) (std : String) : M U O Unit :=
  let f := f.getD W.none
  W.setattr name self (if W.isNone f = true then W.glob std else f)
/-- Lib/xml/etree/ElementTree.py:1435-1453 -/
def buildInit : O × BuildArgs O → M U O Unit := fun (self, a) => do
  W.setattr "_data" self (← W.call "[]" [])
  W.setattr "_elem" self (← W.call "[]" [])
  W.setattr "_last" self W.none
  W.setattr "_root" self W.none
  W.setattr "_tail" self W.none
  setFactory W "_comment_factory" self a.commentF "Comment"
  W.setattr "insert_comments" self (a.comments.getD (W.bool false))
  setFactory W "_pi_factory" self a.piF "ProcessingInstruction"
  W.setattr "insert_pis" self (a.pis.getD (W.bool false))
  setFactory W "_factory" self a.factory "Element"
/-- Lib/xml/etree/ElementTree.py:1455-1459 -/
def buildClose : O → M U O O := fun self => do
  if (← W.num "len(_)" [← W.attr "_elem" self]) ≠ 0 then fail W "AssertionError" (cs "missing end tags")
  else if W.isNone (← W.attr "_root" self) = true then fail W "AssertionError" (cs "missing toplevel element")
  else W.attr "_root" self
/-- `assert self._last.<name> is None, ...; self._last.<name> = text` -/
def giveText (name : String) (self text : O) : M U O Unit := do
  if W.isNone (← W.attr name (← W.attr "_last" self)) = false then fail W "AssertionError" (cs ("internal error (" ++ name ++ ")"))
  else W.setattr name (← W.attr "_last" self) text
/-- Lib/xml/etree/ElementTree.py:1461-1471 -/
def buildFlush : O → M U O Unit := fun self => do
  if (← W.truth (← W.attr "_data" self)) = true then
    if W.isNone (← W.attr "_last" self) = false then
      let text ← W.call "_.join(_)" [W.s "", ← W.attr "_data" self]
      if (← W.truth (← W.attr "_tail" self)) = true then giveText W "tail" self text else giveText W "text" self text
    W.setattr "_data" self (← W.call "[]" [])
/-- Lib/xml/etree/ElementTree.py:1473-1475 -/
def buildData : O × O → M U O Unit := fun (self, data) => do do_ W "_.append(_)" [← W.attr "_data" self, data]
/-- `self._elem[-1].append(elem)` -/
def toOpen (self elem : O) : M U O Unit := do do_ W "_.append(_)" [← W.call "_[-1]" [← W.attr "_elem" self], elem]
/-- Lib/xml/etree/ElementTree.py:1477-1492 -/
def buildStart : O × O × O → M U O O := fun (self, tag, attrs) => do
  do_ W "_._flush()" [self]
  let elem ← W.call "_._factory(_, _)" [self, tag, attrs]
  W.setattr "_last" self elem
  if (← W.truth (← W.attr "_elem" self)) = true then toOpen W self elem
  else if W.isNone (← W.attr "_root" self) = true then W.setattr "_root" self elem
  do_ W "_.append(_)" [← W.attr "_elem" self, elem]
  W.setattr "_tail" self (W.int 0)
  return elem
/-- Lib/xml/etree/ElementTree.py:1494-1506 -/
def buildEnd : O × O → M U O O := fun (self, tag) => do
  do_ W "_._flush()" [self]
  W.setattr "_last" self (← W.call "_.pop()" [← W.attr "_elem" self])
  if (← W.test "_ == _" [← W.attr "tag" (← W.attr "_last" self), tag]) = false then
    let a ← W.text (← W.attr "tag" (← W.attr "_last" self))
    let b ← W.text tag
    fail W "AssertionError" (cs "end tag mismatch (expected " ++ a ++ cs ", got " ++ b ++ cs ")")
  else
  W.setattr "_tail" self (W.int 1)
  W.attr "_last" self
/-- Lib/xml/etree/ElementTree.py:1508-1514 -/
def buildComment : O × O → M U O O := fun (self, text) => do
  let f ← W.attr "_comment_factory" self
  W.call "_._handle_single(_, _, _)" [self, f, ← W.attr "insert_comments" self, text]
/-- Lib/xml/etree/ElementTree.py:1516-1523 -/
def buildPi : O × O × Option O → M U O O := fun (self, target, text) => do
  let f ← W.attr "_pi_factory" self
  W.call "_._handle_single(_, _, _, _)" [self, f, ← W.attr "insert_pis" self, target, text.getD W.none]
/-- Lib/xml/etree/ElementTree.py:1525-1533; `args` is the tuple of the rest. -/
def handleSingle : O × O × O × O → M U O O := fun (self, factory, insert, args) => do
  let elem ← W.call "_(*_)" [factory, args]
  if (← W.truth insert) = true then
    do_ W "_._flush()" [self]
    W.setattr "_last" self elem
    if (← W.truth (← W.attr "_elem" self)) = true then toOpen W self elem
    W.setattr "_tail" self (W.int 1)
  return elem

/-! ### XMLParser -/

/-- `from xml.parsers import expat`, or `import pyexpat as expat`: Lib/xml/etree/ElementTree.py:1548-1556 -/
def importExpat : M U O O :=
  tryX (W.call "from xml.parsers import expat" []) (on W "ImportError" fun _ =>
    tryX (W.call "import pyexpat as expat" []) (on W "ImportError" fun _ => fail W "ImportError" (cs "No module named expat; use SimpleXMLTreeBuilder instead")))
/-- `if hasattr(target, <name>): parser.<handler> = o.<method>` -/
def hook (target parser o : O) (x : String × String × String) : M U O Unit := do
  if (← W.test s!"hasattr(_, '{x.1}')" [target]) = true then W.setattr x.2.1 parser (← W.attr x.2.2 o)
/-- The attributes of the parser, Lib/xml/etree/ElementTree.py:1560-1566 -/
def setOwn (self expat parser target : O) : M U O Unit := do
  W.setattr "parser" self parser
  W.setattr "_parser" self parser
  W.setattr "target" self target
  W.setattr "_target" self target
  W.setattr "_error" self (← W.attr "error" expat)
  W.setattr "_names" self (← W.call "{}" [])
  W.setattr "DefaultHandlerExpand" parser (← W.attr "_default" self)
/-- The handlers, Lib/xml/etree/ElementTree.py:1567-1581 -/
def setHooks (self parser target : O) : M U O Unit := do
  hook W target parser self ("start", "StartElementHandler", "_start")
  hook W target parser self ("end", "EndElementHandler", "_end")
  hook W target parser self ("start_ns", "StartNamespaceDeclHandler", "_start_ns")
  hook W target parser self ("end_ns", "EndNamespaceDeclHandler", "_end_ns")
  hook W target parser target ("data", "CharacterDataHandler", "data")
  hook W target parser target ("comment", "CommentHandler", "comment")
  hook W target parser target ("pi", "ProcessingInstructionHandler", "pi")
/-- The rest, Lib/xml/etree/ElementTree.py:1582-1590 -/
def setRest (self expat parser : O) : M U O Unit := do
  W.setattr "StartDoctypeDeclHandler" parser (← W.attr "_start_doctype" self)
  W.setattr "buffer_text" parser (W.int 1)
  W.setattr "ordered_attributes" parser (W.int 1)
  W.setattr "entity" self (← W.call "{}" [])
  tryX (do W.setattr "version" self (← fmt W "Expat %d.%d.%d" (← W.attr "version_info" expat))) (on W "AttributeError" fun _ => pure ())
/-- Lib/xml/etree/ElementTree.py:1547-1590 -/
def parserInit : O × Option O × Option O → M U O Unit := fun (self, target, encoding) => do
  let expat ← importExpat W
  let parser ← W.call "_.ParserCreate(_, _)" [expat, encoding.getD W.none, W.s "}"]
  let target := target.getD W.none
  let target ← if W.isNone target = true then W.call "TreeBuilder()" [] else pure target
  setOwn W self expat parser target
  setHooks W self parser target
  setRest W self expat parser
/-- One event of the list, Lib/xml/etree/ElementTree.py:1602-1643. A handler is made with what its defaults and its body take. -/
def setEvent (self parser append name : O) : M U O Unit := do
  if (← isText W name "start") = true then
    W.setattr "ordered_attributes" parser (W.int 1)
    W.setattr "StartElementHandler" parser (W.clo "start" [name, append, ← W.attr "_start" self])
  else if (← isText W name "end") = true then W.setattr "EndElementHandler" parser (W.clo "end" [name, append, ← W.attr "_end" self])
  else if (← isText W name "start-ns") = true then
    if (← W.test "hasattr(_, 'start_ns')" [← W.attr "target" self]) = true then W.setattr "StartNamespaceDeclHandler" parser (W.clo "start-ns" [name, append, ← W.attr "_start_ns" self])
    else W.setattr "StartNamespaceDeclHandler" parser (W.clo "start-ns alone" [name, append])
  else if (← isText W name "end-ns") = true then
    if (← W.test "hasattr(_, 'end_ns')" [← W.attr "target" self]) = true then W.setattr "EndNamespaceDeclHandler" parser (W.clo "end-ns" [name, append, ← W.attr "_end_ns" self])
    else W.setattr "EndNamespaceDeclHandler" parser (W.clo "end-ns alone" [name, append])
  else if (← isText W name "comment") = true then W.setattr "CommentHandler" parser (W.clo "comment" [name, append, self])
  else if (← isText W name "pi") = true then W.setattr "ProcessingInstructionHandler" parser (W.clo "pi" [name, append, self])
  else failF W "ValueError" "unknown event %r" name
/-- Lib/xml/etree/ElementTree.py:1592-1643 -/
def setEvents (n : Nat) : O × O × O → M U O Unit := fun (self, queue, events) => do
  let parser ← W.attr "_parser" self
  let append ← W.attr "append" queue
  over W n events () fun _ name => setEvent W self parser append name
/-- `append((event, x))` -/
def report (append event x : O) : M U O Unit := do_ W "_(_)" [append, W.tup [event, x]]
/-- The handlers that `_setevents` makes: `start(tag, attrib_in)`, :1605-1607 -/
def onStart : O × O × O × O × O → M U O Unit := fun (tag, attrib, event, append, start) => do report W append event (← W.call "_(_, _)" [start, tag, attrib])
/-- `end(tag)`, :1610-1612; `end_ns(prefix)`, :1631-1633 -/
def onEnd : O × O × O × O → M U O Unit := fun (tag, event, append, end_) => do report W append event (← W.call "_(_)" [end_, tag])
/-- `start_ns(prefix, uri)`, :1617-1619 -/
def onStartNs : O × O × O × O × O → M U O Unit := fun (pre, uri, event, append, start) => do report W append event (← W.call "_(_, _)" [start, pre, uri])
/-- :1621-1622, for a target without `start_ns` -/
def onStartNs0 : O × O × O × O → M U O Unit := fun (pre, uri, event, append) => do
  let a ← orElse W pre (W.s "")
  let b ← orElse W uri (W.s "")
  report W append event (W.tup [a, b])
/-- :1635-1636, for a target without `end_ns` -/
def onEndNs0 : O × O × O → M U O Unit := fun (_, event, append) => report W append event W.none
/-- :1639-1640 -/
def onComment : O × O × O × O → M U O Unit := fun (text, event, append, self) => do report W append event (← W.call "_.comment(_)" [← W.attr "target" self, text])
/-- :1643-1645 -/
def onPi : O × O × O × O × O → M U O Unit := fun (target, data, event, append, self) => do report W append event (← W.call "_.pi(_, _)" [← W.attr "target" self, target, data])
/-- Lib/xml/etree/ElementTree.py:1645-1649 -/
def raiseError : O × O → M U O Unit := fun (_, value) => do
  let err := W.exc "ParseError" [value]
  W.setattr "code" err (← W.attr "code" value)
  let l ← W.attr "lineno" value
  W.setattr "position" err (W.tup [l, ← W.attr "offset" value])
  raise err
/-- Lib/xml/etree/ElementTree.py:1651-1660 -/
def fixName : O × O → M U O O := fun (self, key) =>
  tryX (do idx W (← W.attr "_names" self) key) (on W "KeyError" fun _ => do
    let name ← if (← isIn W (W.s "}") key) = true then add W (W.s "{") key else pure key
    do_ W "_[_] = _" [← W.attr "_names" self, key, name]
    return name)
/-- Lib/xml/etree/ElementTree.py:1662-1663 -/
def startNs : O × O × O → M U O O := fun (self, pre, uri) => do
  let t ← W.attr "target" self
  let a ← orElse W pre (W.s "")
  W.call "_.start_ns(_, _)" [t, a, ← orElse W uri (W.s "")]
/-- Lib/xml/etree/ElementTree.py:1665-1666 -/
def endNs : O × O → M U O O := fun (self, pre) => do W.call "_.end_ns(_)" [← W.attr "target" self, ← orElse W pre (W.s "")]
/-- Lib/xml/etree/ElementTree.py:1668-1678: `for i in range(0, len(attr_list), 2)`, the value before the name -/
def parserStart : O × O × O → M U O O := fun (self, tag, l) => do
  let fix ← W.attr "_fixname" self
  let tag ← W.call "_(_)" [fix, tag]
  let attrib ← W.call "{}" []
  if (← W.truth l) = true then
    let n ← W.num "len(_)" [l]
    eachX (fun _ (i : Nat) => do
      let v ← idx W l (W.int (2 * (i : Int) + 1))
      let k ← W.call "_(_)" [fix, ← idx W l (W.int (2 * (i : Int)))]
      do_ W "_[_] = _" [attrib, k, v]) (List.range ((n.toNat + 1) / 2)) ()
  W.call "_.start(_, _)" [← W.attr "target" self, tag, attrib]
/-- Lib/xml/etree/ElementTree.py:1680-1681 -/
def parserEnd : O × O → M U O O := fun (self, tag) => do
  let t ← W.attr "target" self
  W.call "_.end(_)" [t, ← W.call "_._fixname(_)" [self, tag]]
/-- `self.parser.<name>` -/
def expatAttr (self : O) (name : String) : M U O O := do W.attr name (← W.attr "parser" self)
/-- Lib/xml/etree/ElementTree.py:1693-1703 -/
def undefinedEntity (self text : O) : M U O Unit := do
  let expat ← W.call "from xml.parsers import expat" []
  let l ← expatAttr W self "ErrorLineNumber"
  let c ← expatAttr W self "ErrorColumnNumber"
  let err ← W.call "_.error(_)" [expat, ← fmt W "undefined entity %s: line %d, column %d" (W.tup [text, l, c])]
  W.setattr "code" err (W.int 11)
  W.setattr "lineno" err (← expatAttr W self "ErrorLineNumber")
  W.setattr "offset" err (← expatAttr W self "ErrorColumnNumber")
  raise err
/-- Lib/xml/etree/ElementTree.py:1683-1703 -/
def parserDefault : O × O → M U O Unit := fun (self, text) => do
  if (← isText W (← W.call "_[:1]" [text]) "&") = true then
    match ← tryX (do return some (← W.attr "data" (← W.attr "target" self))) (on W "AttributeError" fun _ => pure none) with
    | none => pure ()
    | some data => tryX (do
        let e ← W.attr "entity" self
        do_ W "_(_)" [data, ← idx W e (← W.call "_[1:-1]" [text])]) (on W "KeyError" fun _ => undefinedEntity W self text)
/-- Lib/xml/etree/ElementTree.py:1705-1712 -/
def startDoctype : O × O × O × O × O → M U O Unit := fun (self, name, system, pubid, _) => do
  if (← W.test "hasattr(_, 'doctype')" [← W.attr "target" self]) = true then do_ W "_.doctype(_, _, _)" [← W.attr "target" self, name, pubid, system]
  else if (← W.test "hasattr(_, 'doctype')" [self]) = true then
    do_ W "warnings.warn(_, _)" [W.s "The doctype() method of XMLParser is ignored.  Define doctype() method on the TreeBuilder target.", W.glob "RuntimeWarning"]
/-- `except self._error as v: self._raiseerror(v)`: the class is asked for when there is an exception. -/
def expatErrors (self : O) (m : M U O Unit) : M U O Unit := tryX m (onAll fun v => do
  if (← W.test "except _" [v, ← W.attr "_error" self]) = true then do_ W "_._raiseerror(_)" [self, v] else raise v)
/-- Lib/xml/etree/ElementTree.py:1714-1719 -/
def parserFeed : O × O → M U O Unit := fun (self, data) => expatErrors W self do do_ W "_.Parse(_, _)" [← W.attr "parser" self, data, W.bool false]
/-- Lib/xml/etree/ElementTree.py:1721-1736 -/
def parserClose : O → M U O O := fun self => do
  expatErrors W self do do_ W "_.Parse(_, _)" [← W.attr "parser" self, W.glob "b''", W.bool true]
  finallyX (do
      match ← tryX (do return some (← W.attr "close" (← W.attr "target" self))) (on W "AttributeError" fun _ => pure none) with
      | some close => W.call "_()" [close]
      | none => return W.none) (do
    do_ W "del _.parser" [self]
    do_ W "del _._parser" [self]
    do_ W "del _.target" [self]
    do_ W "del _._target" [self])
/-- Lib/xml/etree/ElementTree.py:1738-1746 -/
def parserFlush : O → M U O Unit := fun self => do
  let was ← W.call "_.GetReparseDeferralEnabled()" [← W.attr "parser" self]
  finallyX (expatErrors W self do
      do_ W "_.SetReparseDeferralEnabled(_)" [← W.attr "parser" self, W.bool false]
      do_ W "_.Parse(_, _)" [← W.attr "parser" self, W.glob "b''", W.bool false])
    (do do_ W "_.SetReparseDeferralEnabled(_)" [← W.attr "parser" self, was])
end
end PyLean.TextLibs.Et
