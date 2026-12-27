import PyLean.TextLibs.Et.Parse
import PyLean.TextLibs.Et.WriteSpec

/-! What iterparse, XMLPullParser, XML, XMLID, fromstringlist, TreeBuilder and XMLParser of Lib/xml/etree/ElementTree.py do: every step in its order, with its arguments, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (failF Now NowIs)
open PyLean.TextLibs.Op (fmt over Over RaiseF)
open PyLean.CoreLibs.Cli (Tries cs tries_congr raise tryX finallyX)

section
variable {U O : Type} (W : World U O)

/-- `x` if it is true, else `y` -/
abbrev OrElse (h : O → U → Prop) (x y : O) (s : U) (k : O → U → Prop) : Prop := if? x then gives x else gives y
theorem orElse_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (orElse W x y s) k h ↔ OrElse W h x y s k := by unfold orElse; push_e []

/-! ### iterparse and XMLPullParser -/

/-- An XMLPullParser is made with the events and the parser as they were given, None if left out: so unknown events are refused before the file is opened. A source without `read` is opened by `open(source, "rb")`, to be closed later. The generator is made, not started, and then the iterator over it, whose `root` is None and to which a weak reference is
kept. The iterator is the result; nothing is read yet. -/
def IterparseIs (a : O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (source, events, parser) := a
  after p := W.call "XMLPullParser(events=_, _parser=_)" [events.getD W.none, parser.getD W.none];
  let go (f close : O) (s : U) : Prop :=
    after i := W.call "def iterator" [p, close]; after g := W.call "_(_)" [i, f]; after c := W.call "class IterParseIterator" [g, f, close]; after it := W.call "_()" [c];
    then! W.setattr "root" it W.none; after r := W.call "weakref.ref(_)" [it]; then! W.call "wr = _" [r]; gives it
  after b := W.test "hasattr(_, 'read')" [source]; if b = false then (after f := W.call "open(_, _)" [source, W.s "rb"]; go f (W.bool true) s) else go source (W.bool false) s
theorem iterparse_only : Only (fun a s R => IterparseIs W a s (Ret R) (Err R)) (iterparse W) := by same_e IterparseIs iterparse []
/-- Again and again: all events that the pull parser has are yielded, then at most 16384 units are read, and fed to it if they are true; false ones end this. Then the parser is closed, which gives the root, the events that are left are yielded, and the root is stored in the iterator if that still lives. In each outcome, also when the generator is closed
early, the source is closed if it was opened by iterparse and is not closed yet. -/
def IterparseRunIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h0 : O → U → Prop) : Prop :=
  let (source, pull) := a
  let fin (s : U) (k : U → Prop) : Prop := Go h0 (W.call "close_source" []) s fun c s => Go h0 (W.truth c) s fun b s => if b = true then Go h0 (W.call "_.close()" [source]) s fun _ s => k s else k s
  let h (e : O) (s : U) : Prop := fin s fun s => h0 e s
  let events (s : U) (k : U → Prop) : Prop := after g := W.call "_.read_events()" [pull]; then! W.call "yield from _" [g]; k s
  While W h (fun (_ : Unit) s k => events s fun s => after d := W.call "_.read(_)" [source, W.int 16384]; after b := W.truth d;
      if b = false then gives (.inr ()) else (then! W.call "_.feed(_)" [pull, d]; gives (.inl ()))) n () s fun _ s =>
  after r := W.call "_._close_and_return_root()" [pull]; events s fun s => after it := W.call "wr()" [];
  if W.isNone it = false then (then! W.setattr "root" it r; fin s fun s => k () s) else fin s fun s => k () s
theorem iterparseRun_only (n : Nat) : Only (fun a s R => IterparseRunIs W n a s (Ret R) (Err R)) (iterparseRun W n) := by same_e IterparseRunIs iterparseRun []
/-- A source that iterparse opened and that is not closed yet is closed, and is known as closed only then; the generator is closed after that. -/
def IterparseCloseIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  now? b := "close_source"; if b = true then (then! W.call "_.close()" [a.1]; then! W.call "close_source = _" [W.bool false]; then! W.call "_.close()" [a.2]; gives ()) else (then! W.call "_.close()" [a.2]; gives ())
theorem iterparseClose_only : Only (fun a s R => IterparseCloseIs W a s (Ret R) (Err R)) (iterparseClose W) := by same_e IterparseCloseIs iterparseClose []
/-- Only for a source that iterparse opened and that is not closed yet: a ResourceWarning with the repr of its name, and in each outcome of that the source is closed. -/
def IterparseDelIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  now? b := "close_source"; if b = true then
    (let g (e : O) (s : U) : Prop := then! W.call "_.close()" [a.1]; h e s
     Go g (W.attr "name" a.1) s fun n s => Go g (W.repr n) s fun n s =>
     Go g (W.call "_(_, _, stacklevel=_)" [a.2, W.str (cs "unclosed iterparse iterator " ++ n), W.glob "ResourceWarning", W.int 2]) s fun _ s => then! W.call "_.close()" [a.1]; gives ()) else gives ()
theorem iterparseDel_only : Only (fun a s R => IterparseDelIs W a s (Ret R) (Err R)) (iterparseDel W) := by same_e IterparseDelIs iterparseDel []
/-- The parser if it is true, else a new XMLParser with a new TreeBuilder -/
abbrev ParserOrIs (h : O → U → Prop) (p : O) (s : U) (k : O → U → Prop) : Prop := if? p then gives p else (after t := W.call "TreeBuilder()" []; Go h (W.call "XMLParser(target=_)" [t]) s k)
theorem parserOr_is {h : O → U → Prop} {p : O} {s : U} {k : O → U → Prop} : Tries (parserOr W p s) k h ↔ ParserOrIs W h p s k := by unfold parserOr newParser; push_e []
/-- `_events_queue` becomes a new deque, `_parser` the parser that was given or a new one as ParserOrIs says, and `_setevents` of it is called with the queue and the events, the tuple of `end` for None. -/
def PullInitIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, events, parser) := a
  let ev := events.getD W.none
  after q := W.call "collections.deque()" []; then! W.setattr "_events_queue" self q; ParserOrIs W h (parser.getD W.none) s fun p s => then! W.setattr "_parser" self p;
  get_ p := "_parser" self; get_ q := "_events_queue" self; then! W.call "_._setevents(_, _)" [p, q, if W.isNone ev = true then W.tup [W.s "end"] else ev]; gives ()
theorem pullInit_only : Only (fun a s R => PullInitIs W a s (Ret R) (Err R)) (pullInit W) := by same_e PullInitIs pullInit [parserOr_is]
/-- ValueError after the end. True data is fed to the parser; a SyntaxError of that, so a ParseError, is not raised but put into the queue of events, and any other exception goes out. False data does nothing. -/
def PullFeedIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  get_ p := "_parser" a.1; if W.isNone p = true then raises "ValueError" (cs "feed() called after end of stream") else
  if? a.2 then
    (let g := Exc W "SyntaxError" (fun e s => get_ q := "_events_queue" a.1; then! W.call "_.append(_)" [q, e]; gives ()) h
     Go g (W.attr "_parser" a.1) s fun p s => Go g (W.call "_.feed(_)" [p, a.2]) s fun _ s => gives ()) else gives ()
theorem pullFeed_only : Only (fun a s R => PullFeedIs W a s (Ret R) (Err R)) (pullFeed W) := by same_e PullFeedIs pullFeed []
/-- `close` of the parser gives the root; after that, and not if it raised, `_parser` is None. -/
def PullRootIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ p := "_parser" self; after r := W.call "_.close()" [p]; then! W.setattr "_parser" self W.none; gives r
theorem pullRoot_only : Only (fun a s R => PullRootIs W a s (Ret R) (Err R)) (pullRoot W) := by same_e PullRootIs pullRoot []
/-- The same by `_close_and_return_root`, without its value -/
def PullCloseIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_._close_and_return_root()" [self]; gives ()
theorem pullClose_only : Only (fun a s R => PullCloseIs W a s (Ret R) (Err R)) (pullClose W) := by same_e PullCloseIs pullClose []
/-- As long as the queue, which is asked for once, is true, its first event is taken out; an exception is raised, which ends the generator, and anything else is yielded before the queue is looked at again. -/
def ReadEventsIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  get_ q := "_events_queue" self; While W h (fun (_ : Unit) s k => after b := W.truth q; if b = false then gives (.inr ()) else
    (after e := W.call "_.popleft()" [q]; ift (W.test "isinstance(_, Exception)" [e]) then h e s else (then! W.call "yield" [e]; gives (.inl ())))) n () s k
theorem readEvents_only (n : Nat) : Only (fun a s R => ReadEventsIs W n a s (Ret R) (Err R)) (readEvents W n) := by same_e ReadEventsIs readEvents []
/-- ValueError after the end, else `flush` of the parser -/
def PullFlushIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  get_ p := "_parser" self; if W.isNone p = true then raises "ValueError" (cs "flush() called after end of stream") else (get_ p := "_parser" self; then! W.call "_.flush()" [p]; gives ())
theorem pullFlush_only : Only (fun a s R => PullFlushIs W a s (Ret R) (Err R)) (pullFlush W) := by same_e PullFlushIs pullFlush []
/-- The parser, or a new one as ParserOrIs says, is fed with the text once and closed; what `close` gives is the result. -/
def ParseTextIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := ParserOrIs W h (a.2.getD W.none) s fun p s => then! W.call "_.feed(_)" [p, a.1]; Go h (W.call "_.close()" [p]) s k
theorem parseText_only : Only (fun a s R => ParseTextIs W a s (Ret R) (Err R)) (parseText W) := by same_e ParseTextIs parseText [parserOr_is]
/-- The tree as in ParseTextIs, and a new dict that has for each true attribute `id` of an element its element, the last one in the order of `iter` for an id that comes twice; the result is the pair of both. -/
def ParseIdsIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ParseTextIs W a s (fun t s => after d := W.call "{}" []; after l := W.call "_.iter()" [t];
    Over W h n l () (fun _ e s k => after i := W.call "_.get(_)" [e, W.s "id"]; if? i then (then! W.call "_[_] = _" [d, i, e]; gives ()) else gives ()) s fun _ s => gives (W.tup [t, d])) h
theorem parseIds_only (n : Nat) : Only (fun a s R => ParseIdsIs W n a s (Ret R) (Err R)) (parseIds W n) := by same_e ParseIdsIs parseIds [ParseTextIs, parseText, parserOr_is]
/-- The parser, or a new one, is fed with each piece of the sequence before the next piece is asked for, and closed. -/
def ParseListIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  ParserOrIs W h (a.2.getD W.none) s fun p s => Over W h n a.1 () (fun _ x s k => then! W.call "_.feed(_)" [p, x]; gives ()) s fun _ s => Go h (W.call "_.close()" [p]) s k
theorem parseList_only (n : Nat) : Only (fun a s R => ParseListIs W n a s (Ret R) (Err R)) (parseList W n) := by same_e ParseListIs parseList [parserOr_is]

/-! ### TreeBuilder -/

/-- The attribute becomes the function that was given, or for None or none the standard one with this name. -/
abbrev SetFactoryIs (h : O → U → Prop) (name : String) (self : O) (f : Option O) (std : String) (s : U) (k : U → Prop) : Prop := Go h (W.setattr name self (if W.isNone (f.getD W.none) = true then W.glob std else f.getD W.none)) s fun _ s => k s
/-- `_data` and `_elem` become new lists, `_last`, `_root` and `_tail` None; then the comment factory (Comment), `insert_comments` (False), the factory of processing instructions (ProcessingInstruction), `insert_pis` (False) and the element factory (Element), in brackets what stands for one that is None or left out. -/
def BuildInitIs (a : O × BuildArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  after l := W.call "[]" []; then! W.setattr "_data" self l; after l := W.call "[]" []; then! W.setattr "_elem" self l;
  then! W.setattr "_last" self W.none; then! W.setattr "_root" self W.none; then! W.setattr "_tail" self W.none;
  SetFactoryIs W h "_comment_factory" self a.commentF "Comment" s fun s => then! W.setattr "insert_comments" self (a.comments.getD (W.bool false));
  SetFactoryIs W h "_pi_factory" self a.piF "ProcessingInstruction" s fun s => then! W.setattr "insert_pis" self (a.pis.getD (W.bool false));
  SetFactoryIs W h "_factory" self a.factory "Element" s fun s => gives ()
theorem buildInit_only : Only (fun a s R => BuildInitIs W a s (Ret R) (Err R)) (buildInit W) := by same_e BuildInitIs buildInit [setFactory]
/-- AssertionError `missing end tags` while an element is open, `missing toplevel element` if there is no root; else the root. Data that is still held is not looked at. Without assertions (`-O`) the root, or None, is given in each case; that is not modelled. -/
def BuildCloseIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  get_ l := "_elem" self; after n := W.num "len(_)" [l]; if n ≠ 0 then raises "AssertionError" (cs "missing end tags") else
  get_ r := "_root" self; if W.isNone r = true then raises "AssertionError" (cs "missing toplevel element") else Go h (W.attr "_root" self) s k
theorem buildClose_only : Only (fun a s R => BuildCloseIs W a s (Ret R) (Err R)) (buildClose W) := by same_e BuildCloseIs buildClose []
/-- The attribute of `_last` becomes the text; one that is not None gives an AssertionError `internal error (<name>)`. -/
abbrev GiveTextIs (h : O → U → Prop) (name : String) (self text : O) (s : U) (k : U → Prop) : Prop :=
  get_ e := "_last" self; Go h (W.attr name e) s fun x s => if W.isNone x = false then raises "AssertionError" (cs ("internal error (" ++ name ++ ")")) else (get_ e := "_last" self; Go h (W.setattr name e text) s fun _ s => k s)
theorem giveText_is {h : O → U → Prop} {n : String} {x t : O} {s : U} {k : Unit → U → Prop} : Tries (giveText W n x t s) k h ↔ GiveTextIs W h n x t s (k ()) := by unfold giveText; push_e []
/-- Nothing without data. Else all pieces of it joined become the tail of the last element, if `_tail` is true, or its text; without a last element they are dropped. After that `_data` is a new list. -/
def BuildFlushIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let clear (s : U) : Prop := after l := W.call "[]" []; then! W.setattr "_data" self l; gives ()
  get_ d := "_data" self; if? d then (get_ e := "_last" self; if W.isNone e = false then
      (get_ d := "_data" self; after t := W.call "_.join(_)" [W.s "", d]; get_ b := "_tail" self; if? b then GiveTextIs W h "tail" self t s clear else GiveTextIs W h "text" self t s clear)
    else clear s) else gives ()
theorem buildFlush_only : Only (fun a s R => BuildFlushIs W a s (Ret R) (Err R)) (buildFlush W) := by same_e BuildFlushIs buildFlush [giveText_is]
/-- The piece is appended to `_data`. -/
def BuildDataIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := get_ l := "_data" a.1; then! W.call "_.append(_)" [l, a.2]; gives ()
theorem buildData_only : Only (fun a s R => BuildDataIs W a s (Ret R) (Err R)) (buildData W) := by same_e BuildDataIs buildData []
/-- The element is appended to the innermost open one, by its `append`. -/
abbrev ToOpenIs (h : O → U → Prop) (self e : O) (s : U) (k : U → Prop) : Prop := get_ l := "_elem" self; after p := W.call "_[-1]" [l]; then! W.call "_.append(_)" [p, e]; k s
/-- The data so far is flushed; the factory makes the element from the tag and the attributes; it becomes the last element, a child of the innermost open one if there is one, else the root if there is none yet (a second root is left without a place); it is open now, text goes into it (`_tail` 0), and it is the result. -/
def BuildStartIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag, attrs) := a
  then! W.call "_._flush()" [self]; after e := W.call "_._factory(_, _)" [self, tag, attrs]; then! W.setattr "_last" self e;
  let go (s : U) : Prop := get_ l := "_elem" self; then! W.call "_.append(_)" [l, e]; then! W.setattr "_tail" self (W.int 0); gives e
  get_ l := "_elem" self; if? l then ToOpenIs W h self e s go else (get_ r := "_root" self; if W.isNone r = true then (then! W.setattr "_root" self e; go s) else go s)
theorem buildStart_only : Only (fun a s R => BuildStartIs W a s (Ret R) (Err R)) (buildStart W) := by same_e BuildStartIs buildStart [toOpen]
/-- The data so far is flushed; the innermost open element is closed and becomes the last one; if its tag is not equal to the given one, an AssertionError with both, and it stays closed; else the text that follows is its tail (`_tail` 1), and it is the result. -/
def BuildEndIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag) := a
  then! W.call "_._flush()" [self]; get_ l := "_elem" self; after e := W.call "_.pop()" [l]; then! W.setattr "_last" self e;
  get_ e := "_last" self; get_ t := "tag" e; after b := W.test "_ == _" [t, tag];
  if b = false then (get_ e := "_last" self; get_ t := "tag" e; after p := W.text t; after q := W.text tag; raises "AssertionError" (cs "end tag mismatch (expected " ++ p ++ cs ", got " ++ q ++ cs ")"))
  else (then! W.setattr "_tail" self (W.int 1); Go h (W.attr "_last" self) s k)
theorem buildEnd_only : Only (fun a s R => BuildEndIs W a s (Ret R) (Err R)) (buildEnd W) := by same_e BuildEndIs buildEnd []
/-- What `_handle_single` gives for the comment factory, `insert_comments` and the text -/
def BuildCommentIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ f := "_comment_factory" a.1; get_ i := "insert_comments" a.1; Go h (W.call "_._handle_single(_, _, _)" [a.1, f, i, a.2]) s k
theorem buildComment_only : Only (fun a s R => BuildCommentIs W a s (Ret R) (Err R)) (buildComment W) := by same_e BuildCommentIs buildComment []
/-- What `_handle_single` gives for the factory of processing instructions, `insert_pis`, the target and the text, None if left out -/
def BuildPiIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, target, text) := a; get_ f := "_pi_factory" self; get_ i := "insert_pis" self; Go h (W.call "_._handle_single(_, _, _, _)" [self, f, i, target, text.getD W.none]) s k
theorem buildPi_only : Only (fun a s R => BuildPiIs W a s (Ret R) (Err R)) (buildPi W) := by same_e BuildPiIs buildPi []
/-- The factory is called with the arguments, and what it gives is the result. Only for a true `insert` more happens, after that call: the data so far is flushed, the new element is the last one and a child of the innermost open one if there is one, and text that follows is its tail (`_tail` 1). -/
def HandleSingleIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, factory, insert, args) := a
  after e := W.call "_(*_)" [factory, args];
  let go (s : U) : Prop := then! W.setattr "_tail" self (W.int 1); gives e
  if? insert then (then! W.call "_._flush()" [self]; then! W.setattr "_last" self e; get_ l := "_elem" self; if? l then ToOpenIs W h self e s go else go s) else gives e
theorem handleSingle_only : Only (fun a s R => HandleSingleIs W a s (Ret R) (Err R)) (handleSingle W) := by same_e HandleSingleIs handleSingle [toOpen]

/-! ### XMLParser -/

/-- `xml.parsers.expat`, after an ImportError of that `pyexpat`, and after an ImportError of that too an ImportError with this text -/
def ImportExpatIs (h : O → U → Prop) (s : U) (k : O → U → Prop) : Prop :=
  Go (Exc W "ImportError" (fun _ s => Go (Exc W "ImportError" (fun _ s => raises "ImportError" (cs "No module named expat; use SimpleXMLTreeBuilder instead")) h) (W.call "import pyexpat as expat" []) s k) h) (W.call "from xml.parsers import expat" []) s k
theorem importExpat_is {h : O → U → Prop} {s : U} {k : O → U → Prop} : Tries (importExpat W s) k h ↔ ImportExpatIs W h s k := by unfold importExpat ImportExpatIs; push_e []
/-- If the target has the attribute `n`, the handler `x` of the expat parser becomes the attribute `m` of `o`. -/
def HookIs (h : O → U → Prop) (target parser o : O) (n x m : String) (s : U) (k : U → Prop) : Prop :=
  Go h (W.test s!"hasattr(_, '{n}')" [target]) s fun b s => if b = true then Go h (W.attr m o) s fun f s => Go h (W.setattr x parser f) s fun _ s => k s else k s
theorem hook_is {h : O → U → Prop} {t p o : O} {n x m : String} {s : U} {k : Unit → U → Prop} : Tries (hook W t p o (n, x, m) s) k h ↔ HookIs W h t p o n x m s (k ()) := by unfold hook HookIs; push_e []
/-- The parser and the target are kept under two names each, the exception class of expat in `_error`, a new dict in `_names`; the default handler is `_default`. -/
def SetOwnIs (h : O → U → Prop) (self x p t : O) (s : U) (k : Unit → U → Prop) : Prop :=
  then! W.setattr "parser" self p; then! W.setattr "_parser" self p; then! W.setattr "target" self t; then! W.setattr "_target" self t;
  get_ e := "error" x; then! W.setattr "_error" self e; after d := W.call "{}" []; then! W.setattr "_names" self d; get_ f := "_default" self; then! W.setattr "DefaultHandlerExpand" p f; gives ()
theorem setOwn_is {h : O → U → Prop} {x e p t : O} {s : U} {k : Unit → U → Prop} : Tries (setOwn W x e p t s) k h ↔ SetOwnIs W h x e p t s k := by unfold setOwn SetOwnIs; push_e []
/-- The handlers for elements and namespaces are methods of the parser, those for data, comments and processing instructions the methods of the target itself, each only if the target has the attribute. -/
def SetHooksIs (h : O → U → Prop) (self p t : O) (s : U) (k : Unit → U → Prop) : Prop :=
  HookIs W h t p self "start" "StartElementHandler" "_start" s fun s => HookIs W h t p self "end" "EndElementHandler" "_end" s fun s =>
  HookIs W h t p self "start_ns" "StartNamespaceDeclHandler" "_start_ns" s fun s => HookIs W h t p self "end_ns" "EndNamespaceDeclHandler" "_end_ns" s fun s =>
  HookIs W h t p t "data" "CharacterDataHandler" "data" s fun s => HookIs W h t p t "comment" "CommentHandler" "comment" s fun s => HookIs W h t p t "pi" "ProcessingInstructionHandler" "pi" s fun s => gives ()
theorem setHooks_is {h : O → U → Prop} {x p t : O} {s : U} {k : Unit → U → Prop} : Tries (setHooks W x p t s) k h ↔ SetHooksIs W h x p t s k := by
  unfold setHooks SetHooksIs; simp only [tries_bind, hook_is]
/-- The handler for the doctype is `_start_doctype`. Text is buffered and attributes come as a list. `entity` is a new dict; `version` is set unless that gives an AttributeError. -/
def SetRestIs (h : O → U → Prop) (self x p : O) (s : U) (k : Unit → U → Prop) : Prop :=
  get_ f := "_start_doctype" self; then! W.setattr "StartDoctypeDeclHandler" p f; then! W.setattr "buffer_text" p (W.int 1); then! W.setattr "ordered_attributes" p (W.int 1);
  after d := W.call "{}" []; then! W.setattr "entity" self d;
  let g := Exc W "AttributeError" (fun _ s => gives ()) h
  Go g (W.attr "version_info" x) s fun v s => Go g (W.call "_ % _" [W.s "Expat %d.%d.%d", v]) s fun v s => Go g (W.setattr "version" self v) s fun _ s => gives ()
theorem setRest_is {h : O → U → Prop} {x e p : O} {s : U} {k : Unit → U → Prop} : Tries (setRest W x e p s) k h ↔ SetRestIs W h x e p s k := by unfold setRest SetRestIs; push_e []
/-- Expat is imported as ImportExpatIs says and makes a parser for the encoding, None if left out, with `}` between URI and name. The target is a new TreeBuilder for None. Then the attributes, the handlers and the rest are set as SetOwnIs, SetHooksIs and SetRestIs say. -/
def ParserInitIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, target, encoding) := a
  ImportExpatIs W h s fun x s => after p := W.call "_.ParserCreate(_, _)" [x, encoding.getD W.none, W.s "}"];
  let go (t : O) (s : U) : Prop := SetOwnIs W h self x p t s fun _ s => SetHooksIs W h self p t s fun _ s => SetRestIs W h self x p s k
  if W.isNone (target.getD W.none) = true then (after t := W.call "TreeBuilder()" []; go t s) else go (target.getD W.none) s
theorem parserInit_only : Only (fun a s R => ParserInitIs W a s (Ret R) (Err R)) (parserInit W) := by same_e ParserInitIs parserInit [importExpat_is, setOwn_is, setHooks_is, setRest_is]
/-- One name of an event. `start`, `end`, `comment` and `pi` set the handler of expat to a function that reports; for `start-ns` and `end-ns` it depends on whether the target has `start_ns` or `end_ns` now. The function takes the name and `append`, and the method of the parser or the parser itself. `start` also asks for attributes as a list. Any other name gives a
ValueError with its repr; what was set before stays. -/
def SetEventIs (h : O → U → Prop) (self p ap name : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let set (x : String) (f : O) (s : U) : Prop := Go h (W.setattr x p f) s k
  let bound (x f m : String) (s : U) : Prop := Go h (W.attr m self) s fun g s => set x (W.clo f [name, ap, g]) s
  let ns (x f m own : String) (s : U) : Prop := get_ t := "target" self; Go h (W.test s!"hasattr(_, '{own}')" [t]) s fun b s => if b = true then bound x f m s else set x (W.clo (f ++ " alone") [name, ap]) s
  ift (W.test "_ == _" [name, W.s "start"]) then (then! W.setattr "ordered_attributes" p (W.int 1); bound "StartElementHandler" "start" "_start" s) else
  ift (W.test "_ == _" [name, W.s "end"]) then bound "EndElementHandler" "end" "_end" s else
  ift (W.test "_ == _" [name, W.s "start-ns"]) then ns "StartNamespaceDeclHandler" "start-ns" "_start_ns" "start_ns" s else
  ift (W.test "_ == _" [name, W.s "end-ns"]) then ns "EndNamespaceDeclHandler" "end-ns" "_end_ns" "end_ns" s else
  ift (W.test "_ == _" [name, W.s "comment"]) then set "CommentHandler" (W.clo "comment" [name, ap, self]) s else
  ift (W.test "_ == _" [name, W.s "pi"]) then set "ProcessingInstructionHandler" (W.clo "pi" [name, ap, self]) s else RaiseF W h "ValueError" "unknown event %r" name s
theorem setEvent_is {h : O → U → Prop} {x p a n : O} {s : U} {k : Unit → U → Prop} : Tries (setEvent W x p a n s) k h ↔ SetEventIs W h x p a n s k := by unfold setEvent SetEventIs; push_e []; rfl
/-- Each name of the list is handled in turn, as SetEventIs says, with the expat parser and `append` of the queue, which are asked for once. -/
def SetEventsIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, queue, events) := a; get_ p := "_parser" self; get_ ap := "append" queue; Over W h n events () (fun _ x s k => SetEventIs W h self p ap x s k) s k
theorem setEvents_only (n : Nat) : Only (fun a s R => SetEventsIs W n a s (Ret R) (Err R)) (setEvents W n) := by same_e SetEventsIs setEvents [setEvent_is]
/-- The pair of the event and `x` goes to `append`. -/
abbrev ReportIs (h : O → U → Prop) (ap ev x : O) (s : U) (k : Unit → U → Prop) : Prop := Go h (W.call "_(_)" [ap, W.tup [ev, x]]) s fun _ s => k () s
/-- The handlers: what the method gives for the arguments of expat is reported, after the call. -/
def OnStartIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (tag, attrib, ev, ap, f) := a; after x := W.call "_(_, _)" [f, tag, attrib]; ReportIs W h ap ev x s k
theorem onStart_only : Only (fun a s R => OnStartIs W a s (Ret R) (Err R)) (onStart W) := by same_e OnStartIs onStart [report]
def OnEndIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (tag, ev, ap, f) := a; after x := W.call "_(_)" [f, tag]; ReportIs W h ap ev x s k
theorem onEnd_only : Only (fun a s R => OnEndIs W a s (Ret R) (Err R)) (onEnd W) := by same_e OnEndIs onEnd [report]
theorem onStartNs_only : Only (fun a s R => OnStartIs W a s (Ret R) (Err R)) (onStartNs W) := by same_e OnStartIs onStartNs [report]
/-- Without `start_ns` of the target the pair of prefix and URI is reported, each `''` if it is false. -/
def OnStartNs0Is (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (pre, uri, ev, ap) := a; OrElse W h pre (W.s "") s fun x s => OrElse W h uri (W.s "") s fun y s => ReportIs W h ap ev (W.tup [x, y]) s k
theorem onStartNs0_only : Only (fun a s R => OnStartNs0Is W a s (Ret R) (Err R)) (onStartNs0 W) := by same_e OnStartNs0Is onStartNs0 [report, orElse_is]
/-- Without `end_ns` of the target None is reported. -/
def OnEndNs0Is (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (_, ev, ap) := a; ReportIs W h ap ev W.none s k
theorem onEndNs0_only : Only (fun a s R => OnEndNs0Is W a s (Ret R) (Err R)) (onEndNs0 W) := by same_e OnEndNs0Is onEndNs0 [report]
/-- What `comment` or `pi` of the target, asked for now, gives is reported. -/
def OnCommentIs (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (text, ev, ap, self) := a; get_ t := "target" self; after x := W.call "_.comment(_)" [t, text]; ReportIs W h ap ev x s k
theorem onComment_only : Only (fun a s R => OnCommentIs W a s (Ret R) (Err R)) (onComment W) := by same_e OnCommentIs onComment [report]
def OnPiIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := let (target, data, ev, ap, self) := a; get_ t := "target" self; after x := W.call "_.pi(_, _)" [t, target, data]; ReportIs W h ap ev x s k
theorem onPi_only : Only (fun a s R => OnPiIs W a s (Ret R) (Err R)) (onPi W) := by same_e OnPiIs onPi [report]
/-- Always an exception: a ParseError made from the one of expat, with its `code`, and with the pair of its `lineno` and `offset` as `position` -/
def RaiseErrorIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let e := W.exc "ParseError" [a.2]
  get_ c := "code" a.2; then! W.setattr "code" e c; get_ l := "lineno" a.2; get_ o := "offset" a.2; then! W.setattr "position" e (W.tup [l, o]); h e s
theorem raiseError_only : Only (fun a s R => RaiseErrorIs W a s (Ret R) (Err R)) (raiseError W) := by same_e RaiseErrorIs raiseError []
/-- What `_names` has for the key. After a KeyError of that: the key, with a `{` before it if a `}` is in it, which is then kept in `_names`. -/
def FixNameIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, key) := a
  let keep (n : O) (s : U) : Prop := get_ d := "_names" self; then! W.call "_[_] = _" [d, key, n]; gives n
  let g := Exc W "KeyError" (fun _ s => IsIn W h (W.s "}") key s fun b s => if b = true then Add W h (W.s "{") key s keep else keep key s) h
  Go g (W.attr "_names" self) s fun d s => Go g (W.call "_[_]" [d, key]) s k
theorem fixName_only : Only (fun a s R => FixNameIs W a s (Ret R) (Err R)) (fixName W) := by same_e FixNameIs fixName []
/-- What `start_ns` of the target gives for the prefix and the URI, each `''` if it is false -/
def StartNsIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, pre, uri) := a; get_ t := "target" self; OrElse W h pre (W.s "") s fun x s => OrElse W h uri (W.s "") s fun y s => Go h (W.call "_.start_ns(_, _)" [t, x, y]) s k
theorem startNs_only : Only (fun a s R => StartNsIs W a s (Ret R) (Err R)) (startNs W) := by same_e StartNsIs startNs [orElse_is]
/-- What `end_ns` of the target gives for the prefix, `''` if it is false -/
def EndNsIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ t := "target" a.1; OrElse W h a.2 (W.s "") s fun x s => Go h (W.call "_.end_ns(_)" [t, x]) s k
theorem endNs_only : Only (fun a s R => EndNsIs W a s (Ret R) (Err R)) (endNs W) := by same_e EndNsIs endNs [orElse_is]
theorem each_is {β γ : Type} {body : β → γ → M U O β} {h : O → U → Prop} (l : List γ) (b : β) (s : U) (k : β → U → Prop) : Tries (eachX body l b s) k h ↔ Each (fun b x s k => Tries (body b x s) k h) l b s k := (each_iff (fun _ _ _ _ => Iff.rfl) l b s k).symm
/-- The tag through `_fixname`; a new dict; for a true list of `n` items and each `i` from 0 below half of `n`, rounded up: the item `2i + 1`, then the item `2i` through `_fixname`, and the first stored under the second, so of two equal names the last one counts; and `start` of the target is called with the tag and the dict. Its result is the result. -/
def ParserStartIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, tag, l) := a
  get_ fix := "_fixname" self; after tag := W.call "_(_)" [fix, tag]; after d := W.call "{}" [];
  let go (s : U) : Prop := get_ t := "target" self; Go h (W.call "_.start(_, _)" [t, tag, d]) s k
  if? l then (after n := W.num "len(_)" [l]; Each (fun (_ : Unit) (i : Nat) s k =>
      Idx W h l (W.int (2 * (i : Int) + 1)) s fun v s => Idx W h l (W.int (2 * (i : Int))) s fun x s => after x := W.call "_(_)" [fix, x]; then! W.call "_[_] = _" [d, x, v]; gives ()) (List.range ((n.toNat + 1) / 2)) () s fun _ s => go s) else go s
theorem parserStart_only : Only (fun a s R => ParserStartIs W a s (Ret R) (Err R)) (parserStart W) := by same_e ParserStartIs parserStart [each_is]
/-- What `end` of the target gives for the tag through `_fixname` -/
def ParserEndIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ t := "target" a.1; after x := W.call "_._fixname(_)" [a.1, a.2]; Go h (W.call "_.end(_)" [t, x]) s k
theorem parserEnd_only : Only (fun a s R => ParserEndIs W a s (Ret R) (Err R)) (parserEnd W) := by same_e ParserEndIs parserEnd []
/-- An attribute of the expat parser, asked for now -/
abbrev ExpatAttr (h : O → U → Prop) (self : O) (n : String) (s : U) (k : O → U → Prop) : Prop := get_ p := "parser" self; Go h (W.attr n p) s k
/-- An error of expat `undefined entity <text>: line <l>, column <c>` with the place of the parser, the code 11, and `lineno` and `offset` of the place, asked for again, is raised. -/
abbrev UndefinedIs (h : O → U → Prop) (self text : O) (s : U) : Prop :=
  after x := W.call "from xml.parsers import expat" []; ExpatAttr W h self "ErrorLineNumber" s fun l s => ExpatAttr W h self "ErrorColumnNumber" s fun c s =>
  after m := W.call "_ % _" [W.s "undefined entity %s: line %d, column %d", W.tup [text, l, c]]; after e := W.call "_.error(_)" [x, m]; then! W.setattr "code" e (W.int 11);
  ExpatAttr W h self "ErrorLineNumber" s fun l s => then! W.setattr "lineno" e l; ExpatAttr W h self "ErrorColumnNumber" s fun c s => then! W.setattr "offset" e c; h e s
/-- Only text whose first unit is `&` matters, so a doctype, a comment or a CDATA mark that comes here does nothing. Nothing either for a target without `data` (an AttributeError). Else what `entity` has for the name without `&` and `;` goes to `data`; a KeyError of any of that, one of `data` too, becomes the error that UndefinedIs says. -/
def ParserDefaultIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, text) := a
  after c := W.call "_[:1]" [text]; ift (W.test "_ == _" [c, W.s "&"]) then
    (let none_ := Exc W "AttributeError" (fun _ s => gives ()) h
     Go none_ (W.attr "target" self) s fun t s => Go none_ (W.attr "data" t) s fun f s =>
     let g := Exc W "KeyError" (fun _ s => UndefinedIs W h self text s) h
     Go g (W.attr "entity" self) s fun d s => Go g (W.call "_[1:-1]" [text]) s fun n s => Go g (W.call "_[_]" [d, n]) s fun v s => Go g (W.call "_(_)" [f, v]) s fun _ s => gives ())
  else gives ()
theorem parserDefault_only : Only (fun a s R => ParserDefaultIs W a s (Ret R) (Err R)) (parserDefault W) := by same_e ParserDefaultIs parserDefault [undefinedEntity, expatAttr]
/-- `doctype` of the target, if it has it, is called with the name, the public id and the system id, in this order (expat gives the system id first). Else, if the parser itself has `doctype`, a RuntimeWarning that it is ignored. Whether there is an internal subset is not looked at. -/
def StartDoctypeIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, name, system, pubid, _) := a
  get_ t := "target" self; ift (W.test "hasattr(_, 'doctype')" [t]) then (get_ t := "target" self; then! W.call "_.doctype(_, _, _)" [t, name, pubid, system]; gives ()) else
  ift (W.test "hasattr(_, 'doctype')" [self]) then (then! W.call "warnings.warn(_, _)" [W.s "The doctype() method of XMLParser is ignored.  Define doctype() method on the TreeBuilder target.", W.glob "RuntimeWarning"]; gives ()) else gives ()
theorem startDoctype_only : Only (fun a s R => StartDoctypeIs W a s (Ret R) (Err R)) (startDoctype W) := by same_e StartDoctypeIs startDoctype []
/-- Where an exception goes: `_error` is asked for; if the exception is of that class `_raiseerror` is called with it, and if that comes back `k` follows; any other goes to `h`. -/
abbrev Expat (h : O → U → Prop) (self : O) (k : U → Prop) : O → U → Prop := fun e s => get_ c := "_error" self; ift (W.test "except _" [e, c]) then (then! W.call "_._raiseerror(_)" [self, e]; k s) else h e s
theorem expatErrors_is {h : O → U → Prop} {x : O} {m : M U O Unit} {s : U} {k : Unit → U → Prop} : Tries (expatErrors W x m s) k h ↔ Tries (m s) k (Expat W h x (k ())) := by unfold expatErrors; push_e []
/-- `Parse(data, False)` of the expat parser; its exceptions go as Expat says. -/
def ParserFeedIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let g := Expat W h a.1 fun s => gives (); Go g (W.attr "parser" a.1) s fun p s => Go g (W.call "_.Parse(_, _)" [p, a.2, W.bool false]) s fun _ s => gives ()
theorem parserFeed_only : Only (fun a s R => ParserFeedIs W a s (Ret R) (Err R)) (parserFeed W) := by same_e ParserFeedIs parserFeed [expatErrors_is]
/-- `Parse(b"", True)`; its exceptions go as Expat says, and then nothing else happens, unless `_raiseerror` comes back. Then `close` of the target gives the result, None for a target without it (an AttributeError of the look, not of the call). In each outcome of that the four attributes `parser`, `_parser`, `target` and `_target` are deleted, in this order. -/
def ParserCloseIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let fin (s : U) (k : U → Prop) : Prop := then! W.call "del _.parser" [self]; then! W.call "del _._parser" [self]; then! W.call "del _.target" [self]; then! W.call "del _._target" [self]; k s
  let rest (s : U) : Prop :=
    let g (e : O) (s : U) : Prop := fin s fun s => h e s
    let miss := Exc W "AttributeError" (fun _ s => fin s fun s => gives W.none) g
    Go miss (W.attr "target" self) s fun t s => Go miss (W.attr "close" t) s fun f s => Go g (W.call "_()" [f]) s fun r s => fin s fun s => gives r
  let g := Expat W h self rest
  Go g (W.attr "parser" self) s fun p s => Go g (W.call "_.Parse(_, _)" [p, W.glob "b''", W.bool true]) s fun _ s => rest s
theorem parserClose_only : Only (fun a s R => ParserCloseIs W a s (Ret R) (Err R)) (parserClose W) := by same_e ParserCloseIs parserClose [expatErrors_is]
/-- Whether expat may put off a token is asked for, switched off, and what it has is parsed by `Parse(b"", False)`; exceptions of these two go as Expat says; in each outcome the switch is set to what it was. -/
def ParserFlushIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  get_ p := "parser" self; after was := W.call "_.GetReparseDeferralEnabled()" [p];
  let fin (s : U) (k : U → Prop) : Prop := get_ p := "parser" self; then! W.call "_.SetReparseDeferralEnabled(_)" [p, was]; k s
  let out (e : O) (s : U) : Prop := fin s fun s => h e s
  let g := Expat W out self fun s => fin s fun s => gives ()
  Go g (W.attr "parser" self) s fun p s => Go g (W.call "_.SetReparseDeferralEnabled(_)" [p, W.bool false]) s fun _ s =>
  Go g (W.attr "parser" self) s fun p s => Go g (W.call "_.Parse(_, _)" [p, W.glob "b''", W.bool false]) s fun _ s => fin s fun s => gives ()
theorem parserFlush_only : Only (fun a s R => ParserFlushIs W a s (Ret R) (Err R)) (parserFlush W) := by same_e ParserFlushIs parserFlush [expatErrors_is]
end
end PyLean.TextLibs.Et
