import PyLean.TextLibs.Et.Write

/-! What the methods of ElementTree, the serializers with their helpers, tostring, tostringlist, dump and indent do: every step in its order, with its arguments, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (failF Now)
open PyLean.TextLibs.Op (fmt over Over RaiseF OneOf over_is)
open PyLean.CoreLibs.Cli (Tries cs tries_congr raise tryX)

section
variable {U O : Type} (W : World U O)

/-! ### ElementTree -/

/-- An element that is not None and that iselement refuses gives a TypeError with the name of its type, and nothing is set. Else `_root` becomes the element, or None, and then `parse` of the tree is called with the file, if that is true. -/
def TreeInitIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, element, file) := a
  let x := element.getD W.none; let f := file.getD W.none
  let go (s : U) : Prop := then! W.setattr "_root" self x; if? f then (then! W.call "_.parse(_)" [self, f]; gives ()) else gives ()
  if W.isNone x = true then go s else after b := W.test "iselement(_)" [x]; if b = false then NotElem W h x s else go s
theorem treeInit_only : Only (fun a s R => TreeInitIs W a s (Ret R) (Err R)) (treeInit W) := by same_e TreeInitIs treeInit []
/-- The attribute `_root` -/
def GetRootIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.attr "_root" self) s k
theorem getRoot_only : Only (fun a s R => GetRootIs W a s (Ret R) (Err R)) (getRoot W) := by same_e GetRootIs getRoot []
/-- An object that iselement refuses, None too, gives a TypeError with the name of its type; else it becomes `_root`. -/
def SetRootIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "iselement(_)" [a.2]; if b = false then NotElem W h a.2 s else (then! W.setattr "_root" a.1 a.2; gives ())
theorem setRoot_only : Only (fun a s R => SetRootIs W a s (Ret R) (Err R)) (setRoot W) := by same_e SetRootIs setRoot []
/-- Again and again 65536 units are read from the source and fed to the parser, until what is read is false; that is not fed. -/
def FeedAllIs (h : O → U → Prop) (n : Nat) (source parser : O) (s : U) (k : Unit → U → Prop) : Prop :=
  While W h (fun (_ : Unit) s k => after d := W.call "_.read(_)" [source, W.int 65536]; if? d then (then! W.call "_.feed(_)" [parser, d]; gives (.inl ())) else gives (.inr ())) n () s k
theorem feedAll_is {h : O → U → Prop} {n : Nat} {x p : O} {s : U} {k : Unit → U → Prop} : Tries (feedAll W n x p s) k h ↔ FeedAllIs W h n x p s k := by unfold feedAll FeedAllIs; push_e []
/-- An object without `read` is opened by `open(source, "rb")`, and that file, no other, is closed in each outcome after it is open. Without a parser a new XMLParser is made; if it has `_parse_whole`, that gets the source and gives the root. In all other cases the parser is fed with all that the source gives, in pieces, and its `close`
gives the root. The root is stored in `_root`, and `_root`, asked for again, is the result. If something raises before that, `_root` stays. -/
def TreeParseIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, source, parser) := a
  let parser := parser.getD W.none
  let body (source : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
    let keep (r : O) (s : U) : Prop := then! W.setattr "_root" self r; Go h (W.attr "_root" self) s k
    let feed (p : O) (s : U) : Prop := FeedAllIs W h n source p s fun _ s => after r := W.call "_.close()" [p]; keep r s
    if W.isNone parser = true then
      after p := W.call "XMLParser()" []; ift (W.test "hasattr(_, '_parse_whole')" [p]) then (after r := W.call "_._parse_whole(_)" [p, source]; keep r s) else feed p s
    else feed parser s
  ift (W.test "hasattr(_, 'read')" [source]) then body source s k h else
    (after f := W.call "open(_, _)" [source, W.s "rb"]; body f s (fun r s => then! W.call "_.close()" [f]; gives r) fun e s => then! W.call "_.close()" [f]; h e s)
theorem treeParse_only (n : Nat) : Only (fun a s R => TreeParseIs W n a s (Ret R) (Err R)) (treeParse W n) := by same_e TreeParseIs treeParse [feedAll_is]
/-- What `iter` of the root gives for the tag, None if it is left out -/
def TreeIterIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ r := "_root" a.1; Go h (W.call "_.iter(_)" [r, a.2.getD W.none]) s k
theorem treeIter_only : Only (fun a s R => TreeIterIs W a s (Ret R) (Err R)) (treeIter W) := by same_e TreeIterIs treeIter []
/-- A path whose first unit is `/` gets a dot before it, and a FutureWarning with this text and the repr of the new path is given for the caller's line; any other path stays as it is, without a warning. -/
def DotPathIs (h : O → U → Prop) (path : O) (s : U) (k : O → U → Prop) : Prop :=
  after c := W.call "_[:1]" [path]; ift (W.test "_ == _" [c, W.s "/"]) then
    (Add W h (W.s ".") path s fun p s =>
      after m := W.call "_ % _" [W.s "This search is broken in 1.3 and earlier, and will be fixed in a future version.  If you rely on the current behaviour, change it to %r", p];
      then! W.call "warnings.warn(_, _, stacklevel=_)" [m, W.glob "FutureWarning", W.int 2]; gives p)
  else gives path
theorem dotPath_is {h : O → U → Prop} {p : O} {s : U} {k : O → U → Prop} : Tries (dotPath W p s) k h ↔ DotPathIs W h p s k := by unfold dotPath DotPathIs; push_e []
/-- The path is made to begin with `./` as DotPathIs says; then the method of the root with this name is called with it and the namespaces, None if they are left out, and its result is the result. The root None is not looked for. -/
def TreePathIs (name : String) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, path, ns) := a; DotPathIs W h path s fun p s => get_ r := "_root" self; Go h (W.call name [r, p, ns.getD W.none]) s k
theorem treePath_only (name : String) : Only (fun a s R => TreePathIs W name a s (Ret R) (Err R)) (treePath W name) := by same_e TreePathIs treePath [dotPath_is]
theorem treeFind_only : Only (fun a s R => TreePathIs W "_.find(_, _)" a s (Ret R) (Err R)) (treeFind W) := treePath_only W _
theorem treeFindall_only : Only (fun a s R => TreePathIs W "_.findall(_, _)" a s (Ret R) (Err R)) (treeFindall W) := treePath_only W _
theorem treeIterfind_only : Only (fun a s R => TreePathIs W "_.iterfind(_, _)" a s (Ret R) (Err R)) (treeIterfind W) := treePath_only W _
/-- The same for `findtext`, with the default before the namespaces -/
def TreeFindtextIs (a : O × O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, path, dflt, ns) := a; DotPathIs W h path s fun p s => get_ r := "_root" self; Go h (W.call "_.findtext(_, _, _)" [r, p, dflt.getD W.none, ns.getD W.none]) s k
theorem treeFindtext_only : Only (fun a s R => TreeFindtextIs W a s (Ret R) (Err R)) (treeFindtext W) := by same_e TreeFindtextIs treeFindtext [dotPath_is]
/-- A declaration is written only for the method `xml`: always for a true `xml_declaration`; never for a false one that is not None; for None if the encoding in small letters is not `unicode` and the declared one in small letters is neither `utf-8` nor `us-ascii`. -/
def WantsDeclIs (h : O → U → Prop) (method decl encoding declared : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after b := W.test "_ == _" [method, W.s "xml"]; if b = false then gives false else
  if? decl then gives true else if W.isNone decl = false then gives false else
  after e := W.call "_.lower()" [encoding]; after b := W.test "_ != _" [e, W.s "unicode"]; if b = false then gives false else
  after d := W.call "_.lower()" [declared]; OneOf W h d ["utf-8", "us-ascii"] s fun b s => gives (!b)
theorem wantsDecl_is {h : O → U → Prop} {m d e x : O} {s : U} {k : Bool → U → Prop} : Tries (wantsDecl W m d e x s) k h ↔ WantsDeclIs W h m d e x s k := by
  unfold wantsDecl WantsDeclIs; push_e []
/-- `xml` for a false method; a true one that is no key of `_serialize` gives a ValueError with its repr; any other stays. -/
def MethodIs (h : O → U → Prop) (method : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth method; if b = false then gives (W.s "xml") else after b := W.test "_ in _serialize" [method]; if b = false then RaiseF W h "ValueError" "unknown method %r" method s else gives method
theorem methodOf_is {h : O → U → Prop} {m : O} {s : U} {k : O → U → Prop} : Tries (methodOf W m s) k h ↔ MethodIs W h m s k := by unfold methodOf MethodIs; push_e []
/-- A true encoding stays; a false one becomes `utf-8` for the method `c14n` and `us-ascii` for the others. -/
def EncodingIs (h : O → U → Prop) (method encoding : O) (s : U) (k : O → U → Prop) : Prop :=
  if? encoding then gives encoding else ift (W.test "_ == _" [method, W.s "c14n"]) then gives (W.s "utf-8") else gives (W.s "us-ascii")
theorem encodingOf_is {h : O → U → Prop} {m e : O} {s : U} {k : O → U → Prop} : Tries (encodingOf W m e s) k h ↔ EncodingIs W h m e s k := by unfold encodingOf EncodingIs; push_e []
/-- TypeError for a root that is None. The method is `xml` if it is false; a true one that is no key of `_serialize` gives a ValueError with its repr. A false encoding becomes `utf-8` for the method `c14n` and `us-ascii` for the others. All this comes before the file is touched. Then `_get_writer` gives the function `write` and the encoding to
declare, and its `__exit__` is called in each outcome of the rest: the declaration, as WantsDeclIs says; for the method `text` `_serialize_text` with the root; for any other `_namespaces` of the root and the default namespace, and the function of `_serialize` for the method with the root, the two dicts and `short_empty_elements`, as it
was given (True if it is left out). -/
def TreeWriteIs (a : O × O × WriteArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, file, a) := a
  get_ r := "_root" self; if W.isNone r = true then raises "TypeError" (cs "ElementTree not initialized") else
  MethodIs W h (a.method.getD W.none) s fun method s => EncodingIs W h method (a.encoding.getD W.none) s fun encoding s =>
  after w := W.call "_get_writer(_, _)" [file, encoding];
  Within W h w s k fun x s k h =>
    Go h (W.pair x) s fun x s =>
    let body (s : U) : Prop :=
      ift (W.test "_ == _" [method, W.s "text"]) then (get_ r := "_root" self; then! W.call "_serialize_text(_, _)" [x.1, r]; gives ()) else
        (get_ r := "_root" self; after p := W.call "_namespaces(_, _)" [r, a.dflt.getD W.none]; Go h (W.pair p) s fun q s =>
         after f := W.call "_serialize[_]" [method]; get_ r := "_root" self; then! W.call "_(_, _, _, _, short_empty_elements=_)" [f, x.1, r, q.1, q.2, a.short.getD (W.bool true)]; gives ())
    WantsDeclIs W h method (a.decl.getD W.none) encoding x.2 s fun b s => if b = true then (after t := W.text x.2; Put W h x.1 (W.str (cs "<?xml version='1.0' encoding='" ++ t ++ cs "'?>\n")) s fun s => body s) else body s
theorem treeWrite_only : Only (fun a s R => TreeWriteIs W a s (Ret R) (Err R)) (treeWrite W) := by same_e TreeWriteIs treeWrite [wantsDecl_is, methodOf_is, encodingOf_is]
/-- What `write` of the tree gives for the file and the method `c14n` -/
def WriteC14nIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.write(_, method=_)" [a.1, a.2, W.s "c14n"]) s k
theorem writeC14n_only : Only (fun a s R => WriteC14nIs W a s (Ret R) (Err R)) (writeC14n W) := by same_e WriteC14nIs writeC14n []

/-! ### Serialization -/

/-- The pair of the `write` of the file and the encoding is yielded. -/
abbrev YieldWriter (h : O → U → Prop) (file encoding : O) (s : U) (k : Unit → U → Prop) : Prop := get_ w := "write" file; Yield W h (W.tup [w, encoding]) s fun s => gives ()
/-- A BufferedIOBase itself; for a RawIOBase a new BufferedWriter of it, whose `detach` is put on the stack; for any other object a new BufferedIOBase whose `writable` gives True and whose `write` is that of the object, with its `seekable` and `tell` if it has them: an AttributeError of these, and no other exception, is ignored. -/
def BinaryFileIs (h : O → U → Prop) (f write stack : O) (s : U) (k : O → U → Prop) : Prop :=
  ift (W.test "isinstance(_, io.BufferedIOBase)" [f]) then gives f else
  ift (W.test "isinstance(_, io.RawIOBase)" [f]) then (after b := W.call "io.BufferedWriter(_)" [f]; get_ d := "detach" b; then! W.call "_.callback(_)" [stack, d]; gives b) else
    (after b := W.call "io.BufferedIOBase()" []; then! W.setattr "writable" b (W.glob "lambda: True"); then! W.setattr "write" b write;
     let g := Exc W "AttributeError" (fun _ s => gives b) h
     Go g (W.attr "seekable" f) s fun x s => Go g (W.setattr "seekable" b x) s fun _ s => Go g (W.attr "tell" f) s fun x s => Go g (W.setattr "tell" b x) s fun _ s => gives b)
theorem binaryFile_is {h : O → U → Prop} {f w t : O} {s : U} {k : O → U → Prop} : Tries (binaryFile W f w t s) k h ↔ BinaryFileIs W h f w t s k := by unfold binaryFile BinaryFileIs; push_e []
/-- A generator that yields once: the function that writes text, and the encoding to declare. An object without `write` is a name: it is opened for writing in the encoding, `utf-8` for `unicode` in any case of letters, with `xmlcharrefreplace`, and `__exit__` of the file is called in each outcome. For an object with `write` and the encoding
`unicode` that `write` itself is yielded, with the object's `encoding` if it has a true one, else `utf-8`. For any other encoding a TextIOWrapper over the binary file of BinaryFileIs, with the encoding, `xmlcharrefreplace` and the newline `\n`; its `detach` is put on an ExitStack, whose `__exit__` is called in each outcome. -/
def GetWriterIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (f, encoding) := a
  let name (s : U) : Prop :=
    after l := W.call "_.lower()" [encoding]; after u := W.test "_ == _" [l, W.s "unicode"];
    let e := if u = true then W.s "utf-8" else encoding
    after o := W.call "open(_, _, encoding=_, errors=_)" [f, W.s "w", e, W.s "xmlcharrefreplace"]; Within W h o s k fun file s k h => YieldWriter W h file e s k
  Go (Exc W "AttributeError" (fun _ s => name s) h) (W.attr "write" f) s fun write s =>
    after l := W.call "_.lower()" [encoding]; ift (W.test "_ == _" [l, W.s "unicode"]) then
      (after e := W.call "getattr(_, 'encoding', None)" [f]; if? e then Yield W h (W.tup [write, e]) s (fun s => gives ()) else Yield W h (W.tup [write, W.s "utf-8"]) s (fun s => gives ()))
    else
      (after o := W.call "contextlib.ExitStack()" []; Within W h o s k fun stack s k h => BinaryFileIs W h f write stack s fun b s =>
       after t := W.call "io.TextIOWrapper(_, encoding=_, errors=_, newline=_)" [b, encoding, W.s "xmlcharrefreplace", W.s "\n"]; get_ d := "detach" t; then! W.call "_.callback(_)" [stack, d]; YieldWriter W h t encoding s k)
theorem getWriter_only : Only (fun a s R => GetWriterIs W a s (Ret R) (Err R)) (getWriter W) := by
  same_e GetWriterIs getWriter [binaryFile_is, yieldWriter]
  refine tries_congr (fun w s => ?_) (fun e s => ?_)
  · refine tries_congr (fun l s => tries_congr (fun b s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    split
    · refine tries_congr (fun e s => tries_congr (fun b s => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
      cases b <;> rfl
    · rfl
  · rfl
/-- The prefix that `namespaces` has for the URI. If it has none: that of `_namespace_map`, or if that has none either `ns` and the number of namespaces so far; it is put into `namespaces`, unless it is `xml`. -/
def PrefixIs (h : O → U → Prop) (namespaces uri : O) (s : U) (k : O → U → Prop) : Prop :=
  after p := W.call "_.get(_)" [namespaces, uri]; if W.isNone p = false then gives p else
  let keep (p : O) (s : U) : Prop := ift (W.test "_ != _" [p, W.s "xml"]) then (then! W.call "_[_] = _" [namespaces, uri, p]; gives p) else gives p
  after p := W.call "_.get(_)" [W.glob "_namespace_map", uri];
  if W.isNone p = true then (after n := W.num "len(_)" [namespaces]; after p := W.call "_ % _" [W.s "ns%d", W.int n]; keep p s) else keep p s
theorem prefixOf_is {h : O → U → Prop} {n u : O} {s : U} {k : O → U → Prop} : Tries (prefixOf W n u s) k h ↔ PrefixIs W h n u s k := by unfold prefixOf PrefixIs; push_e []
/-- A name that begins with `{` is cut after the brace at its last `}` into URI and local name; `qnames` gets for it `<prefix>:<local name>`, or the local name alone for an empty prefix. Any other name stands for itself, but with a true default namespace it gives a ValueError. A TypeError of any of these steps, and no other exception, goes to
`_raise_serialization_error` with the name. -/
def AddQnameIs (h0 : O → U → Prop) (qnames namespaces dflt qname : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let h := Exc W "TypeError" (fun _ s => Go h0 (W.call "_raise_serialization_error(_)" [qname]) s fun _ s => gives ()) h0
  let keep (x : O) (s : U) : Prop := then! W.call "_[_] = _" [qnames, qname, x]; gives ()
  after c := W.call "_[:1]" [qname]; ift (W.test "_ == _" [c, W.s "{"]) then
    (after r := W.call "_[1:]" [qname]; after l := W.call "_.rsplit(_, _)" [r, W.s "}", W.int 1]; Go h (W.pair l) s fun x s => PrefixIs W h namespaces x.1 s fun p s =>
     if? p then (after a := W.text p; after b := W.text x.2; keep (W.str (a ++ cs ":" ++ b)) s) else keep x.2 s)
  else if? dflt then raises "ValueError" (cs "cannot use non-qualified names with default_namespace option") else keep qname s
theorem addQname_is {h : O → U → Prop} {q n d x : O} {s : U} {k : Unit → U → Prop} : Tries (addQname W q n d x s) k h ↔ AddQnameIs W h q n d x s k := by unfold addQname AddQnameIs; push_e [prefixOf_is]
/-- A name that `qnames` does not have yet is added; `the` gives the name, once for the question and once for the addition. -/
abbrev AddNewIs (h : O → U → Prop) (q n d : O) (the : U → (O → U → Prop) → Prop) (s : U) (k : Unit → U → Prop) : Prop :=
  the s fun x s => IsIn W h x q s fun b s => if b = false then the s fun x s => AddQnameIs W h q n d x s k else gives ()
theorem addNew_is {h : O → U → Prop} {q n d : O} {x : M U O O} {s : U} {k : Unit → U → Prop} : Tries (addNew W q n d x s) k h ↔ AddNewIs W h q n d (fun s k => Tries (x s) k h) s k := by unfold addNew; push_e [addQname_is]
/-- One element. Its tag: the text of a QName or a str is added if it is new; None, Comment and ProcessingInstruction are passed over; anything else goes to `_raise_serialization_error`. Then for each attribute: the name, or the text of a QName, is added if it is new, and the text of a value that is a QName too. Last the text of the element, if
that is a QName. -/
def OneElemIs (h : O → U → Prop) (n : Nat) (q ns d e : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let new (x : O) := AddNewIs W h q ns d fun s k => k x s
  let newText (x : O) := AddNewIs W h q ns d fun s k => Go h (W.attr "text" x) s k
  let last (s : U) : Prop := get_ t := "text" e; ift (W.test "isinstance(_, QName)" [t]) then newText t s k else gives ()
  let rest (s : U) : Prop := after l := W.call "_.items()" [e]; Over W h n l () (fun _ x s k => Go h (W.pair x) s fun x s =>
    let name (y : O) (s : U) : Prop := new y s fun _ s => ift (W.test "isinstance(_, QName)" [x.2]) then newText x.2 s k else gives ()
    ift (W.test "isinstance(_, QName)" [x.1]) then (get_ y := "text" x.1; name y s) else name x.1 s) s fun _ s => last s
  get_ t := "tag" e; ift (W.test "isinstance(_, QName)" [t]) then newText t s (fun _ s => rest s) else ift (W.test "isinstance(_, str)" [t]) then new t s (fun _ s => rest s) else
    if (W.isNone t || W.same t (W.glob "Comment") || W.same t (W.glob "ProcessingInstruction")) = false then (then! W.call "_raise_serialization_error(_)" [t]; rest s) else rest s
theorem oneElem_is {h : O → U → Prop} {n : Nat} {q ns d e : O} {s : U} {k : Unit → U → Prop} : Tries (oneElem W n q ns d e s) k h ↔ OneElemIs W h n q ns d e s k := by unfold oneElem OneElemIs; push_e [addNew_is, AddNewIs]
/-- Two new dicts: `qnames`, which has None for None, and `namespaces`, which has the empty prefix for a true default namespace. Each element that `iter` of the element gives is looked through as OneElemIs says, in that order. The result is the pair of the dicts. -/
def NamespacesIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let d := a.2.getD W.none
  after q := W.call "{None: None}" []; after ns := W.call "{}" [];
  let go (s : U) : Prop := after l := W.call "_.iter()" [a.1]; Over W h n l () (fun _ e s k => OneElemIs W h n q ns d e s k) s fun _ s => gives (W.tup [q, ns])
  if? d then (then! W.call "_[_] = _" [ns, d, W.s ""]; go s) else go s
theorem namespacesOf_only (n : Nat) : Only (fun a s R => NamespacesIs W n a s (Ret R) (Err R)) (namespacesOf W n) := by same_e NamespacesIs namespacesOf [oneElem_is]
/-- For each pair of URI and prefix, sorted by the prefix: ` xmlns:<prefix>="<URI, escaped as an attribute>"`, or ` xmlns="..."` for an empty prefix, in one call of `write` -/
def WriteNsIs (h : O → U → Prop) (n : Nat) (write ns : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after l := W.call "_.items()" [ns]; after l := W.call "sorted(_, key=lambda x: x[1])" [l];
  Over W h n l () (fun _ x s k => Go h (W.pair x) s fun x s =>
    let go (p : O) (s : U) : Prop := after a := W.text p; after v := W.call "_escape_attrib(_)" [x.1]; after b := W.text v; Put W h write (W.str (cs " xmlns" ++ a ++ cs "=\"" ++ b ++ cs "\"")) s fun s => gives ()
    if? x.2 then Add W h (W.s ":") x.2 s go else go x.2 s) s k
theorem writeNs_is {h : O → U → Prop} {n : Nat} {w ns : O} {s : U} {k : Unit → U → Prop} : Tries (writeNs W n w ns s) k h ↔ WriteNsIs W h n w ns s k := by unfold writeNs WriteNsIs; push_e []
/-- The items of the element are taken as a list. Nothing is written if both the list and `namespaces` are false; else first the declarations, for true `namespaces`, and then `one` for each item. -/
def WriteAttrsIs (h : O → U → Prop) (n : Nat) (write ns e : O) (one : O → U → (Unit → U → Prop) → Prop) (s : U) (k : Unit → U → Prop) : Prop :=
  after l := W.call "_.items()" [e]; after l := W.call "list(_)" [l];
  let attrs (s : U) : Prop := Over W h n l () (fun _ x s k => one x s k) s k
  let some_ (s : U) : Prop := if? ns then WriteNsIs W h n write ns s (fun _ s => attrs s) else attrs s
  if? l then some_ s else if? ns then some_ s else gives ()
theorem writeAttrs_is {h : O → U → Prop} {n : Nat} {w ns e : O} {one : O → M U O Unit} {s : U} {k : Unit → U → Prop} :
    Tries (writeAttrs W n w ns e one s) k h ↔ WriteAttrsIs W h n w ns e (fun x s k => Tries (one x s) k h) s k := by unfold writeAttrs WriteAttrsIs; push_e [writeNs_is]
/-- A true tail is written, escaped as character data; it is asked for twice. -/
abbrev WriteTailIs (h : O → U → Prop) (write e : O) (s : U) (k : Unit → U → Prop) : Prop :=
  get_ t := "tail" e; if? t then (get_ t := "tail" e; after x := W.call "_escape_cdata(_)" [t]; Put W h write x s fun s => gives ()) else gives ()
theorem writeTail_is {h : O → U → Prop} {w e : O} {s : U} {k : Unit → U → Prop} : Tries (writeTail W w e s) k h ↔ WriteTailIs W h w e s k := by unfold writeTail; push_e []
/-- The element whose tag is the function Comment is `<!--text-->` and one whose tag is ProcessingInstruction `<?text?>`, both with the text as it is, not escaped; for any other `other` writes. In each case the tail follows. -/
def WriteNodeIs (h : O → U → Prop) (write e : O) (other : O → O → U → (Unit → U → Prop) → Prop) (s : U) (k : Unit → U → Prop) : Prop :=
  get_ tag := "tag" e; get_ text := "text" e;
  let tail (s : U) : Prop := WriteTailIs W h write e s k
  if W.same tag (W.glob "Comment") = true then (after x := W.call "_ % _" [W.s "<!--%s-->", text]; Put W h write x s tail)
  else if W.same tag (W.glob "ProcessingInstruction") = true then (after x := W.call "_ % _" [W.s "<?%s?>", text]; Put W h write x s tail)
  else other tag text s fun _ s => tail s
theorem writeNode_is {h : O → U → Prop} {w e : O} {other : O → O → M U O Unit} {s : U} {k : Unit → U → Prop} :
    Tries (writeNode W w e other s) k h ↔ WriteNodeIs W h w e (fun a b s k => Tries (other a b s) k h) s k := by unfold writeNode WriteNodeIs; push_e [writeTail_is]
/-- ` <name>="<value>"` in one call of `write`: the name from `qnames`, for a QName by its text; the value escaped as an attribute, but for a QName the name that `qnames` has for its text -/
def XmlAttrIs (h : O → U → Prop) (write q x : O) (s : U) (k : Unit → U → Prop) : Prop := Go h (W.pair x) s fun x s =>
  let out (n v : O) (s : U) : Prop := Idx W h q n s fun n s => after a := W.text n; after b := W.text v; Put W h write (W.str (cs " " ++ a ++ cs "=\"" ++ b ++ cs "\"")) s fun s => gives ()
  let value (n : O) (s : U) : Prop := ift (W.test "isinstance(_, QName)" [x.2]) then (get_ t := "text" x.2; Idx W h q t s fun v s => out n v s) else (after v := W.call "_escape_attrib(_)" [x.2]; out n v s)
  ift (W.test "isinstance(_, QName)" [x.1]) then (get_ n := "text" x.1; value n s) else value x.1 s
theorem xmlAttr_is {h : O → U → Prop} {w q x : O} {s : U} {k : Unit → U → Prop} : Tries (xmlAttr W w q x s) k h ↔ XmlAttrIs W h w q x s k := by unfold xmlAttr XmlAttrIs; push_e []
/-- `</tag>` in one call of `write` -/
abbrev WriteEndIs (h : O → U → Prop) (write tag : O) (s : U) (k : Unit → U → Prop) : Prop := Add W h (W.s "</") tag s fun x s => Add W h x (W.s ">") s fun x s => Put W h write x s fun s => gives ()
theorem writeEnd_is {h : O → U → Prop} {w t : O} {s : U} {k : Unit → U → Prop} : Tries (writeEnd W w t s) k h ↔ WriteEndIs W h w t s k := by unfold writeEnd; push_e []
/-- A true text is written, escaped as character data. -/
abbrev WriteTextIs (h : O → U → Prop) (write t : O) (s : U) (k : Unit → U → Prop) : Prop := if? t then (after x := W.call "_escape_cdata(_)" [t]; Put W h write x s fun s => gives ()) else gives ()
theorem writeText_is {h : O → U → Prop} {w t : O} {s : U} {k : Unit → U → Prop} : Tries (writeText W w t s) k h ↔ WriteTextIs W h w t s k := by unfold writeText; push_e []
/-- The tag needs an end tag: the text is true, or there is a child, or `short_empty_elements` is false; each is asked for only if those before it do not decide. -/
def IsLongIs (h : O → U → Prop) (text e short : O) (s : U) (k : Bool → U → Prop) : Prop :=
  if? text then gives true else after c := W.num "len(_)" [e]; if c ≠ 0 then gives true else after b := W.truth short; gives (!b)
theorem isLong_is {h : O → U → Prop} {t e x : O} {s : U} {k : Bool → U → Prop} : Tries (isLong W t e x s) k h ↔ IsLongIs W h t e x s k := by unfold isLong IsLongIs; push_e []
/-- Comments, processing instructions and tails are as WriteNodeIs says. The name of the tag comes from `qnames`. For the name None only the text and the children are written, without a tag and without the attributes. Else: `<name`, the declarations and attributes, and then either ` />`, if the text is false, there is no child and
`short_empty_elements` is true, or `>`, the text, the children and `</name>`. A child is written by `_serialize_xml` with None for the namespaces and the same `short_empty_elements`, so only the first element has declarations. -/
def SerializeXmlIs (n : Nat) (a : O × O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (write, e, q, ns, short, _) := a
  let kids (s : U) (k : Unit → U → Prop) : Prop := Over W h n e () (fun _ c s k => then! W.call "_serialize_xml(_, _, _, _, short_empty_elements=_)" [write, c, q, W.none, short]; gives ()) s k
  WriteNodeIs W h write e (fun tag text s k => Idx W h q tag s fun tag s =>
    if W.isNone tag = true then WriteTextIs W h write text s fun _ s => kids s k else
    Add W h (W.s "<") tag s fun x s => Put W h write x s fun s => WriteAttrsIs W h n write ns e (XmlAttrIs W h write q) s fun _ s =>
    IsLongIs W h text e short s fun long s =>
    if long = true then Put W h write (W.s ">") s fun s => WriteTextIs W h write text s fun _ s => kids s fun _ s => WriteEndIs W h write tag s k else Put W h write (W.s " />") s fun s => gives ()) s k
theorem serializeXml_only (n : Nat) : Only (fun a s R => SerializeXmlIs W n a s (Ret R) (Err R)) (serializeXml W n) := by
  same_e SerializeXmlIs serializeXml [writeNode_is, writeAttrs_is, xmlAttr_is, writeEnd_is, writeText_is, isLong_is]
/-- As in XmlAttrIs, but a value None gives the name alone, ` <name>`, and others are escaped by `_escape_attrib_html`; the name is looked up before the value is looked at. -/
def HtmlAttrIs (h : O → U → Prop) (write q x : O) (s : U) (k : Unit → U → Prop) : Prop := Go h (W.pair x) s fun x s =>
  let named (n : O) (s : U) : Prop := Idx W h q n s fun n s =>
    let out (v : O) (s : U) : Prop := after a := W.text n; after b := W.text v; Put W h write (W.str (cs " " ++ a ++ cs "=\"" ++ b ++ cs "\"")) s fun s => gives ()
    if W.isNone x.2 = true then (after t := W.call "_ % _" [W.s " %s", n]; Put W h write t s fun s => gives ()) else
    ift (W.test "isinstance(_, QName)" [x.2]) then (get_ t := "text" x.2; Idx W h q t s out) else (after v := W.call "_escape_attrib_html(_)" [x.2]; out v s)
  ift (W.test "isinstance(_, QName)" [x.1]) then (get_ n := "text" x.1; named n s) else named x.1 s
theorem htmlAttr_is {h : O → U → Prop} {w q x : O} {s : U} {k : Unit → U → Prop} : Tries (htmlAttr W w q x s) k h ↔ HtmlAttrIs W h w q x s k := by unfold htmlAttr HtmlAttrIs; push_e []
/-- As SerializeXmlIs, with these differences: every element with a name has `>`, never ` />`; a true text is written as it is, not escaped, if the name in small letters is in `_CDATA_CONTENT_ELEMENTS`; there is no end tag if it is in `HTML_EMPTY`, but text and children are written then too; attributes are as in HtmlAttrIs; a child is
written by `_serialize_html`. The keywords, so `short_empty_elements` too, are not looked at. -/
def SerializeHtmlIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (write, e, q, ns, _) := a
  let kids (s : U) (k : Unit → U → Prop) : Prop := Over W h n e () (fun _ c s k => then! W.call "_serialize_html(_, _, _, _)" [write, c, q, W.none]; gives ()) s k
  WriteNodeIs W h write e (fun tag text s k => Idx W h q tag s fun tag s =>
    if W.isNone tag = true then WriteTextIs W h write text s fun _ s => kids s k else
    Add W h (W.s "<") tag s fun x s => Put W h write x s fun s => WriteAttrsIs W h n write ns e (HtmlAttrIs W h write q) s fun _ s => Put W h write (W.s ">") s fun s =>
    after l := W.call "_.lower()" [tag];
    let rest (s : U) : Prop := kids s fun _ s => after b := W.test "_ in HTML_EMPTY" [l]; if b = false then WriteEndIs W h write tag s k else gives ()
    if? text then (ift (W.test "_ in _CDATA_CONTENT_ELEMENTS" [l]) then Put W h write text s (fun s => rest s) else (after x := W.call "_escape_cdata(_)" [text]; Put W h write x s fun s => rest s)) else rest s) s k
theorem serializeHtml_only (n : Nat) : Only (fun a s R => SerializeHtmlIs W n a s (Ret R) (Err R)) (serializeHtml W n) := by
  same_e SerializeHtmlIs serializeHtml [writeNode_is, writeAttrs_is, htmlAttr_is, writeEnd_is, writeText_is]
/-- Each part that `itertext` gives is written as it is, and then a true tail; nothing is escaped. -/
def SerializeTextIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (write, e) := a
  after g := W.call "_.itertext()" [e]; Over W h n g () (fun _ x s k => Put W h write x s fun s => gives ()) s fun _ s =>
  get_ t := "tail" e; if? t then (get_ t := "tail" e; Put W h write t s fun s => gives ()) else gives ()
theorem serializeText_only (n : Nat) : Only (fun a s R => SerializeTextIs W n a s (Ret R) (Err R)) (serializeText W n) := by same_e SerializeTextIs serializeText []
/-- ValueError for a prefix that `ns\d+$` matches from its start, and nothing is changed. Else each entry of `_namespace_map` with an equal URI or an equal prefix is deleted, the entries being those before the first deletion, and then the prefix is stored for the URI. -/
def RegisterIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (pre, uri) := a
  let m := W.glob "_namespace_map"
  ask b := "re.match(_, _)" [W.s "ns\\d+$", pre]; if b = true then raises "ValueError" (cs "Prefix format reserved for internal use") else
  after l := W.call "_.items()" [m]; after l := W.call "list(_)" [l];
  Over W h n l () (fun _ x s k => Go h (W.pair x) s fun x s =>
    let drop (s : U) : Prop := then! W.call "del _[_]" [m, x.1]; gives ()
    ift (W.test "_ == _" [x.1, uri]) then drop s else ift (W.test "_ == _" [x.2, pre]) then drop s else gives ()) s fun _ s =>
  then! W.call "_[_] = _" [m, uri, pre]; gives ()
theorem registerNamespace_only (n : Nat) : Only (fun a s R => RegisterIs W n a s (Ret R) (Err R)) (registerNamespace W n) := by same_e RegisterIs registerNamespace []
/-- Always a TypeError: `cannot serialize <repr> (type <name of the type>)`, if the repr and the name can be had -/
def SerializationErrorIs (x : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after a := W.repr x; TypeName W h x s fun t s => after b := W.text t; raises "TypeError" (cs "cannot serialize " ++ a ++ cs " (type " ++ b ++ cs ")")
theorem serializationError_only : Only (fun a s R => SerializationErrorIs W a s (Ret R) (Err R)) (serializationError W) := by same_e SerializationErrorIs serializationError []
/-- The pairs of a character and its replacement one after the other: if the character is in the text as it is by then, the text becomes what its `replace` gives. After a TypeError or an AttributeError of any of it, and no other exception, `_raise_serialization_error` is called with the text as it is by then, and if that comes back the result is
None. -/
def EscapeIs : List (String × String) → O → U → (O → U → Prop) → (O → U → Prop) → Prop
  | [], text, s, k, h => gives text
  | (c, r) :: l, text, s, k, h0 =>
    let h := ExcAny W ["TypeError", "AttributeError"] (fun _ s => Go h0 (W.call "_raise_serialization_error(_)" [text]) s fun _ s => gives W.none) h0
    IsIn W h (W.s c) text s fun b s => if b = true then Go h (W.call "_.replace(_, _)" [text, W.s c, W.s r]) s fun t s => EscapeIs l t s k h0 else EscapeIs l text s k h0
theorem escapeWith_is {h : O → U → Prop} : ∀ (l : List (String × String)) {t : O} {s : U} {k : O → U → Prop}, Tries (escapeWith W l t s) k h ↔ EscapeIs W l t s k h
  | [], t, s, k => by unfold escapeWith EscapeIs; push_e []
  | (c, r) :: l, t, s, k => by unfold escapeWith EscapeIs; push_e [fun t s k => @escapeWith_is h l t s k]
theorem escapeWith_only (l : List (String × String)) : Only (fun a s R => EscapeIs W l a s (Ret R) (Err R)) (escapeWith W l) := by intro a s R; rw [run_iff]; exact (escapeWith_is W l).symm
/-- `&`, `<`, `>` become `&amp;`, `&lt;`, `&gt;`. -/
theorem escapeCdata_only : Only (fun a s R => EscapeIs W [("&", "&amp;"), ("<", "&lt;"), (">", "&gt;")] a s (Ret R) (Err R)) (escapeCdata W) := escapeWith_only W _
/-- The same and `"` `&quot;`, CR `&#13;`, LF `&#10;`, tab `&#09;` -/
theorem escapeAttrib_only : Only (fun a s R => EscapeIs W [("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ("\"", "&quot;"), ("\r", "&#13;"), ("\n", "&#10;"), ("\t", "&#09;")] a s (Ret R) (Err R)) (escapeAttrib W) := escapeWith_only W _
/-- `&`, `>`, `"` become `&amp;`, `&gt;`, `&quot;`; `<` stays. -/
theorem escapeAttribHtml_only : Only (fun a s R => EscapeIs W [("&", "&amp;"), (">", "&gt;"), ("\"", "&quot;")] a s (Ret R) (Err R)) (escapeAttribHtml W) := escapeWith_only W _

/-! ### tostring, tostringlist, dump and indent -/

/-- `write` of a new ElementTree for the element gets the stream and, each as it was given, the encoding, `xml_declaration`, `default_namespace`, `method` (None if left out) and `short_empty_elements` (True if left out). -/
abbrev WriteIntoIs (h : O → U → Prop) (e stream : O) (a : WriteArgs O) (s : U) (k : U → Prop) : Prop :=
  after t := W.call "ElementTree(_)" [e];
  Do W h "_.write(_, _, xml_declaration=_, default_namespace=_, method=_, short_empty_elements=_)" [t, stream, a.encoding.getD W.none, a.decl.getD W.none, a.dflt.getD W.none, a.method.getD W.none, a.short.getD (W.bool true)] s k
/-- A new StringIO for an encoding equal to `unicode`, in small letters, else a new BytesIO; the element is written into it as WriteIntoIs says; the result is its `getvalue`. -/
def ToStringIs (a : O × WriteArgs O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let go (f : O) (s : U) : Prop := WriteIntoIs W h a.1 f a.2 s fun s => Go h (W.call "_.getvalue()" [f]) s k
  ift (W.test "_ == _" [a.2.encoding.getD W.none, W.s "unicode"]) then Go h (W.call "io.StringIO()" []) s go else Go h (W.call "io.BytesIO()" []) s go
theorem toString_only : Only (fun a s R => ToStringIs W a s (Ret R) (Err R)) (toString W) := by same_e ToStringIs toString [writeInto]
/-- The list itself, not a copy, becomes `lst`. -/
def ListInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.setattr "lst" a.1 a.2; gives ()
theorem listInit_only : Only (fun a s R => ListInitIs W a s (Ret R) (Err R)) (listInit W) := by same_e ListInitIs listInit []
/-- A constant body: True, for every object, and nothing is asked or changed -/
def ListTrueIs (_ : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives (W.bool true)
theorem listTrue_only : Only (fun a s R => ListTrueIs W a s (Ret R) (Err R)) (listTrue W) := by same_e ListTrueIs listTrue []
/-- The piece is appended to `lst`; the result is None, not a number of bytes. -/
def ListWriteIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := get_ l := "lst" a.1; then! W.call "_.append(_)" [l, a.2]; gives ()
theorem listWrite_only : Only (fun a s R => ListWriteIs W a s (Ret R) (Err R)) (listWrite W) := by same_e ListWriteIs listWrite []
/-- The number of pieces in `lst` -/
def ListTellIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := get_ l := "lst" self; after n := W.num "len(_)" [l]; gives (W.int n)
theorem listTell_only : Only (fun a s R => ListTellIs W a s (Ret R) (Err R)) (listTell W) := by same_e ListTellIs listTell []
/-- A new list, a `_ListDataStream` for it, the element written into that as WriteIntoIs says, and the list is the result. -/
def ToStringListIs (a : O × WriteArgs O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "[]" []; after f := W.call "_ListDataStream(_)" [l]; WriteIntoIs W h a.1 f a.2 s fun s => gives l
theorem toStringList_only : Only (fun a s R => ToStringListIs W a s (Ret R) (Err R)) (toStringList W) := by same_e ToStringListIs toStringList [writeInto]
/-- Anything but an ElementTree is put into a new one. It is written to `sys.stdout` with the encoding `unicode`; then, if the root has no true tail or its last unit is not a newline, a newline to `sys.stdout`, which is asked for again. -/
def DumpIs (e : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let go (t : O) (s : U) : Prop :=
    after o := W.call "sys.stdout" []; then! W.call "_.write(_, encoding=_)" [t, o, W.s "unicode"]; after r := W.call "_.getroot()" [t]; get_ x := "tail" r;
    let nl (s : U) : Prop := after o := W.call "sys.stdout" []; then! W.call "_.write(_)" [o, W.s "\n"]; gives ()
    after b := W.truth x; if b = false then nl s else after c := W.call "_[-1]" [x]; ift (W.test "_ != _" [c, W.s "\n"]) then nl s else gives ()
  ift (W.test "isinstance(_, ElementTree)" [e]) then go e s else Go h (W.call "ElementTree(_)" [e]) s go
theorem dump_only : Only (fun a s R => DumpIs W a s (Ret R) (Err R)) (dump W) := by same_e DumpIs dump []
/-- Nothing but space, tab, CR and LF is in the attribute, by its `strip`. -/
abbrev IsWhiteIs (h : O → U → Prop) (name : String) (o : O) (s : U) (k : Bool → U → Prop) : Prop :=
  Go h (W.attr name o) s fun x s => after y := W.call "_.strip(_)" [x, W.s " \t\r\n"]; after b := W.truth y; gives (!b)
theorem isWhite_is {h : O → U → Prop} {n : String} {o : O} {s : U} {k : Bool → U → Prop} : Tries (isWhite W n o s) k h ↔ (Go h (W.attr n o) s fun x s => Go h (W.call "_.strip(_)" [x, W.s " \t\r\n"]) s fun y s => Go h (W.truth y) s fun b s => k (!b) s) := by
  unfold isWhite; push_e []
/-- The attribute is false, or has only white space; it is asked for twice. -/
abbrev IsBlankIs (h : O → U → Prop) (name : String) (o : O) (s : U) (k : Bool → U → Prop) : Prop :=
  Go h (W.attr name o) s fun x s => after b := W.truth x; if b = false then gives true else
    Go h (W.attr name o) s fun x s => after y := W.call "_.strip(_)" [x, W.s " \t\r\n"]; after b := W.truth y; gives (!b)
theorem isBlank_is {h : O → U → Prop} {n : String} {o : O} {s : U} {k : Bool → U → Prop} : Tries (isBlank W n o s) k h ↔ IsBlankIs W h n o s k := by unfold isBlank; push_e [isWhite_is]
/-- The indentation of the next level: the one that is known, or else that of this level plus `space`, which is then known -/
def NextIndentIs (h : O → U → Prop) (space : O) (level : Nat) (ind : List O) (s : U) (k : O × List O → U → Prop) : Prop :=
  match ind[level + 1]? with
  | some x => gives (x, ind)
  | none => Add W h (ind.getD level W.none) space s fun x s => gives (x, ind ++ [x])
theorem nextIndent_is {h : O → U → Prop} {x : O} {l : Nat} {ind : List O} {s : U} {k : O × List O → U → Prop} : Tries (nextIndent W x l ind s) k h ↔ NextIndentIs W h x l ind s k := by
  unfold nextIndent NextIndentIs; rcases ind[l + 1]? with _ | y <;> push_e []
/-- The tail of the last child of the walk becomes the indentation of this level, if it is white space only; without any child an UnboundLocalError. -/
def LastTailIs (h : O → U → Prop) (level : Nat) (b : Option O × List O) (s : U) (k : List O → U → Prop) : Prop :=
  match b with
  | (none, _) => raises "UnboundLocalError" (cs "cannot access local variable 'child' where it is not associated with a value")
  | (some child, ind) => get_ x := "tail" child; after y := W.call "_.strip(_)" [x, W.s " \t\r\n"]; after w := W.truth y; if (!w) = true then (then! W.setattr "tail" child (ind.getD level W.none); gives ind) else gives ind
theorem lastTail_is {h : O → U → Prop} {l : Nat} {b : Option O × List O} {s : U} {k : List O → U → Prop} : Tries (lastTail W l b s) k h ↔ LastTailIs W h l b s k := by
  rcases b with ⟨_ | c, ind⟩ <;> (unfold lastTail LastTailIs; push_e [isWhite_is])
/-- One element on a level. The text of the element becomes the indentation of the next level, as NextIndentIs says, if it is blank. For each child: first its own children, if it has some, on the next level; then its tail becomes that indentation if it is blank. Last what LastTailIs says. `ind` is the list of known indentations. -/
def IndentKidsIs (n : Nat) (space : O) : Nat → O → Nat → List O → U → (List O → U → Prop) → (O → U → Prop) → Prop
  | 0, _, _, _, s, _, h => h W.out s
  | d + 1, elem, level, ind, s, k, h =>
    NextIndentIs W h space level ind s fun ci s =>
    let walk (s : U) : Prop := Over W h n elem ((none : Option O), ci.2) (fun b child s k =>
        let tail (ind : List O) (s : U) : Prop := IsBlankIs W h "tail" child s fun w s => if w = true then (then! W.setattr "tail" child ci.1; gives (some child, ind)) else gives (some child, ind)
        after c := W.num "len(_)" [child]; if c ≠ 0 then IndentKidsIs n space d child (level + 1) b.2 s tail h else tail b.2 s) s fun b s => LastTailIs W h level b s k
    IsBlankIs W h "text" elem s fun w s => if w = true then (then! W.setattr "text" elem ci.1; walk s) else walk s
theorem indentChildren_is {h : O → U → Prop} (n : Nat) (space : O) : ∀ (d : Nat) {e : O} {l : Nat} {ind : List O} {s : U} {k : List O → U → Prop}, Tries (indentChildren W n space d e l ind s) k h ↔ IndentKidsIs W n space d e l ind s k h
  | 0, e, l, ind, s, k => by unfold indentChildren IndentKidsIs; push_e []
  | d + 1, e, l, ind, s, k => by
    have ih := fun e l ind s k => @indentChildren_is h n space d e l ind s k
    unfold indentChildren IndentKidsIs; push_e [isBlank_is, ih, nextIndent_is, lastTail_is]
/-- For an ElementTree its root is taken. A `level` below 0 (0 if left out) gives a ValueError with it; for an element without children nothing more happens: its own text and tail stay. Else the first indentation is a newline and `level` times `space` (two spaces if left out), and IndentKidsIs says the rest. -/
def IndentIs (n : Nat) (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (tree, space, level) := a
  let level := level.getD (W.int 0); let space := space.getD (W.s "  ")
  let go (tree : O) (s : U) : Prop :=
    ift (W.test "_ < _" [level, W.int 0]) then (after t := W.text level; raises "ValueError" (cs "Initial indentation level must be >= 0, got " ++ t)) else
    (after c := W.num "len(_)" [tree]; if c = 0 then gives () else
     after x := W.call "_ * _" [level, space]; Add W h (W.s "\n") x s fun x s => IndentKidsIs W n space n tree 0 [x] s (fun _ s => gives ()) h)
  ift (W.test "isinstance(_, ElementTree)" [tree]) then Go h (W.call "_.getroot()" [tree]) s go else go tree s
theorem indent_only (n : Nat) : Only (fun a s R => IndentIs W n a s (Ret R) (Err R)) (indent W n) := by same_e IndentIs indent [indentChildren_is]
/-- A new ElementTree; its `parse` with the source and the parser, None if that is left out; the tree is the result. -/
def ParseFileIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.call "ElementTree()" []; then! W.call "_.parse(_, _)" [t, a.1, a.2.getD W.none]; gives t
theorem parseFile_only : Only (fun a s R => ParseFileIs W a s (Ret R) (Err R)) (parseFile W) := by same_e ParseFileIs parseFile []
end
end PyLean.TextLibs.Et
