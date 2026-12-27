import PyLean.TextLibs.Et.Parse

/-! Lib/xml/etree/ElementTree.py:1751-2111, CPython 3.15.2: canonicalize, C14NWriterTarget, the escapes of C14N and the `__getattr__` of the module. See Et/Base.lean for the words. The sets, dicts and lists that a method makes and fills are objects of the outside, so what is done with them are steps. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now failF)
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- A pass that gives new variables goes on, one that gives a value ends the loop with it. -/
def turn {α β : Type} : β ⊕ α → β ⊕ (β ⊕ α)
  | .inl b => .inl b
  | .inr a => .inr (.inr a)
def seekPass {α β : Type} (body : β → O → M U O (β ⊕ α)) (b : β) : Option O → M U O (β ⊕ (β ⊕ α))
  | some x => do return turn (← body b x)
  | none => return .inr (.inl b)
/-- `for x in o:` that a pass can end with a value of the function; `.inl` of the variables if no pass does -/
def seekOver {α β : Type} (n : Nat) (o : O) (b : β) (body : β → O → M U O (β ⊕ α)) : M U O (β ⊕ α) := do
  let it ← W.call "iter(_)" [o]
  whileX W (fun b => do seekPass body b (← W.next it)) n b

/-- Lib/xml/etree/ElementTree.py:1751-1779 -/
def canonicalize : Option O × Option O × Option O × O → M U O O := fun (data, out, file, options) => do
  let data := data.getD W.none
  let out := out.getD W.none
  let file := file.getD W.none
  if (W.isNone data && W.isNone file) = true then fail W "ValueError" (cs "Either 'xml_data' or 'from_file' must be provided as input") else
  let (sio, out) ← if W.isNone out = true then do let f ← W.call "io.StringIO()" []; pure (some f, f) else pure (none, out)
  let parser ← W.call "XMLParser(target=_)" [← W.call "C14NWriterTarget(_, **_)" [← W.attr "write" out, options]]
  if W.isNone data = false then
    do_ W "_.feed(_)" [parser, data]
    do_ W "_.close()" [parser]
  else do_ W "parse(_, parser=_)" [file, parser]
  match sio with
  | some f => W.call "_.getvalue()" [f]
  | none => return W.none

/-- The keywords of `C14NWriterTarget` -/
structure C14nArgs (O : Type) where
  comments : Option O := none
  strip : Option O := none
  rewrite : Option O := none
  qtags : Option O := none
  qattrs : Option O := none
  exAttrs : Option O := none
  exTags : Option O := none
/-- `set(x) if x else None` -/
def setOrNone (x : Option O) : M U O O := do
  let x := x.getD W.none
  if (← W.truth x) = true then W.call "set(_)" [x] else return W.none
/-- The stacks and flags, Lib/xml/etree/ElementTree.py:1831-1845 -/
def initStacks (self rewrite : O) : M U O Unit := do
  W.setattr "_declared_ns_stack" self (← W.call "[[_]]" [W.tup [W.s "http://www.w3.org/XML/1998/namespace", W.s "xml"]])
  W.setattr "_ns_stack" self (← W.call "[]" [])
  if (← W.truth rewrite) = false then
    let l ← W.attr "_ns_stack" self
    do_ W "_.append(_)" [l, ← W.call "list(_)" [← W.call "_.items()" [W.glob "_namespace_map"]]]
  let l ← W.attr "_ns_stack" self
  do_ W "_.append(_)" [l, ← W.call "[]" []]
  W.setattr "_prefix_map" self (← W.call "{}" [])
  W.setattr "_preserve_space" self (← W.call "[_]" [W.bool false])
  W.setattr "_pending_start" self W.none
  W.setattr "_root_seen" self (W.bool false)
  W.setattr "_root_done" self (W.bool false)
  W.setattr "_ignored_depth" self (W.int 0)
/-- Lib/xml/etree/ElementTree.py:1810-1845 -/
def c14nInit : O × O × C14nArgs O → M U O Unit := fun (self, write, a) => do
  let rewrite := a.rewrite.getD (W.bool false)
  W.setattr "_write" self write
  W.setattr "_data" self (← W.call "[]" [])
  W.setattr "_with_comments" self (a.comments.getD (W.bool false))
  W.setattr "_strip_text" self (a.strip.getD (W.bool false))
  W.setattr "_exclude_attrs" self (← setOrNone W a.exAttrs)
  W.setattr "_exclude_tags" self (← setOrNone W a.exTags)
  W.setattr "_rewrite_prefixes" self rewrite
  W.setattr "_qname_aware_tags" self (← setOrNone W a.qtags)
  let q := a.qattrs.getD W.none
  W.setattr "_find_qname_aware_attrs" self (← if (← W.truth q) = true then do W.attr "intersection" (← W.call "set(_)" [q]) else pure W.none)
  initStacks W self rewrite
/-- Lib/xml/etree/ElementTree.py:1847-1850 -/
def iterNamespaces (n : Nat) : O × O × Option O → M U O Unit := fun (_, stack, rev) => do
  over W n (← W.call "_(_)" [rev.getD (W.glob "reversed"), stack]) () fun _ l => do if (← W.truth l) = true then yieldFrom W l
/-- Lib/xml/etree/ElementTree.py:1852-1857 -/
def resolvePrefix (n : Nat) : O × O → M U O O := fun (self, name) => do
  let (pre, loc) ← W.pair (← W.call "_.split(_, _)" [name, W.s ":", W.int 1])
  let r ← seekOver W n (← W.call "_._iter_namespaces(_)" [self, ← W.attr "_ns_stack" self]) () fun _ x => do
    let (uri, p) ← W.pair x
    if (← W.test "_ == _" [p, pre]) = true then
      let a ← W.text uri
      let b ← W.text loc
      return .inr (W.str (cs "{" ++ a ++ cs "}" ++ b))
    else return .inl ()
  match r with
  | .inr x => return x
  | .inl () => do
    let a ← W.text pre
    let b ← W.text name
    fail W "ValueError" (cs "Prefix " ++ a ++ cs " of QName \"" ++ b ++ cs "\" is not declared in scope")
/-- `f'{prefix}:{tag}'` -/
def colon (pre tag : O) : M U O O := do
  let a ← W.text pre
  let b ← W.text tag
  return W.str (a ++ cs ":" ++ b)
/-- `f'{prefix}:{tag}' if prefix else tag, tag, uri` -/
def named (pre tag uri : O) : M U O O := do
  if (← W.truth pre) = true then return W.tup [← colon W pre tag, tag, uri] else return W.tup [tag, tag, uri]
/-- `self._declared_ns_stack[-1].append((uri, prefix))` -/
def declare (self uri pre : O) : M U O Unit := do do_ W "_.append(_)" [← W.call "_[-1]" [← W.attr "_declared_ns_stack" self], W.tup [uri, pre]]
/-- URI and local name, Lib/xml/etree/ElementTree.py:1860-1863 -/
def splitQname (qname uri : O) : M U O (O × O) := do
  if W.isNone uri = false then return (uri, qname)
  else if (← isText W (← W.call "_[:1]" [qname]) "{") = true then W.pair (← W.call "_.rsplit(_, _)" [← W.call "_[1:]" [qname], W.s "}", W.int 1])
  else return (W.s "", qname)
/-- With `rewrite_prefixes`, Lib/xml/etree/ElementTree.py:1873-1878 -/
def rewritten (self uri tag : O) : M U O O := do
  let pre ← if (← isIn W uri (← W.attr "_prefix_map" self)) = true then do idx W (← W.attr "_prefix_map" self) uri
    else do
      let n ← W.num "len(_)" [← W.attr "_prefix_map" self]
      let p ← W.text (W.int n)
      let p := W.str (cs "n" ++ p)
      do_ W "_[_] = _" [← W.attr "_prefix_map" self, uri, p]
      pure p
  declare W self uri pre
  return W.tup [← colon W pre tag, tag, uri]
/-- `not uri and '' not in prefixes_seen`, Lib/xml/etree/ElementTree.py:1880 -/
def isPlain (seen uri : O) : M U O Bool := do if (← W.truth uri) = true then return false else return !(← isIn W (W.s "") seen)
/-- After the loop over `_ns_stack`: what it found, or else Lib/xml/etree/ElementTree.py:1889-1894 -/
def notFound (uri tag : O) : Unit ⊕ O → M U O O
  | .inr x => return x
  | .inl () => do
    if (← W.truth uri) = false then return W.tup [tag, tag, uri] else do
      let a ← W.text uri
      fail W "ValueError" (cs "Namespace \"" ++ a ++ cs "\" is not declared in scope")
/-- Lib/xml/etree/ElementTree.py:1880-1894 -/
def undeclared (n : Nat) (self seen uri tag : O) : M U O O := do
  if (← isPlain W seen uri) = true then return W.tup [tag, tag, uri] else do
    let r ← seekOver W n (← W.call "_._iter_namespaces(_)" [self, ← W.attr "_ns_stack" self]) () fun _ x => do
      let (u, pre) ← W.pair x
      if (← W.test "_ == _" [u, uri]) = true then
        declare W self uri pre
        return .inr (← named W pre tag uri)
      else return .inl ()
    notFound W uri tag r
/-- Lib/xml/etree/ElementTree.py:1859-1894 -/
def c14nQname (n : Nat) : O × O × Option O → M U O O := fun (self, qname, uri) => do
  let (uri, tag) ← splitQname W qname (uri.getD W.none)
  let seen ← W.call "set()" []
  let r ← seekOver W n (← W.call "_._iter_namespaces(_)" [self, ← W.attr "_declared_ns_stack" self]) () fun _ x => do
    let (u, pre) ← W.pair x
    let hit ← if (← W.test "_ == _" [u, uri]) = true then pure !(← isIn W pre seen) else pure false
    if hit = true then return .inr (← named W pre tag uri) else do
      do_ W "_.add(_)" [seen, pre]
      return .inl ()
  match r with
  | .inr x => return x
  | .inl () => if (← W.truth (← W.attr "_rewrite_prefixes" self)) = true then rewritten W self uri tag else undeclared W n self seen uri tag
/-- `if self._ignored_depth:` -/
def ignored (self : O) : M U O Bool := do W.truth (← W.attr "_ignored_depth" self)
/-- `if self._data: self._flush()` -/
def flushData (self : O) : M U O Unit := do if (← W.truth (← W.attr "_data" self)) = true then do_ W "_._flush()" [self]
/-- Lib/xml/etree/ElementTree.py:1896-1898 -/
def c14nData : O × O → M U O Unit := fun (self, data) => do if (← ignored W self) = false then do_ W "_.append(_)" [← W.attr "_data" self, data]
/-- `data.strip(_XML_WHITESPACE)` with `strip_text` outside of `xml:space="preserve"`: Lib/xml/etree/ElementTree.py:1903-1904 -/
def stripped (self data : O) : M U O O := do
  if (← W.truth (← W.attr "_strip_text" self)) = false then return data
  else if (← W.truth (← W.call "_[-1]" [← W.attr "_preserve_space" self])) = true then return data
  else W.call "_.strip(_)" [data, W.s " \t\r\n"]
/-- The start tag that waits for its text, with `data` if that looks like a prefixed name; True if the text is written by that: Lib/xml/etree/ElementTree.py:1905-1910 -/
def pending (self data : O) : M U O Bool := do
  if W.isNone (← W.attr "_pending_start" self) = true then return false else do
    let args ← W.attr "_pending_start" self
    W.setattr "_pending_start" self W.none
    let q ← if (← W.truth data) = true then do if (← asks W "_looks_like_prefix_name(_)" [data]) = true then pure data else pure W.none
      else pure W.none
    do_ W "_._start(*_, _)" [self, args, q]
    return !(W.isNone q)
/-- Lib/xml/etree/ElementTree.py:1900-1912 -/
def c14nFlush : O × Option O → M U O Unit := fun (self, join) => do
  let data ← W.call "_(_)" [join.getD (W.glob "''.join"), ← W.attr "_data" self]
  do_ W "del _[:]" [← W.attr "_data" self]
  let data ← stripped W self data
  if (← pending W self data) = true then pure ()
  else if (← W.truth data) = true then
    if (← W.truth (← W.attr "_root_seen" self)) = true then do_ W "_._write(_)" [self, ← W.call "_escape_cdata_c14n(_)" [data]]
/-- Lib/xml/etree/ElementTree.py:1914-1920 -/
def c14nStartNs : O × O × O → M U O Unit := fun (self, pre, uri) => do
  if (← ignored W self) = true then pure () else
  flushData W self
  do_ W "_.append(_)" [← W.call "_[-1]" [← W.attr "_ns_stack" self], W.tup [uri, pre]]
/-- The tag is excluded, or in an excluded one: Lib/xml/etree/ElementTree.py:1923-1924 -/
def excluded (self tag : O) : M U O Bool := do
  if W.isNone (← W.attr "_exclude_tags" self) = true then return false
  else if (← ignored W self) = true then return true
  else isIn W tag (← W.attr "_exclude_tags" self)
/-- Lib/xml/etree/ElementTree.py:1922-1937 -/
def c14nStart : O × O × O → M U O Unit := fun (self, tag, attrs) => do
  if (← excluded W self tag) = true then W.setattr "_ignored_depth" self (← W.call "_ += _" [← W.attr "_ignored_depth" self, W.int 1]) else
  flushData W self
  let new ← W.call "[]" []
  do_ W "_.append(_)" [← W.attr "_declared_ns_stack" self, new]
  let wait ← if W.isNone (← W.attr "_qname_aware_tags" self) = true then pure false else isIn W tag (← W.attr "_qname_aware_tags" self)
  if wait = true then W.setattr "_pending_start" self (W.tup [tag, attrs, new])
  else do_ W "_._start(_, _, _)" [self, tag, attrs, new]
/-- The attributes that are not excluded, as a new dict: Lib/xml/etree/ElementTree.py:1940-1941 -/
def keptAttrs (n : Nat) (self attrs : O) : M U O O := do
  let cut ← if W.isNone (← W.attr "_exclude_attrs" self) = true then pure false else W.truth attrs
  if cut = false then return attrs else do
    let l ← W.call "_.items()" [attrs]
    let d ← W.call "{}" []
    over W n l () fun _ x => do
      let (k, v) ← W.pair x
      if (← isIn W k (← W.attr "_exclude_attrs" self)) = false then do_ W "_[_] = _" [d, k, v]
    return d
/-- `qname = resolved_names[x] = self._resolve_prefix_name(x); qnames.add(qname)` -/
def resolveInto (self resolved qnames x : O) : M U O Unit := do
  let q ← W.call "_._resolve_prefix_name(_)" [self, x]
  do_ W "_[_] = _" [resolved, x, q]
  do_ W "_.add(_)" [qnames, q]
/-- The attributes whose values can be prefixed names, or None: Lib/xml/etree/ElementTree.py:1950-1961 -/
def awareAttrs (n : Nat) (self attrs resolved qnames : O) : M U O O := do
  let look ← if W.isNone (← W.attr "_find_qname_aware_attrs" self) = true then pure false else W.truth attrs
  if look = false then return W.none else do
    let q ← W.call "_._find_qname_aware_attrs(_)" [self, attrs]
    if (← W.truth q) = false then return W.none else do
      over W n q () fun _ name => do
        let v ← idx W attrs name
        if (← asks W "_looks_like_prefix_name(_)" [v]) = true then resolveInto W self resolved qnames v
      return q
/-- The prefixes of all names, in the order of the sorted names: Lib/xml/etree/ElementTree.py:1963-1966 -/
def parsedQnames (n : Nat) (self qnames : O) : M U O O := do
  let parse ← W.attr "_qname" self
  let l ← W.call "sorted(_, key=lambda n: n.split('}', 1))" [qnames]
  let d ← W.call "{}" []
  over W n l () fun _ x => do do_ W "_[_] = _" [d, x, ← W.call "_(_)" [parse, x]]
  return d
/-- The declarations, sorted: Lib/xml/etree/ElementTree.py:1968-1977 -/
def declList (n : Nat) (new : O) : M U O O := do
  if (← W.truth new) = true then
    let l ← W.call "[]" []
    over W n new () fun _ x => do
      let (uri, pre) ← W.pair x
      let k ← if (← W.truth pre) = true then add W (W.s "xmlns:") pre else pure (W.s "xmlns")
      do_ W "_.append(_)" [l, W.tup [k, uri]]
    do_ W "_.sort()" [l]
    return l
  else W.call "[]" []
/-- One attribute, Lib/xml/etree/ElementTree.py:1981-1986 -/
def putAttr (qattrs resolved parsed out x : O) : M U O Unit := do
  let (k, v) ← W.pair x
  let sub ← if W.isNone qattrs = true then pure false else do
    if (← isIn W k qattrs) = false then pure false else isIn W v resolved
  let v ← if sub = true then do idx W (← idx W parsed (← idx W resolved v)) (W.int 0) else pure v
  let (qn, name, uri) ← W.triple (← idx W parsed k)
  do_ W "_.append(_)" [out, W.tup [if (← W.truth uri) = true then qn else name, v]]
/-- `xml:space`, Lib/xml/etree/ElementTree.py:1988-1992 -/
def spaceMode (self attrs : O) : M U O Unit := do
  let b ← W.call "_.get(_)" [attrs, W.s "{http://www.w3.org/XML/1998/namespace}space"]
  let l ← W.attr "_preserve_space" self
  do_ W "_.append(_)" [l, ← if (← W.truth b) = true then W.call "_ == _" [b, W.s "preserve"] else do W.call "_[-1]" [← W.attr "_preserve_space" self]]
/-- The start tag, Lib/xml/etree/ElementTree.py:1994-2002 -/
def writeStart (n : Nat) (write parsed tag out resolved qtext : O) : M U O Unit := do
  writeTo W write (← add W (W.s "<") (← idx W (← idx W parsed tag) (W.int 0)))
  if (← W.truth out) = true then
    let t ← over W n out ([] : T) fun t x => do
      let (k, v) ← W.pair x
      let a ← W.text k
      let b ← W.text (← W.call "_escape_attrib_c14n(_)" [v])
      return t ++ (cs " " ++ a ++ cs "=\"" ++ b ++ cs "\"")
    writeTo W write (W.str t)
  writeTo W write (W.s ">")
  if W.isNone qtext = false then writeTo W write (← W.call "_escape_cdata_c14n(_)" [← idx W (← idx W parsed (← idx W resolved qtext)) (W.int 0)])
/-- Lib/xml/etree/ElementTree.py:1947-1949 -/
def resolveText (self resolved qnames qtext : O) : M U O Unit := do if W.isNone qtext = false then resolveInto W self resolved qnames qtext
/-- `for k, v in sorted(attrs.items()):` if there are attributes, Lib/xml/etree/ElementTree.py:1980-1986 -/
def putAttrs (n : Nat) (attrs qattrs resolved parsed out : O) : M U O Unit := do
  if (← W.truth attrs) = true then
    over W n (← W.call "sorted(_)" [← W.call "_.items()" [attrs]]) () fun _ x => putAttr W qattrs resolved parsed out x
/-- Lib/xml/etree/ElementTree.py:1939-2006 -/
def c14nStartTag (n : Nat) : O × O × O × O × Option O → M U O Unit := fun (self, tag, attrs, new, qtext) => do
  let qtext := qtext.getD W.none
  let attrs ← keptAttrs W n self attrs
  let qnames ← W.call "{_, *_}" [tag, attrs]
  let resolved ← W.call "{}" []
  resolveText W self resolved qnames qtext
  let qattrs ← awareAttrs W n self attrs resolved qnames
  let parsed ← parsedQnames W n self qnames
  let out ← declList W n new
  putAttrs W n attrs qattrs resolved parsed out
  spaceMode W self attrs
  writeStart W n (← W.attr "_write" self) parsed tag out resolved qtext
  W.setattr "_root_seen" self (W.bool true)
  let l ← W.attr "_ns_stack" self
  do_ W "_.append(_)" [l, ← W.call "[]" []]
/-- Lib/xml/etree/ElementTree.py:2008-2018 -/
def c14nEnd : O × O → M U O Unit := fun (self, tag) => do
  if (← ignored W self) = true then W.setattr "_ignored_depth" self (← W.call "_ -= _" [← W.attr "_ignored_depth" self, W.int 1]) else
  flushData W self
  let t ← W.text (← idx W (← W.call "_._qname(_)" [self, tag]) (W.int 0))
  do_ W "_._write(_)" [self, W.str (cs "</" ++ t ++ cs ">")]
  do_ W "_.pop()" [← W.attr "_preserve_space" self]
  W.setattr "_root_done" self (W.bool ((← W.num "len(_)" [← W.attr "_preserve_space" self]) == 1))
  do_ W "_.pop()" [← W.attr "_declared_ns_stack" self]
  do_ W "_.pop()" [← W.attr "_ns_stack" self]
/-- A newline before what follows the root, else the text before it: Lib/xml/etree/ElementTree.py:2025-2028 and 2036-2039 -/
def beforeNode (self : O) : M U O Unit := do
  if (← W.truth (← W.attr "_root_done" self)) = true then do_ W "_._write(_)" [self, W.s "\n"]
  else if (← W.truth (← W.attr "_root_seen" self)) = true then flushData W self
/-- `if not self._root_seen: self._write('\n')` -/
def afterNode (self : O) : M U O Unit := do if (← W.truth (← W.attr "_root_seen" self)) = false then do_ W "_._write(_)" [self, W.s "\n"]
/-- Lib/xml/etree/ElementTree.py:2020-2031 -/
def c14nComment : O × O → M U O Unit := fun (self, text) => do
  if (← W.truth (← W.attr "_with_comments" self)) = false then pure ()
  else if (← ignored W self) = true then pure ()
  else
    beforeNode W self
    let t ← W.text (← W.call "_escape_cdata_c14n(_)" [text])
    do_ W "_._write(_)" [self, W.str (cs "<!--" ++ t ++ cs "-->")]
    afterNode W self
/-- Lib/xml/etree/ElementTree.py:2033-2043 -/
def c14nPi : O × O × O → M U O Unit := fun (self, target, data) => do
  if (← ignored W self) = true then pure () else
  beforeNode W self
  let t ← if (← W.truth data) = true then do
      let a ← W.text target
      let b ← W.text (← W.call "_escape_cdata_c14n(_)" [data])
      pure (cs "<?" ++ a ++ cs " " ++ b ++ cs "?>")
    else do
      let a ← W.text target
      pure (cs "<?" ++ a ++ cs "?>")
  do_ W "_._write(_)" [self, W.str t]
  afterNode W self
def c14nCdataPairs : List (String × String) := [("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ("\r", "&#xD;")]
def c14nAttribPairs : List (String × String) := [("&", "&amp;"), ("<", "&lt;"), ("\"", "&quot;"), ("\t", "&#x9;"), ("\n", "&#xA;"), ("\r", "&#xD;")]
/-- Lib/xml/etree/ElementTree.py:2046-2062 and 2065-2082 -/
def escapeCdataC14n : O → M U O O := escapeWith W c14nCdataPairs
def escapeAttribC14n : O → M U O O := escapeWith W c14nAttribPairs
/-- Lib/xml/etree/ElementTree.py:2105-2111 -/
def moduleAttr : O → M U O O := fun name => do
  if (← isText W name "VERSION") = true then
    do_ W "from warnings import _deprecated" []
    do_ W "_deprecated(_, remove=_)" [W.s "VERSION", W.tup [W.int 3, W.int 20]]
    return W.s "1.3.0"
  else do
    let m ← W.repr (← now W "__name__")
    let n ← W.repr name
    fail W "AttributeError" (cs "module " ++ m ++ cs " has no attribute " ++ n)
end
end PyLean.TextLibs.Et
