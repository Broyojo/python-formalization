import PyLean.CoreLibs.EmailRest.RBase
import PyLean.CoreLibs.EmailRest.Header

/-! Lib/email/headerregistry.py, CPython 3.15.2, over the world of steps. `kwds`, the dict that `__new__` makes and `parse` fills, is an object of the outside; `args` is a `*args` and `kw` a `**kw` with its names. -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `x = kw.pop(name)`: the value and the other pairs in their order; a KeyError with the name if it is not there -/
def popKw (name : String) (kw : List (String × O)) : M U O (O × List (String × O)) :=
  match kw.find? (·.1 == name) with
  | some p => return (p.2, kw.eraseP (·.1 == name))
  | none => failO W "KeyError" (W.s name)
/-- `**kw` as it is passed on -/
def namesOf (kw : List (String × O)) : O := kwOf W (kw.map fun p => (W.s p.1, p.2))
/-- `super().init(*args, **kw)` -/
def superInit (self args : O) (kw : List (String × O)) : M U O Unit := do_ W "super().init(*_, **_)" [self, args, namesOf W kw]

/-! ### Address -/

/-- Lib/email/headerregistry.py:37-49 -/
def addrParts (username domain spec : O) : M U O (O × O) := do
  if W.isNone spec = true then return (username, domain) else
  if (← orB (W.truth username) (W.truth domain)) = true then fail W "TypeError" (cs "addrspec specified when username and/or domain also specified") else
  let (a, rest) ← W.pair (← W.call "parser.get_addr_spec(_)" [spec])
  if (← W.truth rest) = true then failO W "ValueError" (← W.call "_.format(_, _)" [W.s "Invalid addr_spec; only '{}' could be parsed from '{}'", a, spec]) else
  if (← W.truth (← W.attr "all_defects" a)) = true then raise (← idx W (← W.attr "all_defects" a) (W.int 0)) else
  let username ← W.attr "local_part" a
  return (username, ← W.attr "domain" a)
/-- Lib/email/headerregistry.py:12-52 -/
def addressInit : O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, name, username, domain, spec) => do
  let e := W.s ""
  let (name, username, domain, spec) := (name.getD e, username.getD e, domain.getD e, spec.getD W.none)
  let inputs ← join W "" (← W.call "filter(_, _)" [W.none, W.tup [name, username, domain, spec]])
  if (← orB (isIn W (W.s "\r") inputs) (isIn W (W.s "\n") inputs)) = true then fail W "ValueError" (cs "invalid arguments; address parts cannot contain CR or LF") else
  let (username, domain) ← addrParts W username domain spec
  W.setattr "_display_name" self name
  W.setattr "_username" self username
  W.setattr "_domain" self domain
/-- One field of the object; the lines are those of the property. -/
def oneField (name : String) : O → M U O O := fun self => W.attr name self
/-- Lib/email/headerregistry.py:55-56, 123-124 -/
def getDisplay : O → M U O O := oneField W "_display_name"
/-- Lib/email/headerregistry.py:59-60 -/
def getUsername : O → M U O O := oneField W "_username"
/-- Lib/email/headerregistry.py:63-64 -/
def getDomain : O → M U O O := oneField W "_domain"
/-- `x` in quotes if one of its characters is in the set -/
def quoted (set : String) (x : O) : M U O O := do
  if (← asks W (set ++ ".isdisjoint(_)") [x]) = false then W.call "parser.quote_string(_)" [x] else return x
/-- Lib/email/headerregistry.py:67-78 -/
def addrSpec : O → M U O O := fun self => do
  let lp ← quoted W "parser.DOT_ATOM_ENDS" (← W.attr "username" self)
  if (← W.truth (← W.attr "domain" self)) = true then
    let l ← add W lp (W.s "@")
    add W l (← W.attr "domain" self)
  else if (← W.truth lp) = false then return W.s "<>" else return lp
/-- Lib/email/headerregistry.py:80-83 -/
def addressRepr : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let d ← W.attr "display_name" self
  let u ← W.attr "username" self
  W.call "_.format(_, _, _, _)" [W.s "{}(display_name={!r}, username={!r}, domain={!r})", c, d, u, ← W.attr "domain" self]
/-- Lib/email/headerregistry.py:85-92 -/
def addressStr : O → M U O O := fun self => do
  let disp ← quoted W "parser.SPECIALS" (← W.attr "display_name" self)
  if (← W.truth disp) = true then
    let spec ← if (← W.test "_ == _" [← W.attr "addr_spec" self, W.s "<>"]) = true then pure (W.s "") else W.attr "addr_spec" self
    W.call "_.format(_, _)" [W.s "{} <{}>", disp, spec]
  else W.attr "addr_spec" self
/-- `self.name == other.name` as a value -/
def sameField (name : String) (self other : O) : M U O O := do
  let a ← W.attr name self
  W.call "_ == _" [a, ← W.attr name other]
/-- Lib/email/headerregistry.py:94-99 -/
def addressEq : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, Address)" [other]) = false then return W.glob "NotImplemented" else
  andV W (← sameField W "display_name" self other) do andV W (← sameField W "username" self other) (sameField W "domain" self other)

/-! ### Group -/

/-- Lib/email/headerregistry.py:104-120 -/
def groupInit : O × Option O × Option O → M U O Unit := fun (self, name, addresses) => do
  W.setattr "_display_name" self (name.getD W.none)
  let a := addresses.getD W.none
  W.setattr "_addresses" self (← if (← W.truth a) = true then W.call "tuple(_)" [a] else W.call "tuple()" [])
/-- Lib/email/headerregistry.py:127-128 -/
def groupAddresses : O → M U O O := oneField W "_addresses"
/-- Lib/email/headerregistry.py:130-133 -/
def groupRepr : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let d ← W.attr "display_name" self
  W.call "_.format(_, _, _)" [W.s "{}(display_name={!r}, addresses={!r}", c, d, ← W.attr "addresses" self]
/-- The name, a colon and the addresses, Lib/email/headerregistry.py:138-143 -/
def groupText (n : Nat) (self : O) : M U O O := do
  let disp ← W.attr "display_name" self
  let disp ← if W.isNone disp = true then pure disp else quoted W "parser.SPECIALS" disp
  let l ← over W n (← W.attr "addresses" self) [] fun l x => do return l ++ [W.str (← W.text x)]
  let a ← join W ", " (W.lst l)
  let a ← if (← W.truth a) = true then add W (W.s " ") a else pure a
  W.call "_.format(_, _)" [W.s "{}:{};", disp, a]
/-- Lib/email/headerregistry.py:135-143 -/
def groupStr (n : Nat) : O → M U O O := fun self => do
  if W.isNone (← W.attr "display_name" self) = false then groupText W n self else
  if (← W.num "len(_)" [← W.attr "addresses" self]) ≠ 1 then groupText W n self else
  return W.str (← W.text (← idx W (← W.attr "addresses" self) (W.int 0)))
/-- Lib/email/headerregistry.py:145-149 -/
def groupEq : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, Group)" [other]) = false then return W.glob "NotImplemented" else
  andV W (← sameField W "display_name" self other) (sameField W "addresses" self other)

/-! ### BaseHeader -/

/-- Lib/email/headerregistry.py:188-196 -/
def headerNew : O × O × O → M U O O := fun (cls, name, value) => do
  let kwds ← W.call "{_: _}" [W.s "defects", W.lst []]
  do_ W "_.parse(_, _)" [cls, value, kwds]
  if (← asks W "utils._has_surrogates(_)" [← idx W kwds (W.s "decoded")]) = true then
    let t ← W.call "utils._sanitize(_)" [← idx W kwds (W.s "decoded")]
    putItem W kwds (W.s "decoded") t
  let self ← W.call "str.__new__(_, _)" [cls, ← idx W kwds (W.s "decoded")]
  delItem W kwds (W.s "decoded")
  do_ W "_.init(_, **_)" [self, name, kwds]
  return self
/-- Lib/email/headerregistry.py:198-201 -/
def baseInit' : O × O × O × O → M U O Unit := fun (self, name, tree, defects) => do
  W.setattr "_name" self name
  W.setattr "_parse_tree" self tree
  W.setattr "_defects" self defects
/-- Lib/email/headerregistry.py:204-205 -/
def getName : O → M U O O := oneField W "_name"
/-- Lib/email/headerregistry.py:208-209 -/
def getDefects : O → M U O O := fun self => do W.call "tuple(_)" [← W.attr "_defects" self]
/-- Lib/email/headerregistry.py:211-219 -/
def reduce : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let b ← W.attr "__bases__" (← W.attr "__class__" self)
  let t ← W.text self
  return W.tup [W.glob "_reconstruct_header", W.tup [c, b, W.str t], ← W.call "_.__getstate__()" [self]]
/-- Lib/email/headerregistry.py:222-223 -/
def reconstruct : O × O → M U O O := fun (cls, value) => W.call "str.__new__(_, _)" [cls, value]
/-- Lib/email/headerregistry.py:225-251 -/
def foldHeader : O × O → M U O O := fun (self, policy) => do
  let a ← W.call "parser.ValueTerminal(_, _)" [← W.attr "name" self, W.s "header-name"]
  let b ← W.call "parser.ValueTerminal(_, _)" [W.s ":", W.s "header-sep"]
  let header ← W.call "parser.Header(_)" [W.lst [← W.call "parser.HeaderLabel(_)" [W.lst [a, b]]]]
  if (← W.truth (← W.attr "_parse_tree" self)) = true then
    let w ← W.call "parser.WhiteSpaceTerminal(_, _)" [W.s " ", W.s "fws"]
    do_ W "_.append(_)" [header, ← W.call "parser.CFWSList(_)" [W.lst [w]]]
  do_ W "_.append(_)" [header, ← W.attr "_parse_tree" self]
  W.call "_.fold(policy=_)" [header, policy]
/-- Lib/email/headerregistry.py:254-255 -/
def reconstructHeader : O × O × O → M U O O := fun (name, bases, value) => do
  W.call "_._reconstruct(_)" [← W.call "type(_, _, _)" [name, bases, ← W.call "{}" []], value]

/-! ### The parse and init methods -/

/-- Lib/email/headerregistry.py:264-266 -/
def parseUnstructured : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  putItem W kwds (W.s "parse_tree") (← W.call "_.value_parser(_)" [cls, value])
  putItem W kwds (W.s "decoded") (W.str (← W.text (← idx W kwds (W.s "parse_tree"))))
/-- No date: a defect is added to the list, Lib/email/headerregistry.py:293-296 and 303-305 -/
def addDefect (kwds : O) (d : M U O O) : M U O Unit := do
  let l ← idx W kwds (W.s "defects")
  do_ W "_.append(_)" [l, ← d]
/-- Lib/email/headerregistry.py:307-309 -/
def dateOf (cls kwds value : O) : M U O Unit := do
  putItem W kwds (W.s "datetime") value
  putItem W kwds (W.s "decoded") (← W.call "utils.format_datetime(_)" [← idx W kwds (W.s "datetime")])
  putItem W kwds (W.s "parse_tree") (← W.call "_.value_parser(_)" [cls, ← idx W kwds (W.s "decoded")])
/-- Lib/email/headerregistry.py:291-309 -/
def parseDate : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  if (← W.truth value) = false then
    addDefect W kwds (W.call "errors.HeaderMissingRequiredValue()" [])
    putItem W kwds (W.s "datetime") W.none
    putItem W kwds (W.s "decoded") (W.s "")
    putItem W kwds (W.s "parse_tree") (← W.call "parser.TokenList()" [])
  else if (← W.test "isinstance(_, str)" [value]) = false then dateOf W cls kwds value else
    putItem W kwds (W.s "decoded") value
    match ← tryX (do return some (← W.call "utils.parsedate_to_datetime(_)" [value])) (on W "ValueError" fun _ => return none) with
    | some d => dateOf W cls kwds d
    | none =>
      addDefect W kwds (W.call "errors.InvalidDateDefect(_)" [W.s "Invalid date value or format"])
      putItem W kwds (W.s "datetime") W.none
      putItem W kwds (W.s "parse_tree") (← W.call "parser.TokenList()" [])
/-- Lib/email/headerregistry.py:311-313 -/
def initDate : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (d, kw) ← popKw W "datetime" kw
  W.setattr "_datetime" self d
  superInit W self args kw
/-- Lib/email/headerregistry.py:316-317 -/
def getDatetime : O → M U O O := oneField W "_datetime"
/-- Lib/email/headerregistry.py:330-333 -/
def addressParser : O → M U O O := fun value => do
  let (l, rest) ← W.pair (← W.call "parser.get_address_list(_)" [value])
  if (← W.truth rest) = true then fail W "AssertionError" (cs "this should not happen") else return l
/-- `Address(mb.display_name or '', mb.local_part or '', mb.domain or '')` -/
def mailbox (mb : O) : M U O O := do
  let a ← orV W (← W.attr "display_name" mb) (return W.s "")
  let b ← orV W (← W.attr "local_part" mb) (return W.s "")
  W.call "Address(_, _, _)" [a, b, ← orV W (← W.attr "domain" mb) (return W.s "")]
/-- A Group of each address of the tree, Lib/email/headerregistry.py:342-347 -/
def groupOf (n : Nat) (l : List O) (addr : O) : M U O (List O) := do
  let d ← W.attr "display_name" addr
  let m ← over W n (← W.attr "all_mailboxes" addr) [] fun l mb => do return l ++ [← mailbox W mb]
  return l ++ [← W.call "Group(_, _)" [d, W.lst m]]
/-- An item that is not a Group becomes one, Lib/email/headerregistry.py:353-355. -/
def groupItem (l : List O) (item : O) : M U O (List O) := do
  if (← W.test "hasattr(_, 'addresses')" [item]) = false then return l ++ [← W.call "Group(_, _)" [W.none, W.lst [item]]] else return l ++ [item]
/-- The groups and the defects, Lib/email/headerregistry.py:337-356 -/
def groupsOf (n : Nat) (cls value kwds : O) : M U O (List O × O) := do
  if (← W.test "isinstance(_, str)" [value]) = true then
    let tree ← W.call "_.value_parser(_)" [cls, value]
    putItem W kwds (W.s "parse_tree") tree
    let groups ← over W n (← W.attr "addresses" tree) [] (groupOf W n)
    return (groups, ← W.call "list(_)" [← W.attr "all_defects" tree])
  else if (← W.test "hasattr(_, '__iter__')" [value]) = false then return (← groupItem W [] value, W.lst [])
  else return (← over W n value [] (groupItem W), W.lst [])
/-- Lib/email/headerregistry.py:336-361 -/
def parseAddress (n : Nat) : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let (groups, defects) ← groupsOf W n cls value kwds
  putItem W kwds (W.s "groups") (W.lst groups)
  putItem W kwds (W.s "defects") defects
  let texts ← eachX (fun l item => do return l ++ [W.str (← W.text item)]) groups []
  putItem W kwds (W.s "decoded") (← join W ", " (W.lst texts))
  if (← isIn W (W.s "parse_tree") kwds) = false then
    putItem W kwds (W.s "parse_tree") (← W.call "_.value_parser(_)" [cls, ← idx W kwds (W.s "decoded")])
/-- Lib/email/headerregistry.py:363-366 -/
def initAddress : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (g, kw) ← popKw W "groups" kw
  W.setattr "_groups" self (← W.call "tuple(_)" [g])
  W.setattr "_addresses" self W.none
  superInit W self args kw
/-- Lib/email/headerregistry.py:369-370 -/
def getGroups : O → M U O O := oneField W "_groups"
/-- Lib/email/headerregistry.py:373-377 -/
def getAddresses (n : Nat) : O → M U O O := fun self => do
  if W.isNone (← W.attr "_addresses" self) = true then
    let l ← over W n (← W.attr "_groups" self) [] fun l group => do over W n (← W.attr "addresses" group) l fun l a => return l ++ [a]
    W.setattr "_addresses" self (W.tup l)
  W.attr "_addresses" self
/-- Lib/email/headerregistry.py:388-392 -/
def getAddress : O → M U O O := fun self => do
  if (← W.num "len(_)" [← W.attr "addresses" self]) ≠ 1 then
    failO W "ValueError" (← W.call "_.format(_)" [W.s "value of single address header {} is not a single address", ← W.attr "name" self])
  else idx W (← W.attr "addresses" self) (W.int 0)
/-- The tree of the value, its text and its defects; Lib/email/headerregistry.py:509-512, 529-532, 541-544, and the first lines of 407-416 and 445-455 -/
def parseTree (cls value kwds : O) : M U O O := do
  let tree ← W.call "_.value_parser(_)" [cls, value]
  putItem W kwds (W.s "parse_tree") tree
  putItem W kwds (W.s "decoded") (W.str (← W.text tree))
  let l ← idx W kwds (W.s "defects")
  do_ W "_.extend(_)" [l, ← W.attr "all_defects" tree]
  return tree
/-- Lib/email/headerregistry.py:407-416 -/
def parseVersion : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let tree ← parseTree W cls value kwds
  putItem W kwds (W.s "major") (← if W.isNone (← W.attr "minor" tree) = true then pure W.none else W.attr "major" tree)
  putItem W kwds (W.s "minor") (← W.attr "minor" tree)
  if W.isNone (← W.attr "minor" tree) = false then
    let a ← idx W kwds (W.s "major")
    putItem W kwds (W.s "version") (← W.call "_.format(_, _)" [W.s "{}.{}", a, ← idx W kwds (W.s "minor")])
  else putItem W kwds (W.s "version") W.none
/-- Lib/email/headerregistry.py:418-422 -/
def initVersion : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (v, kw) ← popKw W "version" kw
  W.setattr "_version" self v
  let (v, kw) ← popKw W "major" kw
  W.setattr "_major" self v
  let (v, kw) ← popKw W "minor" kw
  W.setattr "_minor" self v
  superInit W self args kw
/-- Lib/email/headerregistry.py:425-426 -/
def getMajor : O → M U O O := oneField W "_major"
/-- Lib/email/headerregistry.py:429-430 -/
def getMinor : O → M U O O := oneField W "_minor"
/-- Lib/email/headerregistry.py:433-434 -/
def getVersion : O → M U O O := oneField W "_version"
/-- Lib/email/headerregistry.py:445-455 -/
def parseParams (n : Nat) : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let tree ← parseTree W cls value kwds
  if W.isNone (← W.attr "params" tree) = true then putItem W kwds (W.s "params") (← W.call "{}" []) else
  let l ← overP W n (← W.attr "params" tree) [] fun l (name, value) => do
    let a ← W.call "_.lower()" [← W.call "utils._sanitize(_)" [name]]
    return l ++ [W.tup [a, ← W.call "utils._sanitize(_)" [value]]]
  putItem W kwds (W.s "params") (← W.call "dict(_)" [W.lst l])
/-- Lib/email/headerregistry.py:457-459 -/
def initParams : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (p, kw) ← popKw W "params" kw
  W.setattr "_params" self p
  superInit W self args kw
/-- Lib/email/headerregistry.py:462-463 -/
def getParams : O → M U O O := fun self => do W.call "frozendict(_)" [← W.attr "_params" self]
/-- `utils._sanitize(self._parse_tree.name)` -/
def cleanPart (name : String) (self : O) : M U O O := do W.call "utils._sanitize(_)" [← W.attr name (← W.attr "_parse_tree" self)]
/-- Lib/email/headerregistry.py:470-473 -/
def initType : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().init(*_, **_)" [self, args, kw]
  W.setattr "_maintype" self (← cleanPart W "maintype" self)
  W.setattr "_subtype" self (← cleanPart W "subtype" self)
/-- Lib/email/headerregistry.py:476-477 -/
def getMaintype : O → M U O O := oneField W "_maintype"
/-- Lib/email/headerregistry.py:480-481 -/
def getSubtype : O → M U O O := oneField W "_subtype"
/-- Lib/email/headerregistry.py:484-485 -/
def contentType : O → M U O O := fun self => do
  let a ← add W (← W.attr "maintype" self) (W.s "/")
  add W a (← W.attr "subtype" self)
/-- Lib/email/headerregistry.py:492-495 -/
def initDisposition : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().init(*_, **_)" [self, args, kw]
  let cd ← W.attr "content_disposition" (← W.attr "_parse_tree" self)
  W.setattr "_content_disposition" self (← if W.isNone cd = true then pure cd else W.call "utils._sanitize(_)" [cd])
/-- Lib/email/headerregistry.py:498-499 -/
def getDisposition : O → M U O O := oneField W "_content_disposition"
/-- Lib/email/headerregistry.py:509-512 -/
def parseCte : O × O × O → M U O Unit := fun (cls, value, kwds) => do let _ ← parseTree W cls value kwds
/-- Lib/email/headerregistry.py:514-516 -/
def initCte : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().init(*_, **_)" [self, args, kw]
  W.setattr "_cte" self (← cleanPart W "cte" self)
/-- Lib/email/headerregistry.py:519-520 -/
def getCte : O → M U O O := oneField W "_cte"
/-- Lib/email/headerregistry.py:529-532 -/
def parseMessageId : O × O × O → M U O Unit := fun (cls, value, kwds) => do let _ ← parseTree W cls value kwds
/-- Lib/email/headerregistry.py:541-544 -/
def parseReferences : O × O × O → M U O Unit := fun (cls, value, kwds) => do let _ ← parseTree W cls value kwds

/-! ### HeaderRegistry -/

/-- Lib/email/headerregistry.py:578-594 -/
def registryInit : O × Option O × Option O × Option O → M U O Unit := fun (self, base, default, use) => do
  W.setattr "registry" self (← W.call "{}" [])
  W.setattr "base_class" self (base.getD (W.glob "BaseHeader"))
  W.setattr "default_class" self (default.getD (W.glob "UnstructuredHeader"))
  if (← W.truth (use.getD (W.bool true))) = true then do_ W "_.update(_)" [← W.attr "registry" self, W.glob "_default_header_map"]
/-- Lib/email/headerregistry.py:596-600 -/
def mapToType : O × O × O → M U O Unit := fun (self, name, cls) => do
  let r ← W.attr "registry" self
  putItem W r (← W.call "_.lower()" [name]) cls
/-- Lib/email/headerregistry.py:602-604 -/
def getClass : O × O → M U O O := fun (self, name) => do
  let r ← W.attr "registry" self
  let l ← W.call "_.lower()" [name]
  let cls ← W.call "_.get(_, _)" [r, l, ← W.attr "default_class" self]
  let n ← add W (W.s "_") (← W.attr "__name__" cls)
  W.call "type(_, _, _)" [n, W.tup [cls, ← W.attr "base_class" self], ← W.call "{}" []]
/-- Lib/email/headerregistry.py:606-616 -/
def makeHeaderObj : O × O × O → M U O O := fun (self, name, value) => do W.call "_(_, _)" [← idx W self name, name, value]
end
end PyLean.CoreLibs.EmailRest
