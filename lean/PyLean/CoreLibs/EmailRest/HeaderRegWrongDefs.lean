import PyLean.CoreLibs.EmailRest.HeaderReg

/-! Functions that one could write in place of those of headerregistry.py, each with one mistake of meaning. They are refuted in HeaderRegWrong.lean. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- gives the attribute `_username` -/
def wrongDisplay : O → M U O O := fun self => W.attr "_username" self
/-- gives the attribute `_display_name` -/
def wrongUsername : O → M U O O := fun self => W.attr "_display_name" self
/-- gives the attribute `_username` -/
def wrongDomain : O → M U O O := fun self => W.attr "_username" self
/-- gives the attribute `_display_name` -/
def wrongAddresses : O → M U O O := fun self => W.attr "_display_name" self
/-- gives the attribute `_defects` -/
def wrongName : O → M U O O := fun self => W.attr "_defects" self
/-- gives the attribute `_parse_tree` -/
def wrongDatetime : O → M U O O := fun self => W.attr "_parse_tree" self
/-- gives the attribute `_addresses` -/
def wrongGroups : O → M U O O := fun self => W.attr "_addresses" self
/-- gives the attribute `_minor` -/
def wrongMajor : O → M U O O := fun self => W.attr "_minor" self
/-- gives the attribute `_major` -/
def wrongMinor : O → M U O O := fun self => W.attr "_major" self
/-- gives the attribute `_major` -/
def wrongVersion : O → M U O O := fun self => W.attr "_major" self
/-- gives the attribute `_subtype` -/
def wrongMaintype : O → M U O O := fun self => W.attr "_subtype" self
/-- gives the attribute `_maintype` -/
def wrongSubtype : O → M U O O := fun self => W.attr "_maintype" self
/-- gives the attribute `_params` -/
def wrongDisposition : O → M U O O := fun self => W.attr "_params" self
/-- gives the attribute `_parse_tree` -/
def wrongCte : O → M U O O := fun self => W.attr "_parse_tree" self

def hdrInitWith (parts : O → O → O → M U O (O × O)) (late : Bool) : O × Option O × Option O × Option O × Option O → M U O Unit := fun (self, name, username, domain, spec) => do
  let e := W.s ""
  let (name, username, domain, spec) := (name.getD e, username.getD e, domain.getD e, spec.getD W.none)
  if late = true then W.setattr "_display_name" self name
  let inputs ← join W "" (← W.call "filter(_, _)" [W.none, W.tup [name, username, domain, spec]])
  if (← orB (isIn W (W.s "\r") inputs) (isIn W (W.s "\n") inputs)) = true then fail W "ValueError" (cs "invalid arguments; address parts cannot contain CR or LF") else
  let (username, domain) ← parts username domain spec
  if late = false then W.setattr "_display_name" self name
  W.setattr "_username" self username
  W.setattr "_domain" self domain
/-- takes `addr_spec` also where a username is given, and forgets that one -/
def aiSpec : O × Option O × Option O × Option O × Option O → M U O Unit := hdrInitWith W (fun u d p => if W.isNone p = true then return (u, d) else addrParts W W.none W.none p) false
/-- stores the display name before the arguments are tested -/
def aiLate : O × Option O × Option O × Option O × Option O → M U O Unit := hdrInitWith W (addrParts W) true
/-- does not look at what is left of `addr_spec` after the address -/
def aiRest : O × Option O × Option O × Option O × Option O → M U O Unit := hdrInitWith W (fun username domain spec => do
  if W.isNone spec = true then return (username, domain) else
  if (← orB (W.truth username) (W.truth domain)) = true then fail W "TypeError" (cs "addrspec specified when username and/or domain also specified") else
  let (a, _) ← W.pair (← W.call "parser.get_addr_spec(_)" [spec])
  if (← W.truth (← W.attr "all_defects" a)) = true then raise (← idx W (← W.attr "all_defects" a) (W.int 0)) else
  let username ← W.attr "local_part" a
  return (username, ← W.attr "domain" a)) false
def specWith (q : O → M U O O) (bare : M U O O) : O → M U O O := fun self => do
  let lp ← q (← W.attr "username" self)
  if (← W.truth (← W.attr "domain" self)) = true then
    let l ← add W lp (W.s "@")
    add W l (← W.attr "domain" self)
  else if (← W.truth lp) = false then bare else return lp
/-- does not put a username in quotes -/
def asNoQuote : O → M U O O := specWith W (fun x => return x) (return W.s "<>")
/-- gives an empty text for an empty address -/
def asAt : O → M U O O := specWith W (quoted W "parser.DOT_ATOM_ENDS") (return W.s "")
/-- shows `addr_spec` in place of username and domain -/
def arSpec : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let d ← W.attr "display_name" self
  W.call "_.format(_, _, _)" [W.s "{}(display_name={!r}, addr_spec={!r})", c, d, ← W.attr "addr_spec" self]
/-- shows the fields without quotes -/
def arPlain : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let d ← W.attr "display_name" self
  let u ← W.attr "username" self
  W.call "_.format(_, _, _, _)" [W.s "{}(display_name={}, username={}, domain={})", c, d, u, ← W.attr "domain" self]
/-- writes `<<>>` for a name with an empty address -/
def asEmpty : O → M U O O := fun self => do
  let disp ← quoted W "parser.SPECIALS" (← W.attr "display_name" self)
  if (← W.truth disp) = true then W.call "_.format(_, _)" [W.s "{} <{}>", disp, ← W.attr "addr_spec" self] else W.attr "addr_spec" self
/-- puts an address without a name in `<` and `>` too -/
def asBare : O → M U O O := fun self => do
  let disp ← quoted W "parser.SPECIALS" (← W.attr "display_name" self)
  let spec ← if (← W.test "_ == _" [← W.attr "addr_spec" self, W.s "<>"]) = true then pure (W.s "") else W.attr "addr_spec" self
  W.call "_.format(_, _)" [W.s "{} <{}>", disp, spec]
/-- gives False for an object of another class, so that the other is not asked -/
def aeFalse : O × O → M U O O := fun (self, other) => do if (← W.test "isinstance(_, Address)" [other]) = false then return W.bool false else addressEq W (self, other)
/-- does not compare the display names -/
def aeNoName : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, Address)" [other]) = false then return W.glob "NotImplemented" else
  andV W (← sameField W "username" self other) (sameField W "domain" self other)
/-- keeps the list that is given, which can change later -/
def giList : O × Option O × Option O → M U O Unit := fun (self, name, addresses) => do
  W.setattr "_display_name" self (name.getD W.none)
  W.setattr "_addresses" self (addresses.getD W.none)
/-- takes an empty text for a name that is left out -/
def giEmpty : O × Option O × Option O → M U O Unit := fun (self, name, addresses) => groupInit W (self, some (name.getD (W.s "")), addresses)
/-- closes the parenthesis, as the source does not -/
def grClosed : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let d ← W.attr "display_name" self
  W.call "_.format(_, _, _)" [W.s "{}(display_name={!r}, addresses={!r})", c, d, ← W.attr "addresses" self]
/-- gives the text of the group -/
def grStr : O → M U O O := fun self => do return W.str (← W.text self)
/-- writes the form of a group for one address without a name too -/
def gsAlways (n : Nat) : O → M U O O := groupText W n
/-- has no blank after the colon -/
def gsNoBlank (n : Nat) : O → M U O O := fun self => do
  let disp ← W.attr "display_name" self
  let disp ← if W.isNone disp = true then pure disp else quoted W "parser.SPECIALS" disp
  let l ← over W n (← W.attr "addresses" self) [] fun l x => do return l ++ [W.str (← W.text x)]
  W.call "_.format(_, _)" [W.s "{}:{};", disp, ← join W ", " (W.lst l)]
/-- gives False for an object of another class -/
def geFalse : O × O → M U O O := fun (self, other) => do if (← W.test "isinstance(_, Group)" [other]) = false then return W.bool false else groupEq W (self, other)
/-- compares only the names -/
def geName : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, Group)" [other]) = false then return W.glob "NotImplemented" else sameField W "display_name" self other
/-- leaves `decoded` among the keywords of `init` -/
def hnKeeps : O × O × O → M U O O := fun (cls, name, value) => do
  let kwds ← W.call "{_: _}" [W.s "defects", W.lst []]
  do_ W "_.parse(_, _)" [cls, value, kwds]
  if (← asks W "utils._has_surrogates(_)" [← idx W kwds (W.s "decoded")]) = true then
    let t ← W.call "utils._sanitize(_)" [← idx W kwds (W.s "decoded")]
    putItem W kwds (W.s "decoded") t
  let self ← W.call "str.__new__(_, _)" [cls, ← idx W kwds (W.s "decoded")]
  do_ W "_.init(_, **_)" [self, name, kwds]
  return self
/-- keeps surrogates in the text -/
def hnRaw : O × O × O → M U O O := fun (cls, name, value) => do
  let kwds ← W.call "{_: _}" [W.s "defects", W.lst []]
  do_ W "_.parse(_, _)" [cls, value, kwds]
  let self ← W.call "str.__new__(_, _)" [cls, ← idx W kwds (W.s "decoded")]
  delItem W kwds (W.s "decoded")
  do_ W "_.init(_, **_)" [self, name, kwds]
  return self
/-- stores a tuple of the defects -/
def biTuple : O × O × O × O → M U O Unit := fun (self, name, tree, defects) => do
  W.setattr "_name" self name
  W.setattr "_parse_tree" self tree
  W.setattr "_defects" self (← W.call "tuple(_)" [defects])
/-- stores the defects as the tree and the tree as the defects -/
def biTurned : O × O × O × O → M U O Unit := fun (self, name, tree, defects) => baseInit' W (self, name, defects, tree)
/-- gives the list itself, which the caller can change -/
def gdList : O → M U O O := fun self => W.attr "_defects" self
/-- gives the defects of the tree -/
def gdTree : O → M U O O := fun self => do W.call "tuple(_)" [← W.attr "all_defects" (← W.attr "_parse_tree" self)]
/-- leaves the state out, so that the copy has no name -/
def rdNoState : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let b ← W.attr "__bases__" (← W.attr "__class__" self)
  return W.tup [W.glob "_reconstruct_header", W.tup [c, b, W.str (← W.text self)]]
/-- gives the bases before the name -/
def rdSwap : O → M U O O := fun self => do
  let c ← W.attr "__name__" (← W.attr "__class__" self)
  let b ← W.attr "__bases__" (← W.attr "__class__" self)
  let t ← W.text self
  return W.tup [W.glob "_reconstruct_header", W.tup [b, c, W.str t], ← W.call "_.__getstate__()" [self]]
/-- calls the class, which parses the value again -/
def rcCall : O × O → M U O O := fun (cls, value) => W.call "_(_)" [cls, value]
/-- takes the value for the class -/
def rcTurned : O × O → M U O O := fun (cls, value) => W.call "str.__new__(_, _)" [value, cls]
def foldWith (blank tree : Bool) : O × O → M U O O := fun (self, policy) => do
  let a ← W.call "parser.ValueTerminal(_, _)" [← W.attr "name" self, W.s "header-name"]
  let b ← W.call "parser.ValueTerminal(_, _)" [W.s ":", W.s "header-sep"]
  let header ← W.call "parser.Header(_)" [W.lst [← W.call "parser.HeaderLabel(_)" [W.lst [a, b]]]]
  let t ← W.truth (← W.attr "_parse_tree" self)
  if (t || blank) = true then
    let w ← W.call "parser.WhiteSpaceTerminal(_, _)" [W.s " ", W.s "fws"]
    do_ W "_.append(_)" [header, ← W.call "parser.CFWSList(_)" [W.lst [w]]]
  if (t || tree) = true then do_ W "_.append(_)" [header, ← W.attr "_parse_tree" self]
  W.call "_.fold(policy=_)" [header, policy]
/-- puts a blank after the colon of an empty header too -/
def foAlways : O × O → M U O O := foldWith W true true
/-- does not append a tree that is empty -/
def foNoTree : O × O → M U O O := foldWith W false false
/-- calls the new class -/
def rhCall : O × O × O → M U O O := fun (name, bases, value) => do W.call "_(_)" [← W.call "type(_, _, _)" [name, bases, ← W.call "{}" []], value]
/-- gives the bases as the name -/
def rhTurned : O × O × O → M U O O := fun (name, bases, value) => reconstructHeader W (bases, name, value)
/-- stores the value as it is given in place of the text of the tree -/
def puValue : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  putItem W kwds (W.s "parse_tree") (← W.call "_.value_parser(_)" [cls, value])
  putItem W kwds (W.s "decoded") value
/-- does not store the tree -/
def puOrder : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  putItem W kwds (W.s "decoded") (W.str (← W.text (← W.call "_.value_parser(_)" [cls, value])))
def dateWith (empty : O → M U O Unit) (bad : O → O → M U O Unit) (cont : O → O → O → M U O Unit) : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  if (← W.truth value) = false then empty kwds
  else if (← W.test "isinstance(_, str)" [value]) = false then dateOf W cls kwds value else
    putItem W kwds (W.s "decoded") value
    match ← tryX (do return Sum.inl (← W.call "utils.parsedate_to_datetime(_)" [value])) (on W "ValueError" fun e => return Sum.inr e) with
    | .inl d => cont cls kwds d
    | .inr e => bad kwds e
def noDate (kwds : O) (missing : Bool) : M U O Unit := do
  if missing = true then addDefect W kwds (W.call "errors.HeaderMissingRequiredValue()" [])
  putItem W kwds (W.s "datetime") W.none
  putItem W kwds (W.s "decoded") (W.s "")
  putItem W kwds (W.s "parse_tree") (← W.call "parser.TokenList()" [])
def badDate (kwds _ : O) : M U O Unit := do
  addDefect W kwds (W.call "errors.InvalidDateDefect(_)" [W.s "Invalid date value or format"])
  putItem W kwds (W.s "datetime") W.none
  putItem W kwds (W.s "parse_tree") (← W.call "parser.TokenList()" [])
/-- raises the ValueError for a date that cannot be parsed -/
def pdRaises : O × O × O → M U O Unit := dateWith W (fun k => noDate W k true) (fun _ e => raise e) (dateOf W)
/-- keeps the text of the header, where the normal form of the date is documented -/
def pdRaw : O × O × O → M U O Unit := dateWith W (fun k => noDate W k true) (badDate W) fun cls kwds d => do
  putItem W kwds (W.s "datetime") d
  putItem W kwds (W.s "parse_tree") (← W.call "_.value_parser(_)" [cls, ← idx W kwds (W.s "decoded")])
/-- has no defect for an empty value -/
def pdNoDefect : O × O × O → M U O Unit := dateWith W (fun k => noDate W k false) (badDate W) (dateOf W)
/-- leaves `datetime` among the keywords -/
def idKeeps : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (d, _) ← popKw W "datetime" kw
  W.setattr "_datetime" self d
  superInit W self args kw
/-- takes None where `datetime` is missing -/
def idNone : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (d, kw) := match kw.find? (·.1 == "datetime") with | some p => (p.2, kw.eraseP (·.1 == "datetime")) | none => (W.none, kw)
  W.setattr "_datetime" self d
  superInit W self args kw
/-- does not look at the rest -/
def apSilent : O → M U O O := fun value => do return (← W.pair (← W.call "parser.get_address_list(_)" [value])).1
/-- gives the pair of list and rest -/
def apPair : O → M U O O := fun value => W.call "parser.get_address_list(_)" [value]
def addressWith (groups : O → O → O → M U O (List O × O)) (twice : Bool) : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let (groups, defects) ← groups cls value kwds
  putItem W kwds (W.s "groups") (W.lst groups)
  putItem W kwds (W.s "defects") defects
  let texts ← eachX (fun l item => do return l ++ [W.str (← W.text item)]) groups []
  putItem W kwds (W.s "decoded") (← join W ", " (W.lst texts))
  if (← isIn W (W.s "parse_tree") kwds) = false || twice then
    putItem W kwds (W.s "parse_tree") (← W.call "_.value_parser(_)" [cls, ← idx W kwds (W.s "decoded")])
/-- leaves an Address as it is and does not make a Group of it -/
def paNoWrap (n : Nat) : O × O × O → M U O Unit := addressWith W (fun cls value kwds => do
  if (← W.test "isinstance(_, str)" [value]) = true then groupsOf W n cls value kwds
  else if (← W.test "hasattr(_, '__iter__')" [value]) = false then return ([value], W.lst [])
  else return (← over W n value [] (fun l x => return l ++ [x]), W.lst [])) false
/-- parses the normal form again, so that the tree is not that of the source -/
def paTwice (n : Nat) : O × O × O → M U O Unit := addressWith W (groupsOf W n) true
/-- forgets the defects of the tree -/
def paNoDefects (n : Nat) : O × O × O → M U O Unit := addressWith W (fun cls value kwds => do let (g, _) ← groupsOf W n cls value kwds; return (g, W.lst [])) false
/-- stores the list that is given -/
def iaList : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (g, kw) ← popKw W "groups" kw
  W.setattr "_groups" self g
  W.setattr "_addresses" self W.none
  superInit W self args kw
/-- does not set `_addresses`, which the property reads -/
def iaNoCache : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (g, kw) ← popKw W "groups" kw
  W.setattr "_groups" self (← W.call "tuple(_)" [g])
  superInit W self args kw
/-- does not store the tuple -/
def gaNoCache (n : Nat) : O → M U O O := fun self => do
  let a ← W.attr "_addresses" self
  if W.isNone a = false then return a else
  return W.tup (← over W n (← W.attr "_groups" self) [] fun l group => do over W n (← W.attr "addresses" group) l fun l a => return l ++ [a])
/-- gives a tuple of tuples, one for each group -/
def gaGroups (n : Nat) : O → M U O O := fun self => do
  if W.isNone (← W.attr "_addresses" self) = true then
    let l ← over W n (← W.attr "_groups" self) [] fun l group => do return l ++ [← W.attr "addresses" group]
    W.setattr "_addresses" self (W.tup l)
  W.attr "_addresses" self
/-- gives the first of several addresses -/
def adFirst : O → M U O O := fun self => do idx W (← W.attr "addresses" self) (W.int 0)
/-- gives None if there is not just one -/
def adNone : O → M U O O := fun self => do if (← W.num "len(_)" [← W.attr "addresses" self]) ≠ 1 then return W.none else idx W (← W.attr "addresses" self) (W.int 0)
/-- keeps a main version without a minor one -/
def pvMajor : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let tree ← parseTree W cls value kwds
  putItem W kwds (W.s "major") (← W.attr "major" tree)
  putItem W kwds (W.s "minor") (← W.attr "minor" tree)
  if W.isNone (← W.attr "minor" tree) = false then
    let a ← idx W kwds (W.s "major")
    putItem W kwds (W.s "version") (← W.call "_.format(_, _)" [W.s "{}.{}", a, ← idx W kwds (W.s "minor")])
  else putItem W kwds (W.s "version") W.none
/-- takes the text of the header as the version -/
def pvText : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let tree ← parseTree W cls value kwds
  putItem W kwds (W.s "major") (← if W.isNone (← W.attr "minor" tree) = true then pure W.none else W.attr "major" tree)
  putItem W kwds (W.s "minor") (← W.attr "minor" tree)
  putItem W kwds (W.s "version") (← idx W kwds (W.s "decoded"))
/-- takes `major` before `version`, so that another one is named if both are missing -/
def ivOrder : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (a, kw) ← popKw W "major" kw
  let (b, kw) ← popKw W "minor" kw
  let (v, kw) ← popKw W "version" kw
  W.setattr "_version" self v
  W.setattr "_major" self a
  W.setattr "_minor" self b
  superInit W self args kw
/-- leaves the three among the keywords -/
def ivKeeps : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (v, _) ← popKw W "version" kw
  W.setattr "_version" self v
  let (v, _) ← popKw W "major" kw
  W.setattr "_major" self v
  let (v, _) ← popKw W "minor" kw
  W.setattr "_minor" self v
  superInit W self args kw
def paramsWith (name val : O → M U O O) (n : Nat) : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let tree ← parseTree W cls value kwds
  if W.isNone (← W.attr "params" tree) = true then putItem W kwds (W.s "params") (← W.call "{}" []) else
  let l ← overP W n (← W.attr "params" tree) [] fun l (a, b) => do
    let a ← name (← W.call "utils._sanitize(_)" [a])
    return l ++ [W.tup [a, ← val (← W.call "utils._sanitize(_)" [b])]]
  putItem W kwds (W.s "params") (← W.call "dict(_)" [W.lst l])
/-- keeps the case of the names -/
def ppCase (n : Nat) : O × O × O → M U O Unit := paramsWith W (fun x => return x) (fun x => return x) n
/-- writes the values in lower case too -/
def ppLowerValue (n : Nat) : O × O × O → M U O Unit := paramsWith W (fun x => W.call "_.lower()" [x]) (fun x => W.call "_.lower()" [x]) n
/-- leaves `params` among the keywords -/
def ipKeeps : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (p, _) ← popKw W "params" kw
  W.setattr "_params" self p
  superInit W self args kw
/-- calls `init` of the next class first -/
def ipLate : O × O × List (String × O) → M U O Unit := fun (self, args, kw) => do
  let (p, kw) ← popKw W "params" kw
  superInit W self args kw
  W.setattr "_params" self p
/-- gives the dict itself, which the caller can change -/
def gpRaw : O → M U O O := fun self => W.attr "_params" self
/-- gives a view of the dict, as before 3.15 -/
def gpDict : O → M U O O := fun self => do W.call "MappingProxyType(_)" [← W.attr "_params" self]
/-- reads the tree before `init` of the next class has set it -/
def itEarly : O × O × O → M U O Unit := fun (self, args, kw) => do
  W.setattr "_maintype" self (← cleanPart W "maintype" self)
  W.setattr "_subtype" self (← cleanPart W "subtype" self)
  do_ W "super().init(*_, **_)" [self, args, kw]
/-- takes the subtype for the main type -/
def itSwap : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().init(*_, **_)" [self, args, kw]
  W.setattr "_maintype" self (← cleanPart W "subtype" self)
  W.setattr "_subtype" self (← cleanPart W "maintype" self)
/-- has no slash -/
def ctNoSlash : O → M U O O := fun self => do add W (← W.attr "maintype" self) (← W.attr "subtype" self)
/-- has the subtype first -/
def ctTurned : O → M U O O := fun self => do
  let a ← add W (← W.attr "subtype" self) (W.s "/")
  add W a (← W.attr "maintype" self)
/-- gives None to `_sanitize` too -/
def inAlways : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().init(*_, **_)" [self, args, kw]
  W.setattr "_content_disposition" self (← cleanPart W "content_disposition" self)
/-- keeps surrogates -/
def inRaw : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().init(*_, **_)" [self, args, kw]
  W.setattr "_content_disposition" self (← W.attr "content_disposition" (← W.attr "_parse_tree" self))
/-- stores the value as it is given in place of the text of the tree -/
def ptValue : O × O × O → M U O Unit := fun (cls, value, kwds) => do
  let tree ← W.call "_.value_parser(_)" [cls, value]
  putItem W kwds (W.s "parse_tree") tree
  putItem W kwds (W.s "decoded") value
  let l ← idx W kwds (W.s "defects")
  do_ W "_.extend(_)" [l, ← W.attr "all_defects" tree]
/-- forgets the defects of the tree -/
def ptNoDefects : O × O × O → M U O Unit := parseUnstructured W
/-- keeps surrogates -/
def icRaw : O × O × O → M U O Unit := fun (self, args, kw) => do
  do_ W "super().init(*_, **_)" [self, args, kw]
  W.setattr "_cte" self (← W.attr "cte" (← W.attr "_parse_tree" self))
/-- reads the tree before `init` of the next class has set it -/
def icEarly : O × O × O → M U O Unit := fun (self, args, kw) => do
  W.setattr "_cte" self (← cleanPart W "cte" self)
  do_ W "super().init(*_, **_)" [self, args, kw]
/-- begins empty whatever is asked for -/
def riNever : O × Option O × Option O × Option O → M U O Unit := fun (self, base, default, _) => registryInit W (self, base, default, some (W.bool false))
/-- takes the default map itself, so that `map_to_type` changes it for all -/
def riShared : O × Option O × Option O × Option O → M U O Unit := fun (self, base, default, use) => do
  W.setattr "registry" self (← if (← W.truth (use.getD (W.bool true))) = true then pure (W.glob "_default_header_map") else W.call "{}" [])
  W.setattr "base_class" self (base.getD (W.glob "BaseHeader"))
  W.setattr "default_class" self (default.getD (W.glob "UnstructuredHeader"))
/-- stores the name as it is written -/
def mtCase : O × O × O → M U O Unit := fun (self, name, cls) => do putItem W (← W.attr "registry" self) name cls
/-- changes the default class -/
def mtClass : O × O × O → M U O Unit := fun (self, _, cls) => W.setattr "default_class" self cls
/-- looks for the name as it is written -/
def gcCase : O × O → M U O O := fun (self, name) => do
  let r ← W.attr "registry" self
  let cls ← W.call "_.get(_, _)" [r, name, ← W.attr "default_class" self]
  let n ← add W (W.s "_") (← W.attr "__name__" cls)
  W.call "type(_, _, _)" [n, W.tup [cls, ← W.attr "base_class" self], ← W.call "{}" []]
/-- has the base class first, so that its methods win -/
def gcOrder : O × O → M U O O := fun (self, name) => do
  let r ← W.attr "registry" self
  let l ← W.call "_.lower()" [name]
  let cls ← W.call "_.get(_, _)" [r, l, ← W.attr "default_class" self]
  let n ← add W (W.s "_") (← W.attr "__name__" cls)
  W.call "type(_, _, _)" [n, W.tup [← W.attr "base_class" self, cls], ← W.call "{}" []]
/-- gives the value as the name -/
def moSwap : O × O × O → M U O O := fun (self, name, value) => do W.call "_(_, _)" [← idx W self name, value, name]
/-- does not give the name to the class -/
def moNoName : O × O × O → M U O O := fun (self, name, value) => do W.call "_(_)" [← idx W self name, value]
end
end PyLean.CoreLibs.EmailRest
