import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/message.py:418-983, CPython 3.15.2: the headers of a Message as a mapping, the content type and its parameters. `W.lst l` in an attribute is a new list with these items. `missing = object()` is a step that gives an object. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `self.policy.m(a, b)` -/
def byPolicy (m : String) (self a b : O) : M U O O := do W.call m [← W.attr "policy" self, a, b]

/-! ### The headers as a mapping -/

/-- Lib/email/message.py:418-420 -/
def msgLen : O → M U O O := fun self => do return W.int (← W.num "len(_)" [← W.attr "_headers" self])
/-- Lib/email/message.py:422-431 -/
def msgGetitem : O × O → M U O O := fun (self, name) => W.call "_.get(_)" [self, name]
/-- ValueError if there are already as many headers of the name as `max` says, Lib/email/message.py:441-448 -/
def countNames (n : Nat) (self name max : O) : M U O Unit := do
  let l ← W.call "_.lower()" [name]
  let _ ← overP W n (← W.attr "_headers" self) (0 : Int) fun found (k, _) => do
    if (← lowerIs W k l) = false then return found
    if (← W.test "_ >= _" [W.int (found + 1), max]) = true then failO W "ValueError" (← W.call "_.format(_, _)" [W.s "There may be at most {} {} headers in a message", max, name])
    return found + 1
/-- Lib/email/message.py:433-449 -/
def msgSetitem (n : Nat) : O × O × O → M U O Unit := fun (self, name, val) => do
  let max ← W.call "_.header_max_count(_)" [← W.attr "policy" self, name]
  if (← W.truth max) = true then countNames W n self name max
  let l ← W.attr "_headers" self
  do_ W "_.append(_)" [l, ← byPolicy W "_.header_store_parse(_, _)" self name val]
/-- Lib/email/message.py:451-461 -/
def msgDelitem (n : Nat) : O × O → M U O Unit := fun (self, name) => do
  let name ← W.call "_.lower()" [name]
  let new ← overP W n (← W.attr "_headers" self) [] fun l (k, v) => do
    if (← W.test "_ != _" [← W.call "_.lower()" [k], name]) = true then return l ++ [W.tup [k, v]] else return l
  W.setattr "_headers" self (W.lst new)
/-- Lib/email/message.py:463-468 -/
def msgContains (n : Nat) : O × O → M U O O := fun (self, name) => do
  let l ← W.call "_.lower()" [name]
  overEP W n (← W.attr "_headers" self) () (fun _ (k, _) => do
    if (← W.test "_ == _" [l, ← W.call "_.lower()" [k]]) = true then return .inr (W.bool true) else return .inl ()) fun _ => W.bool false
/-- Lib/email/message.py:470-472, a generator -/
def msgIter (n : Nat) : O → M U O Unit := fun self => do overP W n (← W.attr "_headers" self) () fun _ (k, _) => do_ W "yield _" [k]
/-- `[f(k, v) for k, v in self._headers]` -/
def eachHeader (n : Nat) (self : O) (f : O → O → M U O O) : M U O O := do return W.lst (← overP W n (← W.attr "_headers" self) [] fun l (k, v) => do return l ++ [← f k v])
/-- Lib/email/message.py:474-482, 484-493 and 495-504 -/
def msgKeys (n : Nat) : O → M U O O := fun self => eachHeader W n self fun k _ => return k
def msgValues (n : Nat) : O → M U O O := fun self => eachHeader W n self fun k v => byPolicy W "_.header_fetch_parse(_, _)" self k v
def msgItems (n : Nat) : O → M U O O := fun self => eachHeader W n self fun k v => do return W.tup [k, ← byPolicy W "_.header_fetch_parse(_, _)" self k v]
/-- Lib/email/message.py:506-516 -/
def msgGet (n : Nat) : O × O × Option O → M U O O := fun (self, name, failobj) => do
  let name ← W.call "_.lower()" [name]
  overEP W n (← W.attr "_headers" self) () (fun _ (k, v) => do
    if (← lowerIs W k name) = true then return .inr (← byPolicy W "_.header_fetch_parse(_, _)" self k v) else return .inl ()) fun _ => failobj.getD W.none
/-- Lib/email/message.py:523-528 -/
def setRaw : O × O × O → M U O Unit := fun (self, name, value) => do do_ W "_.append(_)" [← W.attr "_headers" self, W.tup [name, value]]
/-- Lib/email/message.py:530-535 -/
def rawItems : O → M U O O := fun self => do W.call "iter(_)" [← W.call "_.copy()" [← W.attr "_headers" self]]
/-- Lib/email/message.py:541-557 -/
def getAll (n : Nat) : O × O × Option O → M U O O := fun (self, name, failobj) => do
  let name ← W.call "_.lower()" [name]
  let l ← overP W n (← W.attr "_headers" self) [] fun l (k, v) => do
    if (← lowerIs W k name) = true then return l ++ [← byPolicy W "_.header_fetch_parse(_, _)" self k v] else return l
  return if l.isEmpty = true then failobj.getD W.none else W.lst l
/-- Lib/email/message.py:559-587 -/
def addHeader : O × O × O × List (O × O) → M U O Unit := fun (self, name, value, params) => do
  let parts ← eachX (fun l (k, v) => do
    let k ← W.call "_.replace(_, _)" [k, W.s "_", W.s "-"]
    if W.isNone v = true then return l ++ [k] else return l ++ [← W.call "_formatparam(_, _)" [k, v]]) params []
  let parts := if W.isNone value = true then parts else value :: parts
  putItem W self name (← join W "; " (W.lst parts))
/-- Lib/email/message.py:589-602. `zip` of the numbers and the headers: when the numbers are at their end no header is asked for. -/
def replaceHeader (n : Nat) : O × O × O → M U O Unit := fun (self, name, value) => do
  let name ← W.call "_.lower()" [name]
  let len ← W.num "len(_)" [← W.attr "_headers" self]
  let it ← W.call "iter(_)" [← W.attr "_headers" self]
  let found ← whileX W (fun (i : Int) => do
    if i ≥ len then return .inr false else
    nextOr W it (return .inr false) fun x => do
      let (k, _) ← W.pair x
      if (← lowerIs W k name) = true then
        let v ← byPolicy W "_.header_store_parse(_, _)" self k value
        putItem W (← W.attr "_headers" self) (W.int i) v
        return .inr true
      else return .inl (i + 1)) n 0
  if found = false then raise (W.exc "KeyError" [name])

/-! ### The content type -/

/-- `_splitparam(value)[0].lower()` -/
def mainValue (value : O) : M U O O := do W.call "_.lower()" [← idx W (← W.call "_splitparam(_)" [value]) (W.int 0)]
/-- Lib/email/message.py:608-630 -/
def contentType : O → M U O O := fun self => do
  let missing ← W.call "object()" []
  let value ← W.call "_.get(_, _)" [self, W.s "content-type", missing]
  if W.same value missing = true then W.call "_.get_default_type()" [self] else
  let t ← mainValue W value
  if (← W.num "_.count(_)" [t, W.s "/"]) ≠ 1 then return W.s "text/plain" else return t
/-- `self.get_content_type().split('/')[i]`, Lib/email/message.py:632-639 (0) and 641-648 (1) -/
def typePart (i : Int) : O → M U O O := fun self => do idx W (← W.call "_.split(_)" [← W.call "_.get_content_type()" [self], W.s "/"]) (W.int i)

/-! ### The parameters -/

/-- Name and value of one parameter, Lib/email/message.py:677-685 -/
def nameValue (p : O) : M U O O :=
  tryX (do
      let (name, val) ← W.pair (← W.call "_.split(_, _)" [p, W.s "=", W.int 1])
      let name ← W.call "_.strip()" [name]
      return W.tup [name, ← W.call "_.strip()" [val]])
    (on W "ValueError" fun _ => do return W.tup [← W.call "_.strip()" [p], W.s ""])
/-- Lib/email/message.py:668-687 -/
def paramsKept (n : Nat) : O × O × O → M U O O := fun (self, failobj, header) => do
  let missing ← W.call "object()" []
  let value ← W.call "_.get(_, _)" [self, header, missing]
  if W.same value missing = true then return failobj else
  let l ← over W n (← W.call "_parseparam(_)" [value]) [] fun l p => do return l ++ [← nameValue W p]
  W.call "utils.decode_params(_)" [W.lst l]
structure ParamsArgs (O : Type) where
  self : O
  failobj : Option O
  header : Option O
  unquote : Option O
/-- Lib/email/message.py:689-709 -/
def getParams (n : Nat) : ParamsArgs O → M U O O := fun a => do
  let missing ← W.call "object()" []
  let params ← W.call "_._get_params_preserve(_, _)" [a.self, missing, a.header.getD (W.s "content-type")]
  if W.same params missing = true then return a.failobj.getD W.none else
  if (← W.truth (a.unquote.getD (W.bool true))) = true then
    return W.lst (← overP W n params [] fun l (k, v) => do return l ++ [W.tup [k, ← W.call "_unquotevalue(_)" [v]]])
  else return params
/-- Lib/email/message.py:711-743 -/
def getParam (n : Nat) : O × ParamsArgs O → M U O O := fun (param, a) => do
  let header := a.header.getD (W.s "content-type")
  let failobj := a.failobj.getD W.none
  if (← isIn W header a.self) = false then return failobj else
  overEP W n (← W.call "_._get_params_preserve(_, _)" [a.self, failobj, header]) () (fun _ (k, v) => do
    let l ← W.call "_.lower()" [k]
    if (← W.test "_ == _" [l, ← W.call "_.lower()" [param]]) = true then
      if (← W.truth (a.unquote.getD (W.bool true))) = true then return .inr (← W.call "_unquotevalue(_)" [v]) else return .inr v
    else return .inl ()) fun _ => failobj
/-- `ctype` with one more parameter: alone if there is nothing yet, else after `; ` -/
def addPart (ctype part : O) : M U O O := do if (← W.truth ctype) = false then return part else join W "; " (W.lst [ctype, part])
structure SetArgs (O : Type) where
  self : O
  param : O
  value : O
  header : Option O
  requote : Option O
  charset : Option O
  language : Option O
  replace : Option O
/-- The new text of the header, Lib/email/message.py:763-788 -/
def paramText (n : Nat) (a : SetArgs O) : M U O O := do
  let header := a.header.getD (W.s "Content-Type")
  let requote := a.requote.getD (W.bool true)
  let value ← if (← W.test "isinstance(_, tuple)" [a.value]) = true then pure a.value else
    if (← W.truth (a.charset.getD W.none)) = true then pure (W.tup [a.charset.getD W.none, a.language.getD (W.s ""), a.value]) else pure a.value
  let ctype ← if (← andB (do let b ← isIn W header a.self; pure !b) (lowerIs W header (W.s "content-type"))) = true then pure (W.s "text/plain") else W.call "_.get(_)" [a.self, header]
  if (← asks W "_.get_param(_, header=_)" [a.self, a.param, header]) = false then
    if (← W.truth ctype) = false then W.call "_formatparam(_, _, _)" [a.param, value, requote]
    else do join W "; " (W.lst [ctype, ← W.call "_formatparam(_, _, _)" [a.param, value, requote]])
  else
    overP W n (← W.call "_.get_params(header=_, unquote=_)" [a.self, header, requote]) (W.s "") fun ctype (k, v) => do
      let l ← W.call "_.lower()" [k]
      let part ← if (← W.test "_ == _" [l, ← W.call "_.lower()" [a.param]]) = true then W.call "_formatparam(_, _, _)" [a.param, value, requote] else W.call "_formatparam(_, _, _)" [k, v, requote]
      addPart W ctype part
/-- Lib/email/message.py:745-794 -/
def setParam (n : Nat) : SetArgs O → M U O Unit := fun a => do
  let header := a.header.getD (W.s "Content-Type")
  let ctype ← paramText W n a
  if (← W.test "_ != _" [ctype, ← W.call "_.get(_)" [a.self, header]]) = true then
    if (← W.truth (a.replace.getD (W.bool false))) = true then do_ W "_.replace_header(_, _)" [a.self, header, ctype]
    else
      delItem W a.self header
      putItem W a.self header ctype
/-- Lib/email/message.py:796-816 -/
def delParam (n : Nat) : O × O × Option O × Option O → M U O Unit := fun (self, param, header, requote) => do
  let header := header.getD (W.s "content-type")
  let requote := requote.getD (W.bool true)
  if (← isIn W header self) = true then
    let new ← overP W n (← W.call "_.get_params(header=_, unquote=_)" [self, header, requote]) (W.s "") fun new (p, v) => do
      let l ← W.call "_.lower()" [p]
      if (← W.test "_ != _" [l, ← W.call "_.lower()" [param]]) = false then return new else
      if (← W.truth new) = false then W.call "_formatparam(_, _, _)" [p, v, requote]
      else do join W "; " (W.lst [new, ← W.call "_formatparam(_, _, _)" [p, v, requote]])
    if (← W.test "_ != _" [new, ← W.call "_.get(_)" [self, header]]) = true then
      delItem W self header
      putItem W self header new
/-- Lib/email/message.py:818-848 -/
def setType (n : Nat) : O × O × Option O × Option O → M U O Unit := fun (self, type, header, requote) => do
  let header := header.getD (W.s "Content-Type")
  let requote := requote.getD (W.bool true)
  if (← W.num "_.count(_)" [type, W.s "/"]) ≠ 1 then raise (W.exc "ValueError" []) else
  if (← lowerIs W header (W.s "content-type")) = true then
    delItem W self (W.s "mime-version")
    putItem W self (W.s "MIME-Version") (W.s "1.0")
  if (← isIn W header self) = false then putItem W self header type else
  let params ← W.call "_.get_params(header=_, unquote=_)" [self, header, requote]
  delItem W self header
  putItem W self header type
  overP W n (← W.call "_[_:]" [params, W.int 1]) () fun _ (p, v) => do_ W "_.set_param(_, _, _, _)" [self, p, v, header, requote]
/-- Lib/email/message.py:850-864 -/
def getFilename : O × Option O → M U O O := fun (self, failobj) => do
  let missing ← W.call "object()" []
  let f ← W.call "_.get_param(_, _, _)" [self, W.s "filename", missing, W.s "content-disposition"]
  let f ← if W.same f missing = true then W.call "_.get_param(_, _, _)" [self, W.s "name", missing, W.s "content-type"] else pure f
  if W.same f missing = true then return failobj.getD W.none else
  W.call "_.strip()" [← W.call "utils.collapse_rfc2231_value(_)" [f]]
/-- Lib/email/message.py:866-877 -/
def getBoundary : O × Option O → M U O O := fun (self, failobj) => do
  let missing ← W.call "object()" []
  let b ← W.call "_.get_param(_, _)" [self, W.s "boundary", missing]
  if W.same b missing = true then return failobj.getD W.none else
  W.call "_.rstrip()" [← W.call "utils.collapse_rfc2231_value(_)" [b]]
/-- `('boundary', '"%s"' % boundary)` -/
def boundaryPair (boundary : O) : M U O (O × O) := do return (W.s "boundary", ← fmt W "\"%s\"" boundary)
/-- The parameters with the new boundary, Lib/email/message.py:895-907 -/
def withBoundary (n : Nat) (params boundary : O) : M U O (List (O × O)) := do
  let (l, found) ← overP W n params ([], false) fun (l, found) (k, v) => do
    if (← lowerIs W k (W.s "boundary")) = true then return (l ++ [← boundaryPair W boundary], true) else return (l ++ [(k, v)], found)
  if found = true then return l else return l ++ [← boundaryPair W boundary]
/-- The text of the parameters, Lib/email/message.py:912-918 -/
def paramsText (params : List (O × O)) : M U O O := do
  let parts ← eachX (fun l (k, v) => do if (← W.test "_ == _" [v, W.s ""]) = true then return l ++ [k] else return l ++ [← fmt W "%s=%s" (W.tup [k, v])]) params []
  join W "; " (W.lst parts)
/-- Lib/email/message.py:879-923 -/
def setBoundary (n : Nat) : O × O → M U O Unit := fun (self, boundary) => do
  let missing ← W.call "object()" []
  let params ← W.call "_._get_params_preserve(_, _)" [self, missing, W.s "content-type"]
  if W.same params missing = true then fail W "errors.HeaderParseError" (cs "No Content-Type header found") else
  let new ← withBoundary W n params boundary
  let hs ← overP W n (← W.attr "_headers" self) [] fun l (h, v) => do
    if (← lowerIs W h (W.s "content-type")) = true then
      let val ← paramsText W new
      return l ++ [← byPolicy W "_.header_store_parse(_, _)" self h val]
    else return l ++ [W.tup [h, v]]
  W.setattr "_headers" self (W.lst hs)
/-- The charset of a parameter that is a tuple, Lib/email/message.py:938-946 -/
def charsetText (c : O) : M U O O := do
  let p ← orV W (← idx W c (W.int 0)) (return W.s "us-ascii")
  tryX (do
      let b ← W.call "_.encode(_)" [← idx W c (W.int 2), W.s "raw-unicode-escape"]
      W.call "str(_, _)" [b, p])
    (onAny W ["LookupError", "UnicodeError"] fun _ => idx W c (W.int 2))
/-- Lib/email/message.py:925-953 -/
def contentCharset : O × Option O → M U O O := fun (self, failobj) => do
  let missing ← W.call "object()" []
  let c ← W.call "_.get_param(_, _)" [self, W.s "charset", missing]
  if W.same c missing = true then return failobj.getD W.none else
  let c ← if (← W.test "isinstance(_, tuple)" [c]) = true then charsetText W c else pure c
  let ascii ← tryX (do do_ W "_.encode(_)" [c, W.s "us-ascii"]; return true) (on W "UnicodeError" fun _ => return false)
  if ascii = false then return failobj.getD W.none else W.call "_.lower()" [c]
/-- Lib/email/message.py:955-971 -/
def getCharsets (n : Nat) : O × Option O → M U O O := fun (self, failobj) => do
  return W.lst (← over W n (← W.call "_.walk()" [self]) [] fun l p => do return l ++ [← W.call "_.get_content_charset(_)" [p, failobj.getD W.none]])
/-- Lib/email/message.py:973-983 -/
def disposition : O → M U O O := fun self => do
  let v ← W.call "_.get(_)" [self, W.s "content-disposition"]
  if W.isNone v = true then return W.none else mainValue W v
end
end PyLean.CoreLibs.EmailMod
