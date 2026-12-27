import PyLean.CoreLibs.EmailMod.MsgTape

/-! Functions that one could write in place of those of message.py, each with one mistake of meaning. They are refuted in MsgWrongA.lean, MsgWrongB.lean and MsgWrongC.lean. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `_splitparam` that gives the empty text, not None, where there is no `;` -/
def splitEmpty : O → M U O O := fun param => do
  let (a, _, b) ← W.triple (← W.call "_.partition(_)" [W.str (← W.text param), W.s ";"])
  let a ← W.call "_.strip()" [a]
  return W.tup [a, ← W.call "_.strip()" [b]]
/-- `_formatparam` that writes `name=""` for an empty value -/
def formatEmpty : O × Option O × Option O → M U O O := fun (param, value, quote) => do
  let v := value.getD W.none
  if W.isNone v = true then return param
  if (← W.num "len(_)" [v]) = 0 then pairText W "%s=\"%s\"" param v else formatParam W (param, value, quote)
/-- `_parseparam` that ends a parameter at the next `;`, in quotes or not -/
def parsePlain (n : Nat) : O → M U O O := fun x => do
  let s := W.str (cs ";" ++ (← W.text x))
  let l ← whileX W (fun (start, plist) => do
    if (← W.num "_.find(_, _)" [s, W.s ";", W.int start]) = start then
      let e ← W.num "_.find(_, _)" [s, W.s ";", W.int (start + 1)]
      let e ← if e < 0 then W.num "len(_)" [s] else pure e
      return .inl (e, plist ++ [← oneParam W s (start + 1) e])
    else return .inr plist) n (0, [])
  return W.lst l
/-- `_unquotevalue` that gives only the text of a tuple -/
def unquoteThird : O → M U O O := fun value => do
  if (← W.test "isinstance(_, tuple)" [value]) = true then W.call "utils.unquote(_)" [← idx W value (W.int 2)] else W.call "utils.unquote(_)" [value]
/-- `_decode_uu` that begins to decode at the first line, without a look for `begin` -/
def decodeAll (n : Nat) : O → M U O O := fun encoded => do
  let it ← W.call "iter(_)" [← W.call "_.splitlines()" [encoded]]
  let l ← overE W n it [] (fun l line => do
    if (← W.truth line) = false then fail W "ValueError" (cs "Truncated input")
    else if (← W.test "_ == _" [← W.call "_.strip(_)" [line, W.glob "b' \\t\\r\\n\\x0c'"], W.glob "b'end'"]) = true then return .inr l
    else return .inl (l ++ [← uuLine W line])) fun l => l
  W.call "_.join(_)" [W.glob "b''", W.lst l]
/-- `Message.__init__` with an empty list as the payload -/
def initList : O × Option O → M U O Unit := fun (self, policy) => do
  W.setattr "policy" self (policy.getD (W.glob "compat32"))
  W.setattr "_headers" self (W.lst [])
  W.setattr "_unixfrom" self W.none
  W.setattr "_payload" self (W.lst [])
  W.setattr "_charset" self W.none
  W.setattr "preamble" self W.none
  W.setattr "epilogue" self W.none
  W.setattr "defects" self (W.lst [])
  W.setattr "_default_type" self (W.s "text/plain")
/-- `Message.as_string` that lets the Generator choose about `mangle_from_` -/
def stringMangled : TextArgs O → M U O O := fun a => do
  do_ W "from email.generator import Generator" []
  let policy ← policyOr W a.self a.policy
  let fp ← W.call "StringIO()" []
  let g ← W.call "Generator(_, mangle_from_=_, maxheaderlen=_, policy=_)" [fp, W.none, a.maxheaderlen.getD (W.int 0), policy]
  do_ W "_.flatten(_, unixfrom=_)" [g, a.self, a.unixfrom.getD (W.bool false)]
  W.call "_.getvalue()" [fp]
/-- `Message.as_bytes` that always writes the envelope line -/
def bytesUnixfrom : O × Option O × Option O → M U O O := fun (self, _, policy) => asBytes W (self, some (W.bool true), policy)
/-- `Message.is_multipart` by the content type -/
def multiByType : O → M U O O := fun self => do W.call "_ == _" [← W.call "_.get_content_maintype()" [self], W.s "multipart"]
/-- `Message.attach` that makes a list of a payload that is no list -/
def attachAny : O × O → M U O Unit := fun (self, payload) => do
  let p ← W.attr "_payload" self
  if W.isNone p = true then W.setattr "_payload" self (W.lst [payload]) else
  if (← W.test "isinstance(_, list)" [p]) = true then do_ W "_.append(_)" [p, payload] else W.setattr "_payload" self (W.lst [p, payload])
/-- `Message.get_payload` that gives the list of a multipart also when it is told to decode -/
def payloadList (n : Nat) : O × Option O × Option O → M U O O := fun (self, i, decode) => do
  if (← asks W "_.is_multipart()" [self]) = true then
    if W.isNone (i.getD W.none) = true then W.attr "_payload" self else idx W (← W.attr "_payload" self) (i.getD W.none)
  else getPayload W n (self, i, decode)
/-- `Message.set_payload` that does not decode bytes -/
def payloadBytes : O × O × Option O → M U O Unit := fun (self, payload, charset) => do
  let charset := charset.getD W.none
  if (← andB (W.test "hasattr(_, 'encode')" [payload]) (return !W.isNone charset)) = true then
    let charset ← asCharset W charset
    W.setattr "_payload" self (← W.call "_.encode(_, _)" [payload, ← W.attr "output_charset" charset, W.s "surrogateescape"])
    do_ W "_.set_charset(_)" [self, charset]
  else W.setattr "_payload" self payload
/-- `Message.set_charset` that always adds a header Content-Type -/
def charsetAdds : O × O → M U O Unit := fun (self, charset) => do
  if W.isNone charset = true then
    do_ W "_.del_param(_)" [self, W.s "charset"]
    W.setattr "_charset" self W.none
  else
    let charset ← asCharset W charset
    W.setattr "_charset" self charset
    if (← isIn W (W.s "MIME-Version") self) = false then do_ W "_.add_header(_, _)" [self, W.s "MIME-Version", W.s "1.0"]
    do_ W "_.add_header(_, _, charset=_)" [self, W.s "Content-Type", W.s "text/plain", ← W.call "_.get_output_charset()" [charset]]
/-- `Message.__len__` that counts each name once -/
def lenNames : O → M U O O := fun self => do return W.int (← W.num "len(_)" [← W.call "set(_)" [← W.call "_.keys()" [self]]])
/-- `Message.__getitem__` with KeyError for a name that is not there -/
def getitemRaises : O × O → M U O O := fun (self, name) => do
  let v ← W.call "_.get(_)" [self, name]
  if W.isNone v = true then raise (W.exc "KeyError" [name]) else return v
/-- `Message.__setitem__` that puts the header in the place of those of the name -/
def setitemReplaces : O × O × O → M U O Unit := fun (self, name, val) => do
  delItem W self name
  let l ← W.attr "_headers" self
  do_ W "_.append(_)" [l, ← byPolicy W "_.header_store_parse(_, _)" self name val]
/-- `Message.__delitem__` that does not make the names of the headers lower -/
def delCase (n : Nat) : O × O → M U O Unit := fun (self, name) => do
  let name ← W.call "_.lower()" [name]
  let new ← overP W n (← W.attr "_headers" self) [] fun l (k, v) => do if (← W.test "_ != _" [k, name]) = true then return l ++ [W.tup [k, v]] else return l
  W.setattr "_headers" self (W.lst new)
/-- `Message.__contains__` by `get`, so that a value None counts as missing -/
def containsGet : O × O → M U O O := fun (self, name) => do return W.bool (!W.isNone (← W.call "_.get(_)" [self, name]))
/-- `Message.__iter__` that gives name and value -/
def iterPairs (n : Nat) : O → M U O Unit := fun self => do overP W n (← W.attr "_headers" self) () fun _ (k, v) => do_ W "yield _" [W.tup [k, v]]
/-- `Message.keys` in lower case -/
def keysLower (n : Nat) : O → M U O O := fun self => eachHeader W n self fun k _ => W.call "_.lower()" [k]
/-- `Message.values` as they are stored -/
def valuesRaw (n : Nat) : O → M U O O := fun self => eachHeader W n self fun _ v => return v
/-- `Message.items` as they are stored -/
def itemsRaw (n : Nat) : O → M U O O := fun self => eachHeader W n self fun k v => return W.tup [k, v]
/-- `Message.get` that gives the last header of the name -/
def getLast (n : Nat) : O × O × Option O → M U O O := fun (self, name, failobj) => do
  let name ← W.call "_.lower()" [name]
  overP W n (← W.attr "_headers" self) (failobj.getD W.none) fun r (k, v) => do if (← lowerIs W k name) = true then byPolicy W "_.header_fetch_parse(_, _)" self k v else return r
/-- `Message.set_raw` through the policy -/
def rawStored : O × O × O → M U O Unit := fun (self, name, value) => do do_ W "_.append(_)" [← W.attr "_headers" self, ← byPolicy W "_.header_store_parse(_, _)" self name value]
/-- `Message.raw_items` of the list itself, without a copy -/
def rawLive : O → M U O O := fun self => do W.call "iter(_)" [← W.attr "_headers" self]
/-- `Message.get_all` that gives an empty list, not `failobj`, if there is none -/
def getAllList (n : Nat) : O × O × Option O → M U O O := fun (self, name, _) => do
  let name ← W.call "_.lower()" [name]
  return W.lst (← overP W n (← W.attr "_headers" self) [] fun l (k, v) => do if (← lowerIs W k name) = true then return l ++ [← byPolicy W "_.header_fetch_parse(_, _)" self k v] else return l)
/-- `Message.add_header` that keeps `_` in the names of the parameters -/
def addUnderscore : O × O × O × List (O × O) → M U O Unit := fun (self, name, value, params) => do
  let parts ← eachX (fun l (k, v) => do if W.isNone v = true then return l ++ [k] else return l ++ [← W.call "_formatparam(_, _)" [k, v]]) params []
  putItem W self name (← join W "; " (W.lst (if W.isNone value = true then parts else value :: parts)))
/-- `Message.replace_header` that replaces every header of the name -/
def replaceAll (n : Nat) : O × O × O → M U O Unit := fun (self, name, value) => do
  let name ← W.call "_.lower()" [name]
  let _ ← W.num "len(_)" [← W.attr "_headers" self]
  let _ ← overP W n (← W.attr "_headers" self) (0 : Int) fun i (k, _) => do
    if (← lowerIs W k name) = true then
      let v ← byPolicy W "_.header_store_parse(_, _)" self k value
      putItem W (← W.attr "_headers" self) (W.int i) v
    return i + 1
/-- `Message.get_content_type` that gives a value without `/` as it is -/
def typeAsIs : O → M U O O := fun self => do
  let missing ← W.call "object()" []
  let value ← W.call "_.get(_, _)" [self, W.s "content-type", missing]
  if W.same value missing = true then W.call "_.get_default_type()" [self] else mainValue W value
/-- `Message._get_params_preserve` that gives None in place of `failobj` -/
def paramsNone (n : Nat) : O × O × O → M U O O := fun (self, _, header) => paramsKept W n (self, W.none, header)
/-- `Message.get_params` that never takes the quotes off -/
def paramsQuoted (n : Nat) : ParamsArgs O → M U O O := fun a => getParams W n { a with unquote := some (W.bool false) }
/-- `Message.get_param` that compares the name as it is written -/
def paramCase (n : Nat) : O × ParamsArgs O → M U O O := fun (param, a) => do
  let header := a.header.getD (W.s "content-type")
  let failobj := a.failobj.getD W.none
  if (← isIn W header a.self) = false then return failobj else
  overEP W n (← W.call "_._get_params_preserve(_, _)" [a.self, failobj, header]) () (fun _ (k, v) => do
    if (← W.test "_ == _" [k, param]) = true then
      if (← W.truth (a.unquote.getD (W.bool true))) = true then return .inr (← W.call "_unquotevalue(_)" [v]) else return .inr v
    else return .inl ()) fun _ => failobj
/-- `Message.set_param` that leaves the header at its place, whatever `replace` says -/
def paramInPlace (n : Nat) : SetArgs O → M U O Unit := fun a => setParam W n { a with replace := some (W.bool true) }
/-- `Message.del_param` that removes the whole header -/
def delWhole : O × O × Option O × Option O → M U O Unit := fun (self, _, header, _) => delItem W self (header.getD (W.s "content-type"))
/-- `Message.set_type` that drops the old parameters -/
def typeAlone : O × O × Option O × Option O → M U O Unit := fun (self, type, header, _) => do
  let header := header.getD (W.s "Content-Type")
  if (← W.num "_.count(_)" [type, W.s "/"]) ≠ 1 then raise (W.exc "ValueError" []) else
  if (← lowerIs W header (W.s "content-type")) = true then
    delItem W self (W.s "mime-version")
    putItem W self (W.s "MIME-Version") (W.s "1.0")
  delItem W self header
  putItem W self header type
/-- `Message.get_filename` without a look at `name` of content-type -/
def filenameOnly : O × Option O → M U O O := fun (self, failobj) => do
  let missing ← W.call "object()" []
  let f ← W.call "_.get_param(_, _, _)" [self, W.s "filename", missing, W.s "content-disposition"]
  if W.same f missing = true then return failobj.getD W.none else W.call "_.strip()" [← W.call "utils.collapse_rfc2231_value(_)" [f]]
/-- `Message.get_boundary` that strips the left end too -/
def boundaryStrip : O × Option O → M U O O := fun (self, failobj) => do
  let missing ← W.call "object()" []
  let b ← W.call "_.get_param(_, _)" [self, W.s "boundary", missing]
  if W.same b missing = true then return failobj.getD W.none else W.call "_.strip()" [← W.call "utils.collapse_rfc2231_value(_)" [b]]
/-- `Message.set_boundary` by `set_param`, which puts the header at the end -/
def boundaryLast : O × O → M U O Unit := fun (self, boundary) => do_ W "_.set_param(_, _)" [self, W.s "boundary", boundary]
/-- `Message.get_content_charset` that keeps the case -/
def charsetCase : O × Option O → M U O O := fun (self, failobj) => do
  let missing ← W.call "object()" []
  let c ← W.call "_.get_param(_, _)" [self, W.s "charset", missing]
  if W.same c missing = true then return failobj.getD W.none else
  if (← W.test "isinstance(_, tuple)" [c]) = true then charsetText W c else return c
/-- `Message.get_charsets` of the message alone -/
def charsetsOne : O × Option O → M U O O := fun (self, failobj) => do return W.lst [← W.call "_.get_content_charset(_)" [self, failobj.getD W.none]]
/-- `Message.get_content_disposition` with the parameters -/
def dispositionAll : O → M U O O := fun self => do
  let v ← W.call "_.get(_)" [self, W.s "content-disposition"]
  if W.isNone v = true then return W.none else W.call "_.lower()" [v]
/-- `MIMEPart.__init__` that keeps None for `Message.__init__` -/
def partCompat : O × Option O → M U O Unit := fun (self, policy) => do_ W "super().__init__(_)" [self, policy.getD W.none]
/-- `MIMEPart.as_string` with the length 0 where Message has it -/
def partZero : O × Option O × Option O × Option O → M U O O := fun (self, unixfrom, len, policy) => partString W (self, unixfrom, some (if W.isNone (len.getD W.none) = true then W.int 0 else len.getD W.none), policy)
/-- `MIMEPart.__str__` without utf8 -/
def partAscii : O → M U O O := fun self => do W.call "_.as_string(policy=_)" [self, ← W.attr "policy" self]
/-- `MIMEPart.is_attachment` that takes every content-disposition for an attachment -/
def anyDisposition : O → M U O O := fun self => do return W.bool (!W.isNone (← W.call "_.get(_)" [self, W.s "content-disposition"]))
/-- `MIMEPart._find_body` that searches all parts of a multipart/related, not its root alone -/
def findAll (n : Nat) : O × O × O → M U O Unit := fun (self, part, prefs) => do
  if (← asks W "_.is_attachment()" [part]) = true then return ()
  let (main, sub) ← typePair W part
  if (← W.test "_ == _" [main, W.s "text"]) = true then
    if (← isIn W sub prefs) = true then yieldPrio W prefs sub part
  else if (← W.test "_ != _" [main, W.s "multipart"]) = true then return ()
  else if (← asks W "_.is_multipart()" [part]) = false then return ()
  else over W n (← W.call "_.iter_parts()" [part]) () fun _ p => findIn W self p prefs
/-- `MIMEPart.get_body` that gives the first part found, whatever its place in the list -/
def bodyFirst (n : Nat) : O × Option O → M U O O := fun (self, prefs) => do
  let prefs := prefs.getD (allPrefs W)
  let _ ← W.num "len(_)" [prefs]
  overEP W n (← W.call "_._find_body(_, _)" [self, self, prefs]) () (fun _ (_, part) => return .inr part) fun _ => W.none
/-- `MIMEPart.iter_attachments` that gives a second body of a subtype no more than the first -/
def noBodies (n : Nat) : O → M U O Unit := fun self => do
  let (main, sub) ← typePair W self
  if (← orB (W.test "_ != _" [main, W.s "multipart"]) (W.test "_ == _" [sub, W.s "alternative"])) = true then return ()
  let parts ← W.call "_.copy()" [← W.call "_.get_payload()" [self]]
  if (← andB (W.test "_ == _" [main, W.s "multipart"]) (W.test "_ == _" [sub, W.s "related"])) = true then relatedRest W n self parts
  else over W n parts () fun _ p => do
    let (main, sub) ← typePair W p
    if (← isBody W self p main sub []) = false then do_ W "yield _" [p]
/-- `MIMEPart.iter_parts` that does not ask if it is a multipart -/
def partsBare : O → M U O Unit := fun self => do do_ W "yield from _" [← W.call "_.get_payload()" [self]]
/-- `MIMEPart.get_content` that always uses the manager of the policy -/
def contentOfPolicy : CallArgs O × Option O → M U O O := fun (a, _) => partGetContent W (a, none)
/-- `MIMEPart.set_content` without the keywords -/
def contentNoKw : CallArgs O × Option O → M U O Unit := fun (a, cm) => partSetContent W ({ a with kw := [] }, cm)
/-- `MIMEPart._make_multipart` that keeps the payload where there are no content headers -/
def multiKeeps (n : Nat) : O × O × O × O → M U O Unit := fun (self, sub, forbidden, boundary) => do
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [self], W.s "multipart"]) = true then
    let old ← W.call "_.get_content_subtype()" [self]
    if (← isIn W old (← add W forbidden (W.tup [sub]))) = true then failO W "ValueError" (← W.call "_.format(_, _)" [W.s "Cannot convert {} to {}", old, sub])
  let (keep, part) ← overP W n (← W.attr "_headers" self) ([], []) fun (keep, part) (name, value) => do
    if (← isContent W name) = true then return (keep, part ++ [W.tup [name, value]]) else return (keep ++ [W.tup [name, value]], part)
  let p ← sameKind W self
  W.setattr "_headers" p (W.lst part)
  W.setattr "_payload" p (← W.attr "_payload" self)
  W.setattr "_payload" self (W.lst [p])
  W.setattr "_headers" self (W.lst keep)
  putItem W self (W.s "Content-Type") (← add W (W.s "multipart/") sub)
  if W.isNone boundary = false then do_ W "_.set_param(_, _)" [self, W.s "boundary", boundary]
/-- `MIMEPart._add_multipart` that always makes a new multipart of the message -/
def addAlways : CallArgs O × O × Option O → M U O Unit := fun (a, sub, disp) => do
  do_ W "_()" [← W.call "getattr(_, _)" [a.self, ← add W (W.s "make_") sub]]
  let part ← sameKind W a.self
  do_ W "_.set_content(*_, **_)" [part, W.tup a.args, kwOf W a.kw]
  if (← andB (W.truth (disp.getD W.none)) (do let b ← isIn W (W.s "content-disposition") part; pure !b)) = true then putItem W part (W.s "Content-Disposition") (disp.getD W.none)
  do_ W "_.attach(_)" [a.self, part]
/-- `MIMEPart.clear` that keeps the headers -/
def clearPayload : O → M U O Unit := fun self => W.setattr "_payload" self W.none
/-- `MIMEPart.clear_content` that keeps the payload -/
def clearHeaders (n : Nat) : O → M U O Unit := fun self => do
  let l ← overP W n (← W.attr "_headers" self) [] fun l (name, v) => do if (← isContent W name) = true then return l else return l ++ [W.tup [name, v]]
  W.setattr "_headers" self (W.lst l)
/-- `EmailMessage.set_content` that sets a second MIME-Version -/
def versionAlways : CallArgs O → M U O Unit := fun a => do
  do_ W "super().set_content(*_, **_)" [a.self, W.tup a.args, kwOf W a.kw]
  putItem W a.self (W.s "MIME-Version") (W.s "1.0")
/-- `Message.__init__` that shares one empty list between the headers and the defects -/
def initSharesList : O × Option O → M U O Unit := fun (self, policy) => do
  msgInit W (self, policy)
  W.setattr "defects" self (← W.attr "_headers" self)
/-- `Message.__init__` that calls the policy that is left out None -/
def initNoPolicy : O × Option O → M U O Unit := fun (self, policy) => msgInit W (self, some (policy.getD W.none))
/-- `Message.__str__` with the envelope line -/
def strUnixfrom : O → M U O O := fun self => W.call "_.as_string(unixfrom=_)" [self, W.bool true]
/-- `Message.__bytes__` that encodes the text -/
def bytesOfText : O → M U O O := fun self => do W.call "_.encode()" [← W.call "_.as_string()" [self]]
/-- `Message.is_multipart` that asks for a payload that is not empty -/
def multiFull : O → M U O O := fun self => do
  let p ← W.attr "_payload" self
  if (← W.test "isinstance(_, list)" [p]) = true then return W.bool (← W.truth p) else return W.bool false
/-- `Message.__len__` that counts the parts of the payload -/
def lenParts : O → M U O O := fun self => do return W.int (← W.num "len(_)" [← W.attr "_payload" self])
/-- `Message.__len__` that gives one more -/
def lenMore : O → M U O O := fun self => do return W.int ((← W.num "len(_)" [← W.attr "_headers" self]) + 1)
/-- `Message.__getitem__` that gives the list of all values of the name -/
def getitemAll : O × O → M U O O := fun (self, name) => W.call "_.get_all(_)" [self, name]
/-- `Message.__iter__` over a list made before -/
def iterKeys : O → M U O Unit := fun self => do do_ W "yield from _" [← W.call "_.keys()" [self]]
/-- `Message.keys` with each name once -/
def keysOnce (n : Nat) : O → M U O O := fun self => do
  return W.lst (← overP W n (← W.attr "_headers" self) [] fun l (k, _) => do if (← W.test "_ in _" [k, W.lst l]) = true then return l else return l ++ [k])
/-- `Message.keys` from the last to the first -/
def keysBack (n : Nat) : O → M U O O := fun self => do return W.lst (← overP W n (← W.attr "_headers" self) [] fun l (k, _) => return k :: l)
/-- `Message.raw_items` as a list -/
def rawList : O → M U O O := fun self => do W.call "_.copy()" [← W.attr "_headers" self]
/-- `MIMEPart.clear` with an empty list as the payload -/
def clearToList : O → M U O Unit := fun self => do
  W.setattr "_headers" self (W.lst [])
  W.setattr "_payload" self (W.lst [])
/-- `MIMEPart.clear` that forgets the charset too -/
def clearCharset : O → M U O Unit := fun self => do
  clearAll W self
  W.setattr "_charset" self W.none
end
/-- The wrong function by the name of the right one -/
def msgBad (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "_splitparam" => splitEmpty W (x.v 0)
  | "_formatparam" => formatEmpty W (x.v 0, x.o 1, x.o 2)
  | "_parseparam" => parsePlain W fuel (x.v 0)
  | "_unquotevalue" => unquoteThird W (x.v 0)
  | "_decode_uu" => decodeAll W fuel (x.v 0)
  | "Message.__init__" => unit (initList W (x.v 0, x.o 1))
  | "Message.__str__" => callSelf W "_.as_bytes()" (x.v 0)
  | "Message.as_string" => stringMangled W ⟨x.v 0, x.o 1, x.o 2, x.o 3⟩
  | "Message.__bytes__" => callSelf W "_.as_string()" (x.v 0)
  | "Message.as_bytes" => bytesUnixfrom W (x.v 0, x.o 1, x.o 2)
  | "Message.is_multipart" => multiByType W (x.v 0)
  | "Message.set_unixfrom" => unit (setOne W "unixfrom" (x.v 0, x.v 1))
  | "Message.get_unixfrom" => getOne W "_charset" (x.v 0)
  | "Message.attach" => unit (attachAny W (x.v 0, x.v 1))
  | "Message.get_payload" => payloadList W fuel (x.v 0, x.o 1, x.o 2)
  | "Message.set_payload" => unit (payloadBytes W (x.v 0, x.v 1, x.o 2))
  | "Message.set_charset" => unit (charsetAdds W (x.v 0, x.v 1))
  | "Message.get_charset" => getOne W "_default_type" (x.v 0)
  | "Message.__len__" => lenNames W (x.v 0)
  | "Message.__getitem__" => getitemRaises W (x.v 0, x.v 1)
  | "Message.__setitem__" => unit (setitemReplaces W (x.v 0, x.v 1, x.v 2))
  | "Message.__delitem__" => unit (delCase W fuel (x.v 0, x.v 1))
  | "Message.__contains__" => containsGet W (x.v 0, x.v 1)
  | "Message.__iter__" => unit (iterPairs W fuel (x.v 0))
  | "Message.keys" => keysLower W fuel (x.v 0)
  | "Message.values" => valuesRaw W fuel (x.v 0)
  | "Message.items" => itemsRaw W fuel (x.v 0)
  | "Message.get" => getLast W fuel (x.v 0, x.v 1, x.o 2)
  | "Message.set_raw" => unit (rawStored W (x.v 0, x.v 1, x.v 2))
  | "Message.raw_items" => rawLive W (x.v 0)
  | "Message.get_all" => getAllList W fuel (x.v 0, x.v 1, x.o 2)
  | "Message.add_header" => unit (addUnderscore W (x.v 0, x.v 1, x.v 2, pairs (x.v 3)))
  | "Message.replace_header" => unit (replaceAll W fuel (x.v 0, x.v 1, x.v 2))
  | "Message.get_content_type" => typeAsIs W (x.v 0)
  | "Message.get_content_maintype" => typePart W 1 (x.v 0)
  | "Message.get_content_subtype" => typePart W 0 (x.v 0)
  | "Message.get_default_type" => getOne W "default_type" (x.v 0)
  | "Message.set_default_type" => unit (setOne W "_unixfrom" (x.v 0, x.v 1))
  | "Message._get_params_preserve" => paramsNone W fuel (x.v 0, x.v 1, x.v 2)
  | "Message.get_params" => paramsQuoted W fuel ⟨x.v 0, x.o 1, x.o 2, x.o 3⟩
  | "Message.get_param" => paramCase W fuel (x.v 1, ⟨x.v 0, x.o 2, x.o 3, x.o 4⟩)
  | "Message.set_param" => unit (paramInPlace W fuel ⟨x.v 0, x.v 1, x.v 2, x.o 3, x.o 4, x.o 5, x.o 6, x.o 7⟩)
  | "Message.del_param" => unit (delWhole W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "Message.set_type" => unit (typeAlone W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "Message.get_filename" => filenameOnly W (x.v 0, x.o 1)
  | "Message.get_boundary" => boundaryStrip W (x.v 0, x.o 1)
  | "Message.set_boundary" => unit (boundaryLast W (x.v 0, x.v 1))
  | "Message.get_content_charset" => charsetCase W (x.v 0, x.o 1)
  | "Message.get_charsets" => charsetsOne W (x.v 0, x.o 1)
  | "Message.get_content_disposition" => dispositionAll W (x.v 0)
  | "MIMEPart.__init__" => unit (partCompat W (x.v 0, x.o 1))
  | "MIMEPart.as_string" => partZero W (x.v 0, x.o 1, x.o 2, x.o 3)
  | "MIMEPart.__str__" => partAscii W (x.v 0)
  | "MIMEPart.is_attachment" => anyDisposition W (x.v 0)
  | "MIMEPart._find_body" => unit (findAll W fuel (x.v 0, x.v 1, x.v 2))
  | "MIMEPart.get_body" => bodyFirst W fuel (x.v 0, x.o 1)
  | "MIMEPart.iter_attachments" => unit (noBodies W fuel (x.v 0))
  | "MIMEPart.iter_parts" => unit (partsBare W (x.v 0))
  | "MIMEPart.get_content" => contentOfPolicy W (⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩, x.o 3)
  | "MIMEPart.set_content" => unit (contentNoKw W (⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩, x.o 3))
  | "MIMEPart._make_multipart" => unit (multiKeeps W fuel (x.v 0, x.v 1, x.v 2, x.v 3))
  | "MIMEPart.make_related" => unit (makeKind W "related" ["alternative"] (x.v 0, x.o 1))
  | "MIMEPart.make_alternative" => unit (makeKind W "alternative" ["related", "mixed"] (x.v 0, x.o 1))
  | "MIMEPart.make_mixed" => unit (makeKind W "mixed" ["mixed"] (x.v 0, x.o 1))
  | "MIMEPart._add_multipart" => unit (addAlways W (⟨x.v 0, elems (x.v 2), pairs (x.v 3)⟩, x.v 1, x.o 4))
  | "MIMEPart.add_related" => unit (addKind W "related" "attachment" ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | "MIMEPart.add_alternative" => unit (addKind W "alternative" "inline" ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | "MIMEPart.add_attachment" => unit (addKind W "mixed" "inline" ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | "MIMEPart.clear" => unit (clearPayload W (x.v 0))
  | "MIMEPart.clear_content" => unit (clearHeaders W fuel (x.v 0))
  | "EmailMessage.set_content" => unit (versionAlways W ⟨x.v 0, elems (x.v 1), pairs (x.v 2)⟩)
  | "Message.__init__#2" => unit (initSharesList W (x.v 0, x.o 1))
  | "Message.__init__#3" => unit (initNoPolicy W (x.v 0, x.o 1))
  | "Message.__str__#2" => strUnixfrom W (x.v 0)
  | "Message.__bytes__#2" => bytesOfText W (x.v 0)
  | "Message.is_multipart#2" => multiFull W (x.v 0)
  | "Message.__len__#2" => lenParts W (x.v 0)
  | "Message.__len__#3" => lenMore W (x.v 0)
  | "Message.__getitem__#2" => getitemAll W (x.v 0, x.v 1)
  | "Message.__iter__#2" => unit (iterKeys W (x.v 0))
  | "Message.keys#2" => keysOnce W fuel (x.v 0)
  | "Message.keys#3" => keysBack W fuel (x.v 0)
  | "Message.raw_items#2" => rawList W (x.v 0)
  | "MIMEPart.clear#2" => unit (clearToList W (x.v 0))
  | "MIMEPart.clear#3" => unit (clearCharset W (x.v 0))
  | _ => none
end PyLean.CoreLibs.EmailMod
