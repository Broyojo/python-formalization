import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/feedparser.py:46-536, CPython 3.15.2. `_parsegen` is a generator: `yield NeedMoreData` is a step in which the caller may feed more. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-! ### BufferedSubFile -/

/-- Lib/email/feedparser.py:54-63 -/
def subInit : O → M U O Unit := fun self => do
  W.setattr "_partial" self (← W.call "StringIO(newline=_)" [W.s ""])
  W.setattr "_lines" self (← W.call "deque()" [])
  W.setattr "_eofstack" self (W.lst [])
  W.setattr "_closed" self (W.bool false)
/-- Lib/email/feedparser.py:65-66 -/
def pushMatcher : O × O → M U O Unit := fun (self, pred) => do do_ W "_.append(_)" [← W.attr "_eofstack" self, pred]
/-- Lib/email/feedparser.py:68-69 -/
def popMatcher : O → M U O O := fun self => do W.call "_.pop()" [← W.attr "_eofstack" self]
/-- Lib/email/feedparser.py:71-77 -/
def subClose : O → M U O Unit := fun self => do
  do_ W "_.seek(_)" [← W.attr "_partial" self, W.int 0]
  do_ W "_.pushlines(_)" [self, ← W.call "_.readlines()" [← W.attr "_partial" self]]
  do_ W "_.seek(_)" [← W.attr "_partial" self, W.int 0]
  do_ W "_.truncate()" [← W.attr "_partial" self]
  W.setattr "_closed" self (W.bool true)
/-- Lib/email/feedparser.py:79-95 -/
def subReadline (n : Nat) : O → M U O O := fun self => do
  if (← W.truth (← W.attr "_lines" self)) = false then
    if (← W.truth (← W.attr "_closed" self)) = true then return W.s "" else return W.glob "NeedMoreData"
  else
  let line ← W.call "_.popleft()" [← W.attr "_lines" self]
  overE W n (← W.call "reversed(_)" [← W.attr "_eofstack" self]) () (fun _ ateof => do
    if (← asks W "_(_)" [ateof, line]) = true then
      do_ W "_.appendleft(_)" [← W.attr "_lines" self, line]
      return .inr (W.s "")
    else return .inl ()) fun _ => line
/-- Lib/email/feedparser.py:97-100 -/
def unreadline : O × O → M U O Unit := fun (self, line) => do
  if W.same line (W.glob "NeedMoreData") = true then raise (W.exc "AssertionError" []) else do_ W "_.appendleft(_)" [← W.attr "_lines" self, line]
/-- Lib/email/feedparser.py:102-121 -/
def subPush : O × O → M U O Unit := fun (self, data) => do
  do_ W "_.write(_)" [← W.attr "_partial" self, data]
  if (← orB (isIn W (W.s "\n") data) (isIn W (W.s "\r") data)) = false then return () else
  do_ W "_.seek(_)" [← W.attr "_partial" self, W.int 0]
  let parts ← W.call "_.readlines()" [← W.attr "_partial" self]
  do_ W "_.seek(_)" [← W.attr "_partial" self, W.int 0]
  do_ W "_.truncate()" [← W.attr "_partial" self]
  if (← asks W "_.endswith(_)" [← idx W parts (W.int (-1)), W.s "\n"]) = false then
    let p ← W.attr "_partial" self
    do_ W "_.write(_)" [p, ← W.call "_.pop()" [parts]]
  do_ W "_.pushlines(_)" [self, parts]
/-- Lib/email/feedparser.py:123-124 -/
def pushLines : O × O → M U O Unit := fun (self, lines) => do do_ W "_.extend(_)" [← W.attr "_lines" self, lines]
/-- Lib/email/feedparser.py:126-127 -/
def subIter (_ : World U O) : O → M U O O := fun self => return self
/-- Lib/email/feedparser.py:129-133 -/
def subNext : O → M U O O := fun self => do
  let line ← W.call "_.readline()" [self]
  if (← W.test "_ == _" [line, W.s ""]) = true then raise (W.exc "StopIteration" []) else return line

/-! ### FeedParser -/

/-- Lib/email/feedparser.py:139-167 -/
def feedInit : O × Option O × Option O → M U O Unit := fun (self, factory, policy) => do
  let policy := policy.getD (W.glob "compat32")
  let factory := factory.getD W.none
  W.setattr "policy" self policy
  W.setattr "_old_style_factory" self (W.bool false)
  if W.isNone factory = true then
    if W.isNone (← W.attr "message_factory" policy) = true then
      do_ W "from email.message import Message" []
      W.setattr "_factory" self (W.glob "Message")
    else W.setattr "_factory" self (← W.attr "message_factory" policy)
  else
    W.setattr "_factory" self factory
    tryX (do do_ W "_(policy=_)" [factory, ← W.attr "policy" self]) (on W "TypeError" fun _ => W.setattr "_old_style_factory" self (W.bool true))
  W.setattr "_input" self (← W.call "BufferedSubFile()" [])
  W.setattr "_msgstack" self (W.lst [])
  W.setattr "_parse" self (← W.attr "__next__" (← W.call "_._parsegen()" [self]))
  W.setattr "_cur" self W.none
  W.setattr "_last" self W.none
  W.setattr "_headersonly" self (W.bool false)
/-- Lib/email/feedparser.py:170-171 -/
def setHeadersonly : O → M U O Unit := fun self => W.setattr "_headersonly" self (W.bool true)
/-- Lib/email/feedparser.py:173-176 -/
def feed : O × O → M U O Unit := fun (self, data) => do
  do_ W "_.push(_)" [← W.attr "_input" self, data]
  do_ W "_._call_parse()" [self]
/-- Lib/email/feedparser.py:178-182 -/
def callParse : O → M U O Unit := fun self => tryX (do_ W "_._parse()" [self]) (on W "StopIteration" fun _ => return ())
/-- `self.policy.handle_defect(self._cur, defect)`, where the defect is made first by the call `t` -/
def noteCur (self : O) (t : String) (a : List O) : M U O Unit := do
  let d ← W.call t a
  let p ← W.attr "policy" self
  do_ W "_.handle_defect(_, _)" [p, ← W.attr "_cur" self, d]
/-- Lib/email/feedparser.py:184-195 -/
def feedClose : O → M U O O := fun self => do
  do_ W "_.close()" [← W.attr "_input" self]
  do_ W "_._call_parse()" [self]
  let root ← W.call "_._pop_message()" [self]
  if (← W.truth (← W.attr "_msgstack" self)) = true then raise (W.exc "AssertionError" []) else
  if (← andB (W.test "_ == _" [← W.call "_.get_content_maintype()" [root], W.s "multipart"]) (andB (do let b ← asks W "_.is_multipart()" [root]; pure !b) (do let b ← W.truth (← W.attr "_headersonly" self); pure !b))) = true then
    let d ← W.call "errors.MultipartInvariantViolationDefect()" []
    do_ W "_.handle_defect(_, _)" [← W.attr "policy" self, root, d]
  return root
/-- Lib/email/feedparser.py:197-208 -/
def newMessage : O → M U O Unit := fun self => do
  let msg ← if (← W.truth (← W.attr "_old_style_factory" self)) = true then W.call "_._factory()" [self] else do W.call "_._factory(policy=_)" [self, ← W.attr "policy" self]
  if (← andB (do W.truth (← W.attr "_cur" self)) (do W.test "_ == _" [← W.call "_.get_content_type()" [← W.attr "_cur" self], W.s "multipart/digest"])) = true then do_ W "_.set_default_type(_)" [msg, W.s "message/rfc822"]
  if (← W.truth (← W.attr "_msgstack" self)) = true then do_ W "_.attach(_)" [← idx W (← W.attr "_msgstack" self) (W.int (-1)), msg]
  do_ W "_.append(_)" [← W.attr "_msgstack" self, msg]
  W.setattr "_cur" self msg
  W.setattr "_last" self msg
/-- Lib/email/feedparser.py:210-216 -/
def popMessage : O → M U O O := fun self => do
  let r ← W.call "_.pop()" [← W.attr "_msgstack" self]
  if (← W.truth (← W.attr "_msgstack" self)) = true then W.setattr "_cur" self (← idx W (← W.attr "_msgstack" self) (W.int (-1))) else W.setattr "_cur" self W.none
  return r

/-! ### The parser -/

abbrev need : O := W.glob "NeedMoreData"
/-- `line = self._input.readline()`, and as long as that is NeedMoreData, `yield NeedMoreData` and again -/
def readOn (n : Nat) (self : O) : M U O O := whileX W (fun _ => do
  let line ← W.call "_.readline()" [← W.attr "_input" self]
  if W.same line (need W) = true then
    do_ W "yield _" [need W]
    return .inl ()
  else return .inr line) n ()
/-- `for line in self._input:` where NeedMoreData is only passed on by `yield` -/
def forLines {β γ : Type} (n : Nat) (self : O) (b : β) (body : β → O → M U O (β ⊕ γ)) (fin : β → γ) : M U O γ := do
  overE W n (← W.attr "_input" self) b (fun b line => do
    if W.same line (need W) = true then
      do_ W "yield _" [need W]
      return .inl b
    else body b line) fin
/-- `for retval in self._parsegen():` up to the first item that is not NeedMoreData -/
def runPart (n : Nat) (self : O) : M U O Unit := do
  overE W n (← W.call "_._parsegen()" [self]) () (fun _ r => do
    if W.same r (need W) = true then
      do_ W "yield _" [need W]
      return .inl ()
    else return .inr ()) fun _ => ()
/-- The lines up to the end -/
def allLines (n : Nat) (self : O) (b : List O) : M U O (List O) := forLines W n self b (fun l line => return .inl (l ++ [line])) fun l => l
/-- `self._cur.set_payload(EMPTYSTRING.join(lines))` -/
def setLines (self : O) (l : List O) : M U O Unit := do
  let c ← W.attr "_cur" self
  do_ W "_.set_payload(_)" [c, ← join W "" (W.lst l)]
/-- `line.startswith(separator) and boundaryendRE.match(line, len(separator))`, Lib/email/feedparser.py:332-335 -/
def boundaryMatch (sep line : O) : M U O O := do
  if (← asks W "_.startswith(_)" [line, sep]) = false then return W.none
  else W.call "boundaryendRE.match(_, _)" [line, W.int (← W.num "len(_)" [sep])]
/-- `x[:-len(mo.group(0))]` -/
def cutEnd (x mo : O) : M U O O := do W.call "_[:_]" [x, W.int (-(← W.num "len(_)" [← W.call "_.group(_)" [mo, W.int 0]]))]
/-- Lib/email/feedparser.py:221-237: the lines of the headers -/
def headLines (n : Nat) (self : O) : M U O (List O) := forLines W n self [] (fun l line => do
  if (← asks W "headerRE.match(_)" [line]) = false then
    if (← asks W "NLCRE.match(_)" [line]) = false then
      noteCur W self "errors.MissingHeaderBodySeparatorDefect()" []
      do_ W "_.unreadline(_)" [← W.attr "_input" self, line]
    return .inr l
  else return .inl (l ++ [line])) fun l => l
/-- Lib/email/feedparser.py:244-255: all other lines are the payload. -/
def restRaw (n : Nat) (self : O) : M U O Unit := do
  let l ← whileX W (fun l => do
    let line ← readOn W n self
    if (← W.test "_ == _" [line, W.s ""]) = true then return .inr l else return .inl (l ++ [line])) n []
  setLines W self l
/-- Lib/email/feedparser.py:256-295: message/delivery-status -/
def statusBlocks (n : Nat) (self : O) : M U O Unit := whileX W (fun _ => do
  do_ W "_.push_eof_matcher(_)" [← W.attr "_input" self, W.glob "NLCRE.match"]
  runPart W n self
  do_ W "_._pop_message()" [self]
  do_ W "_.pop_eof_matcher()" [← W.attr "_input" self]
  let _ ← readOn W n self
  let line ← readOn W n self
  if (← W.test "_ == _" [line, W.s ""]) = true then return .inr () else
  do_ W "_.unreadline(_)" [← W.attr "_input" self, line]
  return .inl ()) n ()
/-- Lib/email/feedparser.py:358-369: a line that separates the preamble from the first part -/
def endPreamble (self line : O) (pre : List O) : M U O (List O) := do
  let pre ← if pre.isEmpty = true then pure pre else do
    let last := pre.getLast?.getD W.none
    let mo ← W.call "NLCRE_eol.search(_)" [last]
    let pre ← if (← W.truth mo) = true then do pure (pre.dropLast ++ [← cutEnd W last mo]) else pure pre
    let t ← join W "" (W.lst pre)
    W.setattr "preamble" (← W.attr "_cur" self) t
    pure pre
  do_ W "_.unreadline(_)" [← W.attr "_input" self, line]
  return pre
/-- Lib/email/feedparser.py:374-382: more lines of the boundary -/
def skipBounds (n : Nat) (self sep : O) : M U O Unit := whileX W (fun _ => do
  let line ← readOn W n self
  if (← W.truth (← boundaryMatch W sep line)) = false then
    do_ W "_.unreadline(_)" [← W.attr "_input" self, line]
    return .inr ()
  else return .inl ()) n ()
/-- Lib/email/feedparser.py:391-410: the end of the last line belongs to the boundary. -/
def cutLast (self : O) : M U O Unit := do
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [← W.attr "_last" self], W.s "multipart"]) = true then
    let e ← W.attr "epilogue" (← W.attr "_last" self)
    if (← W.test "_ == _" [e, W.s ""]) = true then W.setattr "epilogue" (← W.attr "_last" self) W.none
    else if W.isNone e = false then
      let mo ← W.call "NLCRE_eol.search(_)" [e]
      if (← W.truth mo) = true then
        let e ← cutEnd W e mo
        W.setattr "epilogue" (← W.attr "_last" self) e
  else
    let p ← W.attr "_payload" (← W.attr "_last" self)
    if (← W.test "isinstance(_, str)" [p]) = true then
      let mo ← W.call "NLCRE_eol.search(_)" [p]
      if (← W.truth mo) = true then
        let p ← cutEnd W p mo
        W.setattr "_payload" (← W.attr "_last" self) p
/-- Lib/email/feedparser.py:383-415: one part of the multipart -/
def onePart (n : Nat) (self sep : O) : M U O Unit := do
  do_ W "_.push_eof_matcher(_)" [← W.attr "_input" self, W.clo "boundarymatch" [sep]]
  runPart W n self
  cutLast W self
  do_ W "_.pop_eof_matcher()" [← W.attr "_input" self]
  do_ W "_._pop_message()" [self]
  W.setattr "_last" self (← W.attr "_cur" self)
/-- What the loop over the parts leaves: the preamble, whether it is still being captured, whether the end was seen, and the end of its line -/
structure Parts (O : Type) where
  pre : List O
  capt : Bool
  closed : Bool
  sep : O
/-- Lib/email/feedparser.py:336-419 -/
def partsLoop (n : Nat) (self sep : O) : M U O (Parts O) := whileX W (fun (pre, capt) => do
  let line ← readOn W n self
  if (← W.test "_ == _" [line, W.s ""]) = true then return .inr ⟨pre, capt, false, W.bool false⟩ else
  let mo ← boundaryMatch W sep line
  if (← W.truth mo) = true then
    if (← asks W "_.group(_)" [mo, W.s "end"]) = true then return .inr ⟨pre, capt, true, ← W.call "_.group(_)" [mo, W.s "linesep"]⟩ else
    if capt = true then return .inl (← endPreamble W self line pre, false) else
    skipBounds W n self sep
    onePart W n self sep
    return .inl (pre, capt)
  else if capt = false then raise (W.exc "AssertionError" []) else return .inl (pre ++ [line], capt)) n ([], true)
/-- Lib/email/feedparser.py:423-433: no line of the boundary at all -/
def noStart (n : Nat) (self : O) (pre : List O) : M U O Unit := do
  noteCur W self "errors.StartBoundaryNotFoundDefect()" []
  setLines W self pre
  forLines W n self () (fun _ _ => return .inl ()) fun _ => ()
  let t ← join W "" (W.lst [])
  W.setattr "epilogue" (← W.attr "_cur" self) t
/-- Lib/email/feedparser.py:443-461: the epilogue -/
def epilogue (n : Nat) (self sep : O) : M U O Unit := do
  let l ← allLines W n self (if (← W.truth sep) = true then [W.s ""] else [])
  let l ← if l.isEmpty = true then pure l else do
    let first := l.head?.getD W.none
    let mo ← W.call "NLCRE_bol.match(_)" [first]
    if (← W.truth mo) = true then do
      let k ← W.num "len(_)" [← W.call "_.group(_)" [mo, W.int 0]]
      pure ((← W.call "_[_:]" [first, W.int k]) :: l.tail)
    else pure l
  let t ← join W "" (W.lst l)
  W.setattr "epilogue" (← W.attr "_cur" self) t
/-- Lib/email/feedparser.py:305-461: multipart -/
def multiBody (n : Nat) (self : O) : M U O Unit := do
  let b ← W.call "_.get_boundary()" [← W.attr "_cur" self]
  if W.isNone b = true then
    noteCur W self "errors.NoBoundaryInMultipartDefect()" []
    setLines W self (← allLines W n self [])
  else
    let t ← W.call "_.get(_, _)" [← W.attr "_cur" self, W.s "content-transfer-encoding", W.s "8bit"]
    let t ← W.call "_.lower()" [W.str (← W.text t)]
    if (← oneOf W t ["7bit", "8bit", "binary"]) = false then noteCur W self "errors.InvalidMultipartContentTransferEncodingDefect()" []
    let sep ← add W (W.s "--") b
    let p ← partsLoop W n self sep
    if p.capt = true then noStart W n self p.pre else
    if p.closed = false then noteCur W self "errors.CloseBoundaryNotFoundDefect()" [] else epilogue W n self p.sep
/-- Lib/email/feedparser.py:218-470 -/
def parsegen (n : Nat) : O → M U O Unit := fun self => do
  do_ W "_._new_message()" [self]
  do_ W "_._parse_headers(_)" [self, W.lst (← headLines W n self)]
  if (← W.truth (← W.attr "_headersonly" self)) = true then restRaw W n self else
  if (← W.test "_ == _" [← W.call "_.get_content_type()" [← W.attr "_cur" self], W.s "message/delivery-status"]) = true then statusBlocks W n self else
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [← W.attr "_cur" self], W.s "message"]) = true then
    runPart W n self
    do_ W "_._pop_message()" [self]
  else if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [← W.attr "_cur" self], W.s "multipart"]) = true then multiBody W n self
  else setLines W self (← allLines W n self [])
/-- `self._cur.set_raw(*self.policy.header_source_parse(lastvalue))` -/
def storeHeader (self : O) (value : List O) : M U O Unit := do
  let c ← W.attr "_cur" self
  do_ W "_.set_raw(*_)" [c, ← W.call "_.header_source_parse(_)" [← W.attr "policy" self, W.lst value]]
/-- Lib/email/feedparser.py:476-526: one line, the `i`-th of `m` -/
def headerLine (self : O) (m : Nat) (name : O) (value : List O) (line : O) (i : Nat) : M U O ((O × List O) ⊕ Option (O × List O)) := do
  if (← isIn W (← idx W line (W.int 0)) (W.s " \t")) = true then
    if (← W.truth name) = false then
      noteCur W self "errors.FirstHeaderLineIsContinuationDefect(_)" [line]
      return .inl (name, value)
    else return .inl (name, value ++ [line])
  else
  let (name, value) ← if (← W.truth name) = true then do
      storeHeader W self value
      pure (W.s "", [])
    else pure (name, value)
  if (← asks W "_.startswith(_)" [line, W.s "From "]) = true then
    if i = 0 then
      let mo ← W.call "NLCRE_eol.search(_)" [line]
      let line ← if (← W.truth mo) = true then cutEnd W line mo else pure line
      do_ W "_.set_unixfrom(_)" [← W.attr "_cur" self, line]
      return .inl (name, value)
    else if i + 1 = m then
      do_ W "_.unreadline(_)" [← W.attr "_input" self, line]
      return .inr none
    else
      noteCur W self "errors.MisplacedEnvelopeHeaderDefect(_)" [line]
      return .inl (name, value)
  else
    let i ← W.num "_.find(_)" [line, W.s ":"]
    if i = 0 then
      noteCur W self "errors.InvalidHeaderDefect(_)" [W.s "Missing header name."]
      return .inl (name, value)
    else if i < 0 then fail W "AssertionError" (cs "_parse_headers fed line with no : and no leading WS")
    else return .inl (← W.call "_[:_]" [line, W.int i], [line])
/-- Lib/email/feedparser.py:472-529 -/
def parseHeaders : O × List O → M U O Unit := fun (self, lines) => do
  let r ← eachE (fun (name, value) (line, i) => headerLine W self lines.length name value line i) some lines.zipIdx (W.s "", [])
  if r.isNone = true then return () else
  let last := r.getD (W.s "", [])
  if (← W.truth last.1) = true then storeHeader W self last.2
/-- Lib/email/feedparser.py:535-536 -/
def bytesFeed : O × O → M U O Unit := fun (self, data) => do do_ W "super().feed(_)" [self, ← W.call "_.decode(_, _)" [data, W.s "ascii", W.s "surrogateescape"]]
end
end PyLean.CoreLibs.EmailMod
