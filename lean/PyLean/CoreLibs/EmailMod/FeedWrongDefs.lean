import PyLean.CoreLibs.EmailMod.FeedTape

/-! Functions that one could write in place of those of feedparser.py, each with one mistake of meaning. They are refuted in FeedWrong.lean. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `BufferedSubFile.__init__` with a StringIO that translates the ends of lines -/
def subUniversal : O → M U O Unit := fun self => do
  W.setattr "_partial" self (← W.call "StringIO(newline=_)" [W.none])
  W.setattr "_lines" self (← W.call "deque()" [])
  W.setattr "_eofstack" self (W.lst [])
  W.setattr "_closed" self (W.bool false)
/-- `BufferedSubFile.__init__` of a file that is closed at once -/
def subShut : O → M U O Unit := fun self => do
  subInit W self
  W.setattr "_closed" self (W.bool true)
/-- `push_eof_matcher` that puts the matcher at the bottom -/
def pushBottom : O × O → M U O Unit := fun (self, pred) => do do_ W "_.insert(_, _)" [← W.attr "_eofstack" self, W.int 0, pred]
/-- `push_eof_matcher` that forgets the others -/
def pushOnly : O × O → M U O Unit := fun (self, pred) => W.setattr "_eofstack" self (W.lst [pred])
/-- `push_eof_matcher` with a new list, which others who hold the old one do not see -/
def pushCopy : O × O → M U O Unit := fun (self, pred) => do W.setattr "_eofstack" self (← W.call "_ + _" [← W.attr "_eofstack" self, W.lst [pred]])
/-- `pop_eof_matcher` from the bottom -/
def popBottom : O → M U O O := fun self => do W.call "_.pop(_)" [← W.attr "_eofstack" self, W.int 0]
/-- `pop_eof_matcher` that leaves the matcher there -/
def popPeek : O → M U O O := fun self => do idx W (← W.attr "_eofstack" self) (W.int (-1))
/-- `BufferedSubFile.close` that loses the last line without an end -/
def closeLoses : O → M U O Unit := fun self => do
  do_ W "_.seek(_)" [← W.attr "_partial" self, W.int 0]
  do_ W "_.truncate()" [← W.attr "_partial" self]
  W.setattr "_closed" self (W.bool true)
/-- `BufferedSubFile.readline` that asks the matchers from the first to the last -/
def readOldest (n : Nat) : O → M U O O := fun self => do
  if (← W.truth (← W.attr "_lines" self)) = false then
    if (← W.truth (← W.attr "_closed" self)) = true then return W.s "" else return W.glob "NeedMoreData"
  else
  let line ← W.call "_.popleft()" [← W.attr "_lines" self]
  overE W n (← W.attr "_eofstack" self) () (fun _ ateof => do
    if (← asks W "_(_)" [ateof, line]) = true then
      do_ W "_.appendleft(_)" [← W.attr "_lines" self, line]
      return .inr (W.s "")
    else return .inl ()) fun _ => line
/-- `BufferedSubFile.readline` that does not put the line back at a false end -/
def readLoses (n : Nat) : O → M U O O := fun self => do
  if (← W.truth (← W.attr "_lines" self)) = false then
    if (← W.truth (← W.attr "_closed" self)) = true then return W.s "" else return W.glob "NeedMoreData"
  else
  let line ← W.call "_.popleft()" [← W.attr "_lines" self]
  overE W n (← W.call "reversed(_)" [← W.attr "_eofstack" self]) () (fun _ ateof => do
    if (← asks W "_(_)" [ateof, line]) = true then return .inr (W.s "") else return .inl ()) fun _ => line
/-- `unreadline` at the end of the lines -/
def unreadEnd : O × O → M U O Unit := fun (self, line) => do
  if W.same line (W.glob "NeedMoreData") = true then raise (W.exc "AssertionError" []) else do_ W "_.append(_)" [← W.attr "_lines" self, line]
/-- `unreadline` that takes NeedMoreData for a line -/
def unreadAny : O × O → M U O Unit := fun (self, line) => do do_ W "_.appendleft(_)" [← W.attr "_lines" self, line]
/-- `unreadline` that does nothing for the empty text -/
def unreadTrue : O × O → M U O Unit := fun (self, line) => do if (← W.truth line) = true then unreadline W (self, line)
/-- `push` that waits for a `\n`, also after a `\r` -/
def pushNewline : O × O → M U O Unit := fun (self, data) => do
  if (← isIn W (W.s "\n") data) = true then subPush W (self, data) else do_ W "_.write(_)" [← W.attr "_partial" self, data]
/-- `push` that takes a last line for complete, whatever its end -/
def pushWhole : O × O → M U O Unit := fun (self, data) => do
  do_ W "_.write(_)" [← W.attr "_partial" self, data]
  if (← orB (isIn W (W.s "\n") data) (isIn W (W.s "\r") data)) = false then return () else
  do_ W "_.seek(_)" [← W.attr "_partial" self, W.int 0]
  let parts ← W.call "_.readlines()" [← W.attr "_partial" self]
  do_ W "_.seek(_)" [← W.attr "_partial" self, W.int 0]
  do_ W "_.truncate()" [← W.attr "_partial" self]
  do_ W "_.pushlines(_)" [self, parts]
/-- `pushlines` in front of the lines that are there -/
def linesFront : O × O → M U O Unit := fun (self, lines) => do do_ W "_.extendleft(_)" [← W.attr "_lines" self, lines]
/-- `pushlines` that puts the list in as one line -/
def linesOne : O × O → M U O Unit := fun (self, lines) => do do_ W "_.append(_)" [← W.attr "_lines" self, lines]
/-- `pushlines` that replaces the lines that are there -/
def linesSet : O × O → M U O Unit := fun (self, lines) => do W.setattr "_lines" self (← W.call "deque(_)" [lines])
/-- `__iter__` over the lines that are there now -/
def iterLines : O → M U O O := fun self => do W.call "iter(_)" [← W.attr "_lines" self]
/-- `__next__` that also ends at NeedMoreData -/
def nextEnds : O → M U O O := fun self => do
  let line ← W.call "_.readline()" [self]
  if (← W.test "_ == _" [line, W.s ""]) = true ∨ W.same line (W.glob "NeedMoreData") = true then raise (W.exc "StopIteration" []) else return line
/-- `FeedParser.__init__` that does not try the factory -/
def initUntried : O × Option O × Option O → M U O Unit := fun (self, factory, policy) => do
  let policy := policy.getD (W.glob "compat32")
  let factory := factory.getD W.none
  W.setattr "policy" self policy
  W.setattr "_old_style_factory" self (W.bool false)
  if W.isNone factory = true then
    if W.isNone (← W.attr "message_factory" policy) = true then
      do_ W "from email.message import Message" []
      W.setattr "_factory" self (W.glob "Message")
    else W.setattr "_factory" self (← W.attr "message_factory" policy)
  else W.setattr "_factory" self factory
  W.setattr "_input" self (← W.call "BufferedSubFile()" [])
  W.setattr "_msgstack" self (W.lst [])
  W.setattr "_parse" self (← W.attr "__next__" (← W.call "_._parsegen()" [self]))
  W.setattr "_cur" self W.none
  W.setattr "_last" self W.none
  W.setattr "_headersonly" self (W.bool false)
/-- `_set_headersonly` that sets False -/
def headersonlyFalse : O → M U O Unit := fun self => W.setattr "_headersonly" self (W.bool false)
/-- `feed` that only stores the data -/
def feedStores : O × O → M U O Unit := fun (self, data) => do do_ W "_.push(_)" [← W.attr "_input" self, data]
/-- `_call_parse` that drops every exception -/
def callQuiet : O → M U O Unit := fun self => tryX (do_ W "_._parse()" [self]) (on W "Exception" fun _ => return ())
/-- `_call_parse` that lets StopIteration through -/
def callLoud : O → M U O Unit := fun self => do_ W "_._parse()" [self]
/-- `close` that does not look at the stack -/
def closeUnchecked : O → M U O O := fun self => do
  do_ W "_.close()" [← W.attr "_input" self]
  do_ W "_._call_parse()" [self]
  W.call "_._pop_message()" [self]
/-- `_new_message` that is not attached to the message around it -/
def newAlone : O → M U O Unit := fun self => do
  let msg ← if (← W.truth (← W.attr "_old_style_factory" self)) = true then W.call "_._factory()" [self] else do W.call "_._factory(policy=_)" [self, ← W.attr "policy" self]
  if (← andB (do W.truth (← W.attr "_cur" self)) (do W.test "_ == _" [← W.call "_.get_content_type()" [← W.attr "_cur" self], W.s "multipart/digest"])) = true then do_ W "_.set_default_type(_)" [msg, W.s "message/rfc822"]
  do_ W "_.append(_)" [← W.attr "_msgstack" self, msg]
  W.setattr "_cur" self msg
  W.setattr "_last" self msg
/-- `_pop_message` that leaves the message current -/
def popStays : O → M U O O := fun self => do W.call "_.pop()" [← W.attr "_msgstack" self]
/-- `_parsegen` that takes message/delivery-status for one message, as any message/* -/
def parseStatusAsOne (n : Nat) : O → M U O Unit := fun self => do
  do_ W "_._new_message()" [self]
  do_ W "_._parse_headers(_)" [self, W.lst (← headLines W n self)]
  if (← W.truth (← W.attr "_headersonly" self)) = true then restRaw W n self else
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [← W.attr "_cur" self], W.s "message"]) = true then
    runPart W n self
    do_ W "_._pop_message()" [self]
  else if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [← W.attr "_cur" self], W.s "multipart"]) = true then multiBody W n self
  else setLines W self (← allLines W n self [])
/-- `_parsegen` that parses the body even with `_headersonly` -/
def parseAlways (n : Nat) : O → M U O Unit := fun self => do
  do_ W "_._new_message()" [self]
  do_ W "_._parse_headers(_)" [self, W.lst (← headLines W n self)]
  if (← W.test "_ == _" [← W.call "_.get_content_type()" [← W.attr "_cur" self], W.s "message/delivery-status"]) = true then statusBlocks W n self else
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [← W.attr "_cur" self], W.s "message"]) = true then
    runPart W n self
    do_ W "_._pop_message()" [self]
  else if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [← W.attr "_cur" self], W.s "multipart"]) = true then multiBody W n self
  else setLines W self (← allLines W n self [])
/-- `_parse_headers` that forgets the last header -/
def headersNoLast : O × List O → M U O Unit := fun (self, lines) => do
  let _ ← eachE (fun (name, value) (line, i) => headerLine W self lines.length name value line i) some lines.zipIdx (W.s "", [])
  return ()
/-- `_parse_headers` that takes every line for one in the middle -/
def headersMiddle : O × List O → M U O Unit := fun (self, lines) => do
  let r ← eachE (fun (name, value) (line, i) => headerLine W self (lines.length + 9) name value line (i + 1)) some lines.zipIdx (W.s "", [])
  if r.isNone = true then return () else
  let last := r.getD (W.s "", [])
  if (← W.truth last.1) = true then storeHeader W self last.2
/-- `BytesFeedParser.feed` that fails for bytes that are not ascii -/
def bytesStrict : O × O → M U O Unit := fun (self, data) => do do_ W "super().feed(_)" [self, ← W.call "_.decode(_, _)" [data, W.s "ascii", W.s "strict"]]
end
/-- The wrong function by the name of the right one -/
def feedBad (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "BufferedSubFile.__init__" => unit (subUniversal W (x.v 0))
  | "BufferedSubFile.__init__#2" => unit (subShut W (x.v 0))
  | "BufferedSubFile.push_eof_matcher" => unit (pushBottom W (x.v 0, x.v 1))
  | "BufferedSubFile.push_eof_matcher#2" => unit (pushOnly W (x.v 0, x.v 1))
  | "BufferedSubFile.push_eof_matcher#3" => unit (pushCopy W (x.v 0, x.v 1))
  | "BufferedSubFile.pop_eof_matcher" => popBottom W (x.v 0)
  | "BufferedSubFile.pop_eof_matcher#2" => popPeek W (x.v 0)
  | "BufferedSubFile.close" => unit (closeLoses W (x.v 0))
  | "BufferedSubFile.readline" => readOldest W fuel (x.v 0)
  | "BufferedSubFile.readline#2" => readLoses W fuel (x.v 0)
  | "BufferedSubFile.unreadline" => unit (unreadEnd W (x.v 0, x.v 1))
  | "BufferedSubFile.unreadline#2" => unit (unreadAny W (x.v 0, x.v 1))
  | "BufferedSubFile.unreadline#3" => unit (unreadTrue W (x.v 0, x.v 1))
  | "BufferedSubFile.push" => unit (pushNewline W (x.v 0, x.v 1))
  | "BufferedSubFile.push#2" => unit (pushWhole W (x.v 0, x.v 1))
  | "BufferedSubFile.pushlines" => unit (linesFront W (x.v 0, x.v 1))
  | "BufferedSubFile.pushlines#2" => unit (linesOne W (x.v 0, x.v 1))
  | "BufferedSubFile.pushlines#3" => unit (linesSet W (x.v 0, x.v 1))
  | "BufferedSubFile.__iter__" => iterLines W (x.v 0)
  | "BufferedSubFile.__next__" => nextEnds W (x.v 0)
  | "FeedParser.__init__" => unit (initUntried W (x.v 0, x.o 1, x.o 2))
  | "FeedParser._set_headersonly" => unit (headersonlyFalse W (x.v 0))
  | "FeedParser.feed" => unit (feedStores W (x.v 0, x.v 1))
  | "FeedParser._call_parse" => unit (callQuiet W (x.v 0))
  | "FeedParser._call_parse#2" => unit (callLoud W (x.v 0))
  | "FeedParser.close" => closeUnchecked W (x.v 0)
  | "FeedParser._new_message" => unit (newAlone W (x.v 0))
  | "FeedParser._pop_message" => popStays W (x.v 0)
  | "FeedParser._parsegen" => unit (parseStatusAsOne W fuel (x.v 0))
  | "FeedParser._parsegen#2" => unit (parseAlways W fuel (x.v 0))
  | "FeedParser._parse_headers" => unit (headersNoLast W (x.v 0, elems (x.v 1)))
  | "FeedParser._parse_headers#2" => unit (headersMiddle W (x.v 0, elems (x.v 1)))
  | "BytesFeedParser.feed" => unit (bytesStrict W (x.v 0, x.v 1))
  | _ => none
end PyLean.CoreLibs.EmailMod
