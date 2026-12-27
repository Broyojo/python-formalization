import PyLean.CoreLibs.EmailRest.Content

/-! Functions that one could write in place of those of contentmanager.py, each with one mistake of meaning. They are refuted in ContentWrong.lean. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- begins with handlers that are there already -/
def cmShared : O → M U O Unit := fun self => do
  W.setattr "get_handlers" self (W.glob "raw_data_manager.get_handlers")
  W.setattr "set_handlers" self (← W.call "{}" [])
/-- makes no `set_handlers` -/
def cmGetOnly : O → M U O Unit := fun self => do W.setattr "get_handlers" self (← W.call "{}" [])
/-- makes lists and no dicts -/
def cmLists : O → M U O Unit := fun self => do
  W.setattr "get_handlers" self (W.lst [])
  W.setattr "set_handlers" self (W.lst [])
/-- has one dict for both, so that the handlers of get and set are mixed -/
def cmOneDict : O → M U O Unit := fun self => do
  let d ← W.call "{}" []
  W.setattr "get_handlers" self d
  W.setattr "set_handlers" self d
/-- stores among the set handlers -/
def agSet : O × O × O → M U O Unit := addSet W
/-- takes the handler for the key -/
def agTurned : O × O × O → M U O Unit := fun (self, key, handler) => addGet W (self, handler, key)
/-- stores among the get handlers -/
def asGet : O × O × O → M U O Unit := addGet W
/-- takes the handler for the key -/
def asTurned : O × O × O → M U O Unit := fun (self, key, handler) => addSet W (self, handler, key)
/-- prefers the handler of the main type -/
def gcMainFirst : O × O × O × O → M U O O := fun a => do
  let ct ← W.call "_.get_content_type()" [a.2.1]
  let mt ← W.call "_.get_content_maintype()" [a.2.1]
  if (← hasGet W a.1 mt) = true then handled W a mt else
  if (← hasGet W a.1 ct) = true then handled W a ct else
  if (← hasGet W a.1 (W.s "")) = true then handled W a (W.s "") else failO W "KeyError" ct
/-- does not know the handler for the empty text -/
def gcNoDefault : O × O × O × O → M U O O := fun a => do
  let ct ← W.call "_.get_content_type()" [a.2.1]
  if (← hasGet W a.1 ct) = true then handled W a ct else
  let mt ← W.call "_.get_content_maintype()" [a.2.1]
  if (← hasGet W a.1 mt) = true then handled W a mt else failO W "KeyError" ct
/-- clears the message before it looks for the handler, so that the content is lost if there is none -/
def scClearFirst : O × O × O × O × O → M U O Unit := fun (self, msg, obj, args, kw) => do
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [msg], W.s "multipart"]) = true then fail W "TypeError" (cs "set_content not valid on multipart") else
  do_ W "_.clear_content()" [msg]
  let handler ← W.call "_._find_set_handler(_, _)" [self, msg, obj]
  do_ W "_(_, _, *_, **_)" [handler, msg, obj, args, kw]
/-- replaces the content of a multipart too -/
def scMulti : O × O × O × O × O → M U O Unit := fun (self, msg, obj, args, kw) => do
  let _ ← W.call "_.get_content_maintype()" [msg]
  let handler ← W.call "_._find_set_handler(_, _)" [self, msg, obj]
  do_ W "_.clear_content()" [msg]
  do_ W "_(_, _, *_, **_)" [handler, msg, obj, args, kw]
/-- has the path of the last class in its error -/
def fsLastPath (n : Nat) : O × O × O → M U O O := fun (self, _, obj) => do
  let mro ← W.attr "__mro__" (← W.call "type(_)" [obj])
  lastSet W self (← overE W n mro W.none (fun _ t => setClass W self W.none t) Sum.inl)
/-- looks only at the class itself and not at its bases -/
def fsFirstOnly (n : Nat) : O × O × O → M U O O := fun (self, _, obj) => do
  let mro ← W.attr "__mro__" (← W.call "type(_)" [obj])
  match ← W.next (← W.call "iter(_)" [mro]) with
  | none => lastSet W self (.inl W.none)
  | some t => match ← setClass W self W.none t with
    | .inl p => lastSet W self (.inl p)
    | .inr (.inl p) => lastSet W self (.inl p)
    | .inr (.inr r) => return r
/-- decodes strictly if `errors` is left out -/
def gtStrict : O × Option O → M U O O := fun (msg, errors) => getText W (msg, some (errors.getD (W.s "strict")))
/-- does not undo the transfer encoding -/
def gtRaw : O × Option O → M U O O := fun (msg, errors) => do
  let content ← W.call "_.get_payload(decode=_)" [msg, W.bool false]
  let charset ← W.call "_.get_param(_, _)" [msg, W.s "charset", W.s "ASCII"]
  W.call "_.decode(_, errors=_)" [content, charset, errors.getD (W.s "replace")]
/-- does not undo the transfer encoding -/
def gnRaw : O → M U O O := fun msg => W.call "_.get_payload(decode=_)" [msg, W.bool false]
/-- takes the first part -/
def gnFirst : O → M U O O := getMessage W
/-- gives the list of the parts -/
def gmList : O → M U O O := fun msg => W.call "_.get_payload()" [msg]
/-- decodes the payload -/
def gmDecode : O → M U O O := getNonText W
/-- gives the message and not its bytes -/
def guMessage : O → M U O O := getMessage W
/-- gives the text of the message -/
def guStr : O → M U O O := fun msg => do return W.str (← W.text (← W.call "_.get_payload(_)" [msg, W.int 0]))
/-- `prepareSet` with another pass of the loops -/
def prepareWith (pass : O → O → M U O (Option O)) (n : Nat) : O × O × O × O → M U O Unit := fun (msg, maintype, subtype, headers) => do
  let ct ← join W "/" (W.tup [maintype, subtype])
  putItem W msg (W.s "Content-Type") ct
  if (← W.truth headers) = false then return () else
  if (← W.test "hasattr(_, 'name')" [← idx W headers (W.int 0)]) = false then
    let mp ← W.attr "policy" msg
    let made ← over W n headers [] fun l header => do
      let parsed ← W.call "_.header_source_parse(_)" [mp, W.lst [header]]
      return l ++ [← W.call "_.header_factory(*_)" [mp, parsed]]
    let _ ← eachX (fun (_ : Option O) h => pass msg h) made none
  else over W n headers () fun _ h => do let _ ← pass msg h
/-- sets a header with defects too -/
def psNoDefects (n : Nat) : O × O × O × O → M U O Unit := prepareWith W (fun msg header => do putItem W msg (← W.attr "name" header) header; return some header) n
/-- lets the HeaderDefect go to the caller -/
def psRawError (n : Nat) : O × O × O × O → M U O Unit := prepareWith W (putHeader W) n
/-- sets only the Content-Type -/
def psFirst (n : Nat) : O × O × O × O → M U O Unit := fun (msg, maintype, subtype, _) => do
  let ct ← join W "/" (W.tup [maintype, subtype])
  putItem W msg (W.s "Content-Type") ct
/-- takes `inline` for a filename without a disposition -/
def fnInline (n : Nat) : O × O × O × O × O → M U O Unit := fun (msg, disposition, filename, cid, params) =>
  finalizeSet W n (msg, if (W.isNone disposition && !W.isNone filename) = true then W.s "inline" else disposition, filename, cid, params)
/-- sets no disposition for a filename alone -/
def fnNoName (n : Nat) : O × O × O × O × O → M U O Unit := fun (msg, disposition, filename, cid, params) =>
  finalizeSet W n (msg, disposition, if W.isNone disposition = true then W.none else filename, cid, params)
/-- `encodeText` with the test of the length and the encoding of base64 -/
def encodeTextWith (long : Int → O → M U O Bool) (by_ : O → O → O → O → M U O O) (n : Nat) : O × O × O × O → M U O O := fun (string, charset, cte, policy) => do
  let maxlen ← orV W (← W.attr "max_line_length" policy) (return W.glob "sys.maxsize")
  let lines ← W.call "_.splitlines()" [← W.call "_.encode(_)" [string, charset]]
  let linesep ← W.call "_.encode(_)" [← W.attr "linesep" policy, W.s "ascii"]
  if W.isNone cte = false then by_ lines linesep maxlen cte else
  let longest ← over W n lines (0 : Int) fun m x => do return max m (← W.num "len(_)" [x])
  if (← long longest maxlen) = false then sniffed W lines linesep maxlen else
  match ← tryX (do return some (← W.call "_.decode(_)" [← normalBody W lines, W.s "ascii"])) (on W "UnicodeDecodeError" fun _ => return none) with
  | some t => return W.tup [W.s "7bit", t]
  | none =>
    if (← W.test "_ == _" [← W.attr "cte_type" policy, W.s "8bit"]) = true then return W.tup [W.s "8bit", ← surrogates W lines] else sniffed W lines linesep maxlen
/-- takes a line of just the greatest length for too long -/
def etShort (n : Nat) : O × O × O × O → M U O O := encodeTextWith W (fun l m => W.test "_ < _" [W.int l, m]) (encodeBy W) n
/-- does not split the base64 into lines -/
def etWrap (n : Nat) : O × O × O × O → M U O O := encodeTextWith W (fun l m => W.test "_ <= _" [W.int l, m]) (fun lines sep m cte => do
  if (← W.test "_ == _" [cte, W.s "7bit"]) = true then return W.tup [cte, ← W.call "_.decode(_)" [← normalBody W lines, W.s "ascii"]] else
  if (← W.test "_ == _" [cte, W.s "8bit"]) = true then return W.tup [cte, ← surrogates W lines] else
  if (← W.test "_ == _" [cte, W.s "quoted-printable"]) = true then
    let t ← W.call "_.decode(_)" [← normalBody W lines, W.s "latin-1"]
    return W.tup [cte, ← W.call "quoprimime.body_encode(_, _)" [t, m]] else
  let b ← W.call "binascii.b2a_base64(_)" [← embeddedBody W sep lines]
  return W.tup [cte, ← W.call "_.decode(_)" [b, W.s "ascii"]]) n
/-- does not look at the length of the lines -/
def etLines (n : Nat) : O × O × O × O → M U O O := encodeTextWith W (fun _ _ => return true) (encodeBy W) n
/-- `setText` with the attribute of the Charset, and with `_encode_text` first -/
def setTextWith (cset : String) (early : Bool) : O × O × Option O × Option O × Option O × SetRest O → M U O Unit := fun (msg, string, subtype, charset, cte, r) => do
  if early = false then do_ W "_prepare_set(_, _, _, _)" [msg, W.s "text", subtype.getD (W.s "plain"), r.headers.getD W.none]
  let charset ← W.attr cset (← W.call "email.charset.Charset(_)" [charset.getD (W.s "utf-8")])
  let (cte, payload) ← W.pair (← W.call "_encode_text(_, _, _, _)" [string, charset, cte.getD W.none, ← W.attr "policy" msg])
  if early = true then do_ W "_prepare_set(_, _, _, _)" [msg, W.s "text", subtype.getD (W.s "plain"), r.headers.getD W.none]
  do_ W "_.set_payload(_)" [msg, payload]
  do_ W "_.set_param(_, _, replace=_)" [msg, W.s "charset", charset, W.bool true]
  putItem W msg (W.s "Content-Transfer-Encoding") cte
  finish W msg r
/-- encodes with the input charset -/
def stInput : O × O × Option O × Option O × Option O × SetRest O → M U O Unit := setTextWith W "input_charset" false
/-- encodes the text before it sets any header -/
def stEarly : O × O × Option O × Option O × Option O × SetRest O → M U O Unit := setTextWith W "output_charset" true
def setMessageWith (pick : O → O → M U O O) : O × O × Option O × Option O × SetRest O → M U O Unit := fun (msg, message, subtype, cte, r) => do
  let subtype := subtype.getD (W.s "rfc822")
  let cte ← pick subtype (cte.getD W.none)
  do_ W "_prepare_set(_, _, _, _)" [msg, W.s "message", subtype, r.headers.getD W.none]
  do_ W "_.set_payload(_)" [msg, W.lst [message]]
  putItem W msg (W.s "Content-Transfer-Encoding") cte
  finish W msg r
/-- takes any encoding for a message, also base64, which RFC 2046 forbids -/
def smAny : O × O × Option O × Option O × SetRest O → M U O Unit := setMessageWith W fun _ cte => return if W.isNone cte = true then W.s "8bit" else cte
/-- says `7bit` where nothing is given for `rfc822` -/
def smSeven : O × O × Option O × Option O × SetRest O → M U O Unit := setMessageWith W fun sub cte => messageCte W sub (if W.isNone cte = true then W.s "7bit" else cte)
def setBytesWith (enc : O → O → O → M U O O) : O × O × O × O × Option O × SetRest O → M U O Unit := fun (msg, data, maintype, subtype, cte, r) => do
  do_ W "_prepare_set(_, _, _, _)" [msg, maintype, subtype, r.headers.getD W.none]
  let cte := cte.getD (W.s "base64")
  let data ← enc msg data cte
  do_ W "_.set_payload(_)" [msg, data]
  putItem W msg (W.s "Content-Transfer-Encoding") cte
  finish W msg r
/-- encodes the data as a text in quoted-printable, which loses the kind of the line ends -/
def sbText : O × O × O × O × Option O × SetRest O → M U O Unit := setBytesWith W fun msg data cte => do
  if (← W.test "_ == _" [cte, W.s "base64"]) = true then bytesBy W msg data (W.s "base64") else
  let d ← W.call "binascii.b2a_qp(_, istext=_, header=_, quotetabs=_)" [data, W.bool true, W.bool false, W.bool true]
  W.call "_.decode(_)" [d, W.s "ascii"]
/-- does not split the base64 into lines -/
def sbNoWrap : O × O × O × O × Option O × SetRest O → M U O Unit := setBytesWith W fun msg data cte => do
  if (← W.test "_ == _" [cte, W.s "base64"]) = true then W.call "_.decode(_)" [← W.call "binascii.b2a_base64(_)" [data], W.s "ascii"] else bytesBy W msg data cte
end
end PyLean.CoreLibs.EmailRest
