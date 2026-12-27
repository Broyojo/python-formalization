import PyLean.CoreLibs.EmailRest.RBase
import PyLean.CoreLibs.EmailRest.Header

/-! Lib/email/contentmanager.py, CPython 3.15.2, over the world of steps. A constant of bytes is `W.glob` with its text; `args` and `kw` are the `*args` and `**kw` of a definition. -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/email/contentmanager.py:10-12 -/
def managerInit : O → M U O Unit := fun self => do
  W.setattr "get_handlers" self (← W.call "{}" [])
  W.setattr "set_handlers" self (← W.call "{}" [])
/-- Lib/email/contentmanager.py:14-15 -/
def addGet : O × O × O → M U O Unit := fun (self, key, handler) => do putItem W (← W.attr "get_handlers" self) key handler
/-- Lib/email/contentmanager.py:28-29 -/
def addSet : O × O × O → M U O Unit := fun (self, key, handler) => do putItem W (← W.attr "set_handlers" self) key handler
/-- `self.get_handlers[key](msg, *args, **kw)` -/
def handled (a : O × O × O × O) (key : O) : M U O O := do
  let f ← idx W (← W.attr "get_handlers" a.1) key
  W.call "_(_, *_, **_)" [f, a.2.1, a.2.2.1, a.2.2.2]
/-- `key in self.get_handlers` -/
def hasGet (self key : O) : M U O Bool := do isIn W key (← W.attr "get_handlers" self)
/-- Lib/email/contentmanager.py:17-26 -/
def getContent : O × O × O × O → M U O O := fun a => do
  let ct ← W.call "_.get_content_type()" [a.2.1]
  if (← hasGet W a.1 ct) = true then handled W a ct else
  let mt ← W.call "_.get_content_maintype()" [a.2.1]
  if (← hasGet W a.1 mt) = true then handled W a mt else
  if (← hasGet W a.1 (W.s "")) = true then handled W a (W.s "") else failO W "KeyError" ct
/-- Lib/email/contentmanager.py:31-38 -/
def setContent : O × O × O × O × O → M U O Unit := fun (self, msg, obj, args, kw) => do
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [msg], W.s "multipart"]) = true then fail W "TypeError" (cs "set_content not valid on multipart") else
  let handler ← W.call "_._find_set_handler(_, _)" [self, msg, obj]
  do_ W "_.clear_content()" [msg]
  do_ W "_(_, _, *_, **_)" [handler, msg, obj, args, kw]
/-- `if key in self.set_handlers: return self.set_handlers[key]`, and else the rest -/
def orSet {α : Type} (self key : O) (found : O → α) (rest : M U O α) : M U O α := do
  if (← isIn W key (← W.attr "set_handlers" self)) = true then return found (← idx W (← W.attr "set_handlers" self) key) else rest
/-- One class of the `__mro__`, Lib/email/contentmanager.py:43-56; the state is `full_path_for_error` -/
def setClass (self : O) (path : O) (typ : O) : M U O (O ⊕ (O ⊕ O)) :=
  orSet W self typ (.inr ∘ .inr) do
    let qname ← W.attr "__qualname__" typ
    let modname ← W.call "getattr(_, '__module__', _)" [typ, W.s ""]
    let full ← if (← W.truth modname) = true then join W "." (W.tup [modname, qname]) else pure qname
    let path := if W.isNone path = true then full else path
    orSet W self full (.inr ∘ .inr) <| orSet W self qname (.inr ∘ .inr) do
      let name ← W.attr "__name__" typ
      orSet W self name (.inr ∘ .inr) (return .inl path)
/-- After the loop, Lib/email/contentmanager.py:57-59 -/
def lastSet (self : O) : O ⊕ O → M U O O
  | .inr r => return r
  | .inl path => orSet W self W.none id (failO W "KeyError" path)
/-- Lib/email/contentmanager.py:40-59 -/
def findSet (n : Nat) : O × O × O → M U O O := fun (self, _, obj) => do
  let mro ← W.attr "__mro__" (← W.call "type(_)" [obj])
  lastSet W self (← overE W n mro W.none (setClass W self) Sum.inl)

/-- Lib/email/contentmanager.py:65-68 -/
def getText : O × Option O → M U O O := fun (msg, errors) => do
  let content ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  let charset ← W.call "_.get_param(_, _)" [msg, W.s "charset", W.s "ASCII"]
  W.call "_.decode(_, errors=_)" [content, charset, errors.getD (W.s "replace")]
/-- Lib/email/contentmanager.py:72-73 -/
def getNonText : O → M U O O := fun msg => W.call "_.get_payload(decode=_)" [msg, W.bool true]
/-- Lib/email/contentmanager.py:79-80 -/
def getMessage : O → M U O O := fun msg => W.call "_.get_payload(_)" [msg, W.int 0]
/-- Lib/email/contentmanager.py:86-93 -/
def getUnknown : O → M U O O := fun msg => do W.call "bytes(_)" [← W.call "_.get_payload(_)" [msg, W.int 0]]

/-- The handler of `except email.errors.HeaderDefect as exc`, Lib/email/contentmanager.py:110-112; `header` is the last one of the loop, if there is one. -/
def badHeader (msg : O) (header : Option O) (exc : O) : M U O (Option O) :=
  match header with
  | none => fail W "UnboundLocalError" (cs "cannot access local variable 'header' where it is not associated with a value")
  | some header => do
    let v := W.exc "ValueError" [← W.call "_.format(_)" [W.s "Invalid header: {}", ← W.call "_.fold(policy=_)" [header, ← W.attr "policy" msg]]]
    W.setattr "__cause__" v exc
    raise v
/-- One pass of the loop, Lib/email/contentmanager.py:107-109 -/
def putHeader (msg header : O) : M U O (Option O) := do
  if (← W.truth (← W.attr "defects" header)) = true then raise (← idx W (← W.attr "defects" header) (W.int 0)) else
  putItem W msg (← W.attr "name" header) header
  return some header
/-- the same, with the handler -/
def putHeader' (msg header : O) : M U O (Option O) := tryX (putHeader W msg header) (on W "email.errors.HeaderDefect" (badHeader W msg (some header)))
/-- The next header of an iterator, with the handler around it too -/
def nextHeader (msg it : O) (last : Option O) : M U O (Option O ⊕ Unit) := do
  match ← tryX (W.next it) (on W "email.errors.HeaderDefect" (badHeader W msg last)) with
  | none => return .inr ()
  | some header => return .inl (← putHeader' W msg header)
/-- Lib/email/contentmanager.py:98-112 -/
def prepareSet (n : Nat) : O × O × O × O → M U O Unit := fun (msg, maintype, subtype, headers) => do
  let ct ← join W "/" (W.tup [maintype, subtype])
  putItem W msg (W.s "Content-Type") ct
  if (← W.truth headers) = false then return () else
  if (← W.test "hasattr(_, 'name')" [← idx W headers (W.int 0)]) = false then
    let mp ← W.attr "policy" msg
    let made ← over W n headers [] fun l header => do
      let parsed ← W.call "_.header_source_parse(_)" [mp, W.lst [header]]
      return l ++ [← W.call "_.header_factory(*_)" [mp, parsed]]
    let _ ← eachX (fun (_ : Option O) h => putHeader' W msg h) made none
  else
    let it ← tryX (W.call "iter(_)" [headers]) (on W "email.errors.HeaderDefect" fun e => do let _ ← badHeader W msg none e; return W.none)
    whileX W (nextHeader W msg it) n none
/-- Lib/email/contentmanager.py:115-129 -/
def finalizeSet (n : Nat) : O × O × O × O × O → M U O Unit := fun (msg, disposition, filename, cid, params) => do
  let disposition := if (W.isNone disposition && !W.isNone filename) = true then W.s "attachment" else disposition
  if W.isNone disposition = false then putItem W msg (W.s "Content-Disposition") disposition
  if W.isNone filename = false then do_ W "_.set_param(_, _, header=_, replace=_)" [msg, W.s "filename", filename, W.s "Content-Disposition", W.bool true]
  if W.isNone cid = false then putItem W msg (W.s "Content-ID") cid
  if W.isNone params = false then overP W n (← W.call "_.items()" [params]) () fun _ (k, v) => do_ W "_.set_param(_, _)" [msg, k, v]

/-- `embedded_body`, Lib/email/contentmanager.py:137 -/
def embeddedBody (linesep lines : O) : M U O O := do add W (← W.call "_.join(_)" [linesep, lines]) linesep
/-- `normal_body`, Lib/email/contentmanager.py:138 -/
def normalBody (lines : O) : M U O O := do add W (← W.call "_.join(_)" [W.glob "b'\\n'", lines]) (W.glob "b'\\n'")
def surrogates (lines : O) : M U O O := do W.call "_.decode(_, _)" [← normalBody W lines, W.s "ascii", W.s "surrogateescape"]
/-- The encoding by its name, Lib/email/contentmanager.py:158-169 -/
def encodeBy (lines linesep maxlen cte : O) : M U O O := do
  if (← W.test "_ == _" [cte, W.s "7bit"]) = true then return W.tup [cte, ← W.call "_.decode(_)" [← normalBody W lines, W.s "ascii"]] else
  if (← W.test "_ == _" [cte, W.s "8bit"]) = true then return W.tup [cte, ← surrogates W lines] else
  if (← W.test "_ == _" [cte, W.s "quoted-printable"]) = true then
    let t ← W.call "_.decode(_)" [← normalBody W lines, W.s "latin-1"]
    return W.tup [cte, ← W.call "quoprimime.body_encode(_, _)" [t, maxlen]] else
  if (← W.test "_ == _" [cte, W.s "base64"]) = true then
    let b ← W.call "binascii.b2a_base64(_, wrapcol=_)" [← embeddedBody W linesep lines, maxlen]
    return W.tup [cte, ← W.call "_.decode(_)" [b, W.s "ascii"]]
  else failO W "ValueError" (← W.call "_.format(_)" [W.s "Unknown content transfer encoding {}", cte])
/-- The better one of quoted-printable and base64, by the first ten lines, Lib/email/contentmanager.py:148-157 -/
def sniffed (lines linesep maxlen : O) : M U O O := do
  let sniff ← embeddedBody W linesep (← W.call "_[:_]" [lines, W.int 10])
  let qp ← W.call "quoprimime.body_encode(_, _)" [← W.call "_.decode(_)" [sniff, W.s "latin-1"], maxlen]
  let b64 ← W.call "binascii.b2a_base64(_)" [sniff]
  let a ← W.num "len(_)" [qp]
  if a > (← W.num "len(_)" [b64]) then encodeBy W lines linesep maxlen (W.s "base64") else
  if (← W.num "len(_)" [lines]) ≤ 10 then return W.tup [W.s "quoted-printable", qp] else encodeBy W lines linesep maxlen (W.s "quoted-printable")
/-- For `cte=None`, Lib/email/contentmanager.py:139-157 -/
def encodeBest (n : Nat) (lines linesep maxlen policy : O) : M U O O := do
  let longest ← over W n lines (0 : Int) fun m x => do return max m (← W.num "len(_)" [x])
  if (← W.test "_ <= _" [W.int longest, maxlen]) = false then sniffed W lines linesep maxlen else
  match ← tryX (do return some (← W.call "_.decode(_)" [← normalBody W lines, W.s "ascii"])) (on W "UnicodeDecodeError" fun _ => return none) with
  | some t => return W.tup [W.s "7bit", t]
  | none =>
    if (← W.test "_ == _" [← W.attr "cte_type" policy, W.s "8bit"]) = true then return W.tup [W.s "8bit", ← surrogates W lines] else sniffed W lines linesep maxlen
/-- Lib/email/contentmanager.py:132-169 -/
def encodeText (n : Nat) : O × O × O × O → M U O O := fun (string, charset, cte, policy) => do
  let maxlen ← orV W (← W.attr "max_line_length" policy) (return W.glob "sys.maxsize")
  let lines ← W.call "_.splitlines()" [← W.call "_.encode(_)" [string, charset]]
  let linesep ← W.call "_.encode(_)" [← W.attr "linesep" policy, W.s "ascii"]
  if W.isNone cte = false then encodeBy W lines linesep maxlen cte else encodeBest W n lines linesep maxlen policy

/-- The arguments after `cte` that every `set_*_content` has -/
structure SetRest (O : Type) where
  disposition : Option O
  filename : Option O
  cid : Option O
  params : Option O
  headers : Option O
/-- `_finalize_set(msg, disposition, filename, cid, params)` -/
def finish (msg : O) (r : SetRest O) : M U O Unit := do_ W "_finalize_set(_, _, _, _, _)" [msg, r.disposition.getD W.none, r.filename.getD W.none, r.cid.getD W.none, r.params.getD W.none]
/-- Lib/email/contentmanager.py:172-183 -/
def setText : O × O × Option O × Option O × Option O × SetRest O → M U O Unit := fun (msg, string, subtype, charset, cte, r) => do
  do_ W "_prepare_set(_, _, _, _)" [msg, W.s "text", subtype.getD (W.s "plain"), r.headers.getD W.none]
  let charset ← W.attr "output_charset" (← W.call "email.charset.Charset(_)" [charset.getD (W.s "utf-8")])
  let (cte, payload) ← W.pair (← W.call "_encode_text(_, _, _, _)" [string, charset, cte.getD W.none, ← W.attr "policy" msg])
  do_ W "_.set_payload(_)" [msg, payload]
  do_ W "_.set_param(_, _, replace=_)" [msg, W.s "charset", charset, W.bool true]
  putItem W msg (W.s "Content-Transfer-Encoding") cte
  finish W msg r
/-- `cte in (None, ...)` -/
def cteIn (cte : O) (l : List String) : M U O Bool := do
  if W.isNone cte = true then return true else if (← W.test "_ == _" [cte, W.none]) = true then return true else oneOf W cte l
/-- The encoding for a message of a subtype, Lib/email/contentmanager.py:190-212 -/
def messageCte (subtype cte : O) : M U O O := do
  if (← W.test "_ == _" [subtype, W.s "partial"]) = true then fail W "ValueError" (cs "message/partial is not supported for Message objects") else
  if (← W.test "_ == _" [subtype, W.s "rfc822"]) = true then
    if (← cteIn W cte ["7bit", "8bit", "binary"]) = false then failO W "ValueError" (← W.call "_.format(_)" [W.s "message/rfc822 parts do not support cte={}", cte]) else
    return if W.isNone cte = true then W.s "8bit" else cte
  else if (← W.test "_ == _" [subtype, W.s "external-body"]) = true then
    if (← cteIn W cte ["7bit"]) = false then failO W "ValueError" (← W.call "_.format(_)" [W.s "message/external-body parts do not support cte={}", cte]) else return W.s "7bit"
  else return if W.isNone cte = true then W.s "7bit" else cte
/-- Lib/email/contentmanager.py:187-216 -/
def setMessage : O × O × Option O × Option O × SetRest O → M U O Unit := fun (msg, message, subtype, cte, r) => do
  let subtype := subtype.getD (W.s "rfc822")
  let cte ← messageCte W subtype (cte.getD W.none)
  do_ W "_prepare_set(_, _, _, _)" [msg, W.s "message", subtype, r.headers.getD W.none]
  do_ W "_.set_payload(_)" [msg, W.lst [message]]
  putItem W msg (W.s "Content-Transfer-Encoding") cte
  finish W msg r
/-- The data in the encoding of that name, Lib/email/contentmanager.py:224-236; for any other name they are left as they are. -/
def bytesBy (msg data cte : O) : M U O O := do
  if (← W.test "_ == _" [cte, W.s "base64"]) = true then
    let d ← W.call "binascii.b2a_base64(_, wrapcol=_)" [data, ← W.attr "max_line_length" (← W.attr "policy" msg)]
    W.call "_.decode(_)" [d, W.s "ascii"] else
  if (← W.test "_ == _" [cte, W.s "quoted-printable"]) = true then
    let d ← W.call "binascii.b2a_qp(_, istext=_, header=_, quotetabs=_)" [data, W.bool false, W.bool false, W.bool true]
    W.call "_.decode(_)" [d, W.s "ascii"] else
  if (← W.test "_ == _" [cte, W.s "7bit"]) = true then W.call "_.decode(_)" [data, W.s "ascii"] else
  if (← oneOf W cte ["8bit", "binary"]) = true then W.call "_.decode(_, _)" [data, W.s "ascii", W.s "surrogateescape"] else return data
/-- Lib/email/contentmanager.py:220-239 -/
def setBytes : O × O × O × O × Option O × SetRest O → M U O Unit := fun (msg, data, maintype, subtype, cte, r) => do
  do_ W "_prepare_set(_, _, _, _)" [msg, maintype, subtype, r.headers.getD W.none]
  let cte := cte.getD (W.s "base64")
  let data ← bytesBy W msg data cte
  do_ W "_.set_payload(_)" [msg, data]
  putItem W msg (W.s "Content-Transfer-Encoding") cte
  finish W msg r
end
end PyLean.CoreLibs.EmailRest
