import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/generator.py:28-522, CPython 3.15.2. A dict display is `W.clo "dict"` with its keys and values, in order. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

structure GenArgs (O : Type) where
  self : O
  outfp : O
  mangle : Option O
  maxheaderlen : Option O
  policy : Option O
/-- Lib/email/generator.py:38-68 -/
def genInit : GenArgs O → M U O Unit := fun a => do
  let policy := a.policy.getD W.none
  let m ← if W.isNone (a.mangle.getD W.none) = true then
      if W.isNone policy = true then pure (W.bool true) else W.attr "mangle_from_" policy
    else pure (a.mangle.getD W.none)
  W.setattr "_fp" a.self a.outfp
  W.setattr "_mangle_from_" a.self m
  W.setattr "maxheaderlen" a.self (a.maxheaderlen.getD W.none)
  W.setattr "policy" a.self policy
/-- Lib/email/generator.py:70-72 -/
def genWrite : O × O → M U O Unit := fun (self, x) => do do_ W "_.write(_)" [← W.attr "_fp" self, x]
/-- `self.write(x)` -/
def emit (self x : O) : M U O Unit := do_ W "_.write(_)" [self, x]
/-- `self.write(self._NL)` -/
def emitNL (self : O) : M U O Unit := do emit W self (← W.attr "_NL" self)
/-- `policy.clone(name=x)` unless `x` is None -/
def adjust (t : String) (policy x : O) : M U O O := if W.isNone x = true then pure policy else W.call t [policy, x]
/-- With this policy in the generator and the message: the envelope line and the message, lines 100-121 -/
def flatRun (self msg : O) (unixfrom : Option O) (policy : O) : M U O Unit := do
  W.setattr "_NL" self (← W.attr "linesep" policy)
  W.setattr "_encoded_NL" self (← W.call "_._encode(_)" [self, ← W.attr "_NL" self])
  W.setattr "_EMPTY" self (W.s "")
  W.setattr "_encoded_EMPTY" self (← W.call "_._encode(_)" [self, ← W.attr "_EMPTY" self])
  let oldGen ← W.attr "policy" self
  let oldMsg ← W.attr "policy" msg
  finallyX (do
    W.setattr "policy" self policy
    W.setattr "policy" msg policy
    if (← W.truth (unixfrom.getD (W.bool false))) = true then
      let u ← W.call "_.get_unixfrom()" [msg]
      let u ← if (← W.truth u) = false then do add W (W.s "From nobody ") (← W.call "time.ctime(_)" [← W.call "time.time()" []]) else pure u
      emit W self (← add W u (← W.attr "_NL" self))
    do_ W "_._write(_)" [self, msg]) (do
    W.setattr "policy" self oldGen
    W.setattr "policy" msg oldMsg)
/-- Lib/email/generator.py:74-121 -/
def genFlatten : O × O × Option O × Option O → M U O Unit := fun (self, msg, unixfrom, linesep) => do
  let policy ← if W.isNone (← W.attr "policy" self) = true then W.attr "policy" msg else W.attr "policy" self
  let policy ← adjust W "_.clone(linesep=_)" policy (linesep.getD W.none)
  let policy ← if W.isNone (← W.attr "maxheaderlen" self) = true then pure policy else do W.call "_.clone(max_line_length=_)" [policy, ← W.attr "maxheaderlen" self]
  flatRun W self msg unixfrom policy
/-- Lib/email/generator.py:123-128 -/
def genClone : O × O → M U O O := fun (self, fp) => do
  let m ← W.attr "_mangle_from_" self
  W.call "_.__class__(_, _, _, policy=_)" [self, fp, m, W.none, ← W.attr "policy" self]
/-- Lib/email/generator.py:143-145 -/
def genBuffer : O → M U O O := fun _ => W.call "StringIO()" []
/-- Lib/email/generator.py:147-149 -/
def genEncode (_ : World U O) : O × O → M U O O := fun (_, x) => return x
/-- Lib/email/generator.py:151-160 -/
def writeLines (n : Nat) : O × O → M U O Unit := fun (self, lines) => do
  if (← W.truth lines) = false then return () else
  let l ← W.call "NLCRE.split(_)" [lines]
  over W n (← W.call "_[:_]" [l, W.int (-1)]) () fun _ line => do
    emit W self line
    emitNL W self
  if (← W.truth (← idx W l (W.int (-1)))) = true then emit W self (← idx W l (W.int (-1)))
/-- A copy of the message with the transfer encoding and the type that `_handle_text` found, lines 189-196 -/
def mungeCopy (msg cte : O) : M U O O := do
  let msg ← W.call "deepcopy(_)" [msg]
  if W.isNone (← W.call "_.get(_)" [msg, W.s "content-transfer-encoding"]) = true then putItem W msg (W.s "Content-Transfer-Encoding") (← idx W cte (W.int 0))
  else do_ W "_.replace_header(_, _)" [msg, W.s "content-transfer-encoding", ← idx W cte (W.int 0)]
  do_ W "_.replace_header(_, _)" [msg, W.s "content-type", ← idx W cte (W.int 1)]
  return msg
/-- Lib/email/generator.py:167-204 -/
def genWriteMsg : O × O → M U O Unit := fun (self, msg) => do
  let oldfp ← W.attr "_fp" self
  let (sfp, cte) ← finallyG (do
    W.setattr "_munge_cte" self W.none
    let b ← W.call "_._new_buffer()" [self]
    W.setattr "_fp" self b
    do_ W "_._dispatch(_)" [self, msg]
    return b) (do
    W.setattr "_fp" self oldfp
    let m ← W.attr "_munge_cte" self
    do_ W "del _._munge_cte" [self]
    return m)
  let msg ← if (← W.truth cte) = true then mungeCopy W msg cte else pure msg
  let meth ← W.call "getattr(_, '_write_headers', _)" [msg, W.none]
  if W.isNone meth = true then do_ W "_._write_headers(_)" [self, msg] else do_ W "_(_)" [meth, self]
  let fp ← W.attr "_fp" self
  do_ W "_.write(_)" [fp, ← W.call "_.getvalue()" [sfp]]
/-- `getattr(self, '_handle_' + name, None)` -/
def handlerOf (self name : O) : M U O O := do W.call "getattr(_, _, _)" [self, ← add W (W.s "_handle_") name, W.none]
/-- Lib/email/generator.py:206-220 -/
def genDispatch : O × O → M U O Unit := fun (self, msg) => do
  let main ← W.call "_.get_content_maintype()" [msg]
  let sub ← W.call "_.get_content_subtype()" [msg]
  let m ← handlerOf W self (← W.call "_.replace(_, _)" [← join W "_" (W.tup [main, sub]), W.s "-", W.s "_"])
  let m ← if W.isNone m = true then do
      let m ← handlerOf W self (← W.call "_.replace(_, _)" [main, W.s "-", W.s "_"])
      if W.isNone m = true then W.attr "_writeBody" self else pure m
    else pure m
  do_ W "_(_)" [m, msg]
/-- The checks of a folded header, lines 229-236 and 434-441: its end is `linesep`, and `re` finds nothing in the rest. -/
def checkFolded (re : String) (sep folded : O) : M U O Unit := do
  if (← asks W "_.endswith(_)" [folded, sep]) = false then
    let a ← W.repr sep
    let b ← W.repr folded
    fail W "HeaderWriteError" (cs "folded header does not end with " ++ a ++ cs ": " ++ b)
  if (← asks W re [← W.call "_.removesuffix(_)" [folded, sep]]) = true then
    let b ← W.repr folded
    fail W "HeaderWriteError" (cs "folded header contains newline: " ++ b)
/-- Lib/email/generator.py:226-239 -/
def genHeaders (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  overP W n (← W.call "_.raw_items()" [msg]) () fun _ (h, v) => do
    let folded ← W.call "_.fold(_, _)" [← W.attr "policy" self, h, v]
    if (← W.truth (← W.attr "verify_generated_headers" (← W.attr "policy" self))) = true then
      let sep ← W.attr "linesep" (← W.attr "policy" self)
      checkFolded W "NEWLINE_WITHOUT_FWSP.search(_)" sep folded
    emit W self folded
  emitNL W self
/-- `fcre.sub('>From ', x)` if `_mangle_from_` is true -/
def mangled (self : O) (x : M U O O) : M U O O := do
  if (← W.truth (← W.attr "_mangle_from_" self)) = true then W.call "fcre.sub(_, _)" [W.s ">From ", ← x] else x
/-- The payload with its surrogates written in the charset of the message, lines 251-261 -/
def recoded (self msg payload : O) : M U O O := do
  let charset ← W.call "_.get_param(_)" [msg, W.s "charset"]
  if W.isNone charset = true then return payload else
  let msg ← W.call "deepcopy(_)" [msg]
  delItem W msg (W.s "content-transfer-encoding")
  do_ W "_.set_payload(_, _)" [msg, ← W.attr "_payload" msg, charset]
  let payload ← W.call "_.get_payload()" [msg]
  let a ← idx W msg (W.s "content-transfer-encoding")
  W.setattr "_munge_cte" self (W.tup [a, ← idx W msg (W.s "content-type")])
  return payload
/-- Lib/email/generator.py:245-264 -/
def genText : O × O → M U O Unit := fun (self, msg) => do
  let payload ← W.call "_.get_payload()" [msg]
  if W.isNone payload = true then return () else
  if (← W.test "isinstance(_, str)" [payload]) = false then failO W "TypeError" (← fmt W "string payload expected: %s" (← W.call "type(_)" [payload])) else
  let payload ← if (← asks W "_has_surrogates(_)" [← W.attr "_payload" msg]) = true then recoded W self msg payload else pure payload
  do_ W "_._write_lines(_)" [self, ← mangled W self (pure payload)]
/-- One part through a clone of the generator, lines 285-288 and 344-347 -/
def flatPart (self part : O) : M U O O := do
  let s ← W.call "_._new_buffer()" [self]
  let g ← W.call "_.clone(_)" [self, s]
  do_ W "_.flatten(_, unixfrom=_, linesep=_)" [g, part, W.bool false, ← W.attr "_NL" self]
  W.call "_.getvalue()" [s]
/-- The preamble or the epilogue, lines 298-303 and 320-325 -/
def edgeText (t : String) (self msg : O) : M U O Unit := do do_ W "_._write_lines(_)" [self, ← mangled W self (W.attr t msg)]
/-- `self.write(self._NL + '--' + boundary + self._NL)`, with `--` after the boundary for the last one -/
def bound (self boundary : O) (last : Bool) : M U O Unit := do
  let t ← add W (← add W (← W.attr "_NL" self) (W.s "--")) boundary
  let t ← if last = true then add W t (W.s "--") else pure t
  emit W self (← add W t (← W.attr "_NL" self))
/-- Lib/email/generator.py:290-325: all but the texts of the parts -/
def writeParts (self msg : O) (texts : List O) : M U O Unit := do
  let b ← W.call "_.get_boundary()" [msg]
  let b ← if (← W.truth b) = false then do
      let nl ← W.attr "_encoded_NL" self
      let b ← W.call "_._make_boundary(_)" [self, ← W.call "_.join(_)" [nl, W.lst texts]]
      do_ W "_.set_boundary(_)" [msg, b]
      pure b
    else pure b
  if W.isNone (← W.attr "preamble" msg) = false then
    edgeText W "preamble" self msg
    emitNL W self
  let t ← add W (W.s "--") b
  emit W self (← add W t (← W.attr "_NL" self))
  if texts.isEmpty = false then do_ W "_.write(_)" [← W.attr "_fp" self, texts.head?.getD W.none]
  eachX (fun (_ : Unit) text => do
    bound W self b false
    do_ W "_.write(_)" [← W.attr "_fp" self, text]) texts.tail ()
  bound W self b true
  if W.isNone (← W.attr "epilogue" msg) = false then edgeText W "epilogue" self msg
/-- Lib/email/generator.py:269-325 -/
def genMultipart (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  let p ← W.call "_.get_payload()" [msg]
  if W.isNone p = true then writeParts W self msg [] else
  if (← W.test "isinstance(_, str)" [p]) = true then emit W self p else
  if (← W.test "isinstance(_, list)" [p]) = false then writeParts W self msg [← flatPart W self p] else
  writeParts W self msg (← over W n p [] fun l part => return l ++ [← flatPart W self part])
/-- Lib/email/generator.py:327-336 -/
def genSigned : O × O → M U O Unit := fun (self, msg) => do
  let p ← W.attr "policy" self
  W.setattr "policy" self (← W.call "_.clone(max_line_length=_)" [p, W.int 0])
  finallyX (do_ W "_._handle_multipart(_)" [self, msg]) (W.setattr "policy" self p)
/-- One block without the empty line at its end, lines 344-353 -/
def statusBlock (self part : O) : M U O O := do
  let text ← flatPart W self part
  let l ← W.call "_.split(_)" [text, ← W.attr "_encoded_NL" self]
  if (← andB (W.truth l) (do W.test "_ == _" [← idx W l (W.int (-1)), ← W.attr "_encoded_EMPTY" self])) = true then
    let nl ← W.attr "_encoded_NL" self
    W.call "_.join(_)" [nl, ← W.call "_[:_]" [l, W.int (-1)]]
  else return text
/-- Lib/email/generator.py:338-357 -/
def genStatus (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  let l ← over W n (← W.call "_.get_payload()" [msg]) [] fun l part => return l ++ [← statusBlock W self part]
  let fp ← W.attr "_fp" self
  do_ W "_.write(_)" [fp, ← W.call "_.join(_)" [← W.attr "_encoded_NL" self, W.lst l]]
/-- Lib/email/generator.py:359-377 -/
def genMessage : O × O → M U O Unit := fun (self, msg) => do
  let s ← W.call "_._new_buffer()" [self]
  let g ← W.call "_.clone(_)" [self, s]
  let p ← W.attr "_payload" msg
  let p ← if (← W.test "isinstance(_, list)" [p]) = true then do
      let x ← W.call "_.get_payload(_)" [msg, W.int 0]
      do_ W "_.flatten(_, unixfrom=_, linesep=_)" [g, x, W.bool false, ← W.attr "_NL" self]
      W.call "_.getvalue()" [s]
    else W.call "_._encode(_)" [self, p]
  do_ W "_.write(_)" [← W.attr "_fp" self, p]
/-- Lib/email/generator.py:385-400 -/
def makeBoundary (n : Nat) : O × Option O → M U O O := fun (cls, text) => do
  let token ← W.call "random.randrange(_)" [W.glob "sys.maxsize"]
  let b0 ← add W (← add W (W.s "===============") (← W.call "_ % _" [W.glob "_fmt", token])) (W.s "==")
  if W.isNone (text.getD W.none) = true then return b0 else
  whileX W (fun ((b : O), (i : Nat)) => do
    let p ← add W (← add W (W.s "^--") (← W.call "re.escape(_)" [b])) (W.s "(--)?\r?$")
    let re ← W.call "_._compile_re(_, _)" [cls, p, W.glob "re.MULTILINE"]
    if (← asks W "_.search(_)" [re, text.getD W.none]) = false then return .inr b else
    let b ← add W (← add W b0 (W.s ".")) (W.s (toString i))
    return .inl (b, i + 1)) n (b0, 0)
/-- Lib/email/generator.py:403-404 -/
def genCompile : O × O × O → M U O O := fun (_, x, flags) => W.call "re.compile(_, _)" [x, flags]

/-! ### BytesGenerator -/

/-- Lib/email/generator.py:420-421 -/
def bytesWrite : O × O → M U O Unit := fun (self, x) => do
  let fp ← W.attr "_fp" self
  do_ W "_.write(_)" [fp, ← W.call "_.encode(_, _)" [x, W.s "ascii", W.s "surrogateescape"]]
/-- Lib/email/generator.py:423-424 -/
def bytesBuffer : O → M U O O := fun _ => W.call "BytesIO()" []
/-- Lib/email/generator.py:426-427 -/
def bytesEncode : O × O → M U O O := fun (_, x) => W.call "_.encode(_)" [x, W.s "ascii"]
/-- Lib/email/generator.py:429-444 -/
def bytesHeaders (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  overP W n (← W.call "_.raw_items()" [msg]) () fun _ (h, v) => do
    let folded ← W.call "_.fold_binary(_, _)" [← W.attr "policy" self, h, v]
    if (← W.truth (← W.attr "verify_generated_headers" (← W.attr "policy" self))) = true then
      let sep ← W.call "_.encode()" [← W.attr "linesep" (← W.attr "policy" self)]
      checkFolded W "NEWLINE_WITHOUT_FWSP_BYTES.search(_)" sep folded
    do_ W "_.write(_)" [← W.attr "_fp" self, folded]
  emitNL W self
/-- Lib/email/generator.py:446-456 -/
def bytesText : O × O → M U O Unit := fun (self, msg) => do
  if W.isNone (← W.attr "_payload" msg) = true then return () else
  if (← andB (do asks W "_has_surrogates(_)" [← W.attr "_payload" msg]) (do let b ← W.test "_ == _" [← W.attr "cte_type" (← W.attr "policy" self), W.s "7bit"]; pure !b)) = true then
    if (← W.truth (← W.attr "_mangle_from_" self)) = true then
      let t ← W.call "fcre.sub(_, _)" [W.s ">From ", ← W.attr "_payload" msg]
      W.setattr "_payload" msg t
    do_ W "_._write_lines(_)" [self, ← W.attr "_payload" msg]
  else do_ W "super(BytesGenerator, _)._handle_text(_)" [self, msg]
/-- Lib/email/generator.py:462-463 -/
def bytesCompile : O × O × O → M U O O := fun (_, x, flags) => do W.call "re.compile(_, _)" [← W.call "_.encode(_)" [x, W.s "ascii"], flags]

/-! ### DecodedGenerator -/

/-- Lib/email/generator.py:474-502 -/
def decodedInit : GenArgs O × Option O → M U O Unit := fun (a, fmt) => do
  do_ W "Generator.__init__(_, _, _, _, policy=_)" [a.self, a.outfp, a.mangle.getD W.none, a.maxheaderlen.getD W.none, a.policy.getD W.none]
  if W.isNone (fmt.getD W.none) = true then W.setattr "_fmt" a.self (W.glob "_FMT") else W.setattr "_fmt" a.self (fmt.getD W.none)
/-- The text in place of a part that is no text, lines 513-522 -/
def describe (self part : O) : M U O O := do
  let f ← W.attr "_fmt" self
  let type ← W.call "_.get_content_type()" [part]
  let main ← W.call "_.get_content_maintype()" [part]
  let sub ← W.call "_.get_content_subtype()" [part]
  let name ← W.call "_.get_filename(_)" [part, W.s "[no filename]"]
  let d ← W.call "_.get(_, _)" [part, W.s "Content-Description", W.s "[no description]"]
  let e ← W.call "_.get(_, _)" [part, W.s "Content-Transfer-Encoding", W.s "[no encoding]"]
  W.call "_ % _" [f, kwOf W [(W.s "type", type), (W.s "maintype", main), (W.s "subtype", sub), (W.s "filename", name), (W.s "description", d), (W.s "encoding", e)]]
/-- Lib/email/generator.py:504-522 -/
def decodedDispatch (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  over W n (← W.call "_.walk()" [msg]) () fun _ part => do
    let t ← W.call "_.get_content_maintype()" [part]
    if (← W.test "_ == _" [t, W.s "text"]) = true then do_ W "print(_, file=_)" [← W.call "_.get_payload(decode=_)" [part, W.bool false], self]
    else if (← W.test "_ == _" [t, W.s "multipart"]) = true then return ()
    else do_ W "print(_, file=_)" [← describe W self part, self]
end
end PyLean.CoreLibs.EmailMod
