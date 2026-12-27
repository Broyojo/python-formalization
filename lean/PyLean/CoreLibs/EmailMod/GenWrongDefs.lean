import PyLean.CoreLibs.EmailMod.GenTape

/-! Functions that one could write in place of those of generator.py, each with one mistake of meaning. They are refuted in GenWrong.lean. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over oneOf)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `Generator.__init__` where `mangle_from_` is True if it is left out, whatever the policy says -/
def genAlwaysMangle : GenArgs O → M U O Unit := fun a => genInit W { a with mangle := some (if W.isNone (a.mangle.getD W.none) = true then W.bool true else a.mangle.getD W.none) }
/-- `Generator.__init__` with 78 for a length that is left out -/
def gen78 : GenArgs O → M U O Unit := fun a => genInit W { a with maxheaderlen := some (if W.isNone (a.maxheaderlen.getD W.none) = true then W.int 78 else a.maxheaderlen.getD W.none) }
/-- `Generator.__init__` that takes `mangle_from_` false for left out -/
def genFalse : GenArgs O → M U O Unit := fun a => do
  let policy := a.policy.getD W.none
  let given := a.mangle.getD W.none
  let m ← if (← W.truth given) = true then pure given else if W.isNone policy = true then pure (W.bool true) else W.attr "mangle_from_" policy
  W.setattr "_fp" a.self a.outfp
  W.setattr "_mangle_from_" a.self m
  W.setattr "maxheaderlen" a.self (a.maxheaderlen.getD W.none)
  W.setattr "policy" a.self policy
/-- `Generator.write` with the end of a line after the text -/
def writeLine : O × O → M U O Unit := fun (self, x) => do
  genWrite W (self, x)
  do_ W "_.write(_)" [← W.attr "_fp" self, ← W.attr "_NL" self]
/-- `Generator.write` through `_encode` -/
def writeEncoded : O × O → M U O Unit := fun (self, x) => do
  let f ← W.attr "_fp" self
  do_ W "_.write(_)" [f, ← W.call "_._encode(_)" [self, x]]
/-- `Generator.flatten` that prefers the policy of the message -/
def flattenMsgPolicy : O × O × Option O × Option O → M U O Unit := fun (self, msg, unixfrom, linesep) => do
  let policy ← adjust W "_.clone(linesep=_)" (← W.attr "policy" msg) (linesep.getD W.none)
  let policy ← if W.isNone (← W.attr "maxheaderlen" self) = true then pure policy else do W.call "_.clone(max_line_length=_)" [policy, ← W.attr "maxheaderlen" self]
  flatRun W self msg unixfrom policy
/-- `Generator.flatten` that leaves the new policy in the message after an exception -/
def flattenKeeps : O × O × Option O × Option O → M U O Unit := fun (self, msg, unixfrom, linesep) => do
  let policy ← if W.isNone (← W.attr "policy" self) = true then W.attr "policy" msg else W.attr "policy" self
  let policy ← adjust W "_.clone(linesep=_)" policy (linesep.getD W.none)
  let policy ← if W.isNone (← W.attr "maxheaderlen" self) = true then pure policy else do W.call "_.clone(max_line_length=_)" [policy, ← W.attr "maxheaderlen" self]
  W.setattr "_NL" self (← W.attr "linesep" policy)
  W.setattr "_encoded_NL" self (← W.call "_._encode(_)" [self, ← W.attr "_NL" self])
  W.setattr "_EMPTY" self (W.s "")
  W.setattr "_encoded_EMPTY" self (← W.call "_._encode(_)" [self, ← W.attr "_EMPTY" self])
  let oldGen ← W.attr "policy" self
  let oldMsg ← W.attr "policy" msg
  W.setattr "policy" self policy
  W.setattr "policy" msg policy
  if (← W.truth (unixfrom.getD (W.bool false))) = true then
    let u ← W.call "_.get_unixfrom()" [msg]
    let u ← if (← W.truth u) = false then do add W (W.s "From nobody ") (← W.call "time.ctime(_)" [← W.call "time.time()" []]) else pure u
    emit W self (← add W u (← W.attr "_NL" self))
  do_ W "_._write(_)" [self, msg]
  W.setattr "policy" self oldGen
  W.setattr "policy" msg oldMsg
/-- `Generator.clone` with the length of the generator, not None -/
def cloneLength : O × O → M U O O := fun (self, fp) => do
  let m ← W.attr "_mangle_from_" self
  let l ← W.attr "maxheaderlen" self
  W.call "_.__class__(_, _, _, policy=_)" [self, fp, m, l, ← W.attr "policy" self]
/-- `Generator._encode` that encodes -/
def encodeAscii : O × O → M U O O := fun (_, x) => W.call "_.encode(_)" [x, W.s "ascii"]
/-- `Generator._write_lines` with an end after the last line too -/
def linesClosed (n : Nat) : O × O → M U O Unit := fun (self, lines) => do
  if (← W.truth lines) = false then return () else
  let l ← W.call "NLCRE.split(_)" [lines]
  over W n (← W.call "_[:_]" [l, W.int (-1)]) () fun _ line => do
    emit W self line
    emitNL W self
  if (← W.truth (← idx W l (W.int (-1)))) = true then emit W self (← idx W l (W.int (-1))) else emitNL W self
/-- `Generator._write_lines` that keeps the ends of the lines as they are -/
def linesAsIs : O × O → M U O Unit := fun (self, lines) => do if (← W.truth lines) = true then emit W self lines
/-- `Generator._write` that writes the headers before the body is made -/
def writeHeadsFirst : O × O → M U O Unit := fun (self, msg) => do
  do_ W "_._write_headers(_)" [self, msg]
  do_ W "_._dispatch(_)" [self, msg]
/-- `Generator._write` that leaves the buffer in `_fp` after an exception -/
def writeUnsafe : O × O → M U O Unit := fun (self, msg) => do
  let oldfp ← W.attr "_fp" self
  W.setattr "_munge_cte" self W.none
  let sfp ← W.call "_._new_buffer()" [self]
  W.setattr "_fp" self sfp
  do_ W "_._dispatch(_)" [self, msg]
  W.setattr "_fp" self oldfp
  let cte ← W.attr "_munge_cte" self
  do_ W "del _._munge_cte" [self]
  let msg ← if (← W.truth cte) = true then mungeCopy W msg cte else pure msg
  let meth ← W.call "getattr(_, '_write_headers', _)" [msg, W.none]
  if W.isNone meth = true then do_ W "_._write_headers(_)" [self, msg] else do_ W "_(_)" [meth, self]
  let fp ← W.attr "_fp" self
  do_ W "_.write(_)" [fp, ← W.call "_.getvalue()" [sfp]]
/-- `Generator._dispatch` that knows only the main type -/
def dispatchMain : O × O → M U O Unit := fun (self, msg) => do
  let main ← W.call "_.get_content_maintype()" [msg]
  let m ← handlerOf W self (← W.call "_.replace(_, _)" [main, W.s "-", W.s "_"])
  let m ← if W.isNone m = true then W.attr "_writeBody" self else pure m
  do_ W "_(_)" [m, msg]
/-- `Generator._write_headers` without a check -/
def headersUnchecked (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  overP W n (← W.call "_.raw_items()" [msg]) () fun _ (h, v) => do emit W self (← W.call "_.fold(_, _)" [← W.attr "policy" self, h, v])
  emitNL W self
/-- `Generator._handle_text` that recodes the message itself, not a copy -/
def textInPlace : O × O → M U O Unit := fun (self, msg) => do
  let payload ← W.call "_.get_payload()" [msg]
  if W.isNone payload = true then return () else
  if (← W.test "isinstance(_, str)" [payload]) = false then failO W "TypeError" (← fmt W "string payload expected: %s" (← W.call "type(_)" [payload])) else
  let payload ← if (← asks W "_has_surrogates(_)" [← W.attr "_payload" msg]) = true then do
      let charset ← W.call "_.get_param(_)" [msg, W.s "charset"]
      do_ W "_.set_payload(_, _)" [msg, ← W.attr "_payload" msg, charset]
      W.call "_.get_payload()" [msg]
    else pure payload
  do_ W "_._write_lines(_)" [self, ← mangled W self (pure payload)]
/-- `Generator._handle_text` that never mangles -/
def textUnmangled : O × O → M U O Unit := fun (self, msg) => do
  let payload ← W.call "_.get_payload()" [msg]
  if W.isNone payload = true then return () else
  if (← W.test "isinstance(_, str)" [payload]) = false then failO W "TypeError" (← fmt W "string payload expected: %s" (← W.call "type(_)" [payload])) else
  let payload ← if (← asks W "_has_surrogates(_)" [← W.attr "_payload" msg]) = true then recoded W self msg payload else pure payload
  do_ W "_._write_lines(_)" [self, payload]
/-- `Generator._handle_multipart` that writes a boundary also for a payload that is a text -/
def multiText (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  let p ← W.call "_.get_payload()" [msg]
  if W.isNone p = true then writeParts W self msg [] else
  if (← W.test "isinstance(_, str)" [p]) = true then writeParts W self msg [p] else
  if (← W.test "isinstance(_, list)" [p]) = false then writeParts W self msg [← flatPart W self p] else
  writeParts W self msg (← over W n p [] fun l part => return l ++ [← flatPart W self part])
/-- `Generator._handle_multipart` that drops all parts but the first -/
def multiOne (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  let p ← W.call "_.get_payload()" [msg]
  if W.isNone p = true then writeParts W self msg [] else
  if (← W.test "isinstance(_, str)" [p]) = true then emit W self p else
  if (← W.test "isinstance(_, list)" [p]) = false then writeParts W self msg [← flatPart W self p] else
  let l ← over W n p [] fun l part => return l ++ [← flatPart W self part]
  writeParts W self msg (l.take 1)
/-- `Generator._handle_multipart_signed` that wraps headers as any other -/
def signedPlain : O × O → M U O Unit := fun (self, msg) => do_ W "_._handle_multipart(_)" [self, msg]
/-- `Generator._handle_multipart_signed` that does not restore the policy after an exception -/
def signedUnsafe : O × O → M U O Unit := fun (self, msg) => do
  let p ← W.attr "policy" self
  W.setattr "policy" self (← W.call "_.clone(max_line_length=_)" [p, W.int 0])
  do_ W "_._handle_multipart(_)" [self, msg]
  W.setattr "policy" self p
/-- `Generator._handle_message_delivery_status` that keeps the empty line at the end of each block -/
def statusWhole (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  let l ← over W n (← W.call "_.get_payload()" [msg]) [] fun l part => return l ++ [← flatPart W self part]
  let fp ← W.attr "_fp" self
  do_ W "_.write(_)" [fp, ← W.call "_.join(_)" [← W.attr "_encoded_NL" self, W.lst l]]
/-- `Generator._handle_message` that writes a text payload without `_encode` -/
def messageRaw : O × O → M U O Unit := fun (self, msg) => do
  let s ← W.call "_._new_buffer()" [self]
  let g ← W.call "_.clone(_)" [self, s]
  let p ← W.attr "_payload" msg
  let p ← if (← W.test "isinstance(_, list)" [p]) = true then do
      let x ← W.call "_.get_payload(_)" [msg, W.int 0]
      do_ W "_.flatten(_, unixfrom=_, linesep=_)" [g, x, W.bool false, ← W.attr "_NL" self]
      W.call "_.getvalue()" [s]
    else pure p
  do_ W "_.write(_)" [← W.attr "_fp" self, p]
/-- `Generator._make_boundary` that does not look at the text -/
def boundaryBlind : O × Option O → M U O O := fun (cls, _) => makeBoundary W 1 (cls, none)
/-- `Generator._make_boundary` that counts from 1 -/
def boundaryFromOne (n : Nat) : O × Option O → M U O O := fun (cls, text) => do
  let token ← W.call "random.randrange(_)" [W.glob "sys.maxsize"]
  let b0 ← add W (← add W (W.s "===============") (← W.call "_ % _" [W.glob "_fmt", token])) (W.s "==")
  if W.isNone (text.getD W.none) = true then return b0 else
  whileX W (fun ((b : O), (i : Nat)) => do
    let p ← add W (← add W (W.s "^--") (← W.call "re.escape(_)" [b])) (W.s "(--)?\r?$")
    let re ← W.call "_._compile_re(_, _)" [cls, p, W.glob "re.MULTILINE"]
    if (← asks W "_.search(_)" [re, text.getD W.none]) = false then return .inr b else
    let b ← add W (← add W b0 (W.s ".")) (W.s (toString i))
    return .inl (b, i + 1)) n (b0, 1)
/-- `_compile_re` without the flags -/
def compileNoFlags : O × O × O → M U O O := fun (_, x, _) => W.call "re.compile(_)" [x]
/-- `_compile_re` with the flags first -/
def compileTurned : O × O × O → M U O O := fun (_, x, flags) => W.call "re.compile(_, _)" [flags, x]
/-- `BytesGenerator.write` that fails for surrogates -/
def bytesWriteStrict : O × O → M U O Unit := fun (self, x) => do
  let fp ← W.attr "_fp" self
  do_ W "_.write(_)" [fp, ← W.call "_.encode(_)" [x, W.s "ascii"]]
/-- `BytesGenerator._encode` with surrogateescape -/
def bytesEncodeEsc : O × O → M U O O := fun (_, x) => W.call "_.encode(_, _)" [x, W.s "ascii", W.s "surrogateescape"]
/-- `BytesGenerator._write_headers` with the text of `fold` -/
def bytesFoldText (n : Nat) : O × O → M U O Unit := fun (self, msg) => genHeaders W n (self, msg)
/-- `BytesGenerator._handle_text` that leaves the message as it is -/
def bytesTextPure : O × O → M U O Unit := fun (self, msg) => do
  if W.isNone (← W.attr "_payload" msg) = true then return () else
  if (← andB (do asks W "_has_surrogates(_)" [← W.attr "_payload" msg]) (do let b ← W.test "_ == _" [← W.attr "cte_type" (← W.attr "policy" self), W.s "7bit"]; pure !b)) = true then
    do_ W "_._write_lines(_)" [self, ← mangled W self (W.attr "_payload" msg)]
  else do_ W "super(BytesGenerator, _)._handle_text(_)" [self, msg]
/-- `DecodedGenerator.__init__` without the length -/
def decodedNoLength : GenArgs O × Option O → M U O Unit := fun (a, fmt) => decodedInit W ({ a with maxheaderlen := none }, fmt)
/-- `DecodedGenerator._dispatch` that describes a multipart too -/
def decodedMulti (n : Nat) : O × O → M U O Unit := fun (self, msg) => do
  over W n (← W.call "_.walk()" [msg]) () fun _ part => do
    let t ← W.call "_.get_content_maintype()" [part]
    if (← W.test "_ == _" [t, W.s "text"]) = true then do_ W "print(_, file=_)" [← W.call "_.get_payload(decode=_)" [part, W.bool false], self]
    else do_ W "print(_, file=_)" [← describe W self part, self]
end
/-- The wrong function by the name of the right one -/
def genBad (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "Generator.__init__" => unit (genAlwaysMangle W ⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 4⟩)
  | "Generator.__init__#2" => unit (gen78 W ⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 4⟩)
  | "Generator.__init__#3" => unit (genFalse W ⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 4⟩)
  | "Generator.write" => unit (writeLine W (x.v 0, x.v 1))
  | "Generator.write#2" => unit (writeEncoded W (x.v 0, x.v 1))
  | "Generator.flatten" => unit (flattenMsgPolicy W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "Generator.flatten#2" => unit (flattenKeeps W (x.v 0, x.v 1, x.o 2, x.o 3))
  | "Generator.clone" => cloneLength W (x.v 0, x.v 1)
  | "Generator._new_buffer" => bytesBuffer W (x.v 0)
  | "Generator._encode" => encodeAscii W (x.v 0, x.v 1)
  | "Generator._write_lines" => unit (linesClosed W fuel (x.v 0, x.v 1))
  | "Generator._write_lines#2" => unit (linesAsIs W (x.v 0, x.v 1))
  | "Generator._write" => unit (writeHeadsFirst W (x.v 0, x.v 1))
  | "Generator._write#2" => unit (writeUnsafe W (x.v 0, x.v 1))
  | "Generator._dispatch" => unit (dispatchMain W (x.v 0, x.v 1))
  | "Generator._write_headers" => unit (headersUnchecked W fuel (x.v 0, x.v 1))
  | "Generator._handle_text" => unit (textInPlace W (x.v 0, x.v 1))
  | "Generator._handle_text#2" => unit (textUnmangled W (x.v 0, x.v 1))
  | "Generator._handle_multipart" => unit (multiText W fuel (x.v 0, x.v 1))
  | "Generator._handle_multipart#2" => unit (multiOne W fuel (x.v 0, x.v 1))
  | "Generator._handle_multipart_signed" => unit (signedPlain W (x.v 0, x.v 1))
  | "Generator._handle_multipart_signed#2" => unit (signedUnsafe W (x.v 0, x.v 1))
  | "Generator._handle_message_delivery_status" => unit (statusWhole W fuel (x.v 0, x.v 1))
  | "Generator._handle_message" => unit (messageRaw W (x.v 0, x.v 1))
  | "Generator._make_boundary" => boundaryBlind W (x.v 0, x.o 1)
  | "Generator._make_boundary#2" => boundaryFromOne W fuel (x.v 0, x.o 1)
  | "Generator._compile_re" => compileNoFlags W (x.v 0, x.v 1, x.v 2)
  | "Generator._compile_re#2" => compileTurned W (x.v 0, x.v 1, x.v 2)
  | "BytesGenerator.write" => unit (bytesWriteStrict W (x.v 0, x.v 1))
  | "BytesGenerator._new_buffer" => genBuffer W (x.v 0)
  | "BytesGenerator._encode" => bytesEncodeEsc W (x.v 0, x.v 1)
  | "BytesGenerator._encode#2" => genEncode W (x.v 0, x.v 1)
  | "BytesGenerator._write_headers" => unit (bytesFoldText W fuel (x.v 0, x.v 1))
  | "BytesGenerator._handle_text" => unit (bytesTextPure W (x.v 0, x.v 1))
  | "BytesGenerator._compile_re" => genCompile W (x.v 0, x.v 1, x.v 2)
  | "DecodedGenerator.__init__" => unit (decodedNoLength W (⟨x.v 0, x.v 1, x.o 2, x.o 3, x.o 5⟩, x.o 4))
  | "DecodedGenerator._dispatch" => unit (decodedMulti W fuel (x.v 0, x.v 1))
  | _ => none
end PyLean.CoreLibs.EmailMod
