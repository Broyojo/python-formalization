import PyLean.CoreLibs.EmailMod.Gen

/-! What the functions of Lib/email/generator.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (while_is)
open PyLean.TextLibs.Op (over over_is over_congr Over fmt join OneOf oneOf_is)
open PyLean.CoreLibs.Cli (raise Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `_mangle_from_` is what is given; if that is None or left out, the `mangle_from_` of the policy, or True without a policy. `_fp`, `maxheaderlen` and `policy` are what is given, or None. -/
def GenInitIs (a : GenArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let set (m : O) (s : U) : Prop := put "_fp" a.self a.outfp; put "_mangle_from_" a.self m; put "maxheaderlen" a.self (a.maxheaderlen.getD W.none); put "policy" a.self (a.policy.getD W.none); gives ()
  if W.isNone (a.mangle.getD W.none) = true then if W.isNone (a.policy.getD W.none) = true then set (W.bool true) s else Go h (W.attr "mangle_from_" (a.policy.getD W.none)) s set else set (a.mangle.getD W.none) s
theorem genInit_only : Only (fun a s R => GenInitIs W a s (Ret R) (Err R)) (genInit W) := by same_e genInit GenInitIs []
/-- `write` of the output with the text as it is -/
def GenWriteIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after f := W.attr "_fp" a.1; then! W.call "_.write(_)" [f, a.2]; gives ()
theorem genWrite_only : Only (fun a s R => GenWriteIs W a s (Ret R) (Err R)) (genWrite W) := by same_e genWrite GenWriteIs []
abbrev EmitNLIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop := after nl := W.attr "_NL" self; then! W.call "_.write(_)" [self, nl]; k s
theorem emitNL_is {h : O → U → Prop} {x : O} {s : U} {k : Unit → U → Prop} : Tries (emitNL W x s) k h ↔ EmitNLIs W h x s (k ()) := by part_e emitNL EmitNLIs [emit]
/-- `_NL` is the linesep of the policy, `_EMPTY` the empty text, and the two `_encoded_` ones what `_encode` makes of them. Then the generator and the message get this policy. If `unixfrom` is true (False if left out), the envelope line of the message is written with `_NL`, or `From nobody ` and the time now if it has none. Then `_write(msg)`. In any case,
also after an exception, the generator and then the message get back the policies that they had. -/
def FlatRunIs (h : O → U → Prop) (self msg : O) (unixfrom : Option O) (policy : O) (s : U) (k : U → Prop) : Prop :=
  after l := W.attr "linesep" policy; put "_NL" self l; after l := W.attr "_NL" self; after e := W.call "_._encode(_)" [self, l]; put "_encoded_NL" self e; put "_EMPTY" self (W.s ""); after l := W.attr "_EMPTY" self; after e := W.call "_._encode(_)" [self, l]; put "_encoded_EMPTY" self e;
  after oldGen := W.attr "policy" self; after oldMsg := W.attr "policy" msg;
  let back (s : U) (k : U → Prop) : Prop := put "policy" self oldGen; put "policy" msg oldMsg; k s
  let e' : O → U → Prop := fun e s => back s (h e)
  let last (s : U) : Prop := Go e' (W.call "_._write(_)" [self, msg]) s fun _ s => back s k
  let line (u : O) (s : U) : Prop := Go e' (W.attr "_NL" self) s fun l s => Go e' (W.call "_ + _" [u, l]) s fun t s => Go e' (W.call "_.write(_)" [self, t]) s fun _ s => last s
  Go e' (W.setattr "policy" self policy) s fun _ s => Go e' (W.setattr "policy" msg policy) s fun _ s => Go e' (W.truth (unixfrom.getD (W.bool false))) s fun b s =>
  if b = true then Go e' (W.call "_.get_unixfrom()" [msg]) s fun u s => Go e' (W.truth u) s fun b s =>
    if b = false then Go e' (W.call "time.time()" []) s fun t s => Go e' (W.call "time.ctime(_)" [t]) s fun t s => Go e' (W.call "_ + _" [W.s "From nobody ", t]) s line else line u s
  else last s
theorem flatRun_is {h : O → U → Prop} {x y : O} {u : Option O} {p : O} {s : U} {k : Unit → U → Prop} : Tries (flatRun W x y u p s) k h ↔ FlatRunIs W h x y u p s (k ()) := by part_e flatRun FlatRunIs [emit]
/-- The policy is that of the generator, or that of the message if the generator has None; then a clone of it with `linesep`, if that is given and not None; then a clone with `maxheaderlen` as `max_line_length`, if that of the generator is not None. With it all is done as said below. -/
def GenFlattenIs (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let run (policy : O) (s : U) : Prop := FlatRunIs W h a.1 a.2.1 a.2.2.1 policy s (k ())
  let length (policy : O) (s : U) : Prop := after m := W.attr "maxheaderlen" a.1; if W.isNone m = true then run policy s else after m := W.attr "maxheaderlen" a.1; Go h (W.call "_.clone(max_line_length=_)" [policy, m]) s run
  let sep (policy : O) (s : U) : Prop := if W.isNone (a.2.2.2.getD W.none) = true then length policy s else Go h (W.call "_.clone(linesep=_)" [policy, a.2.2.2.getD W.none]) s length
  after p := W.attr "policy" a.1; if W.isNone p = true then Go h (W.attr "policy" a.2.1) s sep else Go h (W.attr "policy" a.1) s sep
theorem genFlatten_only : Only (fun a s R => GenFlattenIs W a s (Ret R) (Err R)) (genFlatten W) := by same_e genFlatten GenFlattenIs [adjust, flatRun_is]
/-- A new generator of the class of this one, for the new output, with the same `_mangle_from_`, None as the length, and the policy that this one has now -/
def GenCloneIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after m := W.attr "_mangle_from_" a.1; after p := W.attr "policy" a.1; Go h (W.call "_.__class__(_, _, _, policy=_)" [a.1, a.2, m, W.none, p]) s k
theorem genClone_only : Only (fun a s R => GenCloneIs W a s (Ret R) (Err R)) (genClone W) := by same_e genClone GenCloneIs []
/-- A new `StringIO()`; the generator is not looked at. The body is constant. -/
def GenBufferIs (_ : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "StringIO()" []) s k
theorem genBuffer_only : Only (fun a s R => GenBufferIs W a s (Ret R) (Err R)) (genBuffer W) := by same_e genBuffer GenBufferIs []
/-- The text itself; nothing is read or changed. The body is constant. -/
def GenEncodeIs (_ : World U O) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives a.2
theorem genEncode_only : Only (fun a s R => GenEncodeIs W a s (Ret R) (Err R)) (genEncode W) := by same_e genEncode GenEncodeIs []
/-- Nothing for lines that are false. Else they are split by `NLCRE`; each piece but the last is written, and `_NL` after it; the last is written alone, if it is true. -/
def WriteLinesIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth a.2; if b = false then gives () else after l := W.call "NLCRE.split(_)" [a.2]; after i := W.call "_[:_]" [l, W.int (-1)];
  Over W h n i () (fun _ line s k => then! W.call "_.write(_)" [a.1, line]; EmitNLIs W h a.1 s (k ())) s fun _ s =>
  after x := W.call "_[_]" [l, W.int (-1)]; after b := W.truth x; if b = true then after x := W.call "_[_]" [l, W.int (-1)]; then! W.call "_.write(_)" [a.1, x]; gives () else gives ()
theorem writeLines_only (n : Nat) : Only (fun a s R => WriteLinesIs W n a s (Ret R) (Err R)) (writeLines W n) := by same_e writeLines WriteLinesIs [emitNL_is, emit]
/-- A deep copy of the message, where Content-Transfer-Encoding is the first item, by `replace_header` if there is one and at the end if there is none, and content-type is replaced by the second. -/
def MungeCopyIs (h : O → U → Prop) (msg cte : O) (s : U) (k : O → U → Prop) : Prop :=
  after m := W.call "deepcopy(_)" [msg]; let last (s : U) : Prop := after t := W.call "_[_]" [cte, W.int 1]; then! W.call "_.replace_header(_, _)" [m, W.s "content-type", t]; gives m
  after c := W.call "_.get(_)" [m, W.s "content-transfer-encoding"]; if W.isNone c = true then after t := W.call "_[_]" [cte, W.int 0]; then! W.call "_[_] = _" [m, W.s "Content-Transfer-Encoding", t]; last s else
  after t := W.call "_[_]" [cte, W.int 0]; then! W.call "_.replace_header(_, _)" [m, W.s "content-transfer-encoding", t]; last s
theorem mungeCopy_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (mungeCopy W x y s) k h ↔ MungeCopyIs W h x y s k := by part_e mungeCopy MungeCopyIs []
/-- The body goes first, into a new buffer that stands in for `_fp` while `_dispatch(msg)` runs; `_munge_cte` is None before it. In any case, also after an exception, `_fp` is again what it was and `_munge_cte` is read and deleted. If that is true, a copy of the message with these headers, as said below, takes the place of the message. Then the headers: by the
`_write_headers` of the message with this generator, if it has one, else by `_write_headers(msg)`. Then the text of the buffer goes to `write` of `_fp`. -/
def GenWriteMsgIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after oldfp := W.attr "_fp" a.1;
  let clean (s : U) (k : O → U → Prop) : Prop := put "_fp" a.1 oldfp; after m := W.attr "_munge_cte" a.1; then! W.call "del _._munge_cte" [a.1]; gives m
  let e' : O → U → Prop := fun e s => clean s fun _ s => h e s
  let body (sfp : O) (s : U) : Prop := after f := W.attr "_fp" a.1; after t := W.call "_.getvalue()" [sfp]; then! W.call "_.write(_)" [f, t]; gives ()
  let heads (sfp msg : O) (s : U) : Prop := after m := W.call "getattr(_, '_write_headers', _)" [msg, W.none]; if W.isNone m = true then then! W.call "_._write_headers(_)" [a.1, msg]; body sfp s else then! W.call "_(_)" [m, a.1]; body sfp s
  Go e' (W.setattr "_munge_cte" a.1 W.none) s fun _ s => Go e' (W.call "_._new_buffer()" [a.1]) s fun sfp s => Go e' (W.setattr "_fp" a.1 sfp) s fun _ s => Go e' (W.call "_._dispatch(_)" [a.1, a.2]) s fun _ s =>
  clean s fun cte s => after b := W.truth cte; if b = true then MungeCopyIs W h a.2 cte s (heads sfp) else heads sfp a.2 s
theorem genWriteMsg_only : Only (fun a s R => GenWriteMsgIs W a s (Ret R) (Err R)) (genWriteMsg W) := by same_e genWriteMsg GenWriteMsgIs [mungeCopy_is]
/-- The attribute of the generator with the name `_handle_` and `name`, or None -/
abbrev HandlerOfIs (h : O → U → Prop) (self name : O) (s : U) (k : O → U → Prop) : Prop := after t := W.call "_ + _" [W.s "_handle_", name]; Go h (W.call "getattr(_, _, _)" [self, t, W.none]) s k
theorem handlerOf_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (handlerOf W x y s) k h ↔ HandlerOfIs W h x y s k := by part_e handlerOf HandlerOfIs []
/-- The message goes to the first of these that the generator has: `_handle_<main>_<sub>`, `_handle_<main>`, both with `_` for each `-`, and `_writeBody`. -/
def GenDispatchIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let use (m : O) (s : U) : Prop := then! W.call "_(_)" [m, a.2]; gives ()
  after main := W.call "_.get_content_maintype()" [a.2]; after sub := W.call "_.get_content_subtype()" [a.2]; after t := W.call "_.join(_)" [W.s "_", W.tup [main, sub]]; after t := W.call "_.replace(_, _)" [t, W.s "-", W.s "_"]; with m := (HandlerOfIs W h a.1) t;
  if W.isNone m = true then after t := W.call "_.replace(_, _)" [main, W.s "-", W.s "_"]; with m := (HandlerOfIs W h a.1) t; if W.isNone m = true then Go h (W.attr "_writeBody" a.1) s use else use m s else use m s
theorem genDispatch_only : Only (fun a s R => GenDispatchIs W a s (Ret R) (Err R)) (genDispatch W) := by same_e genDispatch GenDispatchIs [handlerOf_is]
/-- A folded header that does not end with the linesep is a HeaderWriteError with the `repr` of both; one where the pattern finds the end of a line in what is before that linesep is another. The pattern finds the end of a line that is not followed by a blank or a tab. -/
def CheckFoldedIs (h : O → U → Prop) (re : String) (sep folded : O) (s : U) (k : U → Prop) : Prop :=
  let inner (s : U) : Prop := after x := W.call "_.removesuffix(_)" [folded, sep]; ask b := re [x]; if b = true then after b := W.repr folded; h (W.exc "HeaderWriteError" [W.str (cs "folded header contains newline: " ++ b)]) s else k s
  ask b := "_.endswith(_)" [folded, sep]; if b = false then after a := W.repr sep; after b := W.repr folded; h (W.exc "HeaderWriteError" [W.str (cs "folded header does not end with " ++ a ++ cs ": " ++ b)]) s else inner s
theorem checkFolded_is {h : O → U → Prop} {t : String} {x y : O} {s : U} {k : Unit → U → Prop} : Tries (checkFolded W t x y s) k h ↔ CheckFoldedIs W h t x y s (k ()) := by part_e checkFolded CheckFoldedIs []
/-- For each name and value of `raw_items()` in order: `fold` of the policy, checked as said below with its linesep if `verify_generated_headers` is true, and written with `write` of the generator. At the end `_NL`, also if there is no header. -/
def GenHeadersIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.raw_items()" [a.2]; OverP W h n l () (fun _ x s k => after p := W.attr "policy" a.1; after t := W.call "_.fold(_, _)" [p, x.1, x.2]; let write (s : U) : Prop := then! W.call "_.write(_)" [a.1, t]; gives ()
    after p := W.attr "policy" a.1; after v := W.attr "verify_generated_headers" p; after b := W.truth v; if b = true then after p := W.attr "policy" a.1; after sep := W.attr "linesep" p; CheckFoldedIs W h "NEWLINE_WITHOUT_FWSP.search(_)" sep t s write else write s) s fun _ s =>
  EmitNLIs W h a.1 s (k ())
theorem genHeaders_only (n : Nat) : Only (fun a s R => GenHeadersIs W n a s (Ret R) (Err R)) (genHeaders W n) := by same_e genHeaders GenHeadersIs [checkFolded_is, emitNL_is, emit]
/-- If `_mangle_from_` is true, what `fcre.sub` gives for `>From ` and the text -/
abbrev MangledIs (h : O → U → Prop) (self x : O) (s : U) (k : O → U → Prop) : Prop := after m := W.attr "_mangle_from_" self; after b := W.truth m; if b = true then Go h (W.call "fcre.sub(_, _)" [W.s ">From ", x]) s k else gives x
theorem mangled_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (mangled W x (pure y) s) k h ↔ MangledIs W h x y s k := by part_e mangled MangledIs []
/-- Without a parameter charset, the payload as it is. Else a deep copy of the message without content-transfer-encoding gets its own `_payload` by `set_payload` with the charset; the payload is that of the copy, and `_munge_cte` the pair of its content-transfer-encoding and content-type. The message itself is not changed. -/
def RecodedIs (h : O → U → Prop) (self msg payload : O) (s : U) (k : O → U → Prop) : Prop :=
  after c := W.call "_.get_param(_)" [msg, W.s "charset"]; if W.isNone c = true then gives payload else after m := W.call "deepcopy(_)" [msg]; then! W.call "del _[_]" [m, W.s "content-transfer-encoding"]; after p := W.attr "_payload" m; then! W.call "_.set_payload(_, _)" [m, p, c];
  after p := W.call "_.get_payload()" [m]; after x := W.call "_[_]" [m, W.s "content-transfer-encoding"]; after y := W.call "_[_]" [m, W.s "content-type"]; put "_munge_cte" self (W.tup [x, y]); gives p
theorem recoded_is {h : O → U → Prop} {x y z : O} {s : U} {k : O → U → Prop} : Tries (recoded W x y z s) k h ↔ RecodedIs W h x y z s k := by part_e recoded RecodedIs []
/-- Nothing for a payload None; a TypeError with its type for one that is no text. If `_payload` has surrogates, the text is made as said below. Then `_mangle_from_` is seen to, and the text goes to `_write_lines`. -/
def GenTextIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let last (p : O) (s : U) : Prop := with t := (MangledIs W h a.1) p; then! W.call "_._write_lines(_)" [a.1, t]; gives ()
  after p := W.call "_.get_payload()" [a.2]; if W.isNone p = true then gives () else after b := W.test "isinstance(_, str)" [p];
  if b = false then after t := W.call "type(_)" [p]; after m := W.call "_ % _" [W.s "string payload expected: %s", t]; h (W.exc "TypeError" [m]) s else
  after x := W.attr "_payload" a.2; ask b := "_has_surrogates(_)" [x]; if b = true then RecodedIs W h a.1 a.2 p s last else last p s
theorem genText_only : Only (fun a s R => GenTextIs W a s (Ret R) (Err R)) (genText W) := by same_e genText GenTextIs [recoded_is, mangled_is]
/-- The text of a part: a clone of the generator with a new buffer flattens it, without an envelope line and with `_NL`. -/
abbrev FlatPartIs (h : O → U → Prop) (self part : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.call "_._new_buffer()" [self]; after g := W.call "_.clone(_)" [self, b]; after nl := W.attr "_NL" self; then! W.call "_.flatten(_, unixfrom=_, linesep=_)" [g, part, W.bool false, nl]; Go h (W.call "_.getvalue()" [b]) s k
theorem flatPart_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (flatPart W x y s) k h ↔ FlatPartIs W h x y s k := by part_e flatPart FlatPartIs []
/-- The attribute, with `_mangle_from_` seen to, goes to `_write_lines`. -/
abbrev EdgeTextIs (h : O → U → Prop) (t : String) (self msg : O) (s : U) (k : U → Prop) : Prop :=
  let write (x : O) (s : U) : Prop := then! W.call "_._write_lines(_)" [self, x]; k s
  after m := W.attr "_mangle_from_" self; after b := W.truth m; if b = true then after x := W.attr t msg; Go h (W.call "fcre.sub(_, _)" [W.s ">From ", x]) s write else Go h (W.attr t msg) s write
theorem edgeText_is {h : O → U → Prop} {t : String} {x y : O} {s : U} {k : Unit → U → Prop} : Tries (edgeText W t x y s) k h ↔ EdgeTextIs W h t x y s (k ()) := by part_e edgeText EdgeTextIs [mangled]
/-- `_NL`, `--`, the boundary, `--` for the last one, and `_NL`, in one text to `write` -/
def BoundIs (h : O → U → Prop) (self b : O) (last : Bool) (s : U) (k : U → Prop) : Prop :=
  let write (t : O) (s : U) : Prop := after nl := W.attr "_NL" self; after t := W.call "_ + _" [t, nl]; then! W.call "_.write(_)" [self, t]; k s
  after nl := W.attr "_NL" self; after t := W.call "_ + _" [nl, W.s "--"]; after t := W.call "_ + _" [t, b]; if last = true then Go h (W.call "_ + _" [t, W.s "--"]) s write else write t s
theorem bound_is {h : O → U → Prop} {x y : O} {l : Bool} {s : U} {k : Unit → U → Prop} : Tries (bound W x y l s) k h ↔ BoundIs W h x y l s (k ()) := by part_e bound BoundIs [emit]
/-- The boundary is that of the message; if that is false, `_make_boundary` makes one for all texts of the parts joined by `_encoded_NL`, and the message gets it. A preamble that is not None is written, and `_NL`. Then `--`, the boundary and `_NL`; the text of the first part, if there is one, straight to `_fp`; for each other part `_NL`, a line of the boundary, and its
text; at the end `_NL` and the line of the end boundary; then an epilogue that is not None. -/
def WritePartsIs (h : O → U → Prop) (self msg : O) (texts : List O) (s : U) (k : U → Prop) : Prop :=
  let last (b : O) (s : U) : Prop := BoundIs W h self b true s fun s => after e := W.attr "epilogue" msg; if W.isNone e = false then EdgeTextIs W h "epilogue" self msg s k else k s
  let others (b : O) (s : U) : Prop := Each (fun (_ : Unit) t s k => BoundIs W h self b false s fun s => after f := W.attr "_fp" self; then! W.call "_.write(_)" [f, t]; gives ()) texts.tail () s fun _ s => last b s
  let parts (b : O) (s : U) : Prop := after t := W.call "_ + _" [W.s "--", b]; after nl := W.attr "_NL" self; after t := W.call "_ + _" [t, nl]; then! W.call "_.write(_)" [self, t]; if texts.isEmpty = false then after f := W.attr "_fp" self; then! W.call "_.write(_)" [f, texts.head?.getD W.none]; others b s else others b s
  let pre (b : O) (s : U) : Prop := after p := W.attr "preamble" msg; if W.isNone p = false then EdgeTextIs W h "preamble" self msg s fun s => EmitNLIs W h self s (parts b) else parts b s
  after b := W.call "_.get_boundary()" [msg]; after t := W.truth b; if t = false then after nl := W.attr "_encoded_NL" self; after t := W.call "_.join(_)" [nl, W.lst texts]; after b := W.call "_._make_boundary(_)" [self, t]; then! W.call "_.set_boundary(_)" [msg, b]; pre b s else pre b s
theorem writeParts_is {h : O → U → Prop} {x y : O} {l : List O} {s : U} {k : Unit → U → Prop} : Tries (writeParts W x y l s) k h ↔ WritePartsIs W h x y l s (k ()) := by part_e writeParts WritePartsIs [edgeText_is, bound_is, emitNL_is, emit]
/-- A payload that is a text is written with `write` as it is, and that is all: no boundary, preamble or epilogue. None is a multipart without parts, and any other object that is no list is one part. The text of each part is made, in order, before anything is written. Then all is written as said below. -/
def GenMultipartIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.call "_.get_payload()" [a.2]; if W.isNone p = true then WritePartsIs W h a.1 a.2 [] s (k ()) else after b := W.test "isinstance(_, str)" [p]; if b = true then then! W.call "_.write(_)" [a.1, p]; gives () else
  after b := W.test "isinstance(_, list)" [p]; if b = false then FlatPartIs W h a.1 p s fun t s => WritePartsIs W h a.1 a.2 [t] s (k ()) else
  Over W h n p [] (fun l part s k => FlatPartIs W h a.1 part s fun t s => gives (l ++ [t])) s fun l s => WritePartsIs W h a.1 a.2 l s (k ())
theorem genMultipart_only (n : Nat) : Only (fun a s R => GenMultipartIs W n a s (Ret R) (Err R)) (genMultipart W n) := by same_e genMultipart GenMultipartIs [writeParts_is, flatPart_is, emit]
/-- `_handle_multipart` while the policy of the generator is a clone of it with `max_line_length` 0; in any case, also after an exception, the generator gets its own back. -/
def GenSignedIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "policy" a.1; after q := W.call "_.clone(max_line_length=_)" [p, W.int 0]; put "policy" a.1 q; Go (fun e s => put "policy" a.1 p; h e s) (W.call "_._handle_multipart(_)" [a.1, a.2]) s fun _ s => put "policy" a.1 p; gives ()
theorem genSigned_only : Only (fun a s R => GenSignedIs W a s (Ret R) (Err R)) (genSigned W) := by same_e genSigned GenSignedIs []
/-- The text of the part; if it is split at `_encoded_NL` and the last piece is equal to `_encoded_EMPTY`, the pieces but this last are joined again. -/
def StatusBlockIs (h : O → U → Prop) (self part : O) (s : U) (k : O → U → Prop) : Prop :=
  with t := (FlatPartIs W h self) part; after nl := W.attr "_encoded_NL" self; after l := W.call "_.split(_)" [t, nl]; after b := W.truth l; if b = true then
    (after x := W.call "_[_]" [l, W.int (-1)]; after e := W.attr "_encoded_EMPTY" self; after b := W.test "_ == _" [x, e]; if b = true then after nl := W.attr "_encoded_NL" self; after i := W.call "_[:_]" [l, W.int (-1)]; Go h (W.call "_.join(_)" [nl, i]) s k else gives t)
  else gives t
theorem statusBlock_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (statusBlock W x y s) k h ↔ StatusBlockIs W h x y s k := by part_e statusBlock StatusBlockIs [flatPart_is]
/-- The texts of all parts of the payload, each made as said below, joined by `_encoded_NL`, go to `write` of `_fp`. -/
def GenStatusIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.call "_.get_payload()" [a.2]; Over W h n p [] (fun l part s k => with t := (StatusBlockIs W h a.1) part; gives (l ++ [t])) s fun l s => after f := W.attr "_fp" a.1; after nl := W.attr "_encoded_NL" a.1; after t := W.call "_.join(_)" [nl, W.lst l]; then! W.call "_.write(_)" [f, t]; gives ()
theorem genStatus_only (n : Nat) : Only (fun a s R => GenStatusIs W n a s (Ret R) (Err R)) (genStatus W n) := by same_e genStatus GenStatusIs [statusBlock_is]
/-- A payload that is a list: its first message, by `get_payload(0)`, is flattened by a clone of the generator with a new buffer, without an envelope line and with `_NL`, and its text goes to `write` of `_fp`; the other items are not written. Any other payload goes there through `_encode`. The buffer and the clone are made in any case. -/
def GenMessageIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let write (t : O) (s : U) : Prop := after f := W.attr "_fp" a.1; then! W.call "_.write(_)" [f, t]; gives ()
  after b := W.call "_._new_buffer()" [a.1]; after g := W.call "_.clone(_)" [a.1, b]; after p := W.attr "_payload" a.2; after l := W.test "isinstance(_, list)" [p];
  if l = true then after m := W.call "_.get_payload(_)" [a.2, W.int 0]; after nl := W.attr "_NL" a.1; then! W.call "_.flatten(_, unixfrom=_, linesep=_)" [g, m, W.bool false, nl]; Go h (W.call "_.getvalue()" [b]) s write else Go h (W.call "_._encode(_)" [a.1, p]) s write
theorem genMessage_only : Only (fun a s R => GenMessageIs W a s (Ret R) (Err R)) (genMessage W) := by same_e genMessage GenMessageIs []
/-- A random number below `sys.maxsize`, by the format `_fmt`, between fifteen `=` and `==`. That is the value if no text is given. Else it is tried first, and then with `.0`, `.1`, `.2` and so on after it, and the value is the first for which `search` of the pattern `^--`, the escaped boundary, `(--)?\r?$` with `re.MULTILINE`, made by `_compile_re`, finds nothing in the text. -/
def MakeBoundaryIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.call "random.randrange(_)" [W.glob "sys.maxsize"]; after t := W.call "_ % _" [W.glob "_fmt", t]; after t := W.call "_ + _" [W.s "===============", t]; after b0 := W.call "_ + _" [t, W.s "=="]; if W.isNone (a.2.getD W.none) = true then gives b0 else
  While W h (fun (v : O × Nat) s k => after e := W.call "re.escape(_)" [v.1]; after p := W.call "_ + _" [W.s "^--", e]; after p := W.call "_ + _" [p, W.s "(--)?\r?$"]; after re := W.call "_._compile_re(_, _)" [a.1, p, W.glob "re.MULTILINE"];
    ask b := "_.search(_)" [re, a.2.getD W.none]; if b = false then gives (.inr v.1) else after b := W.call "_ + _" [b0, W.s "."]; after b := W.call "_ + _" [b, W.s (toString v.2)]; gives (.inl (b, v.2 + 1))) n (b0, 0) s k
theorem makeBoundary_only (n : Nat) : Only (fun a s R => MakeBoundaryIs W n a s (Ret R) (Err R)) (makeBoundary W n) := by same_e makeBoundary MakeBoundaryIs []
/-- `re.compile` with the pattern and the flags -/
def GenCompileIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "re.compile(_, _)" [a.2.1, a.2.2]) s k
theorem genCompile_only : Only (fun a s R => GenCompileIs W a s (Ret R) (Err R)) (genCompile W) := by same_e genCompile GenCompileIs []
/-- `write` of the output with the text encoded as ascii with surrogateescape -/
def BytesWriteIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after f := W.attr "_fp" a.1; after t := W.call "_.encode(_, _)" [a.2, W.s "ascii", W.s "surrogateescape"]; then! W.call "_.write(_)" [f, t]; gives ()
theorem bytesWrite_only : Only (fun a s R => BytesWriteIs W a s (Ret R) (Err R)) (bytesWrite W) := by same_e bytesWrite BytesWriteIs []
/-- A new `BytesIO()`; the generator is not looked at. The body is constant. -/
def BytesBufferIs (_ : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "BytesIO()" []) s k
theorem bytesBuffer_only : Only (fun a s R => BytesBufferIs W a s (Ret R) (Err R)) (bytesBuffer W) := by same_e bytesBuffer BytesBufferIs []
/-- The text encoded as ascii, without surrogateescape -/
def BytesEncodeIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.encode(_)" [a.2, W.s "ascii"]) s k
theorem bytesEncode_only : Only (fun a s R => BytesEncodeIs W a s (Ret R) (Err R)) (bytesEncode W) := by same_e bytesEncode BytesEncodeIs []
/-- For each name and value of `raw_items()` in order: `fold_binary` of the policy, checked as said below with its linesep encoded if `verify_generated_headers` is true, and written straight to `_fp`. At the end `_NL` by `write` of the generator, also if there is no header. -/
def BytesHeadersIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.raw_items()" [a.2]; OverP W h n l () (fun _ x s k => after p := W.attr "policy" a.1; after t := W.call "_.fold_binary(_, _)" [p, x.1, x.2]; let write (s : U) : Prop := after f := W.attr "_fp" a.1; then! W.call "_.write(_)" [f, t]; gives ()
    after p := W.attr "policy" a.1; after v := W.attr "verify_generated_headers" p; after b := W.truth v; if b = true then after p := W.attr "policy" a.1; after sep := W.attr "linesep" p; after sep := W.call "_.encode()" [sep]; CheckFoldedIs W h "NEWLINE_WITHOUT_FWSP_BYTES.search(_)" sep t s write else write s) s fun _ s =>
  EmitNLIs W h a.1 s (k ())
theorem bytesHeaders_only (n : Nat) : Only (fun a s R => BytesHeadersIs W n a s (Ret R) (Err R)) (bytesHeaders W n) := by same_e bytesHeaders BytesHeadersIs [checkFolded_is, emitNL_is, emit]
/-- Nothing for a `_payload` None. If it has surrogates and the `cte_type` of the policy is not `7bit`, it goes to `_write_lines` as it is; but if `_mangle_from_` is true, the `_payload` of the message itself is first replaced by the mangled text, and stays so. Else `_handle_text` of Generator. -/
def BytesTextIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let raw (s : U) : Prop := after p := W.attr "_payload" a.2; then! W.call "_._write_lines(_)" [a.1, p]; gives ()
  let up (s : U) : Prop := then! W.call "super(BytesGenerator, _)._handle_text(_)" [a.1, a.2]; gives ()
  after p := W.attr "_payload" a.2; if W.isNone p = true then gives () else after p := W.attr "_payload" a.2; ask b := "_has_surrogates(_)" [p]; if b = true then
    (after q := W.attr "policy" a.1; after c := W.attr "cte_type" q; after b := W.test "_ == _" [c, W.s "7bit"]; if b = false then
      (after m := W.attr "_mangle_from_" a.1; after b := W.truth m; if b = true then after p := W.attr "_payload" a.2; after t := W.call "fcre.sub(_, _)" [W.s ">From ", p]; put "_payload" a.2 t; raw s else raw s)
    else up s)
  else up s
theorem bytesText_only : Only (fun a s R => BytesTextIs W a s (Ret R) (Err R)) (bytesText W) := by same_e bytesText BytesTextIs [Bool.not_eq_true']
/-- `re.compile` with the pattern encoded as ascii, and the flags -/
def BytesCompileIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.call "_.encode(_)" [a.2.1, W.s "ascii"]; Go h (W.call "re.compile(_, _)" [t, a.2.2]) s k
theorem bytesCompile_only : Only (fun a s R => BytesCompileIs W a s (Ret R) (Err R)) (bytesCompile W) := by same_e bytesCompile BytesCompileIs []
/-- `__init__` of Generator with all arguments but `fmt`, None for each that is left out; then `_fmt` is `fmt`, or `_FMT` if that is None or left out. -/
def DecodedInitIs (a : GenArgs O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "Generator.__init__(_, _, _, _, policy=_)" [a.1.self, a.1.outfp, a.1.mangle.getD W.none, a.1.maxheaderlen.getD W.none, a.1.policy.getD W.none]; if W.isNone (a.2.getD W.none) = true then put "_fmt" a.1.self (W.glob "_FMT"); gives () else put "_fmt" a.1.self (a.2.getD W.none); gives ()
theorem decodedInit_only : Only (fun a s R => DecodedInitIs W a s (Ret R) (Err R)) (decodedInit W) := by same_e decodedInit DecodedInitIs []
/-- `_fmt` filled with the type, the main and the sub type, the file name or `[no filename]`, Content-Description or `[no description]`, and Content-Transfer-Encoding or `[no encoding]` of the part -/
def DescribeIs (h : O → U → Prop) (self part : O) (s : U) (k : O → U → Prop) : Prop :=
  after f := W.attr "_fmt" self; after t := W.call "_.get_content_type()" [part]; after m := W.call "_.get_content_maintype()" [part]; after u := W.call "_.get_content_subtype()" [part]; after n := W.call "_.get_filename(_)" [part, W.s "[no filename]"];
  after d := W.call "_.get(_, _)" [part, W.s "Content-Description", W.s "[no description]"]; after e := W.call "_.get(_, _)" [part, W.s "Content-Transfer-Encoding", W.s "[no encoding]"];
  Go h (W.call "_ % _" [f, W.clo "dict" [W.tup [W.s "type", t], W.tup [W.s "maintype", m], W.tup [W.s "subtype", u], W.tup [W.s "filename", n], W.tup [W.s "description", d], W.tup [W.s "encoding", e]]]) s k
theorem describe_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (describe W x y s) k h ↔ DescribeIs W h x y s k := by part_e describe DescribeIs [kwOf, List.map]
/-- For each part that `walk()` gives, in order: for one of main type text, its payload, not decoded, is printed to the generator; for a multipart nothing; for any other the text that is said below is printed. -/
def DecodedDispatchIs (n : Nat) (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after w := W.call "_.walk()" [a.2]; Over W h n w () (fun _ part s k => after t := W.call "_.get_content_maintype()" [part]; after b := W.test "_ == _" [t, W.s "text"];
    if b = true then after p := W.call "_.get_payload(decode=_)" [part, W.bool false]; then! W.call "print(_, file=_)" [p, a.1]; gives () else after b := W.test "_ == _" [t, W.s "multipart"]; if b = true then gives () else with t := (DescribeIs W h a.1) part; then! W.call "print(_, file=_)" [t, a.1]; gives ()) s k
theorem decodedDispatch_only (n : Nat) : Only (fun a s R => DecodedDispatchIs W n a s (Ret R) (Err R)) (decodedDispatch W n) := by same_e decodedDispatch DecodedDispatchIs [describe_is]
end
end PyLean.CoreLibs.EmailMod
