import PyLean.CoreLibs.EmailRest.Content

/-! What the functions of Lib/email/contentmanager.py return, raise, change and call, for every outside -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `get_handlers` becomes a new empty dict, and then `set_handlers` another one. -/
def ManagerInitIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after d := W.call "{}" []; put "get_handlers" self d; after e := W.call "{}" []; put "set_handlers" self e; gives ()
theorem managerInit_only : Only (fun a s R => ManagerInitIs W a s (Ret R) (Err R)) (managerInit W) := by same_e managerInit ManagerInitIs []
/-- `get_handlers[key]` becomes the handler. -/
def AddGetIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "get_handlers" a.1; then! W.call "_[_] = _" [d, a.2.1, a.2.2]; gives ()
theorem addGet_only : Only (fun a s R => AddGetIs W a s (Ret R) (Err R)) (addGet W) := by same_e addGet AddGetIs []
/-- `set_handlers[key]` becomes the handler. -/
def AddSetIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "set_handlers" a.1; then! W.call "_[_] = _" [d, a.2.1, a.2.2]; gives ()
theorem addSet_only : Only (fun a s R => AddSetIs W a s (Ret R) (Err R)) (addSet W) := by same_e addSet AddSetIs []
/-- The keys are tried in this order: `get_content_type()`, `get_content_maintype()` (asked for only then), and the empty text. For the first that is in `get_handlers`, its handler is called with the message, `*args` and `**kw`, and its value is the result. If none is there, a KeyError with the content type. -/
def GetContentIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let run (key : O) (s : U) : Prop := after d := W.attr "get_handlers" a.1; after f := W.call "_[_]" [d, key]; Go h (W.call "_(_, *_, **_)" [f, a.2.1, a.2.2.1, a.2.2.2]) s k
  after ct := W.call "_.get_content_type()" [a.2.1]; after d := W.attr "get_handlers" a.1; after b := W.test "_ in _" [ct, d]; if b = true then run ct s else
  after mt := W.call "_.get_content_maintype()" [a.2.1]; after d := W.attr "get_handlers" a.1; after b := W.test "_ in _" [mt, d]; if b = true then run mt s else
  after d := W.attr "get_handlers" a.1; after b := W.test "_ in _" [W.s "", d]; if b = true then run (W.s "") s else h (W.exc "KeyError" [ct]) s
theorem getContent_only : Only (fun a s R => GetContentIs W a s (Ret R) (Err R)) (getContent W) := by same_e getContent GetContentIs [hasGet, handled]
/-- For the main type `multipart` a TypeError, and nothing is changed. Else the handler of `_find_set_handler` is looked for first, so that the message stays as it is if there is none; then `clear_content()`; then the handler is called with the message, the object, `*args` and `**kw`. Its value is not used. -/
def SetContentIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.call "_.get_content_maintype()" [a.2.1]; after b := W.test "_ == _" [m, W.s "multipart"]; if b = true then raises "TypeError" (cs "set_content not valid on multipart") else
  after f := W.call "_._find_set_handler(_, _)" [a.1, a.2.1, a.2.2.1]; then! W.call "_.clear_content()" [a.2.1]; then! W.call "_(_, _, *_, **_)" [f, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]; gives ()
theorem setContent_only : Only (fun a s R => SetContentIs W a s (Ret R) (Err R)) (setContent W) := by same_e setContent SetContentIs []
/-- If the key is in `set_handlers`, its handler is given to `k`; else `rest`. -/
def OrSetIs (h : O → U → Prop) (self key : O) (s : U) (k : O → U → Prop) (rest : U → Prop) : Prop :=
  after d := W.attr "set_handlers" self; after b := W.test "_ in _" [key, d]; if b = true then after d := W.attr "set_handlers" self; Go h (W.call "_[_]" [d, key]) s k else rest s
theorem orSet_is {α : Type} {h : O → U → Prop} {x key : O} {found : O → α} {m : M U O α} {s : U} {k : α → U → Prop} : Tries (orSet W x key found m s) k h ↔ OrSetIs W h x key s (fun r => k (found r)) fun s => Tries (m s) k h := by
  part_e orSet OrSetIs []
/-- One class: the keys are the class, its path, `__qualname__`, and `__name__`, in this order; the path is `__module__`, a dot and `__qualname__`, or that alone if `__module__` is false or missing. The path of the first class is kept for the error. -/
def SetClassIs (h : O → U → Prop) (self path typ : O) (s : U) (k : O ⊕ (O ⊕ O) → U → Prop) : Prop :=
  OrSetIs W h self typ s (fun r => k (.inr (.inr r))) fun s =>
    after q := W.attr "__qualname__" typ; after m := W.call "getattr(_, '__module__', _)" [typ, W.s ""]; after b := W.truth m
    ; let go (full : O) (s : U) : Prop :=
        OrSetIs W h self full s (fun r => k (.inr (.inr r))) fun s => OrSetIs W h self q s (fun r => k (.inr (.inr r))) fun s => after n := W.attr "__name__" typ; OrSetIs W h self n s (fun r => k (.inr (.inr r))) fun s => gives (.inl (if W.isNone path = true then full else path))
    if b = true then after f := W.call "_.join(_)" [W.s ".", W.tup [m, q]]; go f s else go q s
theorem setClass_is {h : O → U → Prop} {x path typ : O} {s : U} {k : O ⊕ (O ⊕ O) → U → Prop} : Tries (setClass W x path typ s) k h ↔ SetClassIs W h x path typ s k := by
  part_e setClass SetClassIs [orSet_is, Function.comp]
theorem lastSet_is {h : O → U → Prop} {x : O} {v : O ⊕ O} {s : U} {k : O → U → Prop} : Tries (lastSet W x v s) k h ↔ match v with | .inr r => k r s | .inl path => OrSetIs W h x W.none s k fun s => h (W.exc "KeyError" [path]) s := by
  cases v <;> (unfold lastSet; push [orSet_is, failO, id])
/-- The classes of the `__mro__` of the object's type in their order. For each the keys are the class, its path, `__qualname__`, and `__name__`, in this order, where the path is `__module__`, a dot and `__qualname__`, or that alone if `__module__` is false or missing. The handler of the first key that is in `set_handlers` is the result. If there is none, that of the key None, and without it a KeyError with the path of the first class. The message is not looked at. -/
def FindSetIs (n : Nat) (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.call "type(_)" [a.2.2]; after m := W.attr "__mro__" t
  ; OverE W h n m W.none (fun p t s k => SetClassIs W h a.1 p t s k) Sum.inl s fun v s => match v with
    | .inr r => gives r
    | .inl path => OrSetIs W h a.1 W.none s k fun s => h (W.exc "KeyError" [path]) s
theorem findSet_only (n : Nat) : Only (fun a s R => FindSetIs W n a s (Ret R) (Err R)) (findSet W n) := by same_e findSet FindSetIs [setClass_is, lastSet_is]

/-- The decoded payload, a bytes, is decoded with the parameter `charset`, `ASCII` if there is none, and `errors`, `replace` if left out. -/
def GetTextIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.call "_.get_payload(decode=_)" [a.1, W.bool true]; after x := W.call "_.get_param(_, _)" [a.1, W.s "charset", W.s "ASCII"]; Go h (W.call "_.decode(_, errors=_)" [c, x, a.2.getD (W.s "replace")]) s k
theorem getText_only : Only (fun a s R => GetTextIs W a s (Ret R) (Err R)) (getText W) := by same_e getText GetTextIs []
/-- `get_payload(decode=True)` -/
def GetNonTextIs (msg : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.get_payload(decode=_)" [msg, W.bool true]) s k
theorem getNonText_only : Only (fun a s R => GetNonTextIs W a s (Ret R) (Err R)) (getNonText W) := by same_e getNonText GetNonTextIs []
/-- `get_payload(0)`, the first part -/
def GetMessageIs (msg : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.get_payload(_)" [msg, W.int 0]) s k
theorem getMessage_only : Only (fun a s R => GetMessageIs W a s (Ret R) (Err R)) (getMessage W) := by same_e getMessage GetMessageIs []
/-- The `bytes()` of the first part -/
def GetUnknownIs (msg : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after p := W.call "_.get_payload(_)" [msg, W.int 0]; Go h (W.call "bytes(_)" [p]) s k
theorem getUnknown_only : Only (fun a s R => GetUnknownIs W a s (Ret R) (Err R)) (getUnknown W) := by same_e getUnknown GetUnknownIs []

/-- A HeaderDefect `exc`: a ValueError with the text `Invalid header: ` and the `fold` of the header by the policy of the message, whose `__cause__` is `exc`. If no header was there yet, an UnboundLocalError. -/
def BadHeaderIs (h : O → U → Prop) (msg : O) (header : Option O) (exc : O) (s : U) : Prop :=
  match header with
  | none => raises "UnboundLocalError" (cs "cannot access local variable 'header' where it is not associated with a value")
  | some header => after p := W.attr "policy" msg; after f := W.call "_.fold(policy=_)" [header, p]; after t := W.call "_.format(_)" [W.s "Invalid header: {}", f]; put "__cause__" (W.exc "ValueError" [t]) exc; h (W.exc "ValueError" [t]) s
theorem badHeader_is {h : O → U → Prop} {msg : O} {header : Option O} {e : O} {s : U} {k : Option O → U → Prop} : Tries (badHeader W msg header e s) k h ↔ BadHeaderIs W h msg header e s := by
  unfold badHeader BadHeaderIs; cases header <;> push []
/-- If the header has defects, the first one is raised; else it is set under its name. -/
def PutHeaderIs (h : O → U → Prop) (msg header : O) (s : U) (k : Option O → U → Prop) : Prop :=
  let bad (e : O) (s : U) : Prop := if W.isExc "email.errors.HeaderDefect" e = true then BadHeaderIs W h msg (some header) e s else h e s
  Go bad (W.attr "defects" header) s fun d s => Go bad (W.truth d) s fun b s =>
  if b = true then Go bad (W.attr "defects" header) s fun d s => Go bad (W.call "_[_]" [d, W.int 0]) s fun x s => bad x s else
  Go bad (W.attr "name" header) s fun n s => Go bad (W.call "_[_] = _" [msg, n, header]) s fun _ s => k (some header) s
theorem putHeader_is {h : O → U → Prop} {msg x : O} {s : U} {k : Option O → U → Prop} : Tries (putHeader' W msg x s) k h ↔ PutHeaderIs W h msg x s k := by
  unfold putHeader' putHeader PutHeaderIs; push [ite_true, putItem, idx, badHeader_is]
/-- The next header is put, and is the last one then; a HeaderDefect of the iterator itself is treated in the same way with the header before. -/
def NextHeaderIs (h : O → U → Prop) (msg it : O) (last : Option O) (s : U) (k : Option O ⊕ Unit → U → Prop) : Prop :=
  Go (fun e s => if W.isExc "email.errors.HeaderDefect" e = true then BadHeaderIs W h msg last e s else h e s) (W.next it) s fun x s => match x with | none => gives (.inr ()) | some x => PutHeaderIs W h msg x s fun l s => k (.inl l) s
theorem nextHeader_is {h : O → U → Prop} {msg it : O} {l : Option O} {s : U} {k : Option O ⊕ Unit → U → Prop} : Tries (nextHeader W msg it l s) k h ↔ NextHeaderIs W h msg it l s k := by
  unfold nextHeader NextHeaderIs; push [badHeader_is]
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  cases x <;> push [putHeader_is]
/-- First the header Content-Type, `maintype/subtype`, is set. Nothing more if `headers` is false. If the first of them has no attribute `name`, all are parsed first: each goes, in a list of one, to `header_source_parse` of the message's policy, and what that gives to `header_factory`; nothing is set if one of these raises. Then each header is set under its name, in order. The first of its defects is raised; a HeaderDefect, from any step of this loop, becomes a ValueError with `Invalid header: ` and the folded header, whose cause it is; the headers before it stay set. -/
def PrepareSetIs (n : Nat) (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let bad (e : O) (s : U) : Prop := if W.isExc "email.errors.HeaderDefect" e = true then BadHeaderIs W h a.1 none e s else h e s
  after ct := W.call "_.join(_)" [W.s "/", W.tup [a.2.1, a.2.2.1]]; then! W.call "_[_] = _" [a.1, W.s "Content-Type", ct]; after b := W.truth a.2.2.2; if b = false then gives () else
  after f := W.call "_[_]" [a.2.2.2, W.int 0]; after b := W.test "hasattr(_, 'name')" [f];
  if b = false then
    after mp := W.attr "policy" a.1
    ; Over W h n a.2.2.2 [] (fun l x s k => after p := W.call "_.header_source_parse(_)" [mp, W.lst [x]]; after y := W.call "_.header_factory(*_)" [mp, p]; gives (l ++ [y])) s fun made s =>
      Each (fun (_ : Option O) x s k => PutHeaderIs W h a.1 x s k) made none s fun _ s => gives ()
  else
    Go bad (W.call "iter(_)" [a.2.2.2]) s fun it s =>
      While W h (fun (last : Option O) s k => NextHeaderIs W h a.1 it last s k) n none s k
theorem prepareSet_only (n : Nat) : Only (fun a s R => PrepareSetIs W n a s (Ret R) (Err R)) (prepareSet W n) := by same_e prepareSet PrepareSetIs [putHeader_is, badHeader_is, nextHeader_is]
/-- In this order, each only if the value is not None: Content-Disposition is set to the disposition, or to `attachment` if there is only a filename; its parameter `filename` is set, with `replace=True`; Content-ID is set; and each item of `params`, by `set_param`, which without more arguments goes to Content-Type. -/
def FinalizeSetIs (n : Nat) (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let four (s : U) : Prop := if W.isNone a.2.2.2.2 = false then after l := W.call "_.items()" [a.2.2.2.2]; OverP W h n l () (fun _ p s k => then! W.call "_.set_param(_, _)" [a.1, p.1, p.2]; gives ()) s fun _ s => gives () else gives ()
  let three (s : U) : Prop := if W.isNone a.2.2.2.1 = false then then! W.call "_[_] = _" [a.1, W.s "Content-ID", a.2.2.2.1]; four s else four s
  let two (s : U) : Prop := if W.isNone a.2.2.1 = false then then! W.call "_.set_param(_, _, header=_, replace=_)" [a.1, W.s "filename", a.2.2.1, W.s "Content-Disposition", W.bool true]; three s else three s
  let d := if (W.isNone a.2.1 && !W.isNone a.2.2.1) = true then W.s "attachment" else a.2.1
  if W.isNone d = false then then! W.call "_[_] = _" [a.1, W.s "Content-Disposition", d]; two s else two s
theorem finalizeSet_only (n : Nat) : Only (fun a s R => FinalizeSetIs W n a s (Ret R) (Err R)) (finalizeSet W n) := by
  same_e finalizeSet FinalizeSetIs []

/-- The lines, each with a line feed after it, as bytes; `h` gets the exceptions. -/
def NormalIs (h : O → U → Prop) (lines : O) (s : U) (k : O → U → Prop) : Prop := after t := W.call "_.join(_)" [W.glob "b'\\n'", lines]; Go h (W.call "_ + _" [t, W.glob "b'\\n'"]) s k
/-- The encoding with this name. `7bit`: the lines with line feeds, decoded by ascii. `8bit`: the same with surrogateescape. `quoted-printable`: `body_encode` of the lines with line feeds as latin-1, with the greatest length. `base64`: that of the lines with the policy's `linesep`, with that length as `wrapcol`. Any other name is a ValueError. The result is the name and the text. -/
def EncodeByIs (h : O → U → Prop) (lines sep m c : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.test "_ == _" [c, W.s "7bit"]; if b = true then NormalIs W h lines s fun t s => after x := W.call "_.decode(_)" [t, W.s "ascii"]; gives (W.tup [c, x]) else
  after b := W.test "_ == _" [c, W.s "8bit"]; if b = true then NormalIs W h lines s fun t s => after x := W.call "_.decode(_, _)" [t, W.s "ascii", W.s "surrogateescape"]; gives (W.tup [c, x]) else
  after b := W.test "_ == _" [c, W.s "quoted-printable"]; if b = true then NormalIs W h lines s fun t s => after x := W.call "_.decode(_)" [t, W.s "latin-1"]; after y := W.call "quoprimime.body_encode(_, _)" [x, m]; gives (W.tup [c, y]) else
  after b := W.test "_ == _" [c, W.s "base64"]; if b = true then after t := W.call "_.join(_)" [sep, lines]; after t := W.call "_ + _" [t, sep]; after x := W.call "binascii.b2a_base64(_, wrapcol=_)" [t, m]; after y := W.call "_.decode(_)" [x, W.s "ascii"]; gives (W.tup [c, y]) else
  after t := W.call "_.format(_)" [W.s "Unknown content transfer encoding {}", c]; h (W.exc "ValueError" [t]) s
theorem encodeBy_is {h : O → U → Prop} {lines sep m c : O} {s : U} {k : O → U → Prop} : Tries (encodeBy W lines sep m c s) k h ↔ EncodeByIs W h lines sep m c s k := by
  part_e encodeBy EncodeByIs [surrogates, normalBody, embeddedBody, NormalIs]
/-- The first ten lines with `linesep` are encoded in both ways. If quoted-printable is longer than base64, all lines go as `base64`; else as `quoted-printable`, where the text for the ten is the result if there are no more. -/
def SniffedIs (h : O → U → Prop) (lines sep m : O) (s : U) (k : O → U → Prop) : Prop :=
  after l := W.call "_[:_]" [lines, W.int 10]; after t := W.call "_.join(_)" [sep, l]; after t := W.call "_ + _" [t, sep]; after x := W.call "_.decode(_)" [t, W.s "latin-1"]; after qp := W.call "quoprimime.body_encode(_, _)" [x, m]; after b := W.call "binascii.b2a_base64(_)" [t];
  after i := W.num "len(_)" [qp]; after j := W.num "len(_)" [b]; if i > j then EncodeByIs W h lines sep m (W.s "base64") s k else
  after i := W.num "len(_)" [lines]; if i ≤ 10 then gives (W.tup [W.s "quoted-printable", qp]) else EncodeByIs W h lines sep m (W.s "quoted-printable") s k
theorem sniffed_is {h : O → U → Prop} {lines sep m : O} {s : U} {k : O → U → Prop} : Tries (sniffed W lines sep m s) k h ↔ SniffedIs W h lines sep m s k := by
  part_e sniffed SniffedIs [embeddedBody, encodeBy_is]
/-- The greatest length of a line is `max_line_length` of the policy, `sys.maxsize` if that is false. The text is encoded by the charset and split into lines, which lose their line ends; the policy's `linesep` is encoded by ascii. A `cte` that is not None decides the encoding: `7bit` and `8bit` give the lines with a line feed after each, decoded by ascii, the second with surrogateescape, whatever their length; `quoted-printable` gives `body_encode` of these lines as latin-1, with the greatest length; `base64` that of the lines with `linesep` after each, with that length as `wrapcol`; any other is a ValueError. For None: if no line is longer than the greatest length, `7bit` if ascii decodes the lines, and else `8bit` if the policy's `cte_type` is that. In all other cases the first ten lines with `linesep` are encoded in both ways: if quoted-printable is longer than base64, all lines go as `base64`, else as `quoted-printable`; the text for the ten is the result if there are no more. The result is the pair of the encoding and the text. -/
def EncodeTextIs (n : Nat) (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let go (m : O) (s : U) : Prop :=
    after e := W.call "_.encode(_)" [a.1, a.2.1]; after lines := W.call "_.splitlines()" [e]; after l := W.attr "linesep" a.2.2.2; after sep := W.call "_.encode(_)" [l, W.s "ascii"];
    if W.isNone a.2.2.1 = false then EncodeByIs W h lines sep m a.2.2.1 s k else
    Over W h n lines (0 : Int) (fun x l s k => after i := W.num "len(_)" [l]; gives (max x i)) s fun x s =>
    after b := W.test "_ <= _" [W.int x, m]; if b = false then SniffedIs W h lines sep m s k else
    let no (e : O) (s : U) : Prop := if W.isExc "UnicodeDecodeError" e = true then
        after c := W.attr "cte_type" a.2.2.2; after b := W.test "_ == _" [c, W.s "8bit"]; if b = true then NormalIs W h lines s fun t s => after x := W.call "_.decode(_, _)" [t, W.s "ascii", W.s "surrogateescape"]; gives (W.tup [W.s "8bit", x]) else SniffedIs W h lines sep m s k
      else h e s
    NormalIs W no lines s fun t s => Go no (W.call "_.decode(_)" [t, W.s "ascii"]) s fun x s => gives (W.tup [W.s "7bit", x])
  after m := W.attr "max_line_length" a.2.2.2; after b := W.truth m; if b = true then go m s else go (W.glob "sys.maxsize") s
theorem encodeText_only (n : Nat) : Only (fun a s R => EncodeTextIs W n a s (Ret R) (Err R)) (encodeText W n) := by
  same_e encodeText EncodeTextIs [encodeBest, encodeBy_is, sniffed_is, surrogates, normalBody, NormalIs]

/-- `_finalize_set` with disposition, filename, cid and params, each None if left out -/
def FinishIs (h : O → U → Prop) (msg : O) (r : SetRest O) (s : U) (k : Unit → U → Prop) : Prop := then! W.call "_finalize_set(_, _, _, _, _)" [msg, r.disposition.getD W.none, r.filename.getD W.none, r.cid.getD W.none, r.params.getD W.none]; gives ()
/-- `_prepare_set` with `text`, the subtype, `plain` if left out, and `headers`. The charset, `utf-8` if left out, becomes the `output_charset` of its Charset. `_encode_text` of the text with it, `cte`, None if left out, and the policy of the message gives the encoding and the payload. In this order: `set_payload`; the parameter `charset`, with `replace=True`; Content-Transfer-Encoding; and `_finalize_set` with disposition, filename, cid and params. If `_encode_text` raises, what `_prepare_set` did stays. -/
def SetTextIs (a : O × O × Option O × Option O × Option O × SetRest O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "_prepare_set(_, _, _, _)" [a.1, W.s "text", a.2.2.1.getD (W.s "plain"), a.2.2.2.2.2.headers.getD W.none]; after c := W.call "email.charset.Charset(_)" [a.2.2.2.1.getD (W.s "utf-8")]; after c := W.attr "output_charset" c;
  after p := W.attr "policy" a.1; after r := W.call "_encode_text(_, _, _, _)" [a.2.1, c, a.2.2.2.2.1.getD W.none, p]; after r := W.pair r;
  then! W.call "_.set_payload(_)" [a.1, r.2]; then! W.call "_.set_param(_, _, replace=_)" [a.1, W.s "charset", c, W.bool true]; then! W.call "_[_] = _" [a.1, W.s "Content-Transfer-Encoding", r.1]; FinishIs W h a.1 a.2.2.2.2.2 s k
theorem setText_only : Only (fun a s R => SetTextIs W a s (Ret R) (Err R)) (setText W) := by same_e setText SetTextIs [finish, FinishIs]
/-- Is it None, equal to None, or equal to one of the texts? -/
def CteInIs (h : O → U → Prop) (c : O) (l : List String) (s : U) (k : Bool → U → Prop) : Prop :=
  if W.isNone c = true then gives true else after b := W.test "_ == _" [c, W.none]; if b = true then gives true else OneOf W h c l s k
theorem cteIn_is {h : O → U → Prop} {c : O} {l : List String} {s : U} {k : Bool → U → Prop} : Tries (cteIn W c l s) k h ↔ CteInIs W h c l s k := by
  part_e cteIn CteInIs []
/-- The encoding for a subtype. `partial` is a ValueError. For `rfc822` it must be None, `7bit`, `8bit` or `binary`, else a ValueError, and None becomes `8bit`. For `external-body` it must be None or `7bit`, else a ValueError, and is `7bit`. For any other subtype None becomes `7bit`, and another value stays. -/
def MessageCteIs (h : O → U → Prop) (sub cte : O) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.test "_ == _" [sub, W.s "partial"]; if b = true then raises "ValueError" (cs "message/partial is not supported for Message objects") else
  after b := W.test "_ == _" [sub, W.s "rfc822"]; if b = true then CteInIs W h cte ["7bit", "8bit", "binary"] s fun b s =>
    if b = false then after t := W.call "_.format(_)" [W.s "message/rfc822 parts do not support cte={}", cte]; h (W.exc "ValueError" [t]) s else gives (if W.isNone cte = true then W.s "8bit" else cte) else
  after b := W.test "_ == _" [sub, W.s "external-body"]; if b = true then CteInIs W h cte ["7bit"] s fun b s =>
    if b = false then after t := W.call "_.format(_)" [W.s "message/external-body parts do not support cte={}", cte]; h (W.exc "ValueError" [t]) s else gives (W.s "7bit") else
  gives (if W.isNone cte = true then W.s "7bit" else cte)
theorem messageCte_is {h : O → U → Prop} {sub c : O} {s : U} {k : O → U → Prop} : Tries (messageCte W sub c s) k h ↔ MessageCteIs W h sub c s k := by
  part_e messageCte MessageCteIs [cteIn_is]
/-- The subtype is `rfc822` if left out. First, before anything is changed, the encoding: the subtype `partial` is a ValueError; for `rfc822` `cte` must be None, `7bit`, `8bit` or `binary`, else a ValueError, and None becomes `8bit`; for `external-body` it must be None or `7bit`, else a ValueError, and is `7bit`; for any other subtype None becomes `7bit`, and any other value stays. Then `_prepare_set` with `message`, the subtype and `headers`; `set_payload` with a list of the message; Content-Transfer-Encoding; `_finalize_set` with disposition, filename, cid and params. -/
def SetMessageIs (a : O × O × Option O × Option O × SetRest O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let sub := a.2.2.1.getD (W.s "rfc822")
  MessageCteIs W h sub (a.2.2.2.1.getD W.none) s fun c s =>
  then! W.call "_prepare_set(_, _, _, _)" [a.1, W.s "message", sub, a.2.2.2.2.headers.getD W.none]; then! W.call "_.set_payload(_)" [a.1, W.lst [a.2.1]]; then! W.call "_[_] = _" [a.1, W.s "Content-Transfer-Encoding", c]; FinishIs W h a.1 a.2.2.2.2 s k
theorem setMessage_only : Only (fun a s R => SetMessageIs W a s (Ret R) (Err R)) (setMessage W) := by same_e setMessage SetMessageIs [messageCte_is, finish, FinishIs]
/-- `_prepare_set` with the main type, the subtype and `headers` comes first. `cte` is `base64` if left out, and says what the payload is: for `base64` the `b2a_base64` of the data with the policy's `max_line_length` as `wrapcol`, for `quoted-printable` the `b2a_qp` of it with `istext=False, header=False, quotetabs=True`, both decoded by ascii; for `7bit` the data decoded by ascii; for `8bit` and `binary` by ascii with surrogateescape; for any other value the data as they are, with no error. Then `set_payload`, Content-Transfer-Encoding with `cte`, and `_finalize_set` with disposition, filename, cid and params. -/
def SetBytesIs (a : O × O × O × O × Option O × SetRest O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let c := a.2.2.2.2.1.getD (W.s "base64")
  let done (d : O) (s : U) : Prop := then! W.call "_.set_payload(_)" [a.1, d]; then! W.call "_[_] = _" [a.1, W.s "Content-Transfer-Encoding", c]; FinishIs W h a.1 a.2.2.2.2.2 s k
  then! W.call "_prepare_set(_, _, _, _)" [a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.2.headers.getD W.none]; after b := W.test "_ == _" [c, W.s "base64"];
  if b = true then after p := W.attr "policy" a.1; after m := W.attr "max_line_length" p; after d := W.call "binascii.b2a_base64(_, wrapcol=_)" [a.2.1, m]; after d := W.call "_.decode(_)" [d, W.s "ascii"]; done d s else
  after b := W.test "_ == _" [c, W.s "quoted-printable"]; if b = true then after d := W.call "binascii.b2a_qp(_, istext=_, header=_, quotetabs=_)" [a.2.1, W.bool false, W.bool false, W.bool true]; after d := W.call "_.decode(_)" [d, W.s "ascii"]; done d s else
  after b := W.test "_ == _" [c, W.s "7bit"]; if b = true then after d := W.call "_.decode(_)" [a.2.1, W.s "ascii"]; done d s else
  OneOf W h c ["8bit", "binary"] s fun b s => if b = true then after d := W.call "_.decode(_, _)" [a.2.1, W.s "ascii", W.s "surrogateescape"]; done d s else done a.2.1 s
theorem setBytes_only : Only (fun a s R => SetBytesIs W a s (Ret R) (Err R)) (setBytes W) := by same_e setBytes SetBytesIs [bytesBy, finish, FinishIs]
end
end PyLean.CoreLibs.EmailRest
