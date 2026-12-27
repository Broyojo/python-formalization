import PyLean.CoreLibs.EmailMod.Feed

/-! What the functions of Lib/email/feedparser.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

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

/-- `_partial` is a new `StringIO(newline='')`, `_lines` a new deque, `_eofstack` a new empty list and `_closed` False. -/
def SubInitIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.call "StringIO(newline=_)" [W.s ""]; put "_partial" self p; after q := W.call "deque()" []; put "_lines" self q; put "_eofstack" self (W.lst []); put "_closed" self (W.bool false); gives ()
theorem subInit_only : Only (fun a s R => SubInitIs W a s (Ret R) (Err R)) (subInit W) := by same_e subInit SubInitIs []
/-- The matcher is appended to `_eofstack`. -/
def PushMatcherIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "_eofstack" a.1; then! W.call "_.append(_)" [l, a.2]; gives ()
theorem pushMatcher_only : Only (fun a s R => PushMatcherIs W a s (Ret R) (Err R)) (pushMatcher W) := by same_e pushMatcher PushMatcherIs []
/-- What `pop()` takes off `_eofstack` -/
def PopMatcherIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "_eofstack" self; Go h (W.call "_.pop()" [l]) s k
theorem popMatcher_only : Only (fun a s R => PopMatcherIs W a s (Ret R) (Err R)) (popMatcher W) := by same_e popMatcher PopMatcherIs []
/-- `_partial` is read from its start, its lines go to `pushlines`, the last one also where it has no end; then it is emptied and `_closed` is True. -/
def SubCloseIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "_partial" self; then! W.call "_.seek(_)" [p, W.int 0]; after p := W.attr "_partial" self; after l := W.call "_.readlines()" [p]; then! W.call "_.pushlines(_)" [self, l];
  after p := W.attr "_partial" self; then! W.call "_.seek(_)" [p, W.int 0]; after p := W.attr "_partial" self; then! W.call "_.truncate()" [p]; put "_closed" self (W.bool true); gives ()
theorem subClose_only : Only (fun a s R => SubCloseIs W a s (Ret R) (Err R)) (subClose W) := by same_e subClose SubCloseIs []
/-- If there are no lines: the empty text if the file is closed, NeedMoreData if not. Else the first line is taken off. The matchers are asked from the last to the first; the first that gives something true puts the line back in front, and the value is the empty text. If none does, the value is the line. -/
def SubReadlineIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "_lines" self; after b := W.truth l; if b = false then (after c := W.attr "_closed" self; after b := W.truth c; if b = true then gives (W.s "") else gives (W.glob "NeedMoreData")) else
  after l := W.attr "_lines" self; after line := W.call "_.popleft()" [l]; after e := W.attr "_eofstack" self; after r := W.call "reversed(_)" [e];
  OverE W h n r () (fun _ ateof s k => ask b := "_(_)" [ateof, line]; if b = true then after l := W.attr "_lines" self; then! W.call "_.appendleft(_)" [l, line]; gives (.inr (W.s "")) else gives (.inl ())) (fun _ => line) s k
theorem subReadline_only (n : Nat) : Only (fun a s R => SubReadlineIs W n a s (Ret R) (Err R)) (subReadline W n) := by same_e subReadline SubReadlineIs []
/-- The line is put in front of all lines, whatever it is, the empty text too; NeedMoreData is an AssertionError and changes nothing. -/
def UnreadlineIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  if W.same a.2 (W.glob "NeedMoreData") = true then h (W.exc "AssertionError" []) s else after l := W.attr "_lines" a.1; then! W.call "_.appendleft(_)" [l, a.2]; gives ()
theorem unreadline_only : Only (fun a s R => UnreadlineIs W a s (Ret R) (Err R)) (unreadline W) := by same_e unreadline UnreadlineIs []
/-- The text is written at the end of `_partial`. If it has neither `\n` nor `\r`, that is all. Else all lines of `_partial` are read from its start and it is emptied; if the last of them does not end with `\n`, it is taken off and written back to `_partial`, as one that ends with `\r` may be the first half of `\r\n`. The others go to `pushlines`. -/
def SubPushIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let crack (s : U) : Prop :=
    after p := W.attr "_partial" a.1; then! W.call "_.seek(_)" [p, W.int 0]; after p := W.attr "_partial" a.1; after l := W.call "_.readlines()" [p]; after p := W.attr "_partial" a.1; then! W.call "_.seek(_)" [p, W.int 0]; after p := W.attr "_partial" a.1; then! W.call "_.truncate()" [p];
    let rest (s : U) : Prop := then! W.call "_.pushlines(_)" [a.1, l]; gives ()
    after e := W.call "_[_]" [l, W.int (-1)]; ask b := "_.endswith(_)" [e, W.s "\n"]; if b = false then after p := W.attr "_partial" a.1; after e := W.call "_.pop()" [l]; then! W.call "_.write(_)" [p, e]; rest s else rest s
  after p := W.attr "_partial" a.1; then! W.call "_.write(_)" [p, a.2]; after b := W.test "_ in _" [W.s "\n", a.2]; if b = true then crack s else after b := W.test "_ in _" [W.s "\r", a.2]; if b = false then gives () else crack s
theorem subPush_only : Only (fun a s R => SubPushIs W a s (Ret R) (Err R)) (subPush W) := by same_e subPush SubPushIs []
/-- `extend` of `_lines` with the lines -/
def PushLinesIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "_lines" a.1; then! W.call "_.extend(_)" [l, a.2]; gives ()
theorem pushLines_only : Only (fun a s R => PushLinesIs W a s (Ret R) (Err R)) (pushLines W) := by same_e pushLines PushLinesIs []
/-- The object itself; nothing is read or changed. The body is constant. -/
def SubIterIs (_ : World U O) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives self
theorem subIter_only : Only (fun a s R => SubIterIs W a s (Ret R) (Err R)) (subIter W) := by same_e subIter SubIterIs []
/-- What `readline()` gives; StopIteration if that is equal to the empty text -/
def SubNextIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after l := W.call "_.readline()" [self]; after b := W.test "_ == _" [l, W.s ""]; if b = true then h (W.exc "StopIteration" []) s else gives l
theorem subNext_only : Only (fun a s R => SubNextIs W a s (Ret R) (Err R)) (subNext W) := by same_e subNext SubNextIs []

/-- `policy` is compat32 if it is left out. The factory is the one that is given; if that is None or left out, the `message_factory` of the policy, or Message, imported now, if that is None. A factory that is given is called once with the policy, and its value is not used: a TypeError makes it one of the old style, which later gets no policy. `_input` is a new
BufferedSubFile, `_msgstack` a new empty list, `_parse` the `__next__` of a new `_parsegen()`, of which nothing has run yet, `_cur` and `_last` None and `_headersonly` False. -/
def FeedInitIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let policy := a.2.2.getD (W.glob "compat32"); let factory := a.2.1.getD W.none
  let rest (s : U) : Prop :=
    after i := W.call "BufferedSubFile()" []; put "_input" a.1 i; put "_msgstack" a.1 (W.lst []); after g := W.call "_._parsegen()" [a.1]; after p := W.attr "__next__" g; put "_parse" a.1 p; put "_cur" a.1 W.none; put "_last" a.1 W.none; put "_headersonly" a.1 (W.bool false); gives ()
  put "policy" a.1 policy; put "_old_style_factory" a.1 (W.bool false);
  if W.isNone factory = true then
    after m := W.attr "message_factory" policy; if W.isNone m = true then then! W.call "from email.message import Message" []; put "_factory" a.1 (W.glob "Message"); rest s else after m := W.attr "message_factory" policy; put "_factory" a.1 m; rest s
  else put "_factory" a.1 factory;
    let old : O → U → Prop := Exc W "TypeError" (fun _ s => put "_old_style_factory" a.1 (W.bool true); rest s) h
    Go old (W.attr "policy" a.1) s fun p s => Go old (W.call "_(policy=_)" [factory, p]) s fun _ s => rest s
theorem feedInit_only : Only (fun a s R => FeedInitIs W a s (Ret R) (Err R)) (feedInit W) := by same_e feedInit FeedInitIs []
/-- `_headersonly` becomes True; nothing else is read or changed. -/
def SetHeadersonlyIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := put "_headersonly" self (W.bool true); gives ()
theorem setHeadersonly_only : Only (fun a s R => SetHeadersonlyIs W a s (Ret R) (Err R)) (setHeadersonly W) := by same_e setHeadersonly SetHeadersonlyIs []
/-- The data goes to `push` of the input; then `_call_parse()`. -/
def FeedIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after i := W.attr "_input" a.1; then! W.call "_.push(_)" [i, a.2]; then! W.call "_._call_parse()" [a.1]; gives ()
theorem feed_only : Only (fun a s R => FeedIs W a s (Ret R) (Err R)) (feed W) := by same_e feed FeedIs []
/-- `_parse()` is called; a StopIteration is dropped. -/
def CallParseIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := Go (Exc W "StopIteration" (fun _ s => gives ()) h) (W.call "_._parse()" [self]) s fun _ s => gives ()
theorem callParse_only : Only (fun a s R => CallParseIs W a s (Ret R) (Err R)) (callParse W) := by same_e callParse CallParseIs []
/-- The defect is made, and goes with the current message to `handle_defect` of the policy. -/
abbrev NoteCurIs (h : O → U → Prop) (self : O) (t : String) (a : List O) (s : U) (k : U → Prop) : Prop :=
  after d := W.call t a; after p := W.attr "policy" self; after c := W.attr "_cur" self; then! W.call "_.handle_defect(_, _)" [p, c, d]; k s
theorem noteCur_is {h : O → U → Prop} {x : O} {t : String} {a : List O} {s : U} {k : Unit → U → Prop} : Tries (noteCur W x t a s) k h ↔ NoteCurIs W h x t a s (k ()) := by part_e noteCur NoteCurIs []
/-- The input is closed, the parser runs once more, and the value is what `_pop_message()` gives; an AssertionError if there are messages left on the stack. If its main type is multipart, it is no multipart and `_headersonly` is false, a MultipartInvariantViolationDefect goes to `handle_defect` of the policy. -/
def FeedCloseIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after i := W.attr "_input" self; then! W.call "_.close()" [i]; then! W.call "_._call_parse()" [self]; after root := W.call "_._pop_message()" [self]; after l := W.attr "_msgstack" self; after b := W.truth l; if b = true then h (W.exc "AssertionError" []) s else
  after t := W.call "_.get_content_maintype()" [root]; after b := W.test "_ == _" [t, W.s "multipart"]; if b = true then
    (ask b := "_.is_multipart()" [root]; if b = false then
      (after x := W.attr "_headersonly" self; after b := W.truth x; if b = false then after d := W.call "errors.MultipartInvariantViolationDefect()" []; after p := W.attr "policy" self; then! W.call "_.handle_defect(_, _)" [p, root, d]; gives root else gives root)
    else gives root)
  else gives root
theorem feedClose_only : Only (fun a s R => FeedCloseIs W a s (Ret R) (Err R)) (feedClose W) := by same_e feedClose FeedCloseIs [Bool.not_eq_true']
/-- A new message comes from the factory, with the policy, or without it for one of the old style. In a current message multipart/digest its default type becomes message/rfc822. It is attached to the last message on the stack, if there is one, put on the stack, and becomes the current and the last message. -/
def NewMessageIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let last (msg : O) (s : U) : Prop := after l := W.attr "_msgstack" self; then! W.call "_.append(_)" [l, msg]; put "_cur" self msg; put "_last" self msg; gives ()
  let join (msg : O) (s : U) : Prop := after l := W.attr "_msgstack" self; after b := W.truth l; if b = true then after l := W.attr "_msgstack" self; after m := W.call "_[_]" [l, W.int (-1)]; then! W.call "_.attach(_)" [m, msg]; last msg s else last msg s
  let rest (msg : O) (s : U) : Prop :=
    after c := W.attr "_cur" self; after b := W.truth c; if b = true then (after c := W.attr "_cur" self; after t := W.call "_.get_content_type()" [c]; after b := W.test "_ == _" [t, W.s "multipart/digest"]; if b = true then then! W.call "_.set_default_type(_)" [msg, W.s "message/rfc822"]; join msg s else join msg s) else join msg s
  after o := W.attr "_old_style_factory" self; after b := W.truth o; if b = true then after m := W.call "_._factory()" [self]; rest m s else after p := W.attr "policy" self; after m := W.call "_._factory(policy=_)" [self, p]; rest m s
theorem newMessage_only : Only (fun a s R => NewMessageIs W a s (Ret R) (Err R)) (newMessage W) := by same_e newMessage NewMessageIs []
/-- The last message is taken off the stack and is the value; the one below it becomes the current message, or None if there is none. `_last` stays. -/
def PopMessageIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "_msgstack" self; after r := W.call "_.pop()" [l]; after l := W.attr "_msgstack" self; after b := W.truth l; if b = true then after l := W.attr "_msgstack" self; after m := W.call "_[_]" [l, W.int (-1)]; put "_cur" self m; gives r else put "_cur" self W.none; gives r
theorem popMessage_only : Only (fun a s R => PopMessageIs W a s (Ret R) (Err R)) (popMessage W) := by same_e popMessage PopMessageIs []

/-- `readline()` of the input; as long as it is NeedMoreData, that is yielded, and `readline()` is asked again -/
def ReadOnIs (h : O → U → Prop) (n : Nat) (self : O) (s : U) (k : O → U → Prop) : Prop :=
  While W h (fun (_ : Unit) s k => after i := W.attr "_input" self; after line := W.call "_.readline()" [i]; if W.same line (W.glob "NeedMoreData") = true then then! W.call "yield _" [W.glob "NeedMoreData"]; gives (.inl ()) else gives (.inr line)) n () s k
theorem readOn_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : O → U → Prop} : Tries (readOn W n x s) k h ↔ ReadOnIs W h n x s k := by part_e readOn ReadOnIs [need]
/-- The items of the input in order; a NeedMoreData is yielded, and the next item is asked for. -/
def ForLines {β γ : Type} (h : O → U → Prop) (n : Nat) (self : O) (b : β) (step : β → O → U → (β ⊕ γ → U → Prop) → Prop) (fin : β → γ) (s : U) (k : γ → U → Prop) : Prop :=
  after i := W.attr "_input" self; OverE W h n i b (fun b line s k => if W.same line (W.glob "NeedMoreData") = true then then! W.call "yield _" [W.glob "NeedMoreData"]; gives (.inl b) else step b line s k) fin s k
theorem forLines_is {β γ : Type} {h : O → U → Prop} {n : Nat} {x : O} {b : β} {body : β → O → M U O (β ⊕ γ)} {fin : β → γ} {s : U} {k : γ → U → Prop} :
    Tries (forLines W n x b body fin s) k h ↔ ForLines W h n x b (fun b line s k => Tries (body b line s) k h) fin s k := by part_e forLines ForLines [need]
/-- A new `_parsegen()` runs, each NeedMoreData of it is yielded, up to its end or to the first item that is not NeedMoreData. -/
def RunPartIs (h : O → U → Prop) (n : Nat) (self : O) (s : U) (k : U → Prop) : Prop :=
  after g := W.call "_._parsegen()" [self]; OverE W h n g () (fun _ r s k => if W.same r (W.glob "NeedMoreData") = true then then! W.call "yield _" [W.glob "NeedMoreData"]; gives (.inl ()) else gives (.inr ())) (fun _ => ()) s fun _ s => k s
theorem runPart_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : Unit → U → Prop} : Tries (runPart W n x s) k h ↔ RunPartIs W h n x s (k ()) := by part_e runPart RunPartIs [need]
/-- All other lines of the input, in order, after those of `b` -/
abbrev AllLinesIs (h : O → U → Prop) (n : Nat) (self : O) (b : List O) (s : U) (k : List O → U → Prop) : Prop := ForLines W h n self b (fun l line s k => k (.inl (l ++ [line])) s) (fun l => l) s k
theorem allLines_is {h : O → U → Prop} {n : Nat} {x : O} {b : List O} {s : U} {k : List O → U → Prop} : Tries (allLines W n x b s) k h ↔ AllLinesIs W h n x b s k := by part_e allLines AllLinesIs [forLines_is]
/-- The lines joined go to `set_payload` of the current message. -/
abbrev SetLinesIs (h : O → U → Prop) (self : O) (l : List O) (s : U) (k : U → Prop) : Prop := after c := W.attr "_cur" self; after t := W.call "_.join(_)" [W.s "", W.lst l]; then! W.call "_.set_payload(_)" [c, t]; k s
theorem setLines_is {h : O → U → Prop} {x : O} {l : List O} {s : U} {k : Unit → U → Prop} : Tries (setLines W x l s) k h ↔ SetLinesIs W h x l s (k ()) := by part_e setLines SetLinesIs []
/-- A line that does not start with the separator is no line of the boundary. Of one that does, the rest is matched with `boundaryendRE`. -/
abbrev BoundaryMatchIs (h : O → U → Prop) (sep line : O) (s : U) (k : O → U → Prop) : Prop := ask b := "_.startswith(_)" [line, sep]; if b = false then gives W.none else after i := W.num "len(_)" [sep]; Go h (W.call "boundaryendRE.match(_, _)" [line, W.int i]) s k
theorem boundaryMatch_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (boundaryMatch W x y s) k h ↔ BoundaryMatchIs W h x y s k := by part_e boundaryMatch BoundaryMatchIs []
/-- The text without as many characters at its end as the match is long -/
abbrev CutEndIs (h : O → U → Prop) (x mo : O) (s : U) (k : O → U → Prop) : Prop := after g := W.call "_.group(_)" [mo, W.int 0]; after i := W.num "len(_)" [g]; Go h (W.call "_[:_]" [x, W.int (-i)]) s k
theorem cutEnd_is {h : O → U → Prop} {x y : O} {s : U} {k : O → U → Prop} : Tries (cutEnd W x y s) k h ↔ CutEndIs W h x y s k := by part_e cutEnd CutEndIs []
/-- The lines up to the first that `headerRE` does not match are the lines of the headers. That line is dropped if it is an empty one; else a MissingHeaderBodySeparatorDefect is noted and it is put back. -/
def HeadLinesIs (h : O → U → Prop) (n : Nat) (self : O) (s : U) (k : List O → U → Prop) : Prop :=
  ForLines W h n self [] (fun l line s k => ask b := "headerRE.match(_)" [line]; if b = false then
    (ask b := "NLCRE.match(_)" [line]; if b = false then NoteCurIs W h self "errors.MissingHeaderBodySeparatorDefect()" [] s fun s => after i := W.attr "_input" self; then! W.call "_.unreadline(_)" [i, line]; gives (.inr l) else gives (.inr l))
    else gives (.inl (l ++ [line]))) (fun l => l) s k
theorem headLines_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : List O → U → Prop} : Tries (headLines W n x s) k h ↔ HeadLinesIs W h n x s k := by part_e headLines HeadLinesIs [forLines_is, noteCur_is]
/-- With `_headersonly`, all lines up to the empty text of `readline()` are the payload. -/
def RestRawIs (h : O → U → Prop) (n : Nat) (self : O) (s : U) (k : U → Prop) : Prop :=
  While W h (fun l s k => with line := (ReadOnIs W h n) self; after b := W.test "_ == _" [line, W.s ""]; if b = true then gives (.inr l) else gives (.inl (l ++ [line]))) n [] s fun l s => SetLinesIs W h self l s k
theorem restRaw_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : Unit → U → Prop} : Tries (restRaw W n x s) k h ↔ RestRawIs W h n x s (k ()) := by part_e restRaw RestRawIs [readOn_is, setLines_is]
/-- For message/delivery-status: with a matcher for empty lines on the input, a part is parsed and taken off the stack; then the matcher is taken off, one line, the empty one, is dropped, and the next is read. If that is the empty text, it is the end; else it is put back, and the next part begins. -/
def StatusBlocksIs (h : O → U → Prop) (n : Nat) (self : O) (s : U) (k : U → Prop) : Prop :=
  While W h (fun (_ : Unit) s k => after i := W.attr "_input" self; then! W.call "_.push_eof_matcher(_)" [i, W.glob "NLCRE.match"]; RunPartIs W h n self s fun s => then! W.call "_._pop_message()" [self]; after i := W.attr "_input" self; then! W.call "_.pop_eof_matcher()" [i];
    with old := (ReadOnIs W h n) self; with line := (ReadOnIs W h n) self; after b := W.test "_ == _" [line, W.s ""]; if b = true then gives (.inr ()) else after i := W.attr "_input" self; then! W.call "_.unreadline(_)" [i, line]; gives (.inl ())) n () s fun _ s => k s
theorem statusBlocks_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : Unit → U → Prop} : Tries (statusBlocks W n x s) k h ↔ StatusBlocksIs W h n x s (k ()) := by part_e statusBlocks StatusBlocksIs [readOn_is, runPart_is]
/-- At the first line of the boundary: if there are lines before it, the end of the last of them is cut off, and all joined are the `preamble` of the current message. The line of the boundary is put back. -/
def EndPreambleIs (h : O → U → Prop) (self line : O) (pre : List O) (s : U) (k : List O → U → Prop) : Prop :=
  let last (pre : List O) (s : U) : Prop := after i := W.attr "_input" self; then! W.call "_.unreadline(_)" [i, line]; gives pre
  let set (pre : List O) (s : U) : Prop := after t := W.call "_.join(_)" [W.s "", W.lst pre]; after c := W.attr "_cur" self; put "preamble" c t; last pre s
  if pre.isEmpty = true then last pre s else after mo := W.call "NLCRE_eol.search(_)" [pre.getLast?.getD W.none]; after b := W.truth mo; if b = true then CutEndIs W h (pre.getLast?.getD W.none) mo s fun x s => set (pre.dropLast ++ [x]) s else set pre s
theorem endPreamble_is {h : O → U → Prop} {x y : O} {l : List O} {s : U} {k : List O → U → Prop} : Tries (endPreamble W x y l s) k h ↔ EndPreambleIs W h x y l s k := by part_e endPreamble EndPreambleIs [cutEnd_is]
/-- Lines are read as long as they are lines of the boundary; the first other one is put back, the empty text at the end of the input too. -/
def SkipBoundsIs (h : O → U → Prop) (n : Nat) (self sep : O) (s : U) (k : U → Prop) : Prop :=
  While W h (fun (_ : Unit) s k => with line := (ReadOnIs W h n) self; with mo := (BoundaryMatchIs W h sep) line; after b := W.truth mo; if b = false then after i := W.attr "_input" self; then! W.call "_.unreadline(_)" [i, line]; gives (.inr ()) else gives (.inl ())) n () s fun _ s => k s
theorem skipBounds_is {h : O → U → Prop} {n : Nat} {x y : O} {s : U} {k : Unit → U → Prop} : Tries (skipBounds W n x y s) k h ↔ SkipBoundsIs W h n x y s (k ()) := by part_e skipBounds SkipBoundsIs [readOn_is, boundaryMatch_is]
/-- The end of the line before the boundary belongs to the boundary. If the last message is a multipart, it is cut off its `epilogue`, and one that is the empty text becomes None. If not, it is cut off its `_payload`, if that is a text. -/
def CutLastIs (h : O → U → Prop) (self : O) (s : U) (k : U → Prop) : Prop :=
  after m := W.attr "_last" self; after t := W.call "_.get_content_maintype()" [m]; after b := W.test "_ == _" [t, W.s "multipart"]; if b = true then
    after m := W.attr "_last" self; after e := W.attr "epilogue" m; after b := W.test "_ == _" [e, W.s ""]; if b = true then after m := W.attr "_last" self; put "epilogue" m W.none; k s else
    if W.isNone e = false then after mo := W.call "NLCRE_eol.search(_)" [e]; after b := W.truth mo; if b = true then CutEndIs W h e mo s fun e s => after m := W.attr "_last" self; put "epilogue" m e; k s else k s else k s
  else after m := W.attr "_last" self; after p := W.attr "_payload" m; after b := W.test "isinstance(_, str)" [p]; if b = true then after mo := W.call "NLCRE_eol.search(_)" [p]; after b := W.truth mo; if b = true then CutEndIs W h p mo s fun p s => after m := W.attr "_last" self; put "_payload" m p; k s else k s else k s
theorem cutLast_is {h : O → U → Prop} {x : O} {s : U} {k : Unit → U → Prop} : Tries (cutLast W x s) k h ↔ CutLastIs W h x s (k ()) := by part_e cutLast CutLastIs [cutEnd_is]
/-- One part: with a matcher for the boundary on the input, a part is parsed; the end of its last line is cut off; the matcher and the message are taken off, and the current message is the last one. -/
def OnePartIs (h : O → U → Prop) (n : Nat) (self sep : O) (s : U) (k : U → Prop) : Prop :=
  after i := W.attr "_input" self; then! W.call "_.push_eof_matcher(_)" [i, W.clo "boundarymatch" [sep]]; RunPartIs W h n self s fun s => CutLastIs W h self s fun s =>
  after i := W.attr "_input" self; then! W.call "_.pop_eof_matcher()" [i]; then! W.call "_._pop_message()" [self]; after c := W.attr "_cur" self; put "_last" self c; k s
theorem onePart_is {h : O → U → Prop} {n : Nat} {x y : O} {s : U} {k : Unit → U → Prop} : Tries (onePart W n x y s) k h ↔ OnePartIs W h n x y s (k ()) := by part_e onePart OnePartIs [runPart_is, cutLast_is]
/-- Line by line, up to the empty text or a line of the end boundary, of which the end of the line is kept. A line that is no boundary is one of the preamble (an AssertionError if that has ended). The first line of the boundary ends the preamble. Any other begins a part, after more lines of the boundary are dropped. -/
def PartsLoopIs (h : O → U → Prop) (n : Nat) (self sep : O) (s : U) (k : Parts O → U → Prop) : Prop :=
  While W h (fun (v : List O × Bool) s k => with line := (ReadOnIs W h n) self; after b := W.test "_ == _" [line, W.s ""]; if b = true then gives (.inr ⟨v.1, v.2, false, W.bool false⟩) else
    with mo := (BoundaryMatchIs W h sep) line; after b := W.truth mo; if b = true then
      (ask b := "_.group(_)" [mo, W.s "end"]; if b = true then after e := W.call "_.group(_)" [mo, W.s "linesep"]; gives (.inr ⟨v.1, v.2, true, e⟩) else
      if v.2 = true then EndPreambleIs W h self line v.1 s fun l s => gives (.inl (l, false)) else SkipBoundsIs W h n self sep s fun s => OnePartIs W h n self sep s fun s => gives (.inl (v.1, v.2)))
    else if v.2 = false then h (W.exc "AssertionError" []) s else gives (.inl (v.1 ++ [line], v.2))) n ([], true) s k
theorem partsLoop_is {h : O → U → Prop} {n : Nat} {x y : O} {s : U} {k : Parts O → U → Prop} : Tries (partsLoop W n x y s) k h ↔ PartsLoopIs W h n x y s k := by
  part_e partsLoop PartsLoopIs [readOn_is, boundaryMatch_is, endPreamble_is, skipBounds_is, onePart_is]
/-- Without a line of the boundary: a StartBoundaryNotFoundDefect, all lines are the payload, all that still comes is dropped, and `epilogue` is the empty text. -/
def NoStartIs (h : O → U → Prop) (n : Nat) (self : O) (pre : List O) (s : U) (k : U → Prop) : Prop :=
  NoteCurIs W h self "errors.StartBoundaryNotFoundDefect()" [] s fun s => SetLinesIs W h self pre s fun s => ForLines W h n self () (fun _ line s k => k (.inl ()) s) (fun _ => ()) s fun _ s => after t := W.call "_.join(_)" [W.s "", W.lst []]; after c := W.attr "_cur" self; put "epilogue" c t; k s
theorem noStart_is {h : O → U → Prop} {n : Nat} {x : O} {l : List O} {s : U} {k : Unit → U → Prop} : Tries (noStart W n x l s) k h ↔ NoStartIs W h n x l s (k ()) := by part_e noStart NoStartIs [noteCur_is, setLines_is, forLines_is]
/-- After the end boundary: all other lines joined are the `epilogue`, without a line end at the start of the first; if the end boundary had a line end, an empty text comes first, so that the first line keeps its own. -/
def EpilogueIs (h : O → U → Prop) (n : Nat) (self sep : O) (s : U) (k : U → Prop) : Prop :=
  let set (l : List O) (s : U) : Prop := after t := W.call "_.join(_)" [W.s "", W.lst l]; after c := W.attr "_cur" self; put "epilogue" c t; k s
  let rest (l : List O) (s : U) : Prop := if l.isEmpty = true then set l s else after mo := W.call "NLCRE_bol.match(_)" [l.head?.getD W.none]; after b := W.truth mo; if b = true then after g := W.call "_.group(_)" [mo, W.int 0]; after i := W.num "len(_)" [g]; after x := W.call "_[_:]" [l.head?.getD W.none, W.int i]; set (x :: l.tail) s else set l s
  after b := W.truth sep; AllLinesIs W h n self (if b = true then [W.s ""] else []) s rest
theorem epilogue_is {h : O → U → Prop} {n : Nat} {x y : O} {s : U} {k : Unit → U → Prop} : Tries (epilogue W n x y s) k h ↔ EpilogueIs W h n x y s (k ()) := by part_e epilogue EpilogueIs [allLines_is]
/-- For a multipart without a boundary: a NoBoundaryInMultipartDefect, and all lines are the payload. Else a content-transfer-encoding that is not 7bit, 8bit or binary, in any case, is an InvalidMultipartContentTransferEncodingDefect; the parts are parsed as said below; and at the end there is no start, or no end (a CloseBoundaryNotFoundDefect), or the epilogue. -/
def MultiBodyIs (h : O → U → Prop) (n : Nat) (self : O) (s : U) (k : U → Prop) : Prop :=
  after c := W.attr "_cur" self; after b := W.call "_.get_boundary()" [c]; if W.isNone b = true then NoteCurIs W h self "errors.NoBoundaryInMultipartDefect()" [] s fun s => AllLinesIs W h n self [] s fun l s => SetLinesIs W h self l s k else
  let parts (s : U) : Prop := after sep := W.call "_ + _" [W.s "--", b]; PartsLoopIs W h n self sep s fun p s =>
    if p.capt = true then NoStartIs W h n self p.pre s k else if p.closed = false then NoteCurIs W h self "errors.CloseBoundaryNotFoundDefect()" [] s k else EpilogueIs W h n self p.sep s k
  after c := W.attr "_cur" self; after t := W.call "_.get(_, _)" [c, W.s "content-transfer-encoding", W.s "8bit"]; after t := W.text t; after t := W.call "_.lower()" [W.str t];
  OneOf W h t ["7bit", "8bit", "binary"] s fun b s => if b = false then NoteCurIs W h self "errors.InvalidMultipartContentTransferEncodingDefect()" [] s parts else parts s
theorem multiBody_is {h : O → U → Prop} {n : Nat} {x : O} {s : U} {k : Unit → U → Prop} : Tries (multiBody W n x s) k h ↔ MultiBodyIs W h n x s (k ()) := by
  part_e multiBody MultiBodyIs [noteCur_is, allLines_is, setLines_is, partsLoop_is, noStart_is, epilogue_is]
/-- A generator that parses one message from the input, up to its end or its false end. A new message is made; the lines of its headers go to `_parse_headers`. What follows depends on the current message: with `_headersonly`, all is the payload; then message/delivery-status; for any other message/*, one more message is parsed and taken off the stack; then multipart/*;
for any other type all lines are the payload. -/
def ParsegenIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let isMain (t : String) (s : U) (k : Bool → U → Prop) : Prop := after c := W.attr "_cur" self; after m := W.call "_.get_content_maintype()" [c]; Go h (W.test "_ == _" [m, W.s t]) s k
  then! W.call "_._new_message()" [self]; HeadLinesIs W h n self s fun l s => then! W.call "_._parse_headers(_)" [self, W.lst l]; after x := W.attr "_headersonly" self; after b := W.truth x; if b = true then RestRawIs W h n self s (k ()) else
  after c := W.attr "_cur" self; after t := W.call "_.get_content_type()" [c]; after b := W.test "_ == _" [t, W.s "message/delivery-status"]; if b = true then StatusBlocksIs W h n self s (k ()) else
  with b := (isMain) "message"; if b = true then RunPartIs W h n self s fun s => then! W.call "_._pop_message()" [self]; gives () else
  with b := (isMain) "multipart"; if b = true then MultiBodyIs W h n self s (k ()) else AllLinesIs W h n self [] s fun l s => SetLinesIs W h self l s (k ())
theorem parsegen_only (n : Nat) : Only (fun a s R => ParsegenIs W n a s (Ret R) (Err R)) (parsegen W n) := by
  same_e parsegen ParsegenIs [headLines_is, restRaw_is, statusBlocks_is, runPart_is, multiBody_is, allLines_is, setLines_is]
/-- The lines of the header go to `header_source_parse` of the policy, and what that gives, item by item, to `set_raw` of the current message. -/
abbrev StoreHeaderIs (h : O → U → Prop) (self : O) (value : List O) (s : U) (k : U → Prop) : Prop := after c := W.attr "_cur" self; after p := W.attr "policy" self; after v := W.call "_.header_source_parse(_)" [p, W.lst value]; then! W.call "_.set_raw(*_)" [c, v]; k s
theorem storeHeader_is {h : O → U → Prop} {x : O} {l : List O} {s : U} {k : Unit → U → Prop} : Tries (storeHeader W x l s) k h ↔ StoreHeaderIs W h x l s (k ()) := by part_e storeHeader StoreHeaderIs []
/-- One line. If its first character is a blank or a tab, it is a line more of the header that is open; without one, a FirstHeaderLineIsContinuationDefect with the line, which is dropped. Any other line ends the open header, which is stored. A line `From ` is the envelope if it is the first (without its line end, by `set_unixfrom`); if it is the last, it is put back to the input and all
ends; else it is a MisplacedEnvelopeHeaderDefect, and dropped. A line with `:` at its start is an InvalidHeaderDefect, and dropped; without any `:` it is an AssertionError with the text `_parse_headers fed line with no : and no leading WS`; else what is before the `:` is the name of the open header. -/
def HeaderLineIs (h : O → U → Prop) (self : O) (m : Nat) (name : O) (value : List O) (line : O) (i : Nat) (s : U) (k : (O × List O) ⊕ Option (O × List O) → U → Prop) : Prop :=
  let start (name : O) (value : List O) (s : U) : Prop :=
    ask b := "_.startswith(_)" [line, W.s "From "]; if b = true then
      let from_ (x : O) (s : U) : Prop := after c := W.attr "_cur" self; then! W.call "_.set_unixfrom(_)" [c, x]; gives (.inl (name, value))
      if i = 0 then after mo := W.call "NLCRE_eol.search(_)" [line]; after b := W.truth mo; if b = true then CutEndIs W h line mo s from_ else from_ line s else
      if i + 1 = m then after x := W.attr "_input" self; then! W.call "_.unreadline(_)" [x, line]; gives (.inr none) else NoteCurIs W h self "errors.MisplacedEnvelopeHeaderDefect(_)" [line] s fun s => gives (.inl (name, value))
    else after j := W.num "_.find(_)" [line, W.s ":"]; if j = 0 then NoteCurIs W h self "errors.InvalidHeaderDefect(_)" [W.s "Missing header name."] s fun s => gives (.inl (name, value)) else
      if j < 0 then raises "AssertionError" (cs "_parse_headers fed line with no : and no leading WS") else after x := W.call "_[:_]" [line, W.int j]; gives (.inl (x, [line]))
  after c := W.call "_[_]" [line, W.int 0]; after b := W.test "_ in _" [c, W.s " \t"]; if b = true then
    after b := W.truth name; if b = false then NoteCurIs W h self "errors.FirstHeaderLineIsContinuationDefect(_)" [line] s fun s => gives (.inl (name, value)) else gives (.inl (name, value ++ [line]))
  else after b := W.truth name; if b = true then StoreHeaderIs W h self value s fun s => start (W.s "") [] s else start name value s
theorem headerLine_is {h : O → U → Prop} {x : O} {m : Nat} {a : O} {v : List O} {l : O} {i : Nat} {s : U} {k : (O × List O) ⊕ Option (O × List O) → U → Prop} : Tries (headerLine W x m a v l i s) k h ↔ HeaderLineIs W h x m a v l i s k := by
  part_e headerLine HeaderLineIs [noteCur_is, storeHeader_is, cutEnd_is]
/-- The lines are read in their order, each as said below, with no header open at the start. If one ends the reading, that is all; else the header that is still open is stored. -/
def ParseHeadersIs (a : O × List O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  EachE (fun (v : O × List O) (x : O × Nat) s k => HeaderLineIs W h a.1 a.2.length v.1 v.2 x.1 x.2 s k) some a.2.zipIdx (W.s "", []) s fun r s =>
  if r.isNone = true then gives () else after b := W.truth (r.getD (W.s "", [])).1; if b = true then StoreHeaderIs W h a.1 (r.getD (W.s "", [])).2 s (k ()) else gives ()
theorem parseHeaders_only : Only (fun a s R => ParseHeadersIs W a s (Ret R) (Err R)) (parseHeaders W) := by same_e parseHeaders ParseHeadersIs [headerLine_is, storeHeader_is]
/-- `feed` of FeedParser with the data decoded as ascii with surrogateescape -/
def BytesFeedIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after t := W.call "_.decode(_, _)" [a.2, W.s "ascii", W.s "surrogateescape"]; then! W.call "super().feed(_)" [a.1, t]; gives ()
theorem bytesFeed_only : Only (fun a s R => BytesFeedIs W a s (Ret R) (Err R)) (bytesFeed W) := by same_e bytesFeed BytesFeedIs []
end
end PyLean.CoreLibs.EmailMod
