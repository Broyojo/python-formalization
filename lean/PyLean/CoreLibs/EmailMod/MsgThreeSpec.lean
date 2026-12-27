import PyLean.CoreLibs.EmailMod.MsgThree

/-! What MIMEPart and EmailMessage of Lib/email/message.py:991-1217 do: every step in its order, and the outcome. Each statement holds for only one function. -/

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

/-- The policy, or `email.policy.default`, imported now, if it is None or left out, goes to `__init__` of Message. -/
def PartInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  if W.isNone (a.2.getD W.none) = true then then! W.call "from email.policy import default" []; then! W.call "super().__init__(_)" [a.1, W.glob "default"]; gives () else then! W.call "super().__init__(_)" [a.1, a.2.getD W.none]; gives ()
theorem partInit_only : Only (fun a s R => PartInitIs W a s (Ret R) (Err R)) (partInit W) := by same_e partInit PartInitIs []
/-- `as_string` of Message with `unixfrom` (False if left out), the length, and the policy: that of the message if it is None or left out. A length that is None or left out is the `max_line_length` of that policy, not 0. -/
def PartStringIs (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let call (p l : O) (s : U) : Prop := Go h (W.call "super().as_string(_, _, _)" [a.1, a.2.1.getD (W.bool false), l, p]) s k
  let len (p : O) (s : U) : Prop := if W.isNone (a.2.2.1.getD W.none) = true then after l := W.attr "max_line_length" p; call p l s else call p (a.2.2.1.getD W.none) s
  if W.isNone (a.2.2.2.getD W.none) = true then after p := W.attr "policy" a.1; len p s else len (a.2.2.2.getD W.none) s
theorem partString_only : Only (fun a s R => PartStringIs W a s (Ret R) (Err R)) (partString W) := by same_e partString PartStringIs []
/-- `as_string` of the object with a clone of its policy where `utf8` is True -/
def PartStrIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after p := W.attr "policy" self; after p := W.call "_.clone(utf8=_)" [p, W.bool true]; Go h (W.call "_.as_string(policy=_)" [self, p]) s k
theorem partStr_only : Only (fun a s R => PartStrIs W a s (Ret R) (Err R)) (partStr W) := by same_e partStr PartStrIs []
/-- False without a header content-disposition; else what `content_disposition == 'attachment'` of the header gives -/
def IsAttachmentIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after c := W.call "_.get(_)" [self, W.s "content-disposition"]; if W.isNone c = true then gives (W.bool false) else after d := W.attr "content_disposition" c; Go h (W.call "_ == _" [d, W.s "attachment"]) s k
theorem isAttachment_only : Only (fun a s R => IsAttachmentIs W a s (Ret R) (Err R)) (isAttachment W) := by same_e isAttachment IsAttachmentIs []
/-- The two parts of the content type -/
abbrev TypePairIs (h : O → U → Prop) (part : O) (s : U) (k : O × O → U → Prop) : Prop := after t := W.call "_.get_content_type()" [part]; after l := W.call "_.split(_)" [t, W.s "/"]; Go h (W.pair l) s k
theorem typePair_is {h : O → U → Prop} {p : O} {s : U} {k : O × O → U → Prop} : Tries (typePair W p s) k h ↔ TypePairIs W h p s k := by part_e typePair TypePairIs []
abbrev YieldPrioIs (h : O → U → Prop) (prefs x part : O) (s : U) (k : Unit → U → Prop) : Prop := after i := W.call "_.index(_)" [prefs, x]; then! W.call "yield _" [W.tup [i, part]]; gives ()
theorem yieldPrio_is {h : O → U → Prop} {p x q : O} {s : U} {k : Unit → U → Prop} : Tries (yieldPrio W p x q s) k h ↔ YieldPrioIs W h p x q s k := by part_e yieldPrio YieldPrioIs []
abbrev FindInIs (h : O → U → Prop) (self part prefs : O) (s : U) (k : Unit → U → Prop) : Prop := after g := W.call "_._find_body(_, _)" [self, part, prefs]; then! W.call "yield from _" [g]; gives ()
theorem findIn_is {h : O → U → Prop} {x p q : O} {s : U} {k : Unit → U → Prop} : Tries (findIn W x p q s) k h ↔ FindInIs W h x p q s k := by part_e findIn FindInIs []
/-- The root of a multipart/related: the first part whose content-id is equal to the parameter `start`, if that is true; without it, the first item of the payload, or None if the payload is empty -/
def RootOfIs (h : O → U → Prop) (n : Nat) (part : O) (s : U) (k : O → U → Prop) : Prop :=
  let orFirst (c : O) (s : U) : Prop := if W.isNone c = false then gives c else after l := W.call "_.get_payload()" [part]; after b := W.truth l; if b = true then Go h (W.call "_[_]" [l, W.int 0]) s k else gives W.none
  after t := W.call "_.get_param(_)" [part, W.s "start"]; after b := W.truth t; if b = true then
    after l := W.call "_.iter_parts()" [part]; OverE W h n l () (fun _ p s k => after i := W.call "_[_]" [p, W.s "content-id"]; after b := W.test "_ == _" [i, t]; if b = true then gives (.inr p) else gives (.inl ())) (fun _ => W.none) s orFirst
  else orFirst W.none s
theorem rootOf_is {h : O → U → Prop} {n : Nat} {p : O} {s : U} {k : O → U → Prop} : Tries (rootOf W n p s) k h ↔ RootOfIs W h n p s k := by part_e rootOf RootOfIs [W.isNone_none]
/-- A generator of (place in the list, part). Nothing for an attachment. A text part is given if its subtype is in the list. Nothing for any other part that is no multipart. For a multipart that is not related, all that is found in each of its parts, in order. A multipart/related is given itself if `related` is in the list; and then all that is
found in its root alone, which is said below. -/
def FindBodyIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "_.is_attachment()" [a.2.1]; if b = true then gives () else with p := (TypePairIs W h) a.2.1;
  after b := W.test "_ == _" [p.1, W.s "text"]; if b = true then (after b := W.test "_ in _" [p.2, a.2.2]; if b = true then YieldPrioIs W h a.2.2 p.2 a.2.1 s k else gives ()) else
  let multi (s : U) : Prop :=
    after b := W.test "_ != _" [p.2, W.s "related"]; if b = true then after l := W.call "_.iter_parts()" [a.2.1]; Over W h n l () (fun _ q s k => FindInIs W h a.1 q a.2.2 s k) s k else
    let root (s : U) : Prop := RootOfIs W h n a.2.1 s fun c s => if W.isNone c = false then FindInIs W h a.1 c a.2.2 s k else gives ()
    after b := W.test "_ in _" [W.s "related", a.2.2]; if b = true then YieldPrioIs W h a.2.2 (W.s "related") a.2.1 s fun _ s => root s else root s
  after b := W.test "_ != _" [p.1, W.s "multipart"]; if b = true then gives () else ask b := "_.is_multipart()" [a.2.1]; if b = false then gives () else multi s
theorem findBody_only (n : Nat) : Only (fun a s R => FindBodyIs W n a s (Ret R) (Err R)) (findBody W n) := by same_e findBody FindBodyIs [typePair_is, yieldPrio_is, findIn_is, rootOf_is]
/-- Of what `_find_body` finds in the message, the part with the smallest place in the list (related, html, plain if it is left out); of two with the same place the first. The search ends at a part with the place 0. None if nothing is found. -/
def GetBodyIs (n : Nat) (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let prefs := a.2.getD (W.tup [W.s "related", W.s "html", W.s "plain"])
  after m := W.num "len(_)" [prefs]; after g := W.call "_._find_body(_, _)" [a.1, a.1, prefs];
  OverEP W h n g (W.int m, W.none) (fun v p s k => after b := W.test "_ < _" [p.1, v.1]; if b = false then gives (.inl (v.1, v.2)) else after b := W.test "_ == _" [p.1, W.int 0]; if b = true then gives (.inr p.2) else gives (.inl (p.1, p.2))) (fun v => v.2) s k
theorem getBody_only (n : Nat) : Only (fun a s R => GetBodyIs W n a s (Ret R) (Err R)) (getBody W n) := by same_e getBody GetBodyIs [allPrefs]
/-- All parts but the root, in order. If the parameter `start` is true and there are parts with it as content-id, those are left out. If not, the first part is taken off the copy of the list, which is an IndexError where it is empty, and the rest is given. -/
def RelatedRestIs (h : O → U → Prop) (n : Nat) (self parts : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let last (found : Bool) (l : List O) (s : U) : Prop := if found = true then then! W.call "yield from _" [W.lst l]; gives () else then! W.call "_.pop(_)" [parts, W.int 0]; then! W.call "yield from _" [parts]; gives ()
  after t := W.call "_.get_param(_)" [self, W.s "start"]; after b := W.truth t; if b = true then
    Over W h n parts (false, []) (fun r p s k => after i := W.call "_.get(_)" [p, W.s "content-id"]; after b := W.test "_ == _" [i, t]; if b = true then gives (true, r.2) else gives (r.1, r.2 ++ [p])) s fun r s => last r.1 r.2 s
  else last false [] s
theorem relatedRest_is {h : O → U → Prop} {n : Nat} {x p : O} {s : U} {k : Unit → U → Prop} : Tries (relatedRest W n x p s) k h ↔ RelatedRestIs W h n x p s k := by part_e relatedRest RelatedRestIs []
/-- The pair of the types is one of `_body_types`, the part is no attachment, and its subtype is not yet in `seen` -/
def IsBodyIs (h : O → U → Prop) (self part main sub : O) (seen : List O) (s : U) (k : Bool → U → Prop) : Prop :=
  after t := W.attr "_body_types" self; after b := W.test "_ in _" [W.tup [main, sub], t]; if b = true then
    (ask b := "_.is_attachment()" [part]; if b = false then InList W h sub seen s fun b s => gives (!b) else gives false) else gives false
theorem isBody_is {h : O → U → Prop} {x p a b : O} {l : List O} {s : U} {k : Bool → U → Prop} : Tries (isBody W x p a b l s) k h ↔ IsBodyIs W h x p a b l s k := by part_e isBody IsBodyIs [Bool.not_eq_true']
/-- A generator. Nothing for a message that is no multipart, or is multipart/alternative, or whose payload has no `copy` (an AttributeError). The parts are those of a copy of the payload. For multipart/related, what is said below. For any other multipart, each part in order but the first of each subtype that is a body: its types are in `_body_types` and
it is no attachment. -/
def IterAttachmentsIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  with t := (TypePairIs W h) self;
  let main (s : U) : Prop := after p := W.call "_.get_payload()" [self]; Go (Exc W "AttributeError" (fun _ s => gives ()) h) (W.call "_.copy()" [p]) s fun parts s =>
    let others (s : U) : Prop := Over W h n parts [] (fun seen p s k => with t := (TypePairIs W h) p; IsBodyIs W h self p t.1 t.2 seen s fun b s =>
      if b = true then gives (seen ++ [t.2]) else then! W.call "yield _" [p]; gives seen) s fun _ s => gives ()
    after b := W.test "_ == _" [t.1, W.s "multipart"]; if b = true then (after b := W.test "_ == _" [t.2, W.s "related"]; if b = true then RelatedRestIs W h n self parts s k else others s) else others s
  after b := W.test "_ != _" [t.1, W.s "multipart"]; if b = true then gives () else after b := W.test "_ == _" [t.2, W.s "alternative"]; if b = true then gives () else main s
theorem iterAttachments_only (n : Nat) : Only (fun a s R => IterAttachmentsIs W n a s (Ret R) (Err R)) (iterAttachments W n) := by
  same_e iterAttachments IterAttachmentsIs [typePair_is, relatedRest_is, isBody_is]
/-- A generator of what `get_payload()` gives, if `is_multipart()` is true; nothing if not -/
def IterPartsIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := ask b := "_.is_multipart()" [self]; if b = true then after p := W.call "_.get_payload()" [self]; then! W.call "yield from _" [p]; gives () else gives ()
theorem iterParts_only : Only (fun a s R => IterPartsIs W a s (Ret R) (Err R)) (iterParts W) := by same_e iterParts IterPartsIs []
/-- The content manager that is given, or that of the policy if it is None or left out -/
def ManagerOrIs (h : O → U → Prop) (self : O) (cm : Option O) (s : U) (k : O → U → Prop) : Prop := if W.isNone (cm.getD W.none) = true then after p := W.attr "policy" self; Go h (W.attr "content_manager" p) s k else gives (cm.getD W.none)
theorem managerOr_is {h : O → U → Prop} {x : O} {c : Option O} {s : U} {k : O → U → Prop} : Tries (managerOr W x c s) k h ↔ ManagerOrIs W h x c s k := by part_e managerOr ManagerOrIs []
/-- `get_content` of the content manager with the message and all arguments and keywords as they are -/
def PartGetContentIs (a : CallArgs O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := with m := (ManagerOrIs W h a.1.self) a.2; Go h (W.call "_.get_content(_, *_, **_)" [m, a.1.self, W.tup a.1.args, W.clo "dict" (a.1.kw.map fun p => W.tup [p.1, p.2])]) s k
theorem partGetContent_only : Only (fun a s R => PartGetContentIs W a s (Ret R) (Err R)) (partGetContent W) := by same_e partGetContent PartGetContentIs [managerOr_is, kwOf]
/-- `set_content` of the content manager with the message and all arguments and keywords as they are; its value is not used. -/
def PartSetContentIs (a : CallArgs O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := with m := (ManagerOrIs W h a.1.self) a.2; then! W.call "_.set_content(_, *_, **_)" [m, a.1.self, W.tup a.1.args, W.clo "dict" (a.1.kw.map fun p => W.tup [p.1, p.2])]; gives ()
theorem partSetContent_only : Only (fun a s R => PartSetContentIs W a s (Ret R) (Err R)) (partSetContent W) := by same_e partSetContent PartSetContentIs [managerOr_is, kwOf]
/-- A new object of the type of `self`, called with its policy -/
abbrev SameKindIs (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop := after c := W.call "type(_)" [self]; after p := W.attr "policy" self; Go h (W.call "_(policy=_)" [c, p]) s k
theorem sameKind_is {h : O → U → Prop} {x : O} {s : U} {k : O → U → Prop} : Tries (sameKind W x s) k h ↔ SameKindIs W h x s k := by part_e sameKind SameKindIs []
/-- The name in lower case starts with `content-`. -/
abbrev IsContentIs (h : O → U → Prop) (name : O) (s : U) (k : Bool → U → Prop) : Prop := after l := W.call "_.lower()" [name]; Asks W h "_.startswith(_)" [l, W.s "content-"] s k
theorem isContent_is {h : O → U → Prop} {x : O} {s : U} {k : Bool → U → Prop} : Tries (isContent W x s) k h ↔ IsContentIs W h x s k := by part_e isContent IsContentIs []
/-- A message that is a multipart of the wanted subtype, or of one of `disallowed_subtypes`, is a ValueError, and nothing changes. The headers are parted in order into those whose name starts with `content-`, in any case, and the others. If there are any of the first, a new part of the same type and policy gets them and the payload, and is the only item of the new payload;
if there are none, the new payload is an empty list and the old one is lost. The message keeps the other headers, and gets Content-Type multipart/<subtype>, and the parameter boundary if it is not None. -/
def MakeMultipartIs (n : Nat) (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let last (keep : List O) (s : U) : Prop :=
    put "_headers" a.1 (W.lst keep); after t := W.call "_ + _" [W.s "multipart/", a.2.1]; then! W.call "_[_] = _" [a.1, W.s "Content-Type", t];
    if W.isNone a.2.2.2 = false then then! W.call "_.set_param(_, _)" [a.1, W.s "boundary", a.2.2.2]; gives () else gives ()
  let move (s : U) : Prop :=
    after hs := W.attr "_headers" a.1;
    OverP W h n hs ([], []) (fun r p s k => with b := (IsContentIs W h) p.1; if b = true then gives (r.1, r.2 ++ [W.tup [p.1, p.2]]) else gives (r.1 ++ [W.tup [p.1, p.2]], r.2)) s fun r s =>
    if r.2.isEmpty = false then (with p := (SameKindIs W h) a.1; put "_headers" p (W.lst r.2); after y := W.attr "_payload" a.1; put "_payload" p y; put "_payload" a.1 (W.lst [p]); last r.1 s) else put "_payload" a.1 (W.lst []); last r.1 s
  after t := W.call "_.get_content_maintype()" [a.1]; after b := W.test "_ == _" [t, W.s "multipart"]; if b = true then
    after old := W.call "_.get_content_subtype()" [a.1]; after bad := W.call "_ + _" [a.2.2.1, W.tup [a.2.1]]; after b := W.test "_ in _" [old, bad];
    if b = true then after m := W.call "_.format(_, _)" [W.s "Cannot convert {} to {}", old, a.2.1]; h (W.exc "ValueError" [m]) s else move s
  else move s
theorem makeMultipart_only (n : Nat) : Only (fun a s R => MakeMultipartIs W n a s (Ret R) (Err R)) (makeMultipart W n) := by same_e makeMultipart MakeMultipartIs [isContent_is, sameKind_is]
/-- `_make_multipart` with the subtype, the subtypes that it cannot be made of, and the boundary, None if it is left out: make_related is `related` and cannot be made of alternative or mixed, make_alternative is `alternative` and cannot be made of mixed, make_mixed is `mixed` and can be made of the others. -/
def MakeKindIs (sub : String) (bad : List String) (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_._make_multipart(_, _, _)" [a.1, W.s sub, W.tup (bad.map W.s), a.2.getD W.none]; gives ()
theorem makeRelated_only : Only (fun a s R => MakeKindIs W "related" ["alternative", "mixed"] a s (Ret R) (Err R)) (makeKind W "related" ["alternative", "mixed"]) := by same_e makeKind MakeKindIs []
theorem makeAlternative_only : Only (fun a s R => MakeKindIs W "alternative" ["mixed"] a s (Ret R) (Err R)) (makeKind W "alternative" ["mixed"]) := by same_e makeKind MakeKindIs []
theorem makeMixed_only : Only (fun a s R => MakeKindIs W "mixed" [] a s (Ret R) (Err R)) (makeKind W "mixed" []) := by same_e makeKind MakeKindIs []
/-- A message that is no multipart of the subtype is first made one by its method `make_<subtype>`. A new part of the same type and policy gets the content by `set_content` with all arguments and keywords. If `_disp` (None if left out) is true and the part has no content-disposition yet, it gets it. Then the part is attached. -/
def AddMultipartIs (a : CallArgs O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let disp := a.2.2.getD W.none
  let part (s : U) : Prop := with p := (SameKindIs W h) a.1.self; then! W.call "_.set_content(*_, **_)" [p, W.tup a.1.args, W.clo "dict" (a.1.kw.map fun p => W.tup [p.1, p.2])];
    let join (s : U) : Prop := then! W.call "_.attach(_)" [a.1.self, p]; gives ()
    after b := W.truth disp; if b = true then (after b := W.test "_ in _" [W.s "content-disposition", p]; if b = false then then! W.call "_[_] = _" [p, W.s "Content-Disposition", disp]; join s else join s) else join s
  let make (s : U) : Prop := after m := W.call "_ + _" [W.s "make_", a.2.1]; after f := W.call "getattr(_, _)" [a.1.self, m]; then! W.call "_()" [f]; part s
  after t := W.call "_.get_content_maintype()" [a.1.self]; after b := W.test "_ != _" [t, W.s "multipart"]; if b = true then make s else
  after t := W.call "_.get_content_subtype()" [a.1.self]; after b := W.test "_ != _" [t, a.2.1]; if b = true then make s else part s
theorem addMultipart_only : Only (fun a s R => AddMultipartIs W a s (Ret R) (Err R)) (addMultipart W) := by same_e addMultipart AddMultipartIs [sameKind_is, kwOf, Bool.not_eq_true']
/-- `_add_multipart` with the subtype, all arguments, the disposition and all keywords: add_related is `related` and `inline`, add_attachment `mixed` and `attachment`. -/
def AddKindIs (sub disp : String) (a : CallArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_._add_multipart(_, *_, _disp=_, **_)" [a.self, W.s sub, W.tup a.args, W.s disp, W.clo "dict" (a.kw.map fun p => W.tup [p.1, p.2])]; gives ()
theorem addRelated_only : Only (fun a s R => AddKindIs W "related" "inline" a s (Ret R) (Err R)) (addKind W "related" "inline") := by same_e addKind AddKindIs [kwOf]
theorem addAttachment_only : Only (fun a s R => AddKindIs W "mixed" "attachment" a s (Ret R) (Err R)) (addKind W "mixed" "attachment") := by same_e addKind AddKindIs [kwOf]
/-- `_add_multipart` with `alternative` and all arguments and keywords, without a disposition -/
def AddAlternativeIs (a : CallArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_._add_multipart(_, *_, **_)" [a.self, W.s "alternative", W.tup a.args, W.clo "dict" (a.kw.map fun p => W.tup [p.1, p.2])]; gives ()
theorem addAlternative_only : Only (fun a s R => AddAlternativeIs W a s (Ret R) (Err R)) (addAlternative W) := by same_e addAlternative AddAlternativeIs [kwOf]
/-- The headers become a new empty list, and then the payload None. Nothing else changes. -/
def ClearAllIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := put "_headers" self (W.lst []); put "_payload" self W.none; gives ()
theorem clearAll_only : Only (fun a s R => ClearAllIs W a s (Ret R) (Err R)) (clearAll W) := by same_e clearAll ClearAllIs []
/-- The headers become a new list, in the same order, of those whose name does not start with `content-`, in any case; then the payload becomes None. -/
def ClearContentIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after hs := W.attr "_headers" self; OverP W h n hs [] (fun r p s k => with b := (IsContentIs W h) p.1; if b = true then gives r else gives (r ++ [W.tup [p.1, p.2]])) s fun r s => put "_headers" self (W.lst r); put "_payload" self W.none; gives ()
theorem clearContent_only (n : Nat) : Only (fun a s R => ClearContentIs W n a s (Ret R) (Err R)) (clearContent W n) := by same_e clearContent ClearContentIs [isContent_is]
/-- `set_content` of MIMEPart with all arguments and keywords; then MIME-Version 1.0 is set if there is none. -/
def EmailSetContentIs (a : CallArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "super().set_content(*_, **_)" [a.self, W.tup a.args, W.clo "dict" (a.kw.map fun p => W.tup [p.1, p.2])]; after b := W.test "_ in _" [W.s "MIME-Version", a.self]; if b = false then then! W.call "_[_] = _" [a.self, W.s "MIME-Version", W.s "1.0"]; gives () else gives ()
theorem emailSetContent_only : Only (fun a s R => EmailSetContentIs W a s (Ret R) (Err R)) (emailSetContent W) := by same_e emailSetContent EmailSetContentIs [kwOf]
end
end PyLean.CoreLibs.EmailMod
