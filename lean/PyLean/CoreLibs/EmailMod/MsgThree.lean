import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/message.py:991-1217, CPython 3.15.2: MIMEPart and EmailMessage. `*args` is the list of the arguments and `**kw` that of the names and values. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/email/message.py:991-995 -/
def partInit : O × Option O → M U O Unit := fun (self, policy) => do
  let policy ← if W.isNone (policy.getD W.none) = true then do
      do_ W "from email.policy import default" []
      pure (W.glob "default")
    else pure (policy.getD W.none)
  do_ W "super().__init__(_)" [self, policy]
/-- Lib/email/message.py:998-1012 -/
def partString : O × Option O × Option O × Option O → M U O O := fun (self, unixfrom, len, policy) => do
  let policy ← if W.isNone (policy.getD W.none) = true then W.attr "policy" self else pure (policy.getD W.none)
  let len ← if W.isNone (len.getD W.none) = true then W.attr "max_line_length" policy else pure (len.getD W.none)
  W.call "super().as_string(_, _, _)" [self, unixfrom.getD (W.bool false), len, policy]
/-- Lib/email/message.py:1014-1015 -/
def partStr : O → M U O O := fun self => do W.call "_.as_string(policy=_)" [self, ← W.call "_.clone(utf8=_)" [← W.attr "policy" self, W.bool true]]
/-- Lib/email/message.py:1017-1019 -/
def isAttachment : O → M U O O := fun self => do
  let c ← W.call "_.get(_)" [self, W.s "content-disposition"]
  if W.isNone c = true then return W.bool false else W.call "_ == _" [← W.attr "content_disposition" c, W.s "attachment"]
/-- `part.get_content_type().split('/')` into two -/
def typePair (part : O) : M U O (O × O) := do W.pair (← W.call "_.split(_)" [← W.call "_.get_content_type()" [part], W.s "/"])
/-- `yield (preferencelist.index(x), part)` -/
def yieldPrio (prefs x part : O) : M U O Unit := do do_ W "yield _" [W.tup [← W.call "_.index(_)" [prefs, x], part]]
/-- `yield from self._find_body(part, preferencelist)` -/
def findIn (self part prefs : O) : M U O Unit := do do_ W "yield from _" [← W.call "_._find_body(_, _)" [self, part, prefs]]
/-- The root of a multipart/related, or None, Lib/email/message.py:1037-1046 -/
def rootOf (n : Nat) (part : O) : M U O O := do
  let start ← W.call "_.get_param(_)" [part, W.s "start"]
  let c ← if (← W.truth start) = true then
      overE W n (← W.call "_.iter_parts()" [part]) () (fun _ p => do
        if (← W.test "_ == _" [← idx W p (W.s "content-id"), start]) = true then return .inr p else return .inl ()) fun _ => W.none
    else pure W.none
  if W.isNone c = false then return c else
  let l ← W.call "_.get_payload()" [part]
  if (← W.truth l) = true then idx W l (W.int 0) else return W.none
/-- Lib/email/message.py:1021-1048, a generator -/
def findBody (n : Nat) : O × O × O → M U O Unit := fun (self, part, prefs) => do
  if (← asks W "_.is_attachment()" [part]) = true then return ()
  let (main, sub) ← typePair W part
  if (← W.test "_ == _" [main, W.s "text"]) = true then
    if (← isIn W sub prefs) = true then yieldPrio W prefs sub part
  else
    let multi ← if (← W.test "_ != _" [main, W.s "multipart"]) = true then pure false else asks W "_.is_multipart()" [part]
    if multi = false then return ()
    if (← W.test "_ != _" [sub, W.s "related"]) = true then over W n (← W.call "_.iter_parts()" [part]) () fun _ p => findIn W self p prefs
    else
      if (← isIn W (W.s "related") prefs) = true then yieldPrio W prefs (W.s "related") part
      let c ← rootOf W n part
      if W.isNone c = false then findIn W self c prefs
/-- The default of `preferencelist` -/
def allPrefs : O := W.tup [W.s "related", W.s "html", W.s "plain"]
/-- Lib/email/message.py:1050-1068 -/
def getBody (n : Nat) : O × Option O → M U O O := fun (self, prefs) => do
  let prefs := prefs.getD (allPrefs W)
  let best := W.int (← W.num "len(_)" [prefs])
  overEP W n (← W.call "_._find_body(_, _)" [self, self, prefs]) (best, W.none) (fun (best, body) (prio, part) => do
    if (← W.test "_ < _" [prio, best]) = false then return .inl (best, body)
    if (← W.test "_ == _" [prio, W.int 0]) = true then return .inr part else return .inl (prio, part)) fun b => b.2
/-- The attachments of a multipart/related: all parts but the root, Lib/email/message.py:1102-1116 -/
def relatedRest (n : Nat) (self parts : O) : M U O Unit := do
  let start ← W.call "_.get_param(_)" [self, W.s "start"]
  let (found, l) ← if (← W.truth start) = true then
      over W n parts (false, []) fun (found, l) p => do
        if (← W.test "_ == _" [← W.call "_.get(_)" [p, W.s "content-id"], start]) = true then return (true, l) else return (found, l ++ [p])
    else pure (false, [])
  if found = true then do_ W "yield from _" [W.lst l]
  else
    do_ W "_.pop(_)" [parts, W.int 0]
    do_ W "yield from _" [parts]
/-- Is it the first of a type that a body can have, and no attachment? Lib/email/message.py:1123-1124 -/
def isBody (self part main sub : O) (seen : List O) : M U O Bool :=
  andB (do isIn W (W.tup [main, sub]) (← W.attr "_body_types" self)) (andB (do let b ← asks W "_.is_attachment()" [part]; pure !b) (do let b ← inList W sub seen; pure !b))
/-- Lib/email/message.py:1074-1127, a generator -/
def iterAttachments (n : Nat) : O → M U O Unit := fun self => do
  let (main, sub) ← typePair W self
  if (← orB (W.test "_ != _" [main, W.s "multipart"]) (W.test "_ == _" [sub, W.s "alternative"])) = true then return ()
  let payload ← W.call "_.get_payload()" [self]
  match ← tryX (do return some (← W.call "_.copy()" [payload])) (on W "AttributeError" fun _ => return none) with
  | none => return ()
  | some parts =>
    if (← andB (W.test "_ == _" [main, W.s "multipart"]) (W.test "_ == _" [sub, W.s "related"])) = true then relatedRest W n self parts
    else
      let _ ← over W n parts [] fun seen p => do
        let (main, sub) ← typePair W p
        if (← isBody W self p main sub seen) = true then return seen ++ [sub]
        else
          do_ W "yield _" [p]
          return seen
/-- Lib/email/message.py:1129-1135, a generator -/
def iterParts : O → M U O Unit := fun self => do
  if (← asks W "_.is_multipart()" [self]) = true then do_ W "yield from _" [← W.call "_.get_payload()" [self]]
structure CallArgs (O : Type) where
  self : O
  args : List O
  kw : List (O × O)
/-- `content_manager`, or that of the policy, Lib/email/message.py:1138-1139 and 1143-1144 -/
def managerOr (self : O) (cm : Option O) : M U O O := do
  if W.isNone (cm.getD W.none) = true then W.attr "content_manager" (← W.attr "policy" self) else return cm.getD W.none
/-- Lib/email/message.py:1137-1140 -/
def partGetContent : CallArgs O × Option O → M U O O := fun (a, cm) => do W.call "_.get_content(_, *_, **_)" [← managerOr W a.self cm, a.self, W.tup a.args, kwOf W a.kw]
/-- Lib/email/message.py:1142-1145 -/
def partSetContent : CallArgs O × Option O → M U O Unit := fun (a, cm) => do do_ W "_.set_content(_, *_, **_)" [← managerOr W a.self cm, a.self, W.tup a.args, kwOf W a.kw]
/-- `type(self)(policy=self.policy)` -/
def sameKind (self : O) : M U O O := do
  let c ← W.call "type(_)" [self]
  W.call "_(policy=_)" [c, ← W.attr "policy" self]
/-- `name.lower().startswith('content-')` -/
def isContent (name : O) : M U O Bool := do asks W "_.startswith(_)" [← W.call "_.lower()" [name], W.s "content-"]
/-- Lib/email/message.py:1147-1172 -/
def makeMultipart (n : Nat) : O × O × O × O → M U O Unit := fun (self, sub, bad, boundary) => do
  if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [self], W.s "multipart"]) = true then
    let old ← W.call "_.get_content_subtype()" [self]
    if (← isIn W old (← add W bad (W.tup [sub]))) = true then failO W "ValueError" (← W.call "_.format(_, _)" [W.s "Cannot convert {} to {}", old, sub])
  let (keep, part) ← overP W n (← W.attr "_headers" self) ([], []) fun (keep, part) (name, value) => do
    if (← isContent W name) = true then return (keep, part ++ [W.tup [name, value]]) else return (keep ++ [W.tup [name, value]], part)
  if part.isEmpty = false then
    let p ← sameKind W self
    W.setattr "_headers" p (W.lst part)
    W.setattr "_payload" p (← W.attr "_payload" self)
    W.setattr "_payload" self (W.lst [p])
  else W.setattr "_payload" self (W.lst [])
  W.setattr "_headers" self (W.lst keep)
  putItem W self (W.s "Content-Type") (← add W (W.s "multipart/") sub)
  if W.isNone boundary = false then do_ W "_.set_param(_, _)" [self, W.s "boundary", boundary]
/-- make_related, make_alternative and make_mixed, Lib/email/message.py:1174-1175, 1177-1178 and 1180-1181 -/
def makeKind (sub : String) (bad : List String) : O × Option O → M U O Unit := fun (self, boundary) => do
  do_ W "_._make_multipart(_, _, _)" [self, W.s sub, W.tup (bad.map W.s), boundary.getD W.none]
/-- Lib/email/message.py:1183-1191 -/
def addMultipart : CallArgs O × O × Option O → M U O Unit := fun (a, sub, disp) => do
  let disp := disp.getD W.none
  if (← orB (do W.test "_ != _" [← W.call "_.get_content_maintype()" [a.self], W.s "multipart"]) (do W.test "_ != _" [← W.call "_.get_content_subtype()" [a.self], sub])) = true then
    do_ W "_()" [← W.call "getattr(_, _)" [a.self, ← add W (W.s "make_") sub]]
  let part ← sameKind W a.self
  do_ W "_.set_content(*_, **_)" [part, W.tup a.args, kwOf W a.kw]
  if (← andB (W.truth disp) (do let b ← isIn W (W.s "content-disposition") part; pure !b)) = true then putItem W part (W.s "Content-Disposition") disp
  do_ W "_.attach(_)" [a.self, part]
/-- add_related and add_attachment, Lib/email/message.py:1193-1194 and 1199-1200 -/
def addKind (sub disp : String) : CallArgs O → M U O Unit := fun a => do_ W "_._add_multipart(_, *_, _disp=_, **_)" [a.self, W.s sub, W.tup a.args, W.s disp, kwOf W a.kw]
/-- Lib/email/message.py:1196-1197 -/
def addAlternative : CallArgs O → M U O Unit := fun a => do_ W "_._add_multipart(_, *_, **_)" [a.self, W.s "alternative", W.tup a.args, kwOf W a.kw]
/-- Lib/email/message.py:1202-1204 -/
def clearAll : O → M U O Unit := fun self => do
  W.setattr "_headers" self (W.lst [])
  W.setattr "_payload" self W.none
/-- Lib/email/message.py:1206-1209 -/
def clearContent (n : Nat) : O → M U O Unit := fun self => do
  let l ← overP W n (← W.attr "_headers" self) [] fun l (name, v) => do if (← isContent W name) = true then return l else return l ++ [W.tup [name, v]]
  W.setattr "_headers" self (W.lst l)
  W.setattr "_payload" self W.none
/-- Lib/email/message.py:1214-1217 -/
def emailSetContent : CallArgs O → M U O Unit := fun a => do
  do_ W "super().set_content(*_, **_)" [a.self, W.tup a.args, kwOf W a.kw]
  if (← isIn W (W.s "MIME-Version") a.self) = false then putItem W a.self (W.s "MIME-Version") (W.s "1.0")
end
end PyLean.CoreLibs.EmailMod
