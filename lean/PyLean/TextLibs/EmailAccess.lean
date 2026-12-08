import PyLean.TextLibs.EmailParamsGen

/-!
The accessors of the token classes of `Lib/email/_header_value_parser.py`, CPython 3.15.2:
`TokenList.comments`/`contains_token_type`/`_pp`/`ppstr`/`pprint` (:162-201), the
`WhiteSpaceTokenList` and `Comment` overrides (:207-212, :307-309), `QuotedString.content` and
`quoted_value` (:250-264), the address classes (:311-570), `LocalPart` (:627-660),
`DomainLiteral` (:663-676), `Parameter.section_number` (:694-697), `MsgID.fold` (:878-880),
`MessageIDList.message_ids` (:894-895) and the `Terminal` methods (:903-978).

Python looks an attribute up on the class of the object, so every accessor below dispatches on
the class `c` of `Tok.node c ...` (not on its `token_type`, which `get_mailbox` overrides with
'invalid-mailbox' on a `Mailbox`), and a class without the attribute raises
`AttributeError("'<class>' object has no attribute '<name>'")` (`attrErr`). The type of each
accessor is fixed by the classes that define it: `local_part`, `domain`, `addr_spec`,
`display_name` are `None` or a `str` on every class that has them, `route` is `None` or a list of
those, `mailboxes` a list of tokens.

Scope: a `Tok` cannot hold an element that is not a token (the parser never appends one), so the
`!! invalid element` line of `TokenList._pp` (:190-192) is not reachable here; a terminal holds
no instance attributes other than `token_type` and `defects` (the module constant
`ListSeparator`'s `as_ew_allowed` is not read by anything modelled here); the recursion depth of
`str()`, `repr()` and the accessors on deeply nested comments is modelled in `EmailFrames.lean`
only for `Comment.__str__` and `Comment.content`.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `TypeError(msg)`. -/
def typeErr (m : String) : EExc := .decRaise "TypeError" (S m)

/-! ## `TokenList(*args, **kw)` -/

/-- An object handed to `list.__init__` as its iterable, over an abstract element type: what
`iter(x)` does (`TypeError("'<cls>' object is not iterable")` for a non-iterable, or what its
`__iter__` raises), what `PyObject_LengthHint(x, 8)` does (an exception other than `TypeError`
from `__len__` or `__length_hint__`), then each `next()` in order until `StopIteration`; a step
that raises ends the iteration with that exception and no later step is asked for. -/
structure PyIterable (α : Type) where
  getIter : EPy Unit
  hint : EPy Unit
  steps : List (EPy α)

/-- An exact `list` or `tuple`: `_list_extend` copies it without calling anything
(Objects/listobject.c:1488-1497). -/
def PyIterable.ofList {α : Type} (xs : List α) : PyIterable α := ⟨pure (), pure (), xs.map pure⟩

/-- The `for (;;)` loop of `list_extend_iter_lock_held` (Objects/listobject.c:1338-1359): append
each item; `StopIteration` ends it, any other exception is raised. -/
def drainSteps {α : Type} : List (EPy α) → EPy (List α)
  | [] => pure []
  | s :: ss => do
    let x ← s
    let xs ← drainSteps ss
    pure (x :: xs)

/-- `_list_extend(self, iterable)` on the fresh empty list (Objects/listobject.c:1478-1531), the
generic path `list_extend_iter_lock_held` (:1301-1359): `PyObject_GetIter` (:1303-1306), then
`PyObject_LengthHint` (:1310-1314), then the loop. -/
def listExtend {α : Type} (it : PyIterable α) : EPy (List α) := do
  it.getIter
  it.hint
  drainSteps it.steps

/-- `TokenList(*args, **kw)` for a subclass `TokenList` or one of its subclasses, none of which
defines `__new__`: `list`'s `tp_new` makes an empty list, then `TokenList.__init__` (:138-140)
calls `list.__init__(*args, **kw)` (Objects/clinic/listobject.c.h:411-434: keywords are refused
first, as the class's `tp_new` is `list`'s; then at most one positional argument;
`list___init___impl`, Objects/listobject.c:3544-3565, extends the list, whose `list_clear` finds
nothing on a fresh object) and only then sets `self.defects = []`. The result is the elements
and the instance's `defects`. Keyword names are listed, their values never read. -/
def tokenListInit {α : Type} (args : List (PyIterable α)) (kw : List String) :
    EPy (List α × List Defect) :=
  if !kw.isEmpty then throw (typeErr "list() takes no keyword arguments")
  else match args with
    | [] => pure ([], [])
    | [it] => do
      let xs ← listExtend it
      pure (xs, [])
    | _ => throw (typeErr s!"list expected at most 1 argument, got {args.length}")

/-! ## Terminals -/

/-- `Terminal.__new__(cls, value, token_type)`, :911-915, for a `str` value: `str.__new__`
keeps the text, then the instance gets the type and a fresh empty `defects` list. -/
def termNew (c : TC) (value : Str) (ty : String) : Tok := .term c value ty []

/-- `Terminal.__getnewargs__`, :947-948: `(str(self), self.token_type)`, where `str(self)` is
the class's `__str__` (`Tok.str`): the text, but `''` for an `EWWhiteSpaceTerminal`
(:977-978). -/
def termGetnewargs : Tok → Option (Str × String)
  | t@(.term _ _ ty _) => some (t.str, ty)
  | .node .. => none

/-- `copy.copy(t)` and `pickle.loads(pickle.dumps(t, p))` (p ≥ 2) of a terminal:
`object.__reduce_ex__` gives `copyreg.__newobj__(type(t), *t.__getnewargs__())` and the state
`t.__dict__` (`token_type`, `defects`); the copy is `Terminal.__new__(type(t), *args)` with
`__dict__.update(state)` (Lib/copy.py `_reconstruct`, Lib/copyreg.py `__newobj__`). -/
def termCopy (t : Tok) : Option Tok :=
  match t, termGetnewargs t with
  | .term c _ ty ds, some (s, ty') =>
    match termNew c s ty' with
    | .term c' s' _ _ => some (.term c' s' ty ds)
    | x => some x
  | _, _ => none

/-- `WhiteSpaceTerminal.startswith_fws` (:957-958, inherited by `EWWhiteSpaceTerminal`):
`self and self[0] in WSP`, which is `self` itself (an empty, falsy `str`: `.inl`) for an empty
text and otherwise a `bool` (`.inr`); `ValueTerminal.startswith_fws` (:967-968): `False`. It
reads the text the terminal is, not its `__str__`. -/
def termStartsFws : Tok → Option (Sum Tok Bool)
  | .term .val .. => some (.inr false)
  | t@(.term _ s _ _) =>
    match s with
    | [] => some (.inl t)
    | c :: _ => some (.inr (isWsp c))
  | .node .. => none

/-- Truthiness of a `startswith_fws` result: the empty `str` is false. -/
def fwsTruthy : Sum Tok Bool → Bool
  | .inl _ => false
  | .inr b => b

/-! ## Walking the tree -/

mutual
/-- Every token of the tree, the tree first, in preorder. -/
def Tok.sub : Tok → List Tok
  | t@(.term ..) => [t]
  | t@(.node _ _ ks _ _) => t :: subL ks
def subL : List Tok → List Tok
  | [] => []
  | k :: ks => k.sub ++ subL ks
end

/-- `self.token_type in token_types` for token types given as `str`: a `TokenList` whose type
is `None` (the model's "None") is in no list of strings. -/
def tyIn (tys : List String) : Tok → Bool
  | .term _ _ ty _ => tys.contains ty
  | .node _ ty _ _ _ => ty != "None" && tys.contains ty

mutual
/-- `contains_token_type(*token_types)`: `TokenList` (:169-175): its own type, then each
element in order; `Terminal` (:944-945): its own type. -/
def Tok.containsTy (tys : List String) : Tok → Bool
  | t@(.term ..) => tyIn tys t
  | t@(.node _ _ ks _ _) => if tyIn tys t then true else containsL tys ks
def containsL (tys : List String) : List Tok → Bool
  | [] => false
  | k :: ks => if k.containsTy tys then true else containsL tys ks
end

/-! ## Comments -/

/-- `x.content` for an element of type 'comment' of a `WhiteSpaceTokenList` (:212):
`Comment.content` (:303-305, `''.join(str(x) for x in self)`) and `QuotedString.content`
(:250-254, inherited by `BareQuotedString`: the `.value` of the first 'bare-quoted-string'
element, `None` without one); no other class has `content`. -/
def contentOf : Tok → EPy (Option Str)
  | .node .comment _ ks _ _ => pure (some (strs ks))
  | .node .quotedString _ ks _ _ | .node .bareQuotedString _ ks _ _ =>
    match ks.find? (·.ty == "bare-quoted-string") with
    | some x => some <$> x.value
    | none => pure none
  | t => throw (attrErr t.clsName "content")

/-- `[x.content for x in self if x.token_type=='comment']`, :212. -/
def wsComments : List Tok → EPy (List (Option Str))
  | [] => pure []
  | k :: ks =>
    if k.ty == "comment" then do
      let c ← contentOf k
      let r ← wsComments ks
      pure (c :: r)
    else wsComments ks

mutual
/-- `x.comments`: `Terminal.comments` (:941-942) `[]`; `Comment.comments` (:308-309)
`[self.content]`; `WhiteSpaceTokenList.comments` (:211-212, `CFWSList`) the contents of its
'comment' elements; `TokenList.comments` (:163-167) every element's comments, in order. -/
def Tok.comments : Tok → EPy (List (Option Str))
  | .term .. => pure []
  | .node .comment _ ks _ _ => pure [some (strs ks)]
  | .node .cfws _ ks _ _ => wsComments ks
  | .node _ _ ks _ _ => commentsL ks
def commentsL : List Tok → EPy (List (Option Str))
  | [] => pure []
  | k :: ks => do
    let a ← k.comments
    let b ← commentsL ks
    pure (a ++ b)
end

/-! ## `QuotedString` -/

/-- `QuotedString.quoted_value`, :257-264: `str()` of each 'bare-quoted-string' element (its
quoted form), `.value` of every other element. -/
def quotedValue (ks : List Tok) : EPy Str :=
  ks.foldlM (fun acc x => do
    let a ← if x.ty == "bare-quoted-string" then pure x.str else x.value
    pure (acc ++ a)) []

/-! ## `repr`, `_pp`, `ppstr`, `pprint` -/

def npPrefix : Str := S "the following ASCII non-printables found in header: "

/-- `repr(d)` of a defect (`BaseException.__repr__`): `Cls()` without arguments, `Cls(repr(arg))`
with one; `str(d)` is the argument (Lib/email/errors.py:40-43), except `NonPrintableDefect`
whose argument is the list its `__str__` (:104-106) formats after `npPrefix`. -/
def defectRepr (d : Defect) : Str :=
  if d.cls == "NonPrintableDefect" then S d.cls ++ [40] ++ d.msg.drop npPrefix.length ++ [41]
  else if d.msg.isEmpty then S d.cls ++ S "()"
  else S d.cls ++ [40] ++ unicodeRepr d.msg ++ [41]

/-- `'{}'.format(defects)`: `list.__repr__`. -/
def defectsRepr (ds : List Defect) : Str :=
  [91] ++ (S ", ").intercalate (ds.map defectRepr) ++ [93]

mutual
/-- `x._pp(indent)`: `TokenList._pp` (:186-201): `indent + 'Class/type('`, the elements' lines
four spaces deeper, `indent + ')'` with ' Defects: [...]' when there are any; `Terminal._pp`
(:927-934): one line `indent + 'Class/type(' + repr(text) + ')'`, with ' [...]' for defects. -/
def Tok.pp (indent : Str) : Tok → List Str
  | .term c s ty ds =>
    [indent ++ S c.name ++ [47] ++ S ty ++ [40] ++ unicodeRepr s ++ [41] ++
      (if ds.isEmpty then [] else [32] ++ defectsRepr ds)]
  | .node c ty ks ds _ =>
    (indent ++ S c.name ++ [47] ++ S ty ++ [40]) ::
      (ppL (indent ++ S "    ") ks ++
        [indent ++ [41] ++ (if ds.isEmpty then [] else S " Defects: " ++ defectsRepr ds)])
def ppL (indent : Str) : List Tok → List Str
  | [] => []
  | k :: ks => k.pp indent ++ ppL indent ks
end

/-- `TokenList.ppstr(indent)`, :183-184: the lines of `_pp` joined by newlines. -/
def ppstr (indent : Str) (t : Tok) : Str := [10].intercalate (t.pp indent)

/-- What `x.pprint()` writes to `sys.stdout`: `TokenList.pprint` (:180-181) prints
`ppstr(indent)`; `Terminal.pprint` (:920-921) prints `'Class/type'` only. -/
def pprintOut (indent : Str) : Tok → Str
  | .term c _ ty _ => S c.name ++ [47] ++ S ty ++ [10]
  | t@(.node ..) => ppstr indent t ++ [10]

/-! ## Mailboxes -/

mutual
/-- `x.mailboxes` (`all = false`) and `x.all_mailboxes` (`all = true`):
`AddressList` (:319-327) sums them over its 'address' elements; `Address` (:339-353): `[self[0]]`
for a 'mailbox', `[]` (`mailboxes`) or `[self[0]]` (`all_mailboxes`) for an 'invalid-mailbox',
else `self[0]`'s; `MailboxList` (:359-366) its 'mailbox' (and 'invalid-mailbox') elements;
`GroupList` (:373-383) `[]` when empty or `self[0]` is not a 'mailbox-list', else `self[0]`'s;
`Group` (:390-400) `[]` when `self[2]` is not a 'group-list', else `self[2]`'s. -/
def Tok.mbs (all : Bool) : Tok → EPy (List Tok)
  | .node .addressList _ ks _ _ => mbsAddrs all ks
  | .node .address _ ks _ _ =>
    match ks with
    | [] => throw listIndexError
    | k :: _ =>
      if k.ty == "mailbox" then pure [k]
      else if k.ty == "invalid-mailbox" then pure (if all then [k] else [])
      else k.mbs all
  | .node .mailboxList _ ks _ _ =>
    pure (ks.filter (fun x => x.ty == "mailbox" || (all && x.ty == "invalid-mailbox")))
  | .node .groupList _ ks _ _ =>
    match ks with
    | [] => pure []
    | k :: _ => if k.ty != "mailbox-list" then pure [] else k.mbs all
  | .node .group _ ks _ _ => mbsAt2 all ks
  | t => throw (attrErr t.clsName (if all then "all_mailboxes" else "mailboxes"))
/-- `sum((x.mailboxes for x in self if x.token_type=='address'), [])`. -/
def mbsAddrs (all : Bool) : List Tok → EPy (List Tok)
  | [] => pure []
  | k :: ks =>
    if k.ty == "address" then do
      let a ← k.mbs all
      let b ← mbsAddrs all ks
      pure (a ++ b)
    else mbsAddrs all ks
/-- `self[2]` of a `Group`. -/
def mbsAt2 (all : Bool) : List Tok → EPy (List Tok)
  | _ :: _ :: k :: _ => if k.ty != "group-list" then pure [] else k.mbs all
  | _ => throw listIndexError
end

/-- `AddressList.addresses`, :316-317. -/
def addressesOf (ks : List Tok) : List Tok := ks.filter (·.ty == "address")

/-! ## `display_name` -/

mutual
/-- `x.display_name`: `Address` (:335-337) `self[0]`'s for a 'group', else `None`; `Group`
(:403-404) `self[0]`'s; `NameAddr` (:412-415) `None` for one element, else `self[0]`'s;
`Mailbox` (:483-485) `self[0]`'s for a 'name-addr', else `None`; `InvalidMailbox` (:510-511)
`None`; `DisplayName.display_name` (:585-601, `displayName`). -/
def Tok.dispName : Tok → EPy (Option Str)
  | .node .address _ ks _ _ => dnFirst true "group" ks
  | .node .group _ ks _ _ => dnFirst false "" ks
  | .node .nameAddr _ ks _ _ =>
    match ks with
    | [_] => pure none
    | _ => dnFirst false "" ks
  | .node .mailbox _ ks _ _ => dnFirst true "name-addr" ks
  | .node .invalidMailbox .. => pure none
  | t@(.node .displayName ..) => some <$> displayName t
  | t => throw (attrErr t.clsName "display_name")
/-- `self[0].display_name`, when `guard` only if `self[0].token_type == ty` (else `None`). -/
def dnFirst (guard : Bool) (ty : String) : List Tok → EPy (Option Str)
  | [] => throw listIndexError
  | k :: _ => if guard && k.ty != ty then pure none else k.dispName
end

/-! ## `local_part` -/

/-- `last[-1]` of `LocalPart.local_part` (:647): the last element of a `TokenList`; for a
terminal the last character, a plain `str`, whose `token_type` does not exist. -/
def lastElemTy (last : Tok) : EPy String :=
  match last with
  | .node _ _ ks _ _ =>
    match ks.getLast? with
    | some l => pure l.ty
    | none => throw listIndexError
  | .term .. => throw (attrErr "str" "token_type")

/-- Truthiness of a token: a non-empty list, a non-empty `str`. -/
def tokTruthy : Tok → Bool
  | .node _ _ ks _ _ => !ks.isEmpty
  | .term _ s _ _ => !s.isEmpty

/-- The loop of `LocalPart.local_part`, :644-657, over `self[0] + [DOT]`: CFWS is skipped; a
dot after a token list ending in CFWS replaces that list (`res[-1]`) by a `TokenList` without
the CFWS; a token list after a dot that starts with CFWS is appended without it. -/
def lpLoop : List Tok → List Tok → Tok → Bool → EPy (List Tok)
  | [], res, _, _ => pure res
  | tok :: toks, res, last, lastIsTl =>
    if tok.ty == "cfws" then lpLoop toks res last lastIsTl
    else do
      let res ← if lastIsTl && tok.ty == "dot" && tokTruthy last then do
          let lty ← lastElemTy last
          pure (if lty == "cfws" then res.dropLast ++ [plainL last.kids.dropLast] else res)
        else pure res
      let isTl := tok.isList
      let nw := if isTl && last.ty == "dot" && tokTruthy tok && (tok.kids.headD default).ty == "cfws"
        then plainL tok.kids.tail else tok
      lpLoop toks (res ++ [nw]) nw isTl

/-- `LocalPart.local_part`, :640-660: `self[0] + [DOT]` (`TypeError` when `self[0]` is a
terminal, a `str`), the loop from `[DOT]`, then `TokenList(res[1:-1]).value`. -/
def localPartLP (ks : List Tok) : EPy Str :=
  match ks with
  | [] => throw listIndexError
  | .term .. :: _ => throw (typeErr "can only concatenate str (not \"list\") to str")
  | .node _ _ k0s _ _ :: _ => do
    let res ← lpLoop (k0s ++ [DOT]) [DOT] DOT false
    valuesJoin (res.drop 1).dropLast

/-- `LocalPart.value`, :633-637: `self[0].quoted_value` for a 'quoted-string' (an attribute of
`QuotedString` and `BareQuotedString` only), else `self[0].value`. -/
def localPartValue (ks : List Tok) : EPy Str :=
  match ks with
  | [] => throw listIndexError
  | k :: _ =>
    if k.ty == "quoted-string" then
      match k with
      | .node .quotedString _ qs _ _ | .node .bareQuotedString _ qs _ _ => quotedValue qs
      | t => throw (attrErr t.clsName "quoted_value")
    else k.value

mutual
/-- `x.local_part`: `NameAddr` (:418-419) `self[-1]`'s; `AngleAddr` (:440-443) the first
'addr-spec' element's, `None` without one; `Mailbox` (:488-489) and `AddrSpec` (:546-547)
`self[0]`'s; `InvalidMailbox` (:515) `None`; `LocalPart` (:640-660, `localPartLP`). -/
def Tok.localPart : Tok → EPy (Option Str)
  | .node .nameAddr _ ks _ _ => lpLast ks
  | .node .angleAddr _ ks _ _ => lpFind ks
  | .node .mailbox _ ks _ _ => lpFirst ks
  | .node .invalidMailbox .. => pure none
  | .node .addrSpec _ ks _ _ => lpFirst ks
  | .node .localPart _ ks _ _ => some <$> localPartLP ks
  | t => throw (attrErr t.clsName "local_part")
def lpLast : List Tok → EPy (Option Str)
  | [] => throw listIndexError
  | k :: ks => if ks.isEmpty then k.localPart else lpLast ks
def lpFirst : List Tok → EPy (Option Str)
  | [] => throw listIndexError
  | k :: _ => k.localPart
def lpFind : List Tok → EPy (Option Str)
  | [] => pure none
  | k :: ks => if k.ty == "addr-spec" then k.localPart else lpFind ks
end

/-! ## `domain` -/

mutual
/-- `x.domain`: `NameAddr` (:422-423) `self[-1]`'s; `AngleAddr` (:446-449) the first
'addr-spec' element's, `None` without one; `Mailbox` (:492-493) `self[0]`'s; `InvalidMailbox`
(:515) `None`; `Domain` (:522-523) and `DomainLiteral` (:669-670) `''.join(super().value.split())`
(`TokenList.value` without whitespace); `AddrSpec` (:550-553) `None` with fewer than three
elements, else `self[-1]`'s. -/
def Tok.domain : Tok → EPy (Option Str)
  | .node .nameAddr _ ks _ _ => dLast ks
  | .node .angleAddr _ ks _ _ => dFind ks
  | .node .mailbox _ ks _ _ => dFirst ks
  | .node .invalidMailbox .. => pure none
  | .node .domain _ ks _ _ | .node .domainLiteral _ ks _ _ => (some ∘ joinSplit) <$> valuesJoin ks
  | .node .addrSpec _ ks _ _ => if ks.length < 3 then pure none else dLast ks
  | t => throw (attrErr t.clsName "domain")
def dLast : List Tok → EPy (Option Str)
  | [] => throw listIndexError
  | k :: ks => if ks.isEmpty then k.domain else dLast ks
def dFirst : List Tok → EPy (Option Str)
  | [] => throw listIndexError
  | k :: _ => k.domain
def dFind : List Tok → EPy (Option Str)
  | [] => pure none
  | k :: ks => if k.ty == "addr-spec" then k.domain else dFind ks
end

/-- `DomainLiteral.ip`, :673-676: the `.value` of the first 'ptext' element, `None` without
one. -/
def domainIp (ks : List Tok) : EPy (Option Str) :=
  match ks.find? (·.ty == "ptext") with
  | some x => some <$> x.value
  | none => pure none

/-! ## `route` -/

/-- `x.domains` of an 'obs-route' element: `ObsRoute.domains` (:474-475), the `domain` of each
'domain' element; no other class has it. -/
def domainsOf : Tok → EPy (List (Option Str))
  | .node .obsRoute _ ks _ _ => (ks.filter (·.ty == "domain")).mapM Tok.domain
  | t => throw (attrErr t.clsName "domains")

mutual
/-- `x.route`: `NameAddr` (:426-427) `self[-1]`'s; `AngleAddr` (:452-455) the first
'obs-route' element's `domains`, `None` without one; `Mailbox` (:496-498) `self[0]`'s for a
'name-addr', else `None`; `InvalidMailbox` (:515) `None`. -/
def Tok.route : Tok → EPy (Option (List (Option Str)))
  | .node .nameAddr _ ks _ _ => rLast ks
  | .node .angleAddr _ ks _ _ => rFind ks
  | .node .mailbox _ ks _ _ =>
    match ks with
    | [] => throw listIndexError
    | k :: _ => if k.ty == "name-addr" then k.route else pure none
  | .node .invalidMailbox .. => pure none
  | t => throw (attrErr t.clsName "route")
def rLast : List Tok → EPy (Option (List (Option Str)))
  | [] => throw listIndexError
  | k :: ks => if ks.isEmpty then k.route else rLast ks
def rFind : List Tok → EPy (Option (List (Option Str)))
  | [] => pure none
  | k :: ks => if k.ty == "obs-route" then some <$> domainsOf k else rFind ks
end

/-! ## `addr_spec` -/

/-- `str(x)` of a `local_part` result. -/
def pyStrOpt : Option Str → Str
  | some s => s
  | none => S "None"

/-- `AddrSpec.addr_spec`, :562-570: `set(self.local_part)` (`TypeError` for `None`); the local
part quoted (`quote_string`) iff it holds a `DOT_ATOM_ENDS` character
(`len(nameset) > len(nameset-DOT_ATOM_ENDS)`); `'@' + self.domain` unless the domain is
`None`. -/
def addrSpecAS (t : Tok) : EPy Str := do
  let lp ← t.localPart
  match lp with
  | none => throw (typeErr "'NoneType' object is not iterable")
  | some s =>
    let lp := if s.any isDotAtomEnd then quoteString s else s
    match ← t.domain with
    | some d => pure (lp ++ [64] ++ d)
    | none => pure lp

mutual
/-- `x.addr_spec`: `NameAddr` (:430-431) `self[-1]`'s; `AngleAddr` (:458-466) for the first
'addr-spec' element `x`: `x.addr_spec` when `x.local_part` is truthy, else
`quote_string(x.local_part) + x.addr_spec`, and `'<>'` without one; `Mailbox` (:501-502)
`self[0]`'s; `InvalidMailbox` (:515) `None`; `AddrSpec` (`addrSpecAS`). -/
def Tok.addrSpec : Tok → EPy (Option Str)
  | .node .nameAddr _ ks _ _ => asLast ks
  | .node .angleAddr _ ks _ _ => asAngle ks
  | .node .mailbox _ ks _ _ => asFirst ks
  | .node .invalidMailbox .. => pure none
  | t@(.node .addrSpec ..) => some <$> addrSpecAS t
  | t => throw (attrErr t.clsName "addr_spec")
def asLast : List Tok → EPy (Option Str)
  | [] => throw listIndexError
  | k :: ks => if ks.isEmpty then k.addrSpec else asLast ks
def asFirst : List Tok → EPy (Option Str)
  | [] => throw listIndexError
  | k :: _ => k.addrSpec
def asAngle : List Tok → EPy (Option Str)
  | [] => pure (some (S "<>"))
  | x :: xs =>
    if x.ty == "addr-spec" then do
      let lp ← x.localPart
      if (match lp with | some s => !s.isEmpty | none => false) then x.addrSpec
      else do
        let a ← x.addrSpec
        match a with
        | some a => pure (some (quoteString (pyStrOpt lp) ++ a))
        | none => throw (typeErr "can only concatenate str (not \"NoneType\") to str")
    else asAngle xs
end

/-! ## Parameters and message ids -/

/-- `Parameter.section_number`, :694-697: `self[1].number if self.sectioned else 0`.
`sectioned` is the instance attribute when set, else the class's `False` (:689); `number` is
the instance attribute of `self[1]` when set, else `Section.number` (`None`, :732), and no other
class has it. The result is `None` (`none`) or the attribute's value. -/
def sectionNumberE (p : Tok) : EPy (Option AV) :=
  let sectioned := match p.getAttr "sectioned" with
    | some (.b b) => b
    | some (.n k) => k != 0
    | some (.s s) => !s.isEmpty
    | none => false
  if !sectioned then pure (some (.n 0))
  else match p.kids with
    | _ :: k :: _ =>
      match k.getAttr "number" with
      | some v => pure (some v)
      | none =>
        match k with
        | .node .section .. => pure none
        | t => throw (attrErr t.clsName "number")
    | _ => throw listIndexError

/-- `MsgID.fold(policy)`, :878-880 (inherited by `MessageID` and `InvalidMessageID`):
`str(self) + policy.linesep`, never folded. -/
def msgIdFold (linesep : Str) (t : Tok) : Str := t.str ++ linesep

/-- `MessageIDList.message_ids`, :894-895. -/
def messageIdsOf (ks : List Tok) : List Tok := ks.filter (·.ty == "msg-id")

end PyLean.TextLibs.Email
