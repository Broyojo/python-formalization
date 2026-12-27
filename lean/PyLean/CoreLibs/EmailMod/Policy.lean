import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/_policybase.py and Lib/email/policy.py, CPython 3.15.2 -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.Cli (raise cs)

section
variable {U O : Type} (W : World U O)

/-! ### _policybase.py -/

/-- Lib/email/_policybase.py:21-25 -/
def validateName : O → M U O Unit := fun name => do
  if (← asks W "valid_header_name_re.match(_)" [name]) = false then
    fail W "ValueError" (cs "Header field name contains invalid characters: " ++ (← W.repr name))
/-- `self.__class__.__name__` -/
def className (self : O) : M U O O := do W.attr "__name__" (← W.attr "__class__" self)
/-- `raise TypeError("{!r} is an invalid keyword argument for {}".format(name, self.__class__.__name__))` -/
def badKeyword {α : Type} (self name : O) : M U O α := do
  failO W "TypeError" (← W.call "_.format(_, _)" [W.s "{!r} is an invalid keyword argument for {}", name, ← className W self])
/-- Lib/email/_policybase.py:50-62 -/
def baseInit : O × List (O × O) → M U O Unit := fun (self, kw) =>
  eachX (fun _ (name, value) => do
    if (← W.test "hasattr(_, _)" [self, name]) = true then do_ W "super(_PolicyBase, _).__setattr__(_, _)" [self, name, value]
    else badKeyword W self name) kw ()
/-- Lib/email/_policybase.py:64-67 -/
def baseRepr (n : Nat) : O → M U O O := fun self => do
  let args ← over W n (← W.call "_.items()" [← W.attr "__dict__" self]) [] fun l x => do
    let (name, value) ← W.pair x
    return l ++ [← W.call "_.format(_, _)" [W.s "{}={!r}", name, value]]
  let c ← className W self
  let l ← join W ", " (W.lst args)
  W.call "_.format(_, _)" [W.s "{}({})", c, l]
/-- Lib/email/_policybase.py:69-85 -/
def clone (n : Nat) : O × List (O × O) → M U O O := fun (self, kw) => do
  let c ← W.attr "__class__" self
  let new ← W.call "_.__new__(_)" [c, ← W.attr "__class__" self]
  over W n (← W.call "_.items()" [← W.attr "__dict__" self]) () fun _ x => do
    let (attr, value) ← W.pair x
    do_ W "object.__setattr__(_, _, _)" [new, attr, value]
  eachX (fun _ (attr, value) => do
    if (← W.test "hasattr(_, _)" [self, attr]) = false then badKeyword W self attr
    do_ W "object.__setattr__(_, _, _)" [new, attr, value]) kw ()
  return new
/-- Lib/email/_policybase.py:87-92 -/
def baseSetattr : O × O × O → M U O Unit := fun (self, name, _) => do
  let msg := if (← W.test "hasattr(_, _)" [self, name]) = true then W.s "{!r} object attribute {!r} is read-only" else W.s "{!r} object has no attribute {!r}"
  failO W "AttributeError" (← W.call "_.format(_, _)" [msg, ← className W self, name])
/-- Lib/email/_policybase.py:94-100 -/
def baseAdd : O × O → M U O O := fun (self, other) => do W.call "_.clone(**_)" [self, ← W.attr "__dict__" other]
/-- Lib/email/_policybase.py:103-106 -/
def appendDoc : O × O → M U O O := fun (doc, added) => do
  let doc ← idx W (← W.call "_.rsplit(_, _)" [doc, W.s "\n", W.int 1]) (W.int 0)
  let added ← idx W (← W.call "_.split(_, _)" [added, W.s "\n", W.int 1]) (W.int 1)
  add W (← add W doc (W.s "\n")) added
/-- `x.__doc__ and x.__doc__.startswith('+')` -/
def plusDoc (x : O) : M U O Bool := do
  if (← W.truth (← W.attr "__doc__" x)) = true then asks W "_.startswith(_)" [← W.attr "__doc__" x, W.s "+"] else return false
/-- The loop over the classes, Lib/email/_policybase.py:113-117: true if one of them ends it -/
def inheritDoc (n : Nat) (cls name attr : O) : M U O Bool := do
  overE W n (← W.attr "__bases__" cls) () (fun _ base => do
    let r ← overE W n (← W.call "_.mro()" [base]) () (fun _ c => do
      let doc ← W.attr "__doc__" (← W.call "getattr(_, _)" [c, name])
      if (← W.truth doc) = true then
        W.setattr "__doc__" attr (← W.call "_append_doc(_, _)" [doc, ← W.attr "__doc__" attr])
        return .inr true
      else return .inl ()) fun _ => false
    if r = true then return .inr true else return .inl ()) fun _ => false
/-- Lib/email/_policybase.py:108-118 -/
def extendDocs (n : Nat) : O → M U O O := fun cls => do
  if (← plusDoc W cls) = true then
    let d ← W.attr "__doc__" (← idx W (← W.attr "__bases__" cls) (W.int 0))
    W.setattr "__doc__" cls (← W.call "_append_doc(_, _)" [d, ← W.attr "__doc__" cls])
  over W n (← W.call "_.items()" [← W.attr "__dict__" cls]) () fun _ x => do
    let (name, attr) ← W.pair x
    if (← plusDoc W attr) = true then
      let _ ← inheritDoc W n cls name attr
  return cls
/-- Lib/email/_policybase.py:186-203 -/
def handleDefect : O × O × O → M U O Unit := fun (self, obj, defect) => do
  if (← W.truth (← W.attr "raise_on_defect" self)) = true then raise defect
  do_ W "_.register_defect(_, _)" [self, obj, defect]
/-- Lib/email/_policybase.py:205-216 -/
def registerDefect : O × O × O → M U O Unit := fun (_, obj, defect) => do do_ W "_.append(_)" [← W.attr "defects" obj, defect]
/-- Lib/email/_policybase.py:218-235 -/
def maxCount : O × O → M U O O := fun _ => return W.none
/-- The bodies of header_source_parse, header_store_parse, header_fetch_parse, fold and fold_binary of Policy, Lib/email/_policybase.py:245, 252, 263, 275 and 285 -/
def notHere : O × List O → M U O O := fun _ => raise (W.exc "NotImplementedError" [])
/-- `header.Header(value, charset=_charset.UNKNOWN8BIT, header_name=name)` -/
def header8 (name value : O) : M U O O := W.call "header.Header(_, charset=_, header_name=_)" [value, W.glob "_charset.UNKNOWN8BIT", name]
/-- Lib/email/_policybase.py:298-308 -/
def sanitize : O × O × O → M U O O := fun (_, name, value) => do
  if (← W.test "isinstance(_, str)" [value]) = false then return value
  if (← asks W "_has_surrogates(_)" [value]) = true then header8 W name value else return value
/-- Lib/email/_policybase.py:310-320 and Lib/email/policy.py:124-135 -/
def sourceParse : O × O → M U O O := fun (_, lines) => do
  let (name, value) ← W.pair (← W.call "_.split(_, _)" [← idx W lines (W.int 0), W.s ":", W.int 1])
  let rest ← W.items (← W.call "_[_:]" [lines, W.int 1])
  let value ← W.call "_.lstrip(_)" [← join W "" (W.tup (value :: rest)), W.s " \t\r\n"]
  return W.tup [name, ← W.call "_.rstrip(_)" [value, W.s "\r\n"]]
/-- Lib/email/_policybase.py:322-327 -/
def storeParse : O × O × O → M U O O := fun (_, name, value) => do
  do_ W "validate_header_name(_)" [name]
  return W.tup [name, value]
/-- Lib/email/_policybase.py:329-334 -/
def fetchParse : O × O × O → M U O O := fun (self, name, value) => W.call "_._sanitize_header(_, _)" [self, name, value]
/-- Lib/email/_policybase.py:336-344 -/
def fold : O × O × O → M U O O := fun (self, name, value) => W.call "_._fold(_, _, sanitize=_)" [self, name, value, W.bool true]
/-- Lib/email/_policybase.py:346-356 -/
def foldBinary : O × O × O → M U O O := fun (self, name, value) => do
  let b ← W.call "_ == _" [← W.attr "cte_type" self, W.s "7bit"]
  let folded ← W.call "_._fold(_, _, sanitize=_)" [self, name, value, b]
  W.call "_.encode(_, _)" [folded, W.s "ascii", W.s "surrogateescape"]
/-- The parts of the text before the header, and the header or None, Lib/email/_policybase.py:361-380 -/
def foldParts (first name value san : O) : M U O (List O × O) := do
  if (← W.test "isinstance(_, str)" [value]) = false then return ([first], value)
  if (← asks W "_has_surrogates(_)" [value]) = false then return ([first], ← W.call "header.Header(_, header_name=_)" [value, name])
  if (← W.truth san) = true then return ([first], ← header8 W name value) else return ([first, value], W.none)
/-- Lib/email/_policybase.py:358-389 -/
def foldWith : O × O × O × O → M U O O := fun (self, name, value, san) => do
  let first ← fmt W "%s: " name
  let (parts, h) ← foldParts W first name value san
  let parts ← if W.isNone h = true then pure parts else do
    let len ← if W.isNone (← W.attr "max_line_length" self) = true then pure (W.int 0) else W.attr "max_line_length" self
    let sep ← W.attr "linesep" self
    pure (parts ++ [← W.call "_.encode(linesep=_, maxlinelen=_)" [h, sep, len]])
  let sep ← W.attr "linesep" self
  join W "" (W.lst (parts ++ [sep]))

/-! ### policy.py -/

/-- Lib/email/policy.py:99-104 -/
def newInit : O × List (O × O) → M U O Unit := fun (self, kw) => do
  if kw.any (fun p => W.same p.1 (W.s "header_factory")) = false then
    do_ W "object.__setattr__(_, _, _)" [self, W.s "header_factory", ← W.call "HeaderRegistry()" []]
  do_ W "super().__init__(**_)" [self, W.clo "dict" (kw.map fun p => W.tup [p.1, p.2])]
/-- Lib/email/policy.py:106-112 -/
def newMaxCount : O × O → M U O O := fun (self, name) => do W.attr "max_count" (← idx W (← W.attr "header_factory" self) name)
/-- Lib/email/policy.py:137-155 -/
def newStore : O × O × O → M U O O := fun (self, name, value) => do
  do_ W "validate_header_name(_)" [name]
  if (← andB (W.test "hasattr(_, 'name')" [value]) (do
      let a ← W.call "_.lower()" [← W.attr "name" value]
      W.test "_ == _" [a, ← W.call "_.lower()" [name]])) = true then return W.tup [name, value]
  if (← andB (W.test "isinstance(_, str)" [value]) (do return (← W.num "len(_)" [← W.call "_.splitlines()" [value]]) > 1)) = true then
    fail W "ValueError" (cs "Header values may not contain linefeed or carriage return characters")
  return W.tup [name, ← W.call "_.header_factory(_, _)" [self, name, value]]
/-- Lib/email/policy.py:157-170 -/
def newFetch : O × O × O → M U O O := fun (self, name, value) => do
  if (← W.test "hasattr(_, 'name')" [value]) = true then return value
  let value ← join W "" (← W.call "linesep_splitter.split(_)" [value])
  W.call "_.header_factory(_, _)" [self, name, value]
/-- Lib/email/policy.py:172-191 -/
def newFold : O × O × O → M U O O := fun (self, name, value) => W.call "_._fold(_, _, refold_binary=_)" [self, name, value, W.bool true]
/-- Lib/email/policy.py:193-209 -/
def newFoldBinary : O × O × O → M U O O := fun (self, name, value) => do
  let b ← W.call "_ == _" [← W.attr "cte_type" self, W.s "7bit"]
  let folded ← W.call "_._fold(_, _, refold_binary=_)" [self, name, value, b]
  let charset := if (← W.truth (← W.attr "utf8" self)) = true then W.s "utf8" else W.s "ascii"
  W.call "_.encode(_, _)" [folded, charset, W.s "surrogateescape"]
/-- The first line with the name and `': '`, or one of the others, is longer than `maxlen`, Lib/email/policy.py:218-219. -/
def tooLong (n : Nat) (lines name maxlen : O) : M U O Bool :=
  orB (andB (W.truth lines) (do
      let a ← W.num "len(_)" [← idx W lines (W.int 0)]
      let b ← W.num "len(_)" [name]
      W.test "_ > _" [W.int (a + b + 2), maxlen]))
    (do anyIn W n (← W.call "_[_:]" [lines, W.int 1]) fun x => do W.test "_ > _" [W.int (← W.num "len(_)" [x]), maxlen])
/-- Lib/email/policy.py:211-230 -/
def newFoldWith (n : Nat) : O × O × O × Option O → M U O O := fun (self, name, value, bin) => do
  if (← W.test "hasattr(_, 'name')" [value]) = true then W.call "_.fold(policy=_)" [value, self] else
  let maxlen ← if (← W.truth (← W.attr "max_line_length" self)) = true then W.attr "max_line_length" self else pure (W.glob "sys.maxsize")
  let lines ← W.call "linesep_splitter.split(_)" [value]
  let refold ← orB (do W.test "_ == _" [← W.attr "refold_source" self, W.s "all"])
    (andB (do W.test "_ == _" [← W.attr "refold_source" self, W.s "long"]) (tooLong W n lines name maxlen))
  let refold ← if refold = true then pure true else
    if (← W.truth (← W.attr "utf8" self)) = false then (do let b ← asks W "_.isascii()" [value]; pure !b)
    else if (← W.truth (bin.getD (W.bool false))) = true then asks W "_has_surrogates(_)" [value] else pure false
  if refold = true then
    let h ← W.call "_.header_factory(_, _)" [self, name, ← join W "" lines]
    W.call "_.fold(policy=_)" [h, self]
  else
    let a ← add W name (W.s ": ")
    let b ← W.call "_.join(_)" [← W.attr "linesep" self, lines]
    let a ← add W a b
    add W a (← W.attr "linesep" self)
end
end PyLean.CoreLibs.EmailMod
