import PyLean.CoreLibs.EmailMod.PolicyTape

/-! Functions that one could write in place of those of _policybase.py and policy.py, each with one mistake of meaning. They are refuted in PolicyWrong.lean. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.Cli (raise cs)

section
variable {U O : Type} (W : World U O)

/-- `validate_header_name` that puts the name itself in the text, not its repr -/
def nameBare : O → M U O Unit := fun name => do
  if (← asks W "valid_header_name_re.match(_)" [name]) = false then fail W "ValueError" (cs "Header field name contains invalid characters: " ++ (← W.text name))
/-- `_PolicyBase.__init__` that passes over a keyword it does not know -/
def initLoose : O × List (O × O) → M U O Unit := fun (self, kw) =>
  eachX (fun _ (name, value) => do if (← W.test "hasattr(_, _)" [self, name]) = true then do_ W "super(_PolicyBase, _).__setattr__(_, _)" [self, name, value]) kw ()
/-- `_PolicyBase.__repr__` with the names alone -/
def reprNames (n : Nat) : O → M U O O := fun self => do
  let args ← over W n (← W.call "_.items()" [← W.attr "__dict__" self]) [] fun l x => do let (name, _) ← W.pair x; return l ++ [name]
  let c ← className W self
  let l ← join W ", " (W.lst args)
  W.call "_.format(_, _)" [W.s "{}({})", c, l]
/-- `_PolicyBase.clone` that sets a keyword whether or not there is such an attribute -/
def cloneLoose (n : Nat) : O × List (O × O) → M U O O := fun (self, kw) => do
  let new ← clone W n (self, [])
  eachX (fun _ (attr, value) => do_ W "object.__setattr__(_, _, _)" [new, attr, value]) kw ()
  return new
/-- `_PolicyBase.__setattr__` that sets an attribute that is there -/
def setattrWorks : O × O × O → M U O Unit := fun (self, name, value) => do
  if (← W.test "hasattr(_, _)" [self, name]) = true then do_ W "object.__setattr__(_, _, _)" [self, name, value]
  else failO W "AttributeError" (← W.call "_.format(_, _)" [W.s "{!r} object has no attribute {!r}", ← className W self, name])
/-- `_PolicyBase.__add__` where the left one wins -/
def addLeft : O × O → M U O O := fun (self, other) => do W.call "_.clone(**_)" [other, ← W.attr "__dict__" self]
/-- `_append_doc` that keeps the first line of the added text -/
def appendWhole : O × O → M U O O := fun (doc, added) => do
  let doc ← idx W (← W.call "_.rsplit(_, _)" [doc, W.s "\n", W.int 1]) (W.int 0)
  add W (← add W doc (W.s "\n")) added
/-- `_extend_docstrings` that leaves the docstring of the class itself alone -/
def extendMembers (n : Nat) : O → M U O O := fun cls => do
  over W n (← W.call "_.items()" [← W.attr "__dict__" cls]) () fun _ x => do
    let (name, attr) ← W.pair x
    if (← plusDoc W attr) = true then
      let _ ← inheritDoc W n cls name attr
  return cls
/-- `Policy.handle_defect` that also registers a defect that it raises -/
def handleBoth : O × O × O → M U O Unit := fun (self, obj, defect) => do
  do_ W "_.register_defect(_, _)" [self, obj, defect]
  if (← W.truth (← W.attr "raise_on_defect" self)) = true then raise defect
/-- `Policy.register_defect` that keeps the defect on the policy -/
def registerHere : O × O × O → M U O Unit := fun (self, _, defect) => do do_ W "_.append(_)" [← W.attr "defects" self, defect]
/-- `Policy.header_max_count` that allows one -/
def maxOne : O × O → M U O O := fun _ => return W.int 1
/-- The methods of Policy that raise NotImplementedError, giving None -/
def nothing : O × List O → M U O O := fun _ => return W.none
/-- `Compat32._sanitize_header` that makes a Header of each str -/
def sanitizeAll : O × O × O → M U O O := fun (_, name, value) => do
  if (← W.test "isinstance(_, str)" [value]) = false then return value else header8 W name value
/-- `header_source_parse` that also takes blanks off the right end -/
def parseTrim : O × O → M U O O := fun (_, lines) => do
  let (name, value) ← W.pair (← W.call "_.split(_, _)" [← idx W lines (W.int 0), W.s ":", W.int 1])
  let rest ← W.items (← W.call "_[_:]" [lines, W.int 1])
  let value ← W.call "_.lstrip(_)" [← join W "" (W.tup (value :: rest)), W.s " \t\r\n"]
  return W.tup [name, ← W.call "_.rstrip(_)" [value, W.s " \t\r\n"]]
/-- `Compat32.header_store_parse` that does not check the name -/
def storeUnchecked : O × O × O → M U O O := fun (_, name, value) => return W.tup [name, value]
/-- `Compat32.header_store_parse` with the value first -/
def storeTurned : O × O × O → M U O O := fun (_, name, value) => do
  do_ W "validate_header_name(_)" [name]
  return W.tup [value, name]
/-- `Compat32.header_fetch_parse` that gives the value as it is stored -/
def fetchRaw (_ : World U O) : O × O × O → M U O O := fun (_, _, value) => return value
/-- `Compat32.fold` that keeps raw bytes -/
def foldRaw : O × O × O → M U O O := fun (self, name, value) => W.call "_._fold(_, _, sanitize=_)" [self, name, value, W.bool false]
/-- `Compat32.fold_binary` that sanitizes for 8bit -/
def foldEight : O × O × O → M U O O := fun (self, name, value) => do
  let b ← W.call "_ == _" [← W.attr "cte_type" self, W.s "8bit"]
  W.call "_.encode(_, _)" [← W.call "_._fold(_, _, sanitize=_)" [self, name, value, b], W.s "ascii", W.s "surrogateescape"]
/-- `Compat32._fold` with a line length of 78 where the policy has None -/
def fold78 : O × O × O × O → M U O O := fun (self, name, value, san) => do
  let first ← fmt W "%s: " name
  let (parts, h) ← foldParts W first name value san
  let parts ← if W.isNone h = true then pure parts else do
    let len ← if W.isNone (← W.attr "max_line_length" self) = true then pure (W.int 78) else W.attr "max_line_length" self
    let sep ← W.attr "linesep" self
    pure (parts ++ [← W.call "_.encode(linesep=_, maxlinelen=_)" [h, sep, len]])
  let sep ← W.attr "linesep" self
  join W "" (W.lst (parts ++ [sep]))
/-- `EmailPolicy.__init__` that leaves the factory of the class to all instances -/
def initShared : O × List (O × O) → M U O Unit := fun (self, kw) => do_ W "super().__init__(**_)" [self, W.clo "dict" (kw.map fun p => W.tup [p.1, p.2])]
/-- `EmailPolicy.header_max_count` of the factory, for every name -/
def maxOfFactory : O × O → M U O O := fun (self, _) => do W.attr "max_count" (← W.attr "header_factory" self)
/-- `EmailPolicy.header_store_parse` that takes each value with a `name`, whatever the name is -/
def storeAnyName : O × O × O → M U O O := fun (self, name, value) => do
  do_ W "validate_header_name(_)" [name]
  if (← W.test "hasattr(_, 'name')" [value]) = true then return W.tup [name, value]
  if (← andB (W.test "isinstance(_, str)" [value]) (do return (← W.num "len(_)" [← W.call "_.splitlines()" [value]]) > 1)) = true then
    fail W "ValueError" (cs "Header values may not contain linefeed or carriage return characters")
  return W.tup [name, ← W.call "_.header_factory(_, _)" [self, name, value]]
/-- `EmailPolicy.header_fetch_parse` that puts a blank for each line end -/
def fetchBlank : O × O × O → M U O O := fun (self, name, value) => do
  if (← W.test "hasattr(_, 'name')" [value]) = true then return value
  W.call "_.header_factory(_, _)" [self, name, ← join W " " (← W.call "linesep_splitter.split(_)" [value])]
/-- `EmailPolicy.fold` that keeps raw bytes -/
def newFoldRaw : O × O × O → M U O O := fun (self, name, value) => W.call "_._fold(_, _, refold_binary=_)" [self, name, value, W.bool false]
/-- `EmailPolicy.fold_binary` that always encodes as ascii -/
def foldAscii : O × O × O → M U O O := fun (self, name, value) => do
  let b ← W.call "_ == _" [← W.attr "cte_type" self, W.s "7bit"]
  let folded ← W.call "_._fold(_, _, refold_binary=_)" [self, name, value, b]
  let _ ← W.truth (← W.attr "utf8" self)
  W.call "_.encode(_, _)" [folded, W.s "ascii", W.s "surrogateescape"]
/-- `EmailPolicy._fold` that looks only for `long`, so that `all` keeps short lines -/
def foldLongOnly (n : Nat) : O × O × O × Option O → M U O O := fun (self, name, value, bin) => do
  if (← W.test "hasattr(_, 'name')" [value]) = true then W.call "_.fold(policy=_)" [value, self] else
  let maxlen ← if (← W.truth (← W.attr "max_line_length" self)) = true then W.attr "max_line_length" self else pure (W.glob "sys.maxsize")
  let lines ← W.call "linesep_splitter.split(_)" [value]
  let refold ← tooLong W n lines name maxlen
  let refold ← if refold = true then pure true else
    if (← W.truth (← W.attr "utf8" self)) = false then (do let b ← asks W "_.isascii()" [value]; pure !b)
    else if (← W.truth (bin.getD (W.bool false))) = true then asks W "_has_surrogates(_)" [value] else pure false
  if refold = true then W.call "_.fold(policy=_)" [← W.call "_.header_factory(_, _)" [self, name, ← join W "" lines], self]
  else
    let a ← add W name (W.s ": ")
    let a ← add W a (← W.call "_.join(_)" [← W.attr "linesep" self, lines])
    add W a (← W.attr "linesep" self)
end
/-- The wrong function by the name of the right one -/
def policyBad (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "validate_header_name" => unit (nameBare W (x.v 0))
  | "_PolicyBase.__init__" => unit (initLoose W (x.v 0, pairs (x.v 1)))
  | "_PolicyBase.__repr__" => reprNames W fuel (x.v 0)
  | "_PolicyBase.clone" => cloneLoose W fuel (x.v 0, pairs (x.v 1))
  | "_PolicyBase.__setattr__" => unit (setattrWorks W (x.v 0, x.v 1, x.v 2))
  | "_PolicyBase.__add__" => addLeft W (x.v 0, x.v 1)
  | "_append_doc" => appendWhole W (x.v 0, x.v 1)
  | "_extend_docstrings" => extendMembers W fuel (x.v 0)
  | "Policy.handle_defect" => unit (handleBoth W (x.v 0, x.v 1, x.v 2))
  | "Policy.register_defect" => unit (registerHere W (x.v 0, x.v 1, x.v 2))
  | "Policy.header_max_count" => maxOne W (x.v 0, x.v 1)
  | "Policy.header_source_parse" => nothing W (x.v 0, l.drop 1)
  | "Compat32._sanitize_header" => sanitizeAll W (x.v 0, x.v 1, x.v 2)
  | "Compat32.header_source_parse" => parseTrim W (x.v 0, x.v 1)
  | "Compat32.header_store_parse" => storeUnchecked W (x.v 0, x.v 1, x.v 2)
  | "Compat32.header_store_parse#2" => storeTurned W (x.v 0, x.v 1, x.v 2)
  | "Compat32.header_fetch_parse" => fetchRaw W (x.v 0, x.v 1, x.v 2)
  | "Compat32.fold" => foldRaw W (x.v 0, x.v 1, x.v 2)
  | "Compat32.fold_binary" => foldEight W (x.v 0, x.v 1, x.v 2)
  | "Compat32._fold" => fold78 W (x.v 0, x.v 1, x.v 2, x.v 3)
  | "EmailPolicy.__init__" => unit (initShared W (x.v 0, pairs (x.v 1)))
  | "EmailPolicy.header_max_count" => maxOfFactory W (x.v 0, x.v 1)
  | "EmailPolicy.header_store_parse" => storeAnyName W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy.header_fetch_parse" => fetchBlank W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy.fold" => newFoldRaw W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy.fold_binary" => foldAscii W (x.v 0, x.v 1, x.v 2)
  | "EmailPolicy._fold" => foldLongOnly W fuel (x.v 0, x.v 1, x.v 2, x.o 3)
  | _ => none
end PyLean.CoreLibs.EmailMod
