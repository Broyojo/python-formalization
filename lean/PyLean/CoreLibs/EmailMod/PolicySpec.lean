import PyLean.CoreLibs.EmailMod.Policy

/-! What the functions of Lib/email/_policybase.py and Lib/email/policy.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over over_is over_congr Over fmt join)
open PyLean.CoreLibs.Cli (raise Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-! ### _policybase.py -/

/-- A name that `valid_header_name_re.match` finds nothing in is a ValueError with the repr of the name. Nothing is given otherwise. -/
def ValidateNameIs (name : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  ask b := "valid_header_name_re.match(_)" [name]; if b = true then gives () else after r := W.repr name; raises "ValueError" (cs "Header field name contains invalid characters: " ++ r)
theorem validateName_only : Only (fun a s R => ValidateNameIs W a s (Ret R) (Err R)) (validateName W) := by
  same_e validateName ValidateNameIs []
  refine tries_congr (fun _ _ => tries_congr (fun b _ => ?_) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  cases b <;> simp
/-- The name of the class of `self`, now -/
abbrev ClassNameIs (h : O → U → Prop) (self : O) (s : U) (k : O → U → Prop) : Prop := after c := W.attr "__class__" self; Go h (W.attr "__name__" c) s k
theorem className_is {h : O → U → Prop} {self : O} {s : U} {k : O → U → Prop} : Tries (className W self s) k h ↔ ClassNameIs W h self s k := by part_e className ClassNameIs []
/-- TypeError with the name and the name of the class -/
abbrev BadKeywordIs (h : O → U → Prop) (self name : O) (s : U) : Prop :=
  with c := (ClassNameIs W h) self; after m := W.call "_.format(_, _)" [W.s "{!r} is an invalid keyword argument for {}", name, c]; h (W.exc "TypeError" [m]) s
theorem badKeyword_is {α : Type} {h : O → U → Prop} {self name : O} {s : U} {k : α → U → Prop} : Tries (badKeyword W self name s) k h ↔ BadKeywordIs W h self name s := by part_e badKeyword BadKeywordIs [className_is]
/-- The keywords are taken in their order. One that `self` has as an attribute is set by the `__setattr__` of the class above `_PolicyBase`; the first that it has not is a TypeError, and what was set before it stays set. -/
def BaseInitIs (a : O × List (O × O)) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Each (fun _ p s k => after b := W.test "hasattr(_, _)" [a.1, p.1];
    if b = true then then! W.call "super(_PolicyBase, _).__setattr__(_, _)" [a.1, p.1, p.2]; gives () else BadKeywordIs W h a.1 p.1 s) a.2 () s k
theorem baseInit_only : Only (fun a s R => BaseInitIs W a s (Ret R) (Err R)) (baseInit W) := by same_e baseInit BaseInitIs [badKeyword_is]
/-- `Class(name=value, ...)` of the attributes that the instance itself has, in the order of its `__dict__`: each by the format `{}={!r}`, joined by `, `. The name of the class is asked for after that. -/
def BaseReprIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "__dict__" self; after d := W.call "_.items()" [d];
  Over W h n d [] (fun l x s k => after p := W.pair x; after t := W.call "_.format(_, _)" [W.s "{}={!r}", p.1, p.2]; gives (l ++ [t])) s fun l s =>
    with c := (ClassNameIs W h) self; after t := W.call "_.join(_)" [W.s ", ", W.lst l]; Go h (W.call "_.format(_, _)" [W.s "{}({})", c, t]) s k
theorem baseRepr_only (n : Nat) : Only (fun a s R => BaseReprIs W n a s (Ret R) (Err R)) (baseRepr W n) := by same_e baseRepr BaseReprIs [className_is]
/-- A new object of the class of `self`, made without `__init__`, gets each attribute of the `__dict__` of `self` and then each keyword, all by `object.__setattr__`. A keyword that `self` (not the new object) has no attribute of is a TypeError, and nothing is given. The value is the new object. -/
def CloneIs (n : Nat) (a : O × List (O × O)) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "__class__" a.1; after c' := W.attr "__class__" a.1; after new := W.call "_.__new__(_)" [c, c']; after d := W.attr "__dict__" a.1; after d := W.call "_.items()" [d];
  Over W h n d () (fun _ x s k => after p := W.pair x; then! W.call "object.__setattr__(_, _, _)" [new, p.1, p.2]; gives ()) s fun _ s =>
    Each (fun _ p s k => after b := W.test "hasattr(_, _)" [a.1, p.1]; if b = false then BadKeywordIs W h a.1 p.1 s else then! W.call "object.__setattr__(_, _, _)" [new, p.1, p.2]; gives ()) a.2 () s fun _ s => gives new
theorem clone_only (n : Nat) : Only (fun a s R => CloneIs W n a s (Ret R) (Err R)) (clone W n) := by
  same_e clone CloneIs [badKeyword_is]
/-- Every assignment is an AttributeError; the text says if `self` has the attribute (then it is read-only) or not. The value is not looked at and nothing is set. -/
def BaseSetattrIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "hasattr(_, _)" [a.1, a.2.1]; with c := (ClassNameIs W h) a.1;
  after m := W.call "_.format(_, _)" [if b = true then W.s "{!r} object attribute {!r} is read-only" else W.s "{!r} object has no attribute {!r}", c, a.2.1]; h (W.exc "AttributeError" [m]) s
theorem baseSetattr_only : Only (fun a s R => BaseSetattrIs W a s (Ret R) (Err R)) (baseSetattr W) := by same_e baseSetattr BaseSetattrIs [className_is]
/-- A clone of the left one with all that the `__dict__` of the right one holds as keywords -/
def BaseAddIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "__dict__" a.2; Go h (W.call "_.clone(**_)" [a.1, d]) s k
theorem baseAdd_only : Only (fun a s R => BaseAddIs W a s (Ret R) (Err R)) (baseAdd W) := by same_e baseAdd BaseAddIs []
/-- `doc` without its last line, a newline, and `added` without its first line. An `added` of one line is what `[1]` of a list of one raises. -/
def AppendDocIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.rsplit(_, _)" [a.1, W.s "\n", W.int 1]; after d := W.call "_[_]" [l, W.int 0]; after l := W.call "_.split(_, _)" [a.2, W.s "\n", W.int 1]; after e := W.call "_[_]" [l, W.int 1];
  after x := W.call "_ + _" [d, W.s "\n"]; Go h (W.call "_ + _" [x, e]) s k
theorem appendDoc_only : Only (fun a s R => AppendDocIs W a s (Ret R) (Err R)) (appendDoc W) := by same_e appendDoc AppendDocIs []
/-- The docstring is there, is not empty, and begins with `+`. It is read twice. -/
abbrev PlusDocIs (h : O → U → Prop) (x : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after d := W.attr "__doc__" x; after b := W.truth d; if b = true then after d := W.attr "__doc__" x; Asks W h "_.startswith(_)" [d, W.s "+"] s k else gives false
theorem plusDoc_is {h : O → U → Prop} {x : O} {s : U} {k : Bool → U → Prop} : Tries (plusDoc W x s) k h ↔ PlusDocIs W h x s k := by part_e plusDoc PlusDocIs []
/-- The classes of the `mro()` of each base, one base after the other, each asked for the attribute `name` and its docstring, until one has a docstring that is not empty: `attr` gets `_append_doc` of it and its own. If none has, nothing is set. -/
def InheritDocIs (h : O → U → Prop) (n : Nat) (cls name attr : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after l := W.attr "__bases__" cls; OverE W h n l () (fun _ base s k => after m := W.call "_.mro()" [base];
    OverE W h n m () (fun _ c s k => after f := W.call "getattr(_, _)" [c, name]; after doc := W.attr "__doc__" f; after b := W.truth doc;
      if b = true then (after own := W.attr "__doc__" attr; after t := W.call "_append_doc(_, _)" [doc, own]; put "__doc__" attr t; gives (.inr true)) else gives (.inl ()))
      (fun _ => false) s fun r s => if r = true then gives (.inr true) else gives (.inl ())) (fun _ => false) s k
theorem inheritDoc_is {h : O → U → Prop} {n : Nat} {cls name attr : O} {s : U} {k : Bool → U → Prop} : Tries (inheritDoc W n cls name attr s) k h ↔ InheritDocIs W h n cls name attr s k := by part_e inheritDoc InheritDocIs []
/-- A class whose docstring begins with `+` gets `_append_doc` of that of its first base and its own. Then each attribute of its `__dict__` whose docstring begins with `+` gets the one that it inherits, as said above. The value is the class. -/
def ExtendDocsIs (n : Nat) (cls : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let members (s : U) : Prop := after d := W.attr "__dict__" cls; after d := W.call "_.items()" [d];
    Over W h n d () (fun _ x s k => after p := W.pair x; with b := (PlusDocIs W h) p.2; if b = true then InheritDocIs W h n cls p.1 p.2 s fun _ s => gives () else gives ()) s fun _ s => gives cls
  with b := (PlusDocIs W h) cls; if b = true then
    after l := W.attr "__bases__" cls; after c := W.call "_[_]" [l, W.int 0]; after d := W.attr "__doc__" c; after own := W.attr "__doc__" cls; after t := W.call "_append_doc(_, _)" [d, own]; put "__doc__" cls t; members s
  else members s
theorem extendDocs_only (n : Nat) : Only (fun a s R => ExtendDocsIs W n a s (Ret R) (Err R)) (extendDocs W n) := by same_e extendDocs ExtendDocsIs [plusDoc_is, inheritDoc_is]
/-- If `raise_on_defect` is true the defect itself is raised and `obj` is not touched; if not, `register_defect` of `self` is called with both, and what it gives is not used. -/
def HandleDefectIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.attr "raise_on_defect" a.1; after b := W.truth r; if b = true then h a.2.2 s else then! W.call "_.register_defect(_, _)" [a.1, a.2.1, a.2.2]; gives ()
theorem handleDefect_only : Only (fun a s R => HandleDefectIs W a s (Ret R) (Err R)) (handleDefect W) := by same_e handleDefect HandleDefectIs []
/-- The defect is appended to what `obj.defects` is now. The policy is not looked at. -/
def RegisterDefectIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "defects" a.2.1; then! W.call "_.append(_)" [l, a.2.2]; gives ()
theorem registerDefect_only : Only (fun a s R => RegisterDefectIs W a s (Ret R) (Err R)) (registerDefect W) := by same_e registerDefect RegisterDefectIs []
/-- A constant body: None for every name. Neither argument is looked at and nothing changes. -/
def MaxCountIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := gives W.none
theorem maxCount_only : Only (fun a s R => MaxCountIs W a s (Ret R) (Err R)) (maxCount W) := by same_e maxCount MaxCountIs []
/-- A constant body: NotImplementedError without arguments. Neither `self` nor an argument is looked at and nothing changes. -/
def NotHereIs (a : O × List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := h (W.exc "NotImplementedError" []) s
theorem notHere_only : Only (fun a s R => NotHereIs W a s (Ret R) (Err R)) (notHere W) := by same_e notHere NotHereIs []
/-- A value that is no str, and a str without surrogates, is given as it is. A str with surrogates becomes a Header with the charset unknown-8bit and the name. -/
def SanitizeIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, str)" [a.2.2]; if b = false then gives a.2.2 else ask b := "_has_surrogates(_)" [a.2.2];
  if b = true then Go h (W.call "header.Header(_, charset=_, header_name=_)" [a.2.2, W.glob "_charset.UNKNOWN8BIT", a.2.1]) s k else gives a.2.2
theorem sanitize_only : Only (fun a s R => SanitizeIs W a s (Ret R) (Err R)) (sanitize W) := by same_e sanitize SanitizeIs [header8]
/-- The first line is split at its first `:` into the name and the value; without one the unpacking raises. The value with all other lines, joined by nothing, loses blanks, tabs, CR and LF at its left, and CR and LF at its right. The name is not changed. -/
def SourceParseIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_[_]" [a.2, W.int 0]; after l := W.call "_.split(_, _)" [l, W.s ":", W.int 1]; after p := W.pair l; after r := W.call "_[_:]" [a.2, W.int 1]; after r := W.items r;
  after v := W.call "_.join(_)" [W.s "", W.tup (p.2 :: r)]; after v := W.call "_.lstrip(_)" [v, W.s " \t\r\n"]; after v := W.call "_.rstrip(_)" [v, W.s "\r\n"]; gives (W.tup [p.1, v])
theorem sourceParse_only : Only (fun a s R => SourceParseIs W a s (Ret R) (Err R)) (sourceParse W) := by same_e sourceParse SourceParseIs []
/-- The name is checked by `validate_header_name`; then the pair of the name and the value as they are. -/
def StoreParseIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call "validate_header_name(_)" [a.2.1]; gives (W.tup [a.2.1, a.2.2])
theorem storeParse_only : Only (fun a s R => StoreParseIs W a s (Ret R) (Err R)) (storeParse W) := by same_e storeParse StoreParseIs []
/-- What `_sanitize_header` of `self` gives for the name and the value -/
def FetchParseIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_._sanitize_header(_, _)" [a.1, a.2.1, a.2.2]) s k
theorem fetchParse_only : Only (fun a s R => FetchParseIs W a s (Ret R) (Err R)) (fetchParse W) := by same_e fetchParse FetchParseIs []
/-- What `_fold` of `self` gives, always with `sanitize=True` -/
def FoldIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_._fold(_, _, sanitize=_)" [a.1, a.2.1, a.2.2, W.bool true]) s k
theorem fold_only : Only (fun a s R => FoldIs W a s (Ret R) (Err R)) (fold W) := by same_e fold FoldIs []
/-- `sanitize` is what `cte_type == '7bit'` gives; the text of `_fold` is encoded as ascii with surrogateescape. -/
def FoldBinaryIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "cte_type" a.1; after b := W.call "_ == _" [t, W.s "7bit"]; after f := W.call "_._fold(_, _, sanitize=_)" [a.1, a.2.1, a.2.2, b]; Go h (W.call "_.encode(_, _)" [f, W.s "ascii", W.s "surrogateescape"]) s k
theorem foldBinary_only : Only (fun a s R => FoldBinaryIs W a s (Ret R) (Err R)) (foldBinary W) := by same_e foldBinary FoldBinaryIs []
/-- The text is `name: ` by `%`, then what the header encodes to, then the line separator, joined by nothing. A str becomes a Header with the name; with surrogates it becomes one of unknown-8bit if `sanitize` is true, and is put in as it is, unfolded, if not. Anything else is
taken for a Header, and None for no header at all. `encode` gets the policy's `linesep`, and as `maxlinelen` 0 where `max_line_length` is None, else its value. `linesep` is read again for the end. -/
def FoldWithIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let last (parts : List O) (s : U) : Prop := after e := W.attr "linesep" a.1; Go h (W.call "_.join(_)" [W.s "", W.lst (parts ++ [e])]) s k
  after first := W.call "_ % _" [W.s "%s: ", a.2.1];
  let withHeader (hd : O) (s : U) : Prop :=
    let go (len : O) (s : U) : Prop := after e := W.attr "linesep" a.1; after t := W.call "_.encode(linesep=_, maxlinelen=_)" [hd, e, len]; last [first, t] s
    after m := W.attr "max_line_length" a.1; if W.isNone m = true then go (W.int 0) s else after m := W.attr "max_line_length" a.1; go m s
  let orNone (hd : O) (s : U) : Prop := if W.isNone hd = true then last [first] s else withHeader hd s
  after b := W.test "isinstance(_, str)" [a.2.2.1]; if b = false then orNone a.2.2.1 s else
  ask b := "_has_surrogates(_)" [a.2.2.1]; if b = false then (after hd := W.call "header.Header(_, header_name=_)" [a.2.2.1, a.2.1]; orNone hd s) else
  after b := W.truth a.2.2.2; if b = true then (after hd := W.call "header.Header(_, charset=_, header_name=_)" [a.2.2.1, W.glob "_charset.UNKNOWN8BIT", a.2.1]; orNone hd s) else last [first, a.2.2.1] s
theorem foldWith_only : Only (fun a s R => FoldWithIs W a s (Ret R) (Err R)) (foldWith W) := by
  same_e foldWith FoldWithIs [foldParts, header8, W.isNone_none, List.cons_append, List.nil_append]

/-! ### policy.py -/

/-- Unless `header_factory` is one of the keywords, the instance gets a new HeaderRegistry of its own, by `object.__setattr__`. Then `__init__` of the class above gets all keywords. -/
def NewInitIs (a : O × List (O × O)) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let rest (s : U) : Prop := then! W.call "super().__init__(**_)" [a.1, W.clo "dict" (a.2.map fun p => W.tup [p.1, p.2])]; gives ()
  if a.2.any (fun p => W.same p.1 (W.s "header_factory")) = true then rest s else after r := W.call "HeaderRegistry()" []; then! W.call "object.__setattr__(_, _, _)" [a.1, W.s "header_factory", r]; rest s
theorem newInit_only : Only (fun a s R => NewInitIs W a s (Ret R) (Err R)) (newInit W) := by
  same_e newInit NewInitIs []
  cases List.any _ _ <;> simp
/-- `max_count` of what the header factory holds for the name -/
def NewMaxCountIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after f := W.attr "header_factory" a.1; after c := W.call "_[_]" [f, a.2]; Go h (W.attr "max_count" c) s k
theorem newMaxCount_only : Only (fun a s R => NewMaxCountIs W a s (Ret R) (Err R)) (newMaxCount W) := by same_e newMaxCount NewMaxCountIs []
/-- The name is checked. A value with a `name` that is the same in lower case is stored as it is. A str of more than one line (by `splitlines`) is a ValueError. Anything else goes through `header_factory` with the name. The name of the pair is always the one that was given. -/
def NewStoreIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let make (s : U) : Prop := after v := W.call "_.header_factory(_, _)" [a.1, a.2.1, a.2.2]; gives (W.tup [a.2.1, v])
  let text (s : U) : Prop := after b := W.test "isinstance(_, str)" [a.2.2]; if b = true then
      (after l := W.call "_.splitlines()" [a.2.2]; after n := W.num "len(_)" [l]; if n > 1 then raises "ValueError" (cs "Header values may not contain linefeed or carriage return characters") else make s) else make s
  then! W.call "validate_header_name(_)" [a.2.1]; after b := W.test "hasattr(_, 'name')" [a.2.2]; if b = true then
    (after m := W.attr "name" a.2.2; after x := W.call "_.lower()" [m]; after y := W.call "_.lower()" [a.2.1]; after b := W.test "_ == _" [x, y]; if b = true then gives (W.tup [a.2.1, a.2.2]) else text s)
  else text s
theorem newStore_only : Only (fun a s R => NewStoreIs W a s (Ret R) (Err R)) (newStore W) := by same_e newStore NewStoreIs [decide_eq_true_eq]
/-- A value with a `name` is given as it is; any other is split at its line ends, joined by nothing, and goes through `header_factory` with the name. -/
def NewFetchIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "hasattr(_, 'name')" [a.2.2]; if b = true then gives a.2.2 else
  after l := W.call "linesep_splitter.split(_)" [a.2.2]; after v := W.call "_.join(_)" [W.s "", l]; Go h (W.call "_.header_factory(_, _)" [a.1, a.2.1, v]) s k
theorem newFetch_only : Only (fun a s R => NewFetchIs W a s (Ret R) (Err R)) (newFetch W) := by same_e newFetch NewFetchIs []
/-- What `_fold` of `self` gives, always with `refold_binary=True` -/
def NewFoldIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_._fold(_, _, refold_binary=_)" [a.1, a.2.1, a.2.2, W.bool true]) s k
theorem newFold_only : Only (fun a s R => NewFoldIs W a s (Ret R) (Err R)) (newFold W) := by same_e newFold NewFoldIs []
/-- `refold_binary` is what `cte_type == '7bit'` gives; the text of `_fold` is encoded with surrogateescape, as utf8 if the policy's `utf8` is true, else as ascii. -/
def NewFoldBinaryIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.attr "cte_type" a.1; after b := W.call "_ == _" [t, W.s "7bit"]; after f := W.call "_._fold(_, _, refold_binary=_)" [a.1, a.2.1, a.2.2, b]; after u := W.attr "utf8" a.1; after u := W.truth u;
  Go h (W.call "_.encode(_, _)" [f, if u = true then W.s "utf8" else W.s "ascii", W.s "surrogateescape"]) s k
theorem newFoldBinary_only : Only (fun a s R => NewFoldBinaryIs W a s (Ret R) (Err R)) (newFoldBinary W) := by same_e newFoldBinary NewFoldBinaryIs []
/-- There are lines and the first, with the name and 2 more, is longer than `maxlen`, or one of the others is -/
def TooLongIs (h : O → U → Prop) (n : Nat) (lines name maxlen : O) (s : U) (k : Bool → U → Prop) : Prop :=
  let others (s : U) : Prop := after r := W.call "_[_:]" [lines, W.int 1]; AnyIn W h n r (fun x s k => after m := W.num "len(_)" [x]; Go h (W.test "_ > _" [W.int m, maxlen]) s k) s k
  after b := W.truth lines; if b = true then (after l := W.call "_[_]" [lines, W.int 0]; after p := W.num "len(_)" [l]; after q := W.num "len(_)" [name]; after b := W.test "_ > _" [W.int (p + q + 2), maxlen];
    if b = true then gives true else others s) else others s
theorem tooLong_is {h : O → U → Prop} {n : Nat} {lines name maxlen : O} {s : U} {k : Bool → U → Prop} : Tries (tooLong W n lines name maxlen s) k h ↔ TooLongIs W h n lines name maxlen s k := by part_e tooLong TooLongIs []
/-- A value with a `name` folds itself with this policy. Any other is split at its line ends. It is made a header by `header_factory`, from its lines joined by nothing, and that folds itself, if `refold_source` is `all`; or is `long` and a line is too long, where the limit is `max_line_length`
or, if that is false, `sys.maxsize`; or `utf8` is false and the value is not ascii; or `utf8` and `refold_binary` (False if it is left out) are true and the value has surrogates. In all other cases the text is the name, `: `, the lines joined by `linesep`, and `linesep`. -/
def NewFoldWithIs (n : Nat) (a : O × O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let main (maxlen : O) (s : U) : Prop :=
    after lines := W.call "linesep_splitter.split(_)" [a.2.2.1];
    let again (s : U) : Prop := after v := W.call "_.join(_)" [W.s "", lines]; after hd := W.call "_.header_factory(_, _)" [a.1, a.2.1, v]; Go h (W.call "_.fold(policy=_)" [hd, a.1]) s k
    let keep (s : U) : Prop := after x := W.call "_ + _" [a.2.1, W.s ": "]; after e := W.attr "linesep" a.1; after y := W.call "_.join(_)" [e, lines]; after x := W.call "_ + _" [x, y]; after e := W.attr "linesep" a.1; Go h (W.call "_ + _" [x, e]) s k
    let binary (s : U) : Prop :=
      after u := W.attr "utf8" a.1; after u := W.truth u; if u = false then (ask b := "_.isascii()" [a.2.2.1]; if b = false then again s else keep s) else
      after b := W.truth (a.2.2.2.getD (W.bool false)); if b = true then (ask b := "_has_surrogates(_)" [a.2.2.1]; if b = true then again s else keep s) else keep s
    after r := W.attr "refold_source" a.1; after b := W.test "_ == _" [r, W.s "all"]; if b = true then again s else
    after r := W.attr "refold_source" a.1; after b := W.test "_ == _" [r, W.s "long"]; if b = true then (with b := (TooLongIs W h n lines a.2.1) maxlen; if b = true then again s else binary s) else binary s
  after b := W.test "hasattr(_, 'name')" [a.2.2.1]; if b = true then Go h (W.call "_.fold(policy=_)" [a.2.2.1, a.1]) s k else
  after m := W.attr "max_line_length" a.1; after b := W.truth m; if b = true then after m := W.attr "max_line_length" a.1; main m s else main (W.glob "sys.maxsize") s
theorem newFoldWith_only (n : Nat) : Only (fun a s R => NewFoldWithIs W n a s (Ret R) (Err R)) (newFoldWith W n) := by
  same_e newFoldWith NewFoldWithIs [tooLong_is, Bool.not_eq_true']
end
end PyLean.CoreLibs.EmailMod
