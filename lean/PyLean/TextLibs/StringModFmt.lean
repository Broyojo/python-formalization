import PyLean.UnicodeObj.FormatStr
import PyLean.TextLibs.StringModTpl

/-!
`string.Formatter`, `Lib/string/__init__.py:206-323` (CPython 3.15.2).

Scope. Objects are of any type `O`; the builtins the default methods call are a structure of
fallible functions (`FB`): `str()`, `repr()`, `ascii()`, `format(value, spec)`, `getattr(obj,
name)`, `obj[key]` (key an int or a str), the `str` object of a text, and the `tuple`/`dict` that
`*args`/`**kwargs` build. Every method reaches the others through `self`, so a subclass may
override any of them: `FSelf` holds what `self.parse`, `self.get_field`, `self.get_value`,
`self.convert_field`, `self.format_field`, `self.check_unused_args`, `self.vformat` and
`self._vformat` do, and each default method is modelled against an arbitrary `FSelf`. Callbacks
are functions of their arguments (state a callback keeps between calls is not modelled).
`self.parse(...)` returns an iterable of 4-tuples `(literal_text, field_name, format_spec,
conversion)` of `str`/`None` (the documented contract); it is consumed lazily, so it is a run
(`PRun`): the items it yields, then how it ends (exhausted, or the exception of a `next`).
`auto_arg_index` is an int or `False`; `used_args` is a set of the keys `get_field` returns (an
int or a str), kept as its distinct elements in the order added. The C helpers are the
`UnicodeObj` models of `Objects/stringlib/unicode_format.h` (`markupNext`, `parserItem`,
`fieldInteger`, `fieldNameNext`), run one step per `next`.
-/

namespace PyLean.TextLibs.StringMod

open PyLean
open PyLean.UnicodeObj (markupNext parserItem fieldInteger fieldNameNext isFieldStop NameStep GKey)

/-- A key of `get_value` and of `obj[key]`: an int or a str. -/
inductive FKey where
  | int (i : Int)
  | str (s : Str)
  deriving Repr, DecidableEq

/-- The builtins the default methods call. -/
structure FB (O : Type) where
  str : O → Py Str
  repr : O → Py Str
  ascii : O → Py Str
  format : O → Str → Py Str
  getattr : O → Str → Py O
  getitem : O → FKey → Py O
  ofStr : Str → O
  tuple : List O → O
  dict : List (Str × O) → O

/-- A format string as `parse` receives it: a `str`, `None`, or anything else (by type name). -/
inductive FS where
  | str (s : Str)
  | none
  | other (tp : String)
  deriving Repr, DecidableEq

def FS.ofOpt : Option Str → FS
  | some s => .str s
  | Option.none => .none

/-- `(literal_text, field_name, format_spec, conversion)`. -/
abbrev Item := Str × Option Str × Option Str × Option Str

/-- What iterating `self.parse(format_string)` gives: the items, then the exception that ended
it (`none`: exhausted). -/
structure PRun where
  items : List Item
  stop : Option PyExc
  deriving DecidableEq

/-- `auto_arg_index`: an int, or `False` after a manual field. -/
inductive AutoIdx where
  | idx (n : Nat)
  | off
  deriving Repr, DecidableEq

/-- What the methods do when called through `self`. -/
structure FSelf (O : Type) where
  parse : FS → Py PRun
  getField : Str → O → O → Py (O × FKey)
  getValue : FKey → O → O → Py O
  convertField : O → Option Str → Py O
  formatField : O → Str → Py Str
  checkUnused : List FKey → O → O → Py Unit
  vformat : FS → O → O → Py Str
  vformatI : FS → O → O → List FKey → Int → AutoIdx → Py (Str × AutoIdx × List FKey)

/-! ## `_string` -/

/-- `formatteriter_next` repeated: the lazy run of `_string.formatter_parser(s)`
(unicode_format.h:996-1060, 1103-1123). `fuel` is more than the length of `s`. -/
def parserRun : Nat → List Nat → PRun
  | 0, _ => ⟨[], some .modelFuel⟩
  | fuel + 1, s =>
    match markupNext s with
    | .error e => ⟨[], some e⟩
    | .ok Option.none => ⟨[], Option.none⟩
    | .ok (some (lit, field, rest)) =>
      let r := parserRun fuel rest
      ⟨parserItem lit field :: r.items, r.stop⟩

/-- The first part of `_string.formatter_field_name_split(name)` (unicode_format.h:1239-1284 with
`field_name_split`, :320-389, `auto_number` NULL): an int for a decimal integer, else the str.
The rest is an iterator, consumed later. -/
def fnsFirst (s : Str) : Py FKey := do
  let first := s.takeWhile (fun c => !isFieldStop c)
  match ← fieldInteger first with
  | some n => .ok (.int n)
  | Option.none => .ok (.str first)

/-- The rest of the field name, which the iterator walks. -/
def fnsRest (s : Str) : Str := s.dropWhile (fun c => !isFieldStop c)

/-! ## The methods -/

/-- `Formatter.format`, `Lib/string/__init__.py:209-210`. -/
def fFormat {O : Type} (B : FB O) (self : FSelf O) (fs : FS) (args : List O)
    (kwargs : List (Str × O)) : Py Str :=
  self.vformat fs (B.tuple args) (B.dict kwargs)

/-- The call `formatter.format(*pos, **kw)` against the signature
`format(self, format_string, /, *args, **kwargs)`, `Lib/string/__init__.py:209`: the first
positional argument is `format_string` (`fsOf` says what kind of object it is), the others are
`args`; every keyword, `format_string` too (the parameter is positional-only), lands in `kwargs`;
with no positional argument the call raises before the body runs. -/
def fFormatCall {O : Type} (B : FB O) (self : FSelf O) (fsOf : O → FS) (pos : List O)
    (kw : List (Str × O)) : Py Str :=
  match pos with
  | [] => .error (.typeError "Formatter.format() missing 1 required positional argument: 'format_string'")
  | f :: rest => fFormat B self (fsOf f) rest kw

/-- `Formatter.vformat`, `Lib/string/__init__.py:212-216`. -/
def fVformat {O : Type} (self : FSelf O) (fs : FS) (args kwargs : O) : Py Str := do
  let (result, _, used) ← self.vformatI fs args kwargs [] 2 (.idx 0)
  self.checkUnused used args kwargs
  .ok result

/-- `used_args.add(key)`. -/
def addKey (used : List FKey) (k : FKey) : List FKey := if k ∈ used then used else used ++ [k]

/-- `str(n)` of an int. -/
def decStr (n : Nat) : Str := (toString n).toList.map Char.toNat

def errManualToAuto : PyExc :=
  .valueError "cannot switch from manual field specification to automatic field numbering"

def errAutoToManual : PyExc :=
  .valueError "cannot switch from automatic field numbering to manual field specification"

/-- `Lib/string/__init__.py:236-251`: the field name and `auto_arg_index` after the numbering
checks. -/
def renumber (first : FKey) (fn : Str) (ai : AutoIdx) : Py (Str × AutoIdx) :=
  match first with
  | .str [] =>
    match ai with
    | .off => .error errManualToAuto
    | .idx n => .ok (decStr n ++ fn, .idx (n + 1))
  | .int _ =>
    match ai with
    | .idx (_ + 1) => .error errAutoToManual
    | _ => .ok (fn, .off)
  | .str _ => .ok (fn, ai)

/-- The `for` loop of `_vformat`, `Lib/string/__init__.py:223-268`, over the run of
`self.parse(format_string)`. -/
def vfLoop {O : Type} (self : FSelf O) (args kwargs : O) (depth : Int) :
    List Item → Option PyExc → List Str → AutoIdx → List FKey → Py (Str × AutoIdx × List FKey)
  | [], Option.none, result, ai, used => .ok (result.flatten, ai, used)
  | [], some e, _, _, _ => .error e
  | (lit, fname, spec, conv) :: rest, stop, result, ai, used => do
    let result := if lit ≠ [] then result ++ [lit] else result
    match fname with
    | Option.none => vfLoop self args kwargs depth rest stop result ai used
    | some fn =>
      let first ← fnsFirst fn
      let (fn, ai) ← renumber first fn ai
      let (obj, argUsed) ← self.getField fn args kwargs
      let used := addKey used argUsed
      let obj ← self.convertField obj conv
      let (spec, ai, used) ← self.vformatI (FS.ofOpt spec) args kwargs used (depth - 1) ai
      let text ← self.formatField obj spec
      vfLoop self args kwargs depth rest stop (result ++ [text]) ai used

/-- `Formatter._vformat`, `Lib/string/__init__.py:218-270`: the text, `auto_arg_index`, and
`used_args` after the call. -/
def fVformatI {O : Type} (self : FSelf O) (fs : FS) (args kwargs : O) (used : List FKey)
    (depth : Int) (ai : AutoIdx) : Py (Str × AutoIdx × List FKey) :=
  if depth < 0 then .error (.valueError "Max string recursion exceeded")
  else do
    let run ← self.parse fs
    vfLoop self args kwargs depth run.items run.stop [] ai used

/-- `Formatter.get_value`, `Lib/string/__init__.py:272-276`. -/
def fGetValue {O : Type} (B : FB O) (key : FKey) (args kwargs : O) : Py O :=
  match key with
  | .int _ => B.getitem args key
  | .str _ => B.getitem kwargs key

/-- `Formatter.check_unused_args`, `Lib/string/__init__.py:278-279`. -/
def fCheckUnused {O : Type} (_used : List FKey) (_args _kwargs : O) : Py Unit := .ok ()

/-- `Formatter.format_field`, `Lib/string/__init__.py:281-282`. -/
def fFormatField {O : Type} (B : FB O) (value : O) (spec : Str) : Py Str := B.format value spec

/-- `Formatter.convert_field`, `Lib/string/__init__.py:284-294`. -/
def fConvertField {O : Type} (B : FB O) (value : O) (conv : Option Str) : Py O :=
  match conv with
  | Option.none => .ok value
  | some c =>
    if c = [115] then B.ofStr <$> B.str value
    else if c = [114] then B.ofStr <$> B.repr value
    else if c = [97] then B.ofStr <$> B.ascii value
    else .error (.valueError ("Unknown conversion specifier " ++ UnicodeObj.toLeanString c))

/-- `Formatter.parse`, `Lib/string/__init__.py:296-305`: `_string.formatter_parser`, whose first
check refuses anything but a `str`. -/
def fParse (fs : FS) : Py PRun :=
  match fs with
  | .str s => .ok (parserRun (s.length + 1) s)
  | .none => .error (.typeError "expected str, got NoneType")
  | .other tp => .error (.typeError s!"expected str, got {tp}")

/-- The loop of `get_field`, `Lib/string/__init__.py:318-322`, one `next` of the field-name
iterator (`fieldnameiter_next`) then one `getattr` or `[]`. -/
def walkRest {O : Type} (B : FB O) : Nat → O → Str → Py O
  | 0, _, _ => .error .modelFuel
  | fuel + 1, o, rest => do
    match ← fieldNameNext rest with
    | .done => .ok o
    | .attr name r => walkRest B fuel (← B.getattr o name) r
    | .item (.idx n) r => walkRest B fuel (← B.getitem o (.int n)) r
    | .item (.name s) r => walkRest B fuel (← B.getitem o (.str s)) r

/-- `Formatter.get_field`, `Lib/string/__init__.py:307-323`. -/
def fGetField {O : Type} (B : FB O) (self : FSelf O) (fn : Str) (args kwargs : O) : Py (O × FKey) := do
  let first ← fnsFirst fn
  let obj ← self.getValue first args kwargs
  let obj ← walkRest B ((fnsRest fn).length + 1) obj (fnsRest fn)
  .ok (obj, first)

/-! ## `Formatter()` itself -/

/-- `self._vformat` of a `Formatter` whose `_vformat` is the default one: the recursion ends
because `recursion_depth` goes down and the body raises below 0. -/
def defaultVI {O : Type} (other : FSelf O) : Nat → FS → O → O → List FKey → Int → AutoIdx →
    Py (Str × AutoIdx × List FKey)
  | 0, _, _, _, _, _, _ => .error .modelFuel
  | fuel + 1, fs, args, kwargs, used, depth, ai =>
    fVformatI { other with vformatI := defaultVI other fuel } fs args kwargs used depth ai

/-- An instance of a class whose `parse`, `get_value`, `convert_field`, `format_field` and
`check_unused_args` are those of `base`, and whose `get_field`, `vformat` and `_vformat` are
`Formatter`'s. The recursion of `_vformat` starts at depth 2 and stops below 0, so 5 levels of
fuel are never exhausted from `vformat`. -/
def buildSelf {O : Type} (B : FB O) (base : FSelf O) : FSelf O :=
  let withField : FSelf O := { base with getField := fGetField B base }
  let withVI : FSelf O := { withField with vformatI := defaultVI withField 5 }
  { withVI with vformat := fVformat withVI }

/-- `Formatter`'s own `parse`, `get_value`, `convert_field`, `format_field`,
`check_unused_args` (the other three are set by `buildSelf`). -/
def baseDefault {O : Type} (B : FB O) : FSelf O :=
  { parse := fParse
    getField := fun _ _ _ => .error .modelFuel
    getValue := fGetValue B
    convertField := fConvertField B
    formatField := fFormatField B
    checkUnused := fCheckUnused
    vformat := fun _ _ _ => .error .modelFuel
    vformatI := fun _ _ _ _ _ _ => .error .modelFuel }

/-- `Formatter()`: every method the default one. -/
def defaultSelf {O : Type} (B : FB O) : FSelf O := buildSelf B (baseDefault B)

end PyLean.TextLibs.StringMod
