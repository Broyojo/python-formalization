import PyLean.CoreLibs.ArgMod.ParseRows

/-!
The constructors of the actions, `_AttributeHolder`, `Namespace`, `FileType` and other small functions. Lib/argparse.py, CPython 3.15.2.

An object is the list of its attributes, in the order in which they are set.
-/

namespace PyLean.CoreLibs.ArgMod.Small

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false

abbrev Attrs (U : Type) := List (String × Val U)
def valueError {ω U α : Type} (t : PStr) : M ω U α := raise (.py "ValueError" t)

section
variable {ω U : Type} (W : World ω U)

/-! ### Constructors -/

/-- The arguments of a constructor. -/
structure Args (U : Type) where
  opts : List PStr := []
  dest : PStr := []
  nargs : Val U := .none
  const : Val U := .none
  dflt : Val U := .none
  type : Val U := .none
  choices : Val U := .none
  required : Val U := .bool false
  help : Val U := .none
  metavar : Val U := .none
  deprecated : Val U := .bool false
def strsV (l : List PStr) : Val U := .list (l.map .str)
/-- `Action.__init__`, :1001-1023. -/
def action (a : Args U) : Attrs U := [("option_strings", strsV a.opts), ("dest", .str a.dest), ("nargs", a.nargs), ("const", a.const), ("default", a.dflt), ("type", a.type),
  ("choices", a.choices), ("required", a.required), ("help", a.help), ("metavar", a.metavar), ("deprecated", a.deprecated)]
/-- `v == 0` and `v != '?'`; another object answers for itself. -/
def isZero (v : Val U) : M ω U Bool := match v with
  | .int n => pure (n == 0) | .bool b => pure (!b) | .other _ => run (W.eq v (.int 0)) | _ => pure false
def notOpt (v : Val U) : M ω U Bool := match v with
  | .str s => pure (s != cs "?") | .other _ => do pure (!(← run (W.eq v (.str (cs "?"))))) | _ => pure true
def isNone : Val U → Bool | .none => true | _ => false
/-- The two checks of `_StoreAction` and `_AppendAction`, and `Action.__init__`. -/
def checked (zero : String) (a : Args U) : M ω U (Attrs U) := do
  if ← isZero W a.nargs then valueError (cs zero)
  else if isNone a.const then pure (action a)
  else do
    if ← notOpt W a.nargs then valueError (cs "nargs must be '?' to supply const") else pure (action a)
/-- `_StoreAction.__init__`, :1100-1129. -/
def store := checked W "nargs for store actions must be != 0; if you have nothing to store, actions such as store true or store const may be more appropriate"
/-- `_AppendAction.__init__`, :1200-1229. -/
def append := checked W "nargs for append actions must be != 0; if arg strings are not supplying the value to append, the append const action may be more appropriate"
/-- `_StoreConstAction.__init__`, :1137-1154. -/
def storeConst (a : Args U) : Attrs U := action { opts := a.opts, dest := a.dest, nargs := .int 0, const := a.const, dflt := a.dflt, required := a.required, help := a.help, deprecated := a.deprecated }
/-- `_StoreTrueAction.__init__`, :1162-1176. -/
def storeTrue (a : Args U) : Attrs U := storeConst { opts := a.opts, dest := a.dest, const := .bool true, deprecated := a.deprecated, required := a.required, help := a.help, dflt := a.dflt }
/-- `_StoreFalseAction.__init__`, :1181-1195. -/
def storeFalse (a : Args U) : Attrs U := storeConst { opts := a.opts, dest := a.dest, const := .bool false, dflt := a.dflt, required := a.required, help := a.help, deprecated := a.deprecated }
/-- `_AppendConstAction.__init__`, :1240-1258. -/
def appendConst (a : Args U) : Attrs U := action { opts := a.opts, dest := a.dest, nargs := .int 0, const := a.const, dflt := a.dflt, required := a.required, help := a.help, metavar := a.metavar, deprecated := a.deprecated }
/-- `_CountAction.__init__`, :1269-1283. -/
def count (a : Args U) : Attrs U := action { opts := a.opts, dest := a.dest, nargs := .int 0, dflt := a.dflt, required := a.required, help := a.help, deprecated := a.deprecated }
/-- `_HelpAction.__init__`, :1294-1306. -/
def help (a : Args U) : Attrs U := action { opts := a.opts, dest := a.dest, dflt := a.dflt, nargs := .int 0, help := a.help, deprecated := a.deprecated }
/-- `_VersionAction.__init__`, :1315-1330: `deprecated` is not used. -/
def version (a : Args U) (v : Val U) : Attrs U :=
  let h := match a.help with | .none => .str (cs "show program's version number and exit") | h => h
  action { opts := a.opts, dest := a.dest, dflt := a.dflt, nargs := .int 0, help := h } ++ [("version", v)]
/-- `_ChoicesPseudoAction.__init__`, :1346-1352. -/
def pseudo (name : PStr) (aliases : List PStr) (h : Val U) : Attrs U :=
  let m := if aliases ≠ [] then name ++ (cs " (" ++ join (cs ", ") aliases ++ cs ")") else name
  action { opts := [], dest := name, help := h, metavar := .str m }
/-- `_SubParsersAction.__init__`, :1354-1377; `m`, `l` and `d` are the new dict, list and set. -/
def subParsers (a : Args U) (prog cls : Val U) (m l d : U) : Attrs U :=
  [("_prog_prefix", prog), ("_parser_class", cls), ("_name_parser_map", .other m), ("_choices_actions", .other l), ("_deprecated", .other d), ("_color", .bool true)] ++
  action { opts := a.opts, dest := a.dest, nargs := .str (cs "A..."), choices := .other m, required := a.required, help := a.help, metavar := a.metavar }
/-- One pass of the loop of `BooleanOptionalAction.__init__`, :1057-1077: the option string of the opposite, if there is one. -/
def negation (o : PStr) : Except PStr (Option PStr) := match o with
  | a :: b :: c :: r =>
    if a = b then if (c :: r).take 3 = [110, 111, 45] then .error o else .ok (some (a :: b :: cs "no-" ++ c :: r))
    else if (b :: c :: r).take 2 = [110, 111] then .error o else .ok (some (a :: cs "no" ++ b :: c :: r))
  | _ => .ok none
def negations : List PStr → Except PStr (List PStr × List PStr)
  | [] => .ok ([], [])
  | o :: l => match negation o with
    | .error e => .error e
    | .ok n => match negations l with
      | .error e => .error e
      | .ok (all, neg) => .ok (o :: n.toList ++ all, n.toList ++ neg)
/-- `BooleanOptionalAction.__init__`, :1049-1087. -/
def boolean (a : Args U) : Except (Exc U) (Attrs U) := match negations a.opts with
  | .error o => .error (.py "ValueError" (cs "invalid option name " ++ repr o ++ cs " for BooleanOptionalAction"))
  | .ok (all, neg) => .ok (action { opts := all, dest := a.dest, nargs := .int 0, dflt := a.dflt, required := a.required, help := a.help, deprecated := a.deprecated } ++ [("neg_option_strings", strsV neg)])

/-! ### What an object tells about itself -/

/-- `getattr(self, name)` for each of `names`, with the name. -/
def pick (o : Attrs U) (cls : String) : List String → Except (Exc U) (List (String × Val U))
  | [] => .ok []
  | n :: l => match o.lookup n with
    | none => .error (.py "AttributeError" (cs ("'" ++ cls ++ "' object has no attribute '" ++ n ++ "'")))
    | some v => (pick o cls l).map ((n, v) :: ·)
/-- `Action._get_kwargs`, :1025-1039. -/
def actionKwargs (o : Attrs U) (cls : String) := pick o cls ["option_strings", "dest", "nargs", "const", "default", "type", "choices", "required", "help", "metavar", "deprecated"]
/-- `ArgumentParser._get_kwargs`, :2075-2084. -/
def parserKwargs (o : Attrs U) (cls : String) := pick o cls ["prog", "usage", "description", "formatter_class", "conflict_handler", "add_help"]
/-- `Action.format_usage`, :1041-1042. -/
def usage (opts : List PStr) : Except (Exc U) PStr := match opts with
  | [] => .error (.py "IndexError" (cs "list index out of range"))
  | o :: _ => .ok o
/-- `BooleanOptionalAction.format_usage`, :1094-1095. -/
def booleanUsage (opts : List PStr) : PStr := join (cs " | ") opts
/-- `d[k] = v` for the pairs in turn. -/
def dictOf (l : List (PStr × Val U)) : List (PStr × Val U) := l.foldl (fun d q => put q.1 q.2 d) []
/-- `_AttributeHolder.__repr__`, :119-132, for what `_get_args` and `_get_kwargs` give. -/
def holderRepr (ident : PStr → Bool) (cls : PStr) (args : List (Val U)) (kwargs : List (PStr × Val U)) : M ω U PStr := do
  let a ← mapX (reprM W) args
  let k ← mapX (fun q => do
    let r ← reprM W q.2
    pure (q.1 ++ cs "=" ++ r)) (kwargs.filter fun q => ident q.1)
  let star := dictOf (kwargs.filter fun q => !ident q.1)
  if star = [] then pure (cls ++ cs "(" ++ join (cs ", ") (a ++ k) ++ cs ")")
  else do
    let s ← mapX (fun q => do
      let r ← reprM W q.2
      pure (repr q.1 ++ cs ": " ++ r)) star
    pure (cls ++ cs "(" ++ join (cs ", ") (a ++ k ++ [cs "**{" ++ join (cs ", ") s ++ cs "}"]) ++ cs ")")

/-! ### Namespace -/

/-- `Namespace.__init__`, :1539-1541. -/
def nsInit (l : NS U) : NS U := l.foldl (fun ns q => put q.1 q.2 ns) []
/-- `Namespace.__contains__`, :1548-1549. -/
def nsHas (ns : NS U) (k : PStr) : Bool := (ns.lookup k).isSome
/-- The loop of the comparison of two dicts, Objects/dictobject.c:4633-4681. -/
def sameItems (b : NS U) : NS U → M ω U Bool
  | [] => pure true
  | (k, v) :: l => match b.lookup k with
    | none => pure false
    | some w => do if ← eqM W v w then sameItems b l else pure false
/-- `Namespace.__eq__`, :1543-1546: none for NotImplemented, for an object that is no Namespace. -/
def nsEq (a : NS U) (b : Option (NS U)) : M ω U (Option Bool) := match b with
  | none => pure none
  | some b => if a.length ≠ b.length then pure (some false) else do pure (some (← sameItems W b a))
end

/-! ### FileType and the rest -/

/-- What these functions call outside. -/
structure Host (ω U : Type) where
  /-- `warnings.warn(text, category, stacklevel=n)`; `sys.stdin` or `sys.stdout`; `f.buffer`; `open(name, mode, bufsize, encoding, errors)`; `str(e)` of an exception. -/
  warn : PStr → String → Nat → Op ω U Unit
  stdio : Bool → Op ω U (Val U)
  buffer : Val U → Op ω U (Val U)
  open_ : PStr → PStr → Int → Option PStr → Option PStr → Op ω U (Val U)
  text : Exc U → Op ω U PStr
  /-- `sys.argv[0]`, `sys.executable`; `sys.modules['__main__'].__spec__`: none for a KeyError or AttributeError, and None or its name and origin. -/
  argv0 : Op ω U PStr
  executable : Op ω U PStr
  spec : Op ω U (Option (PStr × Option PStr))
  /-- `os.path.basename`. -/
  base : PStr → PStr
structure FileTy where
  mode : PStr := cs "r"
  bufsize : Int := -1
  encoding : Option PStr := none
  errors : Option PStr := none
section
variable {ω U : Type} (W : World ω U) (H : Host ω U)
/-- `FileType.__init__`, :1488-1498. -/
def fileInit (m : PStr) (b : Int) (e r : Option PStr) : M ω U FileTy := do
  run (H.warn (cs "FileType is deprecated. Simply open files after parsing arguments.") "PendingDeprecationWarning" 2)
  pure ⟨m, b, e, r⟩
def std (inp bin : Bool) : M ω U (Val U) := do
  let f ← run (H.stdio inp)
  if bin then run (H.buffer f) else pure f
/-- `FileType.__call__`, :1500-1518. -/
def fileCall (t : FileTy) (s : PStr) : M ω U (Val U) :=
  if s = cs "-" then
    if 114 ∈ t.mode then std H true (decide (98 ∈ t.mode))
    else if 119 ∈ t.mode ∨ 97 ∈ t.mode ∨ 120 ∈ t.mode then std H false (decide (98 ∈ t.mode))
    else valueError (cs "argument \"-\" with mode " ++ repr t.mode)
  else tryX (run (H.open_ s t.mode t.bufsize t.encoding t.errors)) fun e => if isExc W e "OSError" then some (do
      let x ← run (H.text e)
      raise (.argType (cs "can't open '" ++ s ++ cs "': " ++ x))) else none
/-- `FileType.__repr__`, :1520-1526. -/
def fileRepr (cls : PStr) (t : FileTy) : PStr :=
  let kw (n : String) (v : Option PStr) := v.toList.map fun x => cs n ++ cs "=" ++ repr x
  cls ++ cs "(" ++ join (cs ", ") ([repr t.mode] ++ (if t.bufsize = -1 then [] else [intText t.bufsize]) ++ (kw "encoding" t.encoding ++ kw "errors" t.errors)) ++ cs ")"
/-- `s.removesuffix('.__main__')`. -/
def noMain (s : PStr) : PStr := if (cs ".__main__").isSuffixOf s then s.take (s.length - 9) else s
/-- `_prog_name`, :1958-1980. -/
def progName (prog : Option PStr) : M ω U PStr := match prog with
  | some p => pure p
  | none => do
    let a ← run H.argv0
    let sp ← run H.spec
    match sp with
    | none => pure (H.base a)
    | some (name, origin) =>
      if name ≠ cs "__main__" ∧ origin ≠ some a then pure (H.base a)
      else do
        let py ← run H.executable
        let py := H.base py
        pure (if name ≠ cs "__main__" then py ++ cs " -m " ++ noMain name else py ++ cs " " ++ a)
/-- `__getattr__` of the module, :2968-2974. -/
def moduleAttr (n : PStr) : M ω U (Val U) :=
  if n = cs "__version__" then do
    run (H.warn (cs "'__version__' is deprecated and slated for removal in Python 3.20") "DeprecationWarning" 3)
    pure (.str (cs "1.1"))
  else raise (.py "AttributeError" (cs "module 'argparse' has no attribute " ++ repr n))
end
end PyLean.CoreLibs.ArgMod.Small
