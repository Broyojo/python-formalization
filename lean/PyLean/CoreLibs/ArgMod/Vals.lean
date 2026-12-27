import PyLean.CoreLibs.ArgMod.Obj

/-! Values: `_get_value`, `_check_value`, `_get_values`, and the `__call__` of each action. Lib/argparse.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω U : Type} (W : World ω U) (P : Parser U)

/-! ### Conversion -/

/-- `_registry_get('type', t, t)`, :1612-1613. -/
def typeFn [DecidableEq U] (t : Option U) : TyFn U := (P.types.lookup t).getD (.obj t)
/-- `getattr(t, '__name__', repr(t))`: the `repr` is made first, whether it is used or not. -/
def tyText : Option U → M ω U PStr
  | none => pure (cs "None")
  | some u => do
    let r ← run (W.repr u)
    let n ← run (W.name u)
    pure (n.getD r)
/-- What an exception of a type function becomes, :2799-2809; none if it passes. -/
def typeError (a : Act U) (s : PStr) : Exc U → Option (M ω U (Val U))
  | .argType t => some (argError W a t)
  | e => if isExc W e "TypeError" ∨ isExc W e "ValueError" then some (do
      let n ← tyText W a.type
      argError W a (cs "invalid " ++ n ++ cs " value: " ++ repr s)) else none
/-- `_get_value`, :2790-2812. -/
def getValue [DecidableEq U] (a : Act U) (s : PStr) : M ω U (Val U) :=
  match typeFn P a.type with
  | .ident => pure (.str s)
  | .obj none => err "TypeError" "None is not callable"
  | .obj (some f) =>
    if W.callable f then tryX (run (W.call f s)) (typeError W a s)
    else do
      let r ← run (W.repr f)
      raise (.py "TypeError" (r ++ cs " is not callable"))

/-- `value in choices`; the characters of a str one by one. -/
def inChoices (v : Val U) : Choices U → M ω U Bool
  | .none => pure true
  | .chars s => memM W v (s.map fun c => .str [c])
  | .list l => memM W v l
  | .other u => run (W.contains u v)
/-- The suggestion, :2829-2833. -/
def closest (a : Act U) (v : Val U) : M ω U (Option PStr) :=
  match P.suggest, isStr v with
  | true, some s => do
    let l ← elems W a.choices
    if l.all fun c => (isStr c).isSome then
      let l ← elems W a.choices
      pure (W.closest s (l.filterMap isStr))
    else pure none
  | _, _ => pure none
/-- `_check_value`, :2814-2837. -/
def checkValue (a : Act U) (v : Val U) : M ω U Unit := do
  if ← inChoices W v a.choices then pure ()
  else
    let t ← strM W v
    let l ← elems W a.choices
    let c ← mapX (strM W) l
    let hint ← closest W P a v
    let more := match hint with | some h => cs ", maybe you meant " ++ repr h ++ cs "?" | none => []
    argError W a (cs "invalid choice: " ++ repr t ++ more ++ cs " (choose from " ++ join (cs ", ") (c.map repr) ++ cs ")")

/-- `_get_values`, :2743-2788. -/
def getValues [DecidableEq U] (a : Act U) (args : List PStr) : M ω U (Val U) :=
  if args = [] ∧ a.nargs = .opt then
    let v := if a.opts ≠ [] then a.const else a.dflt
    match v with
    | .str s => if s = SUPPRESS then pure v else getValue W P a s
    | v => pure v
  else if args = [] ∧ a.nargs = .star ∧ a.opts = [] then
    match a.dflt with
    | .none => pure (.list [])
    | v => pure v
  else if args.length = 1 ∧ (a.nargs = .one ∨ a.nargs = .opt) then do
    let v ← getValue W P a (args.headD [])
    checkValue W P a v
    pure v
  else if a.nargs = .rem then do pure (.list (← mapX (getValue W P a) args))
  else if a.nargs = .parser then do
    let l ← mapX (getValue W P a) args
    match l with
    | [] => err "IndexError" "list index out of range"
    | v :: _ => do
      checkValue W P a v
      pure (.list l)
  else if a.nargs = .sup then pure (.str SUPPRESS)
  else do
    let l ← mapX (getValue W P a) args
    eachX (checkValue W P a) l
    pure (.list l)

/-! ### Actions -/

/-- `_copy_items`, :141-150: a copy of a list, a new list for None. -/
def copyItems : Val U → M ω U (Val U)
  | .none => pure (.list [])
  | .other u => run (W.copy u)
  | v => pure v
def noMethod {α : Type} (v : Val U) (m : String) : M ω U α := err "AttributeError" ("'" ++ typeName v ++ "' object has no attribute '" ++ m ++ "'")
/-- `items.append(v)`: the items after it. -/
def appendTo (v : Val U) : Val U → M ω U (Val U)
  | .list l => pure (.list (l ++ [v]))
  | .other u => do
    run (W.append u v)
    pure (.other u)
  | o => noMethod o "append"
/-- `items.extend(v)`. -/
def extendBy (v : Val U) : Val U → M ω U (Val U)
  | .list l => match v with
    | .list m => pure (.list (l ++ m))
    | .str s => pure (.list (l ++ s.map fun c => .str [c]))
    | .other u => do
      let m ← run (W.elems u)
      pure (.list (l ++ m))
    | v => err "TypeError" ("'" ++ typeName v ++ "' object is not iterable")
  | .other u => do
    run (W.extend u v)
    pure (.other u)
  | o => noMethod o "extend"
/-- `count + 1`. -/
def addOne : Val U → M ω U (Val U)
  | .none => pure (.int 1)
  | .int n => pure (.int (n + 1))
  | .bool b => pure (.int (if b then 2 else 1))
  | .str _ => err "TypeError" "can only concatenate str (not \"int\") to str"
  | .list _ => err "TypeError" "can only concatenate list (not \"int\") to list"
  | .other u => run (W.add1 u)
/-- `getattr(namespace, dest, None)`. -/
def getAttr (d : PStr) : M ω U (Val U) := do
  let s ← peek
  pure ((s.ns.lookup d).getD .none)

/-- `parse_known_args(args, None)` of the parser with this number: the namespace and the extras. -/
abbrev Sub (ω U : Type) := Nat → List PStr → Op ω U (NS U × List PStr)

/-- `values` of a `_SubParsersAction`: a list of strings with the name first. -/
def strs : Val U → Option (PStr × List PStr)
  | .list (.str n :: l) => if l.all fun v => (isStr v).isSome then some (n, l.filterMap isStr) else none
  | _ => none
/-- :1440-1458, for the parser with the number `p`. -/
def runSub (sub : Sub ω U) (p : Nat) (args : List PStr) : M ω U Unit := do
  let r ← run (sub p args)
  eachX (fun q => setAttr q.1 q.2) r.1
  change fun s => { s with unrec := if r.2 = [] then s.unrec else some (s.unrec.getD [] ++ r.2) }
/-- :1431-1458, after the name is stored. -/
def findSub (sub : Sub ω U) (a : Act U) (name : PStr) (args : List PStr) : M ω U Unit :=
  match a.subs.lookup name with
  | none => argError W a (cs "unknown parser " ++ repr name ++ cs " (choices: " ++ join (cs ", ") (a.subs.map (·.1)) ++ cs ")")
  | some p =>
    if name ∈ a.subDepr then do
      run (W.warning P.id (cs "command '" ++ name ++ cs "' is deprecated"))
      runSub sub p args
    else runSub sub p args
/-- `_SubParsersAction.__call__`, :1423-1458. -/
def callSub (sub : Sub ω U) (a : Act U) (values : Val U) : M ω U Unit :=
  match strs values with
  | none => err "TypeError" "~values that are no strings"
  | some (name, args) =>
    if a.dest ≠ SUPPRESS then do
      setAttr a.dest (.str name)
      findSub W P sub a name args
    else findSub W P sub a name args

/-- `action(parser, namespace, values, option_string)`. -/
def callAction (sub : Sub ω U) (a : Act U) (v : Val U) (os : Option PStr) : M ω U Unit :=
  match a.kind with
  /- `_StoreAction`, :1131-1132 -/
  | .store => setAttr a.dest v
  /- `_StoreConstAction`, :1156-1157 -/
  | .storeConst => setAttr a.dest a.const
  /- `_AppendAction`, :1231-1235 -/
  | .append => do
    let items ← copyItems W (← getAttr a.dest)
    let items ← appendTo W v items
    setAttr a.dest items
  /- `_AppendConstAction`, :1260-1264 -/
  | .appendConst => do
    let items ← copyItems W (← getAttr a.dest)
    let items ← appendTo W a.const items
    setAttr a.dest items
  /- `_ExtendAction`, :1461-1465 -/
  | .extend => do
    let items ← copyItems W (← getAttr a.dest)
    let items ← extendBy W v items
    setAttr a.dest items
  /- `_CountAction`, :1285-1289 -/
  | .count => do
    let n ← addOne W (← getAttr a.dest)
    setAttr a.dest n
  /- `BooleanOptionalAction`, :1090-1092 -/
  | .boolean => match os with
    | some o => if o ∈ a.opts then setAttr a.dest (.bool (decide (o ∉ a.neg))) else pure ()
    | none => pure ()
  /- `_HelpAction`, :1308-1310 -/
  | .help => do
    run (W.printHelp P.id)
    run (W.exit P.id)
  /- `_VersionAction`, :1332-1339 -/
  | .version => do
    let t ← match a.version with
      | some t => pure t
      | none => run (W.version P.id)
    run (W.printText P.id t)
    run (W.exit P.id)
  | .parsers => callSub W P sub a v
  | .user u => W.action u P.id a v os
end
end PyLean.CoreLibs.ArgMod
