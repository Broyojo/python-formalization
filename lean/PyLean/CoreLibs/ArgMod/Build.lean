import PyLean.CoreLibs.ArgMod.Small2Rows

/-!
`_ActionsContainer`, `_ArgumentGroup`, `_MutuallyExclusiveGroup` and the methods of `ArgumentParser` that add arguments. Lib/argparse.py, CPython 3.15.2.

Actions, containers and the dicts and lists that a parser shares with its groups are numbered objects in a store. Keyword arguments are the list of the names that are given, with their values.
-/

namespace PyLean.CoreLibs.ArgMod.Build

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod PyLean.CoreLibs.ArgMod.Small
set_option linter.unusedSectionVars false

/-- The class of an action. -/
inductive Cls (U : Type) where
  | store | storeConst | storeTrue | storeFalse | append | appendConst | count | help | version | parsers | extend | boolean | user (u : U)
  deriving DecidableEq, Repr
/-- An action: `opts` is `option_strings`, `attrs` the other attributes, `owner` the number in `container`. -/
structure Node (U : Type) where
  cls : Cls U := .store
  opts : List PStr := []
  attrs : Attrs U := []
  owner : Nat := 0
  deriving Inhabited
/-- A key of the registry of types: None, an int (a bool is one), a str, or an object, which is known by its identity. -/
inductive TKey (U : Type) where
  | none | int (n : Int) | str (s : PStr) | obj (u : U)
  deriving DecidableEq, Repr
/-- What is registered as a type: `_identity`, or an object. -/
inductive TVal (U : Type) where
  | ident | val (v : Val U)
/-- A list cannot be a key. -/
def keyOf {U : Type} : Val U → Option (TKey U)
  | .none => some .none | .bool b => some (.int b.toNat) | .int n => some (.int n) | .str s => some (.str s) | .other u => some (.obj u) | .list _ => none
def unhashable : PStr := cs "cannot use 'list' as a dict key (unhashable type: 'list')"
inductive Sort_ where
  | parser | group | mutex (parent : Nat) (required : Bool)
  deriving DecidableEq, Repr
/-- A container; `core` is what it shares. -/
structure Cont (U : Type) where
  sort : Sort_ := .parser
  core : Nat := 0
  chars : PStr := [45]
  handler : PStr := cs "error"
  argDefault : Val U := .none
  title : Option PStr := none
  description : Val U := .none
  /-- `_group_actions`, `_action_groups`; `_positionals`, `_optionals`, `_subparsers` of a parser. -/
  gacts : List Nat := []
  groups : List Nat := []
  pos : Nat := 0
  opt : Nat := 0
  sub : Option Nat := none
  /-- What `ArgumentParser.__init__` keeps for later, :2032-2041, and `type(self)`, of a parser. -/
  attrs : Attrs U := []
  cls : Val U := .none
  deriving Inhabited
/-- `_actions`, `_option_string_actions`, `_defaults`, `_has_negative_number_optionals`, `_mutually_exclusive_groups`, and the two registries. -/
structure Core (U : Type) where
  acts : List Nat := []
  optMap : List (PStr × Nat) := []
  defaults : NS U := []
  neg : Bool := false
  mutex : List Nat := []
  actions : List (Option PStr × Cls U) := []
  types : List (TKey U × TVal U) := []
  deriving Inhabited
structure BSt (ω U : Type) where
  acts : List (Node U) := []
  conts : List (Cont U) := []
  cores : List (Core U) := []
  ext : ω
abbrev BM (ω U α : Type) := XM (Exc U) (BSt ω U) α
/-- What is outside: `cls(**kwargs)` of a class of the user, with the option strings first; `_format_args(action, None)` and `_expand_help(action)` of the validation formatter; the usage, without spaces around it, that a new formatter of this class for this `prog` gives, without colour, for these actions and these exclusive groups; whether an object is the class `FileType`. -/
structure Shop (ω U : Type) where
  make : U → List PStr → Attrs U → Op ω U (Attrs U × List PStr)
  formatArgs : Node U → Op ω U Unit
  expand : Node U → Op ω U Unit
  usage : Val U → Val U → List Nat → List Nat → Op ω U PStr
  fileType : U → Bool
  /-- The class of this module that the object is, such as `BooleanOptionalAction`. -/
  known : U → Option (Cls U)
  /-- `warnings.warn`, and what `_prog_name` asks for. -/
  host : Host ω U

section
variable {ω U : Type} [DecidableEq U] (W : World ω U) (S : Shop ω U)
def errB {α : Type} (c : String) (t : PStr) : BM ω U α := raise (.py c t)
def call {α : Type} (f : Op ω U α) : BM ω U α := fun s => ((f s.ext).1, { s with ext := (f s.ext).2 })
def lift {α : Type} (m : M ω U α) : BM ω U α := fun s => ((m { ext := s.ext }).1, { s with ext := (m { ext := s.ext }).2.ext })
def getB : BM ω U (BSt ω U) := fun s => (.ok s, s)
def setB (f : BSt ω U → BSt ω U) : BM ω U Unit := fun s => (.ok (), f s)
def BSt.act (s : BSt ω U) (a : Nat) : Node U := s.acts[a]?.getD {}
def BSt.cont (s : BSt ω U) (c : Nat) : Cont U := s.conts[c]?.getD {}
def BSt.core (s : BSt ω U) (c : Nat) : Core U := s.cores[(s.cont c).core]?.getD {}
def BSt.onAct (s : BSt ω U) (a : Nat) (f : Node U → Node U) : BSt ω U := { s with acts := s.acts.modify a f }
def BSt.onCont (s : BSt ω U) (c : Nat) (f : Cont U → Cont U) : BSt ω U := { s with conts := s.conts.modify c f }
/-- A change of what the container `c` shares. -/
def BSt.onCore (s : BSt ω U) (c : Nat) (f : Core U → Core U) : BSt ω U := { s with cores := s.cores.modify (s.cont c).core f }
def attr (o : Attrs U) (n : String) : Val U := (o.lookup n).getD .none
def Node.dest (n : Node U) : PStr := (isStr (attr n.attrs "dest")).getD []
def truthy : Val U → Bool
  | .none => false | .bool b => b | .int n => n ≠ 0 | .str s => s ≠ [] | .list l => !l.isEmpty | .other _ => true

/-! ### Small methods -/

section
variable {K V : Type} [DecidableEq K]
/-- `_registries`: for each name its registry. -/
abbrev Regs (K V : Type) := List (String × List (K × V))
/-- `register`, :1608-1610. -/
def register (g : Regs K V) (name : String) (v : K) (o : V) : Regs K V := put name (put v o ((g.lookup name).getD [])) g
/-- `_registry_get`, :1612-1613. -/
def registryGet (g : Regs K V) (name : String) (v : K) (d : V) : Except (Exc U) V := match g.lookup name with
  | none => .error (.py "KeyError" (cs name))
  | some r => .ok ((r.lookup v).getD d)
/-- `_pop_action_class`, :1833-1835, with `inj` for the object that a key is: the class, and the other keyword arguments. -/
def popClass (g : Regs K V) (inj : K → V) (kw : List (String × K)) (d : K) : Except (Exc U) (V × List (String × K)) :=
  let a := (kw.lookup "action").getD d
  match registryGet g "action" a (inj a) with
  | .ok c => .ok (c, kw.filter fun q => q.1 ≠ "action")
  | .error e => .error e
end

/-- `_registry_get('action', v, v)`, :1612-1613: none for a value that is no class. -/
def findClass (k : Core U) (v : Val U) : Option (Cls U) := match v with
  | .none => k.actions.lookup none
  | .str s => k.actions.lookup (some s)
  | .other u => if W.callable u then some ((S.known u).getD (.user u)) else none
  | _ => none
/-- The same for `action`, where a list is a TypeError. -/
def actionClass (k : Core U) (v : Val U) : BM ω U (Option (Cls U)) := match v with
  | .list _ => errB "TypeError" unhashable
  | v => pure (findClass W S k v)
/-- `register('type', v, o)`, :1608-1610: every container that shares the registry has it. -/
def registerType (c : Nat) (v o : Val U) : BM ω U Unit := match keyOf v with
  | none => errB "TypeError" unhashable
  | some k => setB fun s => s.onCore c fun d => { d with types := put k (.val o) d.types }
/-- `set_defaults`, :1619-1626. -/
def setDefaults (c : Nat) (kw : NS U) : BM ω U Unit := setB fun s =>
  let s := s.onCore c fun k => { k with defaults := kw.foldl (fun d q => put q.1 q.2 d) k.defaults }
  (s.core c).acts.foldl (fun s a => match kw.lookup (s.act a).dest with
    | some v => s.onAct a fun n => { n with attrs := put "default" v n.attrs }
    | none => s) s
/-- `get_default`, :1628-1632. -/
def getDefault (s : BSt ω U) (c : Nat) (d : PStr) : Val U :=
  match (s.core c).acts.find? fun a => decide ((s.act a).dest = d) && !isNone (attr (s.act a).attrs "default") with
  | some a => attr (s.act a).attrs "default"
  | none => ((s.core c).defaults.lookup d).getD .none
/-- `_get_handler`, :1837-1844: whether it is `_handle_conflict_resolve`. -/
def getHandler (h : PStr) : BM ω U Bool :=
  if h = cs "error" then pure false
  else if h = cs "resolve" then pure true
  else errB "ValueError" (cs "invalid conflict_resolution value: " ++ repr h)
/-- `_get_positional_kwargs`, :1778-1793, after the dest. -/
def positionalKw (dest : PStr) (kw : Attrs U) : BM ω U (Attrs U) := do
  if (kw.lookup "required").isSome then errB "TypeError" (cs "'required' is an invalid argument for positionals")
  else do
    let z ← lift (isZero W (attr kw "nargs"))
    if z then errB "ValueError" (cs "nargs for positionals must be != 0")
    else do
      let free ← lift (memM W (attr kw "nargs") [.str (cs "?"), .str (cs "*"), .str (cs "..."), .str SUPPRESS])
      pure (put "dest" (.str dest) (if free then kw else put "required" (.bool true) kw))
def lstrip (chars s : PStr) : PStr := s.dropWhile fun c => decide (c ∈ chars)
/-- The loop of :1809-1824: `prio` is `priority`. -/
def inferDest (chars : PStr) : List PStr → Nat → Option PStr → Option PStr
  | [], _, d => d
  | o :: l, prio, d =>
    if o.length ≤ 2 then (if prio < 1 then inferDest chars l 1 (some (lstrip chars o)) else inferDest chars l prio d)
    else if (o[1]?.getD 0) ∉ chars then (if prio < 2 then inferDest chars l 2 (some (lstrip chars o)) else inferDest chars l prio d)
    else some (lstrip chars o)
/-- An option string that is empty or begins with no prefix character. -/
def badStart (chars : PStr) : PStr → Bool
  | [] => true
  | c :: _ => decide (c ∉ chars)
/-- `_get_optional_kwargs`, :1795-1831. -/
def optionalKw (chars : PStr) (args : List PStr) (kw : Attrs U) : BM ω U (Attrs U) :=
  match args.find? (badStart chars) with
  | some [] => errB "IndexError" (cs "string index out of range")
  | some o => errB "ValueError" (cs "invalid option string " ++ repr o ++ cs ": must start with a character " ++ repr chars)
  | none =>
    if ¬ isNone (attr kw "dest") then pure kw
    else match inferDest chars args 0 none with
      | some (c :: d) => pure (put "dest" (.str ((c :: d).map fun x => if x = 45 then 95 else x)) kw)
      | _ => errB "TypeError" (cs "dest= is required for options like " ++ join (cs ", ") (args.map repr))

/-! ### Constructing an action -/

/-- The names that a class accepts, beside `option_strings` and `dest`, and the default of `default`. -/
def accepts : Cls U → List String
  | .store | .append | .extend => ["nargs", "const", "default", "type", "choices", "required", "help", "metavar", "deprecated"]
  | .storeConst | .appendConst => ["const", "default", "required", "help", "metavar", "deprecated"]
  | .storeTrue | .storeFalse | .count | .boolean => ["default", "required", "help", "deprecated"]
  | .help => ["default", "help", "deprecated"]
  | .version => ["version", "default", "help", "deprecated"]
  | .parsers => ["prog", "parser_class", "required", "help", "metavar"]
  | .user _ => []
def argsOf (c : Cls U) (opts : List PStr) (kw : Attrs U) : Args U :=
  let d : Val U := match c with | .storeTrue => .bool false | .storeFalse => .bool true | .help | .version => .str SUPPRESS | _ => .none
  { opts := opts, dest := (isStr (attr kw "dest")).getD [], nargs := attr kw "nargs", const := attr kw "const", dflt := (kw.lookup "default").getD d, type := attr kw "type", choices := attr kw "choices",
    required := (kw.lookup "required").getD (.bool false), help := attr kw "help", metavar := attr kw "metavar", deprecated := (kw.lookup "deprecated").getD (.bool false) }
def optsOf (a : Attrs U) : List PStr := match a.lookup "option_strings" with | some (.list l) => l.filterMap isStr | _ => []
/-- `_SubParsersAction.__init__`, :1354-1377: `prog` is `_prog_prefix`, `parser_class` is `_parser_class`, `color` is `_color`, and the choices are the new dict, here an empty list. -/
def parsersAttrs (kw : Attrs U) : Attrs U := [("dest", (kw.lookup "dest").getD (.str SUPPRESS)), ("nargs", .str (cs "A...")), ("const", .none), ("default", .none), ("type", .none), ("choices", .list []),
  ("required", (kw.lookup "required").getD (.bool false)), ("help", attr kw "help"), ("metavar", attr kw "metavar"), ("deprecated", .bool false), ("prog", attr kw "prog"), ("parser_class", attr kw "parser_class"), ("color", .bool true)]
/-- `action_class(**kwargs)`: the option strings and the other attributes. -/
def construct (c : Cls U) (opts : List PStr) (kw : Attrs U) : BM ω U (Node U) :=
  let node (a : Attrs U) : Node U := { cls := c, opts := optsOf a, attrs := a.filter fun q => q.1 ≠ "option_strings" }
  match c with
  | .user u => do
    let r ← call (S.make u opts kw)
    pure { cls := c, opts := r.2, attrs := r.1 }
  | c =>
    if ∃ q ∈ kw, q.1 ≠ "dest" ∧ q.1 ∉ accepts c then errB "TypeError" (cs "~")
    else
      let a := argsOf c opts kw
      match c with
      | .store => do pure (node (← lift (Small.store W a)))
      | .append | .extend => do pure (node (← lift (Small.append W a)))
      | .storeConst => pure (node (Small.storeConst a))
      | .storeTrue => pure (node (Small.storeTrue a))
      | .storeFalse => pure (node (Small.storeFalse a))
      | .appendConst => pure (node (Small.appendConst a))
      | .count => pure (node (Small.count a))
      | .help => pure (node (Small.help a))
      | .version => pure (node (Small.version a (attr kw "version")))
      | .boolean => match Small.boolean a with
        | .ok r => pure (node r)
        | .error e => raise e
      | .parsers => if (kw.lookup "prog").isNone ∨ (kw.lookup "parser_class").isNone then errB "TypeError" (cs "~") else pure { cls := .parsers, opts := opts, attrs := parsersAttrs kw }
      | .user _ => errB "TypeError" (cs "~")

/-! ### Adding and removing -/

/-- `_check_conflict`, :1846-1858: the option strings that are there already, with their actions. -/
def conflictsOf (s : BSt ω U) (c a : Nat) : List (PStr × Nat) := (s.act a).opts.filterMap fun o => ((s.core c).optMap.lookup o).map fun b => (o, b)
/-- `l` without its first `x`. -/
def without {A : Type} [DecidableEq A] (x : A) : List A → List A
  | [] => []
  | y :: l => if y = x then l else y :: without x l
/-- `l.remove(x)`. -/
def removeB {A : Type} [DecidableEq A] (x : A) (l : List A) (set : List A → BSt ω U → BSt ω U) : BM ω U Unit :=
  if x ∈ l then setB (set (without x l)) else errB "ValueError" (cs "list.remove(x): x not in list")
/-- `_ActionsContainer._remove_action`, :1729-1730. -/
def removeBase (a c : Nat) : BM ω U Unit := do
  let s ← getB
  removeB a (s.core c).acts fun l s => s.onCore c fun k => { k with acts := l }
def dropGact (a c : Nat) : BM ω U Unit := do
  let s ← getB
  removeB a (s.cont c).gacts fun l s => s.onCont c fun g => { g with gacts := l }
/-- `_remove_action` of a parser, which is that of `_ActionsContainer`, and of an argument group, :1929-1931. A mutually exclusive group is never in another one, so there is nothing to do for it here. -/
def removePlain (a c : Nat) : BM ω U Unit := do
  let s ← getB
  match (s.cont c).sort with
  | .parser => removeBase a c
  | .group => do
    removeBase a c
    dropGact a c
  | .mutex _ _ => pure ()
/-- `_remove_action` of any container, with `_MutuallyExclusiveGroup._remove_action`, :1951-1953. -/
def removeAction (a c : Nat) : BM ω U Unit := do
  let s ← getB
  match (s.cont c).sort with
  | .mutex p _ => do
    removePlain a p
    dropGact a c
  | _ => removePlain a c
/-- One pass of `_handle_conflict_resolve`, :1871-1881. -/
def resolveOne (c : Nat) (q : PStr × Nat) : BM ω U Unit := do
  let s ← getB
  removeB q.1 (s.act q.2).opts fun l s => s.onAct q.2 fun n => { n with opts := l }
  setB fun s => s.onCore c fun k => { k with optMap := k.optMap.filter fun r => decide (r.1 ≠ q.1) }
  let s ← getB
  if (s.act q.2).opts = [] then removeAction q.2 (s.act q.2).owner else pure ()
/-- The name of the action in an ArgumentError. -/
def nodeName (n : Node U) : Option PStr := if n.opts ≠ [] then some (join (cs "/") n.opts) else some n.dest
/-- `_handle_conflict_error`, :1860-1867. -/
def conflictError (n : Node U) (l : List (PStr × Nat)) : BM ω U Unit :=
  raise (.arg (nodeName n) (cs (if l.length = 1 then "conflicting option string: " else "conflicting option strings: ") ++ join (cs ", ") (l.map (·.1))))
def checkConflict (c a : Nat) : BM ω U Unit := do
  let s ← getB
  let l := conflictsOf s c a
  if l = [] then pure ()
  else do
    let r ← getHandler (s.cont c).handler
    if r then eachX (resolveOne c) l else conflictError (s.act a) l
/-- `_ActionsContainer._add_action`, :1708-1727. -/
def baseAdd (c a : Nat) : BM ω U Unit := do
  checkConflict c a
  setB fun s =>
    let s := (s.onCore c fun k => { k with acts := k.acts ++ [a] }).onAct a fun n => { n with owner := c }
    s.onCore c fun k => { k with optMap := (s.act a).opts.foldl (fun m o => put o a m) k.optMap, neg := k.neg || (s.act a).opts.any (negNumber W) }
def pushGact (a c : Nat) (s : BSt ω U) : BSt ω U := s.onCont c fun g => { g with gacts := g.gacts ++ [a] }
/-- `_ArgumentGroup._add_action`, :1924-1927. -/
def groupAdd (a c : Nat) : BM ω U Unit := do
  baseAdd W c a
  setB (pushGact a c)
/-- `_add_action` of a parser, :2127-2132, and of an argument group. -/
def addPlain (a c : Nat) : BM ω U Unit := do
  let s ← getB
  match (s.cont c).sort with
  | .parser => groupAdd W a (if (s.act a).opts ≠ [] then (s.cont c).opt else (s.cont c).pos)
  | .group => groupAdd W a c
  | .mutex _ _ => pure ()
/-- `_add_action` of any container, with `_MutuallyExclusiveGroup._add_action`, :1943-1949. -/
def addAction (a c : Nat) : BM ω U Unit := do
  let s ← getB
  match (s.cont c).sort with
  | .mutex p _ =>
    if truthy (attr (s.act a).attrs "required") then errB "ValueError" (cs "mutually exclusive arguments must be optional")
    else do
      addPlain W a p
      setB (pushGact a c)
  | _ => addPlain W a c
def badHelp (e : Exc U) : Option (BM ω U Unit) := if isExc W e "ValueError" ∨ isExc W e "TypeError" ∨ isExc W e "KeyError" then some (errB "ValueError" (cs "badly formed help string")) else none
def badMetavar (e : Exc U) : Option (BM ω U Unit) := if isExc W e "TypeError" then some (errB "ValueError" (cs "length of metavar tuple does not match nargs")) else none
/-- `_check_help`, :1883-1889. -/
def checkHelp (c : Nat) (n : Node U) : BM ω U Unit := do
  let s ← getB
  if truthy (attr n.attrs "help") ∧ (s.cont c).sort = .parser then tryX (call (S.expand n)) (badHelp W)
  else pure ()
/-- :1679-1686: the type function. -/
def checkType (k : Core U) (t : Val U) : BM ω U Unit :=
  let no {α : Type} (m : BM ω U PStr) (t : String) : BM ω U α := do
    let r ← m
    errB "TypeError" (r ++ cs t)
  match keyOf t with
  | none => errB "TypeError" unhashable
  | some key => match (k.types.lookup key).getD (.val t) with
    | .ident => pure ()
    | .val (.other u) =>
      if ¬ W.callable u then no (call (W.repr u)) " is not callable"
      else if S.fileType u then no (call (W.repr u)) " is a FileType class object, instance of it must be passed"
      else pure ()
    | .val v => no (lift (reprM W v)) " is not callable"
/-- :1689-1694. -/
def checkMetavar (c : Nat) (n : Node U) : BM ω U Unit := do
  let s ← getB
  if (s.cont c).sort = .parser then tryX (call (S.formatArgs n)) (badMetavar W)
  else pure ()
/-- :1648-1657: the keyword arguments of a positional or an option, and its option strings. -/
def kwargsOf (chars : PStr) (args : List PStr) (kw : Attrs U) : BM ω U (List PStr × Attrs U) :=
  let optional : BM ω U (List PStr × Attrs U) := do pure (args, ← optionalKw chars args kw)
  match args with
  | [] => match kw.lookup "dest" with
    | some (.str d) => do pure ([], ← positionalKw W d kw)
    | _ => errB "TypeError" (cs "~")
  | [[]] => errB "IndexError" (cs "string index out of range")
  | [c :: d] =>
    if c ∈ chars then optional
    else if (kw.lookup "dest").isSome then errB "TypeError" (cs "dest supplied twice for positional argument, did you mean metavar?")
    else do pure ([], ← positionalKw W (c :: d) kw)
  | _ => optional
/-- :1659-1665. -/
def withDefault (k : Core U) (argDefault : Val U) (kw : Attrs U) : Attrs U :=
  if (kw.lookup "default").isSome then kw
  else match (isStr (attr kw "dest")).bind fun d => k.defaults.lookup d with
    | some v => put "default" v kw
    | none => if isNone argDefault then kw else put "default" argDefault kw
/-- `add_argument`, :1639-1696: the number of the new action. -/
def addArgument (c : Nat) (args : List PStr) (kw : Attrs U) : BM ω U Nat := do
  let s ← getB
  let r ← kwargsOf W (s.cont c).chars args kw
  let kw := withDefault (s.core c) (s.cont c).argDefault r.2
  let name := attr kw "action"
  let cls ← actionClass W S (s.core c) name
  match cls with
  | none => do
    let t ← lift (reprM W name)
    errB "ValueError" (cs "unknown action " ++ t)
  | some cls => do
    let n ← construct W S cls r.1 (kw.filter fun q => q.1 ≠ "action")
    let z ← lift (if n.opts = [] then isZero W (attr n.attrs "nargs") else pure false)
    if z then do
      let t ← lift (reprM W name)
      errB "ValueError" (cs "action " ++ t ++ cs " is not valid for positional arguments")
    else do
      checkType W S (s.core c) (attr n.attrs "type")
      checkMetavar W S c n
      checkHelp W S c n
      let s ← getB
      setB fun s => { s with acts := s.acts ++ [n] }
      addAction W s.acts.length c
      pure s.acts.length

/-! ### Groups and parsers -/

/-- The arguments of `add_argument_group`: none for a `conflict_handler`, `prefix_chars` or `argument_default` that is not given. -/
structure GOpts (U : Type) where
  title : Option PStr := none
  description : Val U := .none
  handler : Option PStr := none
  chars : Option PStr := none
  argDefault : Option (Val U) := none
/-- `_ArgumentGroup.__init__`, :1894-1922, for the container `c`. The number of the group. -/
def newGroup (c : Nat) (sort : Sort_) (o : GOpts U) : BM ω U Nat := do
  if o.chars.isSome then call (S.host.warn (cs "The use of the undocumented 'prefix_chars' parameter in ArgumentParser.add_argument_group() is deprecated.") "DeprecationWarning" 3) else pure ()
  let s ← getB
  let p := s.cont c
  let h := o.handler.getD p.handler
  let _ ← getHandler h
  setB fun s => { s with conts := s.conts ++ [{ sort := sort, core := p.core, chars := o.chars.getD p.chars, handler := h, argDefault := o.argDefault.getD p.argDefault, title := o.title, description := o.description }] }
  pure s.conts.length
/-- `add_argument_group`, :1698-1701 and 1933-1934. -/
def addGroup (c : Nat) (o : GOpts U) : BM ω U Nat := do
  let s ← getB
  if (s.cont c).sort = .parser then do
    let g ← newGroup S c .group o
    setB fun s => s.onCont c fun p => { p with groups := p.groups ++ [g] }
    pure g
  else errB "ValueError" (cs "argument groups cannot be nested")
/-- `add_mutually_exclusive_group`, :1703-1706 and 1955-1956. -/
def addMutex (c : Nat) (required : Bool) : BM ω U Nat := do
  let s ← getB
  match (s.cont c).sort with
  | .mutex _ _ => errB "ValueError" (cs "mutually exclusive groups cannot be nested")
  | _ => do
    let g ← newGroup S c (.mutex c required) {}
    setB fun s => s.onCore c fun k => { k with mutex := k.mutex ++ [g] }
    pure g
/-- :1734-1741: the groups by their titles. -/
def titles (s : BSt ω U) : List Nat → List (Option PStr × Nat) → Except (Option PStr) (List (Option PStr × Nat))
  | [], m => .ok m
  | g :: l, m => if (m.lookup (s.cont g).title).isSome then .error (s.cont g).title else titles s l (m ++ [((s.cont g).title, g)])
def titleText (t : Option PStr) : PStr := match t with | none => cs "None" | some t => repr t
/-- :1745-1757, with `m` for `title_group_map` and `g` for `group_map`. -/
def copyGroups (c : Nat) : List Nat → List (Option PStr × Nat) → List (Nat × Nat) → BM ω U (List (Option PStr × Nat) × List (Nat × Nat))
  | [], m, g => pure (m, g)
  | x :: l, m, g => do
    let s ← getB
    let q := s.cont x
    let m ← (match m.lookup q.title with
      | some _ => pure m
      | none => do
        let y ← addGroup S c { title := q.title, description := q.description, handler := some q.handler }
        pure (m ++ [(q.title, y)]))
    copyGroups c l m (q.gacts.foldl (fun g a => put a ((m.lookup q.title).getD 0) g) g)
/-- :1762-1772. -/
def copyMutex (c other : Nat) (m : List (Option PStr × Nat)) : List Nat → List (Nat × Nat) → BM ω U (List (Nat × Nat))
  | [], g => pure g
  | x :: l, g => do
    let s ← getB
    let (p, r) := match (s.cont x).sort with | .mutex p r => (p, r) | _ => (other, false)
    let y ← addMutex S (if p = other then c else (m.lookup (s.cont p).title).getD 0) r
    copyMutex c other m l ((s.cont x).gacts.foldl (fun g a => put a y g) g)
/-- `_add_container_actions`, :1732-1776. -/
def addContainer (c other : Nat) : BM ω U Unit := do
  let s ← getB
  match titles s (s.cont c).groups [] with
  | .error t => errB "ValueError" (cs "cannot merge actions - two groups are named " ++ titleText t)
  | .ok m => do
    let r ← copyGroups S c (s.cont other).groups m []
    let g ← copyMutex S c other r.1 (s.core other).mutex r.2
    let s ← getB
    eachX (fun a => addAction W a ((g.lookup a).getD c)) (s.core other).acts
def registry : List (Option PStr × Cls U) := [(none, .store), (some (cs "store"), .store), (some (cs "store_const"), .storeConst), (some (cs "store_true"), .storeTrue), (some (cs "store_false"), .storeFalse),
  (some (cs "append"), .append), (some (cs "append_const"), .appendConst), (some (cs "count"), .count), (some (cs "help"), .help), (some (cs "version"), .version), (some (cs "parsers"), .parsers), (some (cs "extend"), .extend)]
/-- The arguments of `ArgumentParser(...)`; `cls` is the class that is called. -/
structure Opts_ (U : Type) where
  prog : Option PStr := none
  usage : Val U := .none
  epilog : Val U := .none
  formatter : Val U := .none
  fromfile : Val U := .none
  abbrev_ : Val U := .bool true
  exitOnError : Val U := .bool true
  suggest : Val U := .bool true
  color : Val U := .bool true
  cls : Val U := .none
  chars : PStr := [45]
  argDefault : Val U := .none
  handler : PStr := cs "error"
  addHelp : Bool := true
  description : Val U := .none
/-- `ArgumentParser.__init__`, :2008-2069. A parent is the number of a container, or none for any other object. The number of the parser. -/
def newParser (o : Opts_ U) (parents : List (Option Nat)) : BM ω U Nat := do
  let _ ← getHandler o.handler
  let s ← getB
  let p := s.conts.length
  setB fun s => { s with cores := s.cores ++ [{ actions := registry }], conts := s.conts ++ [{ sort := .parser, core := s.cores.length, chars := o.chars, handler := o.handler, argDefault := o.argDefault, description := o.description, cls := o.cls }] }
  let prog ← lift (progName S.host o.prog)
  setB fun s => s.onCont p fun c => { c with attrs := [("prog", .str prog), ("usage", o.usage), ("epilog", o.epilog), ("formatter_class", o.formatter), ("fromfile_prefix_chars", o.fromfile), ("add_help", .bool o.addHelp),
    ("allow_abbrev", o.abbrev_), ("exit_on_error", o.exitOnError), ("suggest_on_error", o.suggest), ("color", o.color)] }
  let a ← addGroup S p { title := some (cs "positional arguments") }
  setB fun s => s.onCont p fun c => { c with pos := a }
  let b ← addGroup S p { title := some (cs "options") }
  setB fun s => s.onCont p fun c => { c with opt := b }
  setB fun s => s.onCore p fun k => { k with types := put .none .ident k.types }
  match (if 45 ∈ o.chars then some 45 else o.chars.head?) with
  | none => errB "IndexError" (cs "string index out of range")
  | some d => do
    if o.addHelp then do
      let _ ← addArgument W S p [d :: cs "h", d :: d :: cs "help"] [("action", .str (cs "help")), ("default", .str SUPPRESS), ("help", .str (cs "show this help message and exit"))]
      eachX (parent p) parents
      pure p
    else do
      eachX (parent p) parents
      pure p
where
  /-- One parent, :2065-2069. -/
  parent (p : Nat) (q : Option Nat) : BM ω U Unit := do
    let s ← getB
    match q.filter fun q => decide ((s.cont q).sort = .parser) with
    | none => errB "TypeError" (cs "parents must be a list of ArgumentParser")
    | some q => take p q
  /-- The actions of a parser, and then its `_defaults` over those that are there. -/
  take (p q : Nat) : BM ω U Unit := do
    addContainer W S p q
    setB fun s => s.onCore p fun k => { k with defaults := (s.core q).defaults.foldl (fun d r => put r.1 r.2 d) k.defaults }
/-- `_get_optional_actions`, `_get_positional_actions`, :2134-2142. -/
def optionalActions (s : BSt ω U) (c : Nat) : List Nat := (s.core c).acts.filter fun a => decide ((s.act a).opts ≠ [])
def positionalActions (s : BSt ω U) (c : Nat) : List Nat := (s.core c).acts.filter fun a => decide ((s.act a).opts = [])
/-- `add_subparsers`, :2090-2125. The number of the action. -/
def addSubparsers (c : Nat) (kw : Attrs U) : BM ω U Nat := do
  let s ← getB
  if (s.cont c).sub.isSome then errB "ValueError" (cs "cannot have multiple subparser arguments")
  else do
    let P := s.cont c
    let kw := if (kw.lookup "parser_class").isSome then kw else kw ++ [("parser_class", P.cls)]
    let g ← (if (kw.lookup "title").isSome ∨ (kw.lookup "description").isSome then
        addGroup S c { title := match kw.lookup "title" with | some t => isStr t | none => some (cs "subcommands"), description := attr kw "description" }
      else pure P.pos)
    setB fun s => s.onCont c fun p => { p with sub := some g }
    let kw := kw.filter fun q => q.1 ≠ "title" ∧ q.1 ≠ "description"
    let s ← getB
    let need := (optionalActions s c).filter fun a => truthy (attr (s.act a).attrs "required")
    let prog ← (if isNone (attr kw "prog") then do pure (.str (← call (S.usage (attr P.attrs "formatter_class") (attr P.attrs "prog") (need ++ positionalActions s c) (s.core c).mutex))) else pure (attr kw "prog"))
    let kw := put "prog" prog kw
    let cls ← actionClass W S (s.core c) ((kw.lookup "action").getD (.str (cs "parsers")))
    match cls with
    | none => errB "TypeError" (cs "~")
    | some cls => do
      let n ← construct W S cls [] (kw.filter fun q => q.1 ≠ "action")
      let n := { n with attrs := put "color" (attr P.attrs "color") n.attrs }
      checkHelp W S c n
      let s ← getB
      setB fun s => { s with acts := s.acts ++ [n] }
      addAction W s.acts.length g
      pure s.acts.length

/-! ### `_SubParsersAction.add_parser` -/

/-- A subparsers action: `_prog_prefix`, `_color`, `_name_parser_map`, `_choices_actions` and `_deprecated`. -/
structure SubSt (ω U : Type) where
  pre : Val U := .none
  color : Val U := .bool true
  map : List (PStr × U) := []
  pseudo : List (Attrs U) := []
  deprecated : List PStr := []
  ext : ω
abbrev SM (ω U α : Type) := XM (Exc U) (SubSt ω U) α
def callS {α : Type} (f : Op ω U α) : SM ω U α := fun s => ((f s.ext).1, { s with ext := (f s.ext).2 })
def setS (f : SubSt ω U → SubSt ω U) : SM ω U Unit := fun s => (.ok (), f s)
def getS : SM ω U (SubSt ω U) := fun s => (.ok s, s)
/-- `v` for a name that is not given or is None. -/
def fill (n : String) (v : Val U) (kw : Attrs U) : Attrs U := if isNone (attr kw n) then put n v kw else kw
/-- :1397-1418: the pseudo-action, the parser, and its names. -/
def addRest (make : Attrs U → Op ω U U) (check : U → Attrs U → Op ω U Unit) (name : PStr) (aliases : List PStr) (deprecated : Bool) (kw : Attrs U) : SM ω U U := do
  let ch := (kw.lookup "help").map fun h => pseudo name aliases h
  setS fun s => { s with pseudo := s.pseudo ++ ch.toList }
  let p ← callS (make (kw.filter fun q => q.1 ≠ "help"))
  (match ch with | some a => callS (check p a) | none => pure ())
  setS fun s => { s with map := (name :: aliases).foldl (fun m n => put n p m) s.map, deprecated := if deprecated then s.deprecated ++ name :: aliases else s.deprecated }
  pure p
/-- :1379-1418. `text` is `str()` of the prefix, `make` is `_parser_class(**kwargs)`, `check` the `_check_help` of what it gives. -/
def addParser (text : Val U → Op ω U PStr) (make : Attrs U → Op ω U U) (check : U → Attrs U → Op ω U Unit) (name : PStr) (aliases : List PStr) (deprecated : Bool) (kw : Attrs U) : SM ω U U := do
  let s ← getS
  let kw ← (if isNone (attr kw "prog") then do
      let t ← callS (text s.pre)
      pure (put "prog" (.str (t ++ cs " " ++ name)) kw)
    else pure kw)
  let s ← getS
  let kw := fill "color" s.color kw
  if (s.map.lookup name).isSome then raise (.py "ValueError" (cs "conflicting subparser: " ++ name))
  else match aliases.find? fun a => (s.map.lookup a).isSome with
    | some a => raise (.py "ValueError" (cs "conflicting subparser alias: " ++ a))
    | none => addRest make check name aliases deprecated kw
end
end PyLean.CoreLibs.ArgMod.Build
