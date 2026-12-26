import PyLean.CoreLibs.EnumDC.EffRun
import PyLean.CoreLibs.EnumDC.DcAnnot
import PyLean.UnicodeObj.Ctype

/-!
Bodies of `Lib/dataclasses.py`, CPython 3.15.2, as programs over any objects: `field`, `_field_init`, `_init_fn`,
`_get_type_from_annotation`, `_get_field`, `_AutoDocstring.__get__`, `asdict`, `astuple`, `replace` and their inner
functions.

An object is its identity (`Ref`), so `is` is `=`. A body is a program (`EM σ`, `CoreLibs/Functools/Eff.lean`): it gives a value
or an exception and the state it leaves. A `DWorld σ` says what each operation on an object does. Each is any function of
the state, so it may raise anything, change any object, and answer differently the next time. The bodies run the
operations in the order in which CPython evaluates them.

Scope, for the whole file: classes by identity (a metaclass that overrides `__eq__` or `__hash__` is out); the module's own
globals and the builtins it calls are the objects this module defines; a list, tuple or dict that a body makes is a new
object in the state (`Made`); running out of memory is out. `fuel` bounds the items of one loop, and `depth` the
nesting of the two recursive functions; beyond them the outcome is `modelFuel`, which is not a Python outcome (CPython has
no bound on the first and raises `RecursionError` for the second).
-/

namespace PyLean.CoreLibs.EnumDC.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

/-- The containers that the bodies make. -/
inductive Made where
  | list (l : List Ref)
  | tuple (l : List Ref)
  /-- A new dict with these keys. -/
  | dict (l : List (String × Ref))
  /-- `**changes` in the called function: a new dict with the items of this one. -/
  | copy (d : Ref)
  deriving DecidableEq, Repr

structure DWorld (σ : Type) where
  getattr : Ref → String → EM σ Ref
  /-- `getattr(o, name)` with an object as the name; one that is no `str` is a `TypeError`. -/
  getattrO : Ref → Ref → EM σ Ref
  setattr : Ref → String → Ref → EM σ Unit
  call : Ref → List Ref → List (String × Ref) → EM σ Ref
  /-- `f(<generator>)`: `f` is called with one new generator, and each `next` of it that `f` makes runs the program given
  here (`none` at the end). A generator that has ended or raised gives `StopIteration` without running it. -/
  callGen : Ref → EM σ (Option Ref) → EM σ Ref
  /-- `f(**d)`. -/
  callMap : Ref → Ref → EM σ Ref
  /-- `isinstance(o, C)` for a class `C` of this name: it can read `o.__class__`. -/
  isinst : Ref → String → EM σ Bool
  /-- `issubclass(t, C)` for a type `t`, which reads the MRO and runs nothing. -/
  subtype : Ref → String → σ → Bool
  typeOf : Ref → σ → Ref
  truth : Ref → EM σ Bool
  repr : Ref → EM σ String
  /-- `f"{o}"`. -/
  format : Ref → EM σ String
  /-- `a is b or a == b`, one test of `x in (a, b)`. -/
  eq : Ref → Ref → EM σ Bool
  /-- `k in d`. -/
  contains : Ref → Ref → EM σ Bool
  /-- `d[k] = v`. -/
  setitem : Ref → Ref → Ref → EM σ Unit
  iter : Ref → EM σ Ref
  /-- `next` of an iterator, `none` at its end. -/
  next : Ref → EM σ (Option Ref)
  /-- `k, v = o`. -/
  unpack2 : Ref → EM σ (Ref × Ref)
  /-- `','.join(l)`. -/
  join : List Ref → EM σ String
  add : Ref → Ref → EM σ Ref
  /-- `o.replace(a, b)`. -/
  replace : Ref → String → String → EM σ Ref
  /-- The characters a regular expression reads from `o`, or the `TypeError` for an object that is no `str`. -/
  text : Ref → Py (List Char)
  /-- `sys.modules.get(k)`. -/
  modules : Ref → EM σ Ref
  /-- `sys.modules[__name__]`. -/
  thisModule : EM σ Ref
  /-- `import inspect`. -/
  importInspect : EM σ Ref
  new : Made → σ → Ref × σ
  /-- `isinstance(e, AttributeError)`, `Exception`, `TypeError` and `ValueError`. -/
  isAttr : PyExc → Bool
  isExc : PyExc → Bool
  isType : PyExc → Bool
  isValue : PyExc → Bool
  none : Ref
  bool : Bool → Ref
  str : String → Ref
  /-- A module global or a builtin. -/
  glob : String → Ref
  /-- What exact `str` objects do. -/
  getattrO_str : ∀ o a s, getattrO o (str a) s = getattr o a s
  format_str : ∀ a s, format (str a) s = (.ok a, s)
  join_str : ∀ l s, join (l.map str) s = (.ok (",".intercalate l), s)
  add_str : ∀ a b s, add (str a) (str b) s = (.ok (str (a ++ b)), s)
  replace_str : ∀ a s, replace (str a) " -> None" "" s = (.ok (str (String.ofList (dropArrowNone a.toList))), s)

variable {σ α β : Type}

def DWorld.make (W : DWorld σ) (m : Made) : EM σ Ref := fun s => (.ok (W.new m s).1, (W.new m s).2)
def DWorld.type (W : DWorld σ) (o : Ref) : EM σ Ref := fun s => (.ok (W.typeOf o s), s)
def DWorld.sub (W : DWorld σ) (t : Ref) (c : String) : EM σ Bool := fun s => (.ok (W.subtype t c s), s)

/-- `getattr(o, name, dflt)`: only an `AttributeError` gives the default. -/
def getD (W : DWorld σ) (o : Ref) (name : String) (dflt : Ref) : EM σ Ref := tryE (W.getattr o name) W.isAttr (pure dflt)
def getOD (W : DWorld σ) (o name dflt : Ref) : EM σ Ref := tryE (W.getattrO o name) W.isAttr (pure dflt)
/-- `hasattr(o, name)`. -/
def hasE (W : DWorld σ) (o : Ref) (name : String) : EM σ Bool :=
  tryE (do let _ ← W.getattr o name; pure true) W.isAttr (pure false)

/-- `f"{o.a}"`, `f"{o.a!r}"` and the truth test of `o.a`. -/
def fmtA (W : DWorld σ) (o : Ref) (a : String) : EM σ String := do W.format (← W.getattr o a)
def reprA (W : DWorld σ) (o : Ref) (a : String) : EM σ String := do W.repr (← W.getattr o a)
def truthA (W : DWorld σ) (o : Ref) (a : String) : EM σ Bool := do W.truth (← W.getattr o a)

/-- `for x in xs: b = step(b, x)` over a list that no other code can reach. -/
def foldE (step : β → α → EM σ β) : List α → β → EM σ β
  | [], b => pure b
  | x :: xs, b => do foldE step xs (← step b x)

/-- `for x in <iterator>: b = step(b, x)`. -/
def pullE (W : DWorld σ) (it : Ref) (step : β → Ref → EM σ β) : Nat → β → EM σ β
  | 0, _ => raise .modelFuel
  | n + 1, b => do
    match ← W.next it with
    | none => pure b
    | some x => do pullE W it step n (← step b x)

/-- `[f(x) for x in <iterator>]`, the objects in order. -/
def listE (W : DWorld σ) (it : Ref) (f : Ref → EM σ α) (fuel : Nat) : EM σ (List α) :=
  pullE W it (fun acc x => do pure (acc ++ [← f x])) fuel []

/-- One `next` of `(f(x) for x in <iterator>)`. A `StopIteration` that comes out of it is a `RuntimeError`. -/
def genE (W : DWorld σ) (it : Ref) (f : Ref → EM σ Ref) : EM σ (Option Ref) :=
  inGen (do
    match ← W.next it with
    | none => pure none
    | some x => do pure (some (← f x)))

/-! ### `field`, Lib/dataclasses.py:384-405 -/

/-- The value of a keyword-only parameter. -/
def kwArg (kw : List (String × Ref)) (name : String) (dflt : Ref) : Ref := (kw.lookup name).getD dflt

/-- `field(**kw)`; the keywords are among the nine parameters (any other argument is the interpreter's `TypeError`). -/
def fieldE (W : DWorld σ) (kw : List (String × Ref)) : EM σ Ref := do
  let missing := W.glob "MISSING"
  let default := kwArg kw "default" missing
  let defaultFactory := kwArg kw "default_factory" missing
  if default ≠ missing ∧ defaultFactory ≠ missing then
    raise (.valueError "cannot specify both default and default_factory")
  else
    W.call (W.glob "Field") [default, defaultFactory, kwArg kw "init" (W.bool true), kwArg kw "repr" (W.bool true),
      kwArg kw "hash" W.none, kwArg kw "compare" (W.bool true), kwArg kw "metadata" W.none, kwArg kw "kw_only" missing,
      kwArg kw "doc" W.none] []

/-! ### `_field_init`, Lib/dataclasses.py:584-641 -/

/-- `_field_assign`, Lib/dataclasses.py:572-581. -/
def fieldAssignE (W : DWorld σ) (frozen name value : Ref) (selfName : String) : EM σ String := do
  if ← W.truth frozen then do
    let n ← W.repr name
    let v ← W.format value
    pure ("  __dataclass_builtins_object__.__setattr__(" ++ selfName ++ "," ++ n ++ "," ++ v ++ ")")
  else do
    let n ← W.format name
    let v ← W.format value
    pure ("  " ++ selfName ++ "." ++ n ++ "=" ++ v)

/-- What :589-632 leave: `return None`, the local `value`, or `value` never assigned (`f.default is MISSING` answered no and
then yes). -/
inductive InitValue where
  | skip
  | unbound
  | val (v : Ref)
  deriving DecidableEq, Repr

/-- `globals[name] = f.a`. -/
def storeA (W : DWorld σ) (globals : Ref) (name : String) (f : Ref) (a : String) : EM σ Unit := do
  W.setitem globals (W.str name) (← W.getattr f a)

/-- Lib/dataclasses.py:588-632. -/
def initValueE (W : DWorld σ) (f globals slots : Ref) : EM σ InitValue := do
  let missing := W.glob "MISSING"
  let n ← fmtA W f "name"
  let dflt := "__dataclass_dflt_" ++ n ++ "__"
  if (← W.getattr f "default_factory") ≠ missing then do
    if ← truthA W f "init" then do
      storeA W globals dflt f "default_factory"
      let a ← fmtA W f "name"
      let b ← fmtA W f "name"
      pure (.val (W.str (dflt ++ "() if " ++ a ++ " is __dataclass_HAS_DEFAULT_FACTORY__ else " ++ b)))
    else do
      storeA W globals dflt f "default_factory"
      pure (.val (W.str (dflt ++ "()")))
  else do
    if ← truthA W f "init" then do
      if (← W.getattr f "default") = missing then do
        pure (.val (← W.getattr f "name"))
      else do
        if (← W.getattr f "default") ≠ missing then do
          storeA W globals dflt f "default"
          pure (.val (← W.getattr f "name"))
        else pure .unbound
    else do
      if ← W.truth slots then do
        if (← W.getattr f "default") ≠ missing then do
          storeA W globals dflt f "default"
          pure (.val (W.str dflt))
        else pure .skip
      else pure .skip

def unboundMsg (v : String) : PyExc :=
  .named "UnboundLocalError" ("cannot access local variable '" ++ v ++ "' where it is not associated with a value")

/-- :634-641; `none` is a `value` that was never assigned, found when the arguments of `_field_assign` are read. -/
def assignLineE (W : DWorld σ) (f frozen : Ref) (selfName : String) (value : Option Ref) : EM σ (Option String) := do
  if (← W.getattr f "_field_type") = W.glob "_FIELD_INITVAR" then pure none
  else do
    let name ← W.getattr f "name"
    match value with
    | some v => do pure (some (← fieldAssignE W frozen name v selfName))
    | none => raise (unboundMsg "value")

/-- `_field_init(f, frozen, globals, self_name, slots)`. `self_name` is an exact `str` (`_process_class` gives it). -/
def fieldInitE (W : DWorld σ) (f frozen globals : Ref) (selfName : String) (slots : Ref) : EM σ (Option String) := do
  match ← initValueE W f globals slots with
  | .skip => pure none
  | .unbound => assignLineE W f frozen selfName none
  | .val v => assignLineE W f frozen selfName (some v)

/-! ### `_init_fn`, Lib/dataclasses.py:663-718 -/

/-- `f.default is MISSING and f.default_factory is MISSING`. -/
def noDefaultE (W : DWorld σ) (f : Ref) : EM σ Bool := do
  if (← W.getattr f "default") = W.glob "MISSING" then do
    pure (decide ((← W.getattr f "default_factory") = W.glob "MISSING"))
  else pure false

/-- `_init_param(f)`, Lib/dataclasses.py:644-660. -/
def initParamE (W : DWorld σ) (f : Ref) : EM σ String := do
  if ← noDefaultE W f then fmtA W f "name"
  else do
    if (← W.getattr f "default") ≠ W.glob "MISSING" then do
      let d ← fmtA W f "name"
      let n ← fmtA W f "name"
      pure (n ++ "=__dataclass_dflt_" ++ d ++ "__")
    else do
      if (← W.getattr f "default_factory") ≠ W.glob "MISSING" then do
        let n ← fmtA W f "name"
        pure (n ++ "=__dataclass_HAS_DEFAULT_FACTORY__")
      else do
        let _ ← fmtA W f "name"
        raise (unboundMsg "default")

/-- One pass of :673-681; the state is `seen_default`. -/
def checkOrderE (W : DWorld σ) (seen : Option Ref) (f : Ref) : EM σ (Option Ref) := do
  if ← truthA W f "init" then do
    if ← noDefaultE W f then do
      match seen with
      | none => pure none
      | some g => do
        if ← W.truth g then do
          let a ← reprA W f "name"
          let b ← reprA W g "name"
          raise (.typeError ("non-default argument " ++ a ++ " follows default argument " ++ b))
        else pure (some g)
    else pure (some f)
  else pure seen

/-- `[f.name for f in fields if f.init]`, one pass. -/
def initNameE (W : DWorld σ) (acc : List Ref) (f : Ref) : EM σ (List Ref) := do
  if ← truthA W f "init" then do pure (acc ++ [← W.getattr f "name"]) else pure acc

/-- `(f.name for f in fields if f._field_type is _FIELD_INITVAR)`, one pass. -/
def initVarNameE (W : DWorld σ) (acc : List Ref) (f : Ref) : EM σ (List Ref) := do
  if (← W.getattr f "_field_type") = W.glob "_FIELD_INITVAR" then do pure (acc ++ [← W.getattr f "name"]) else pure acc

/-- One pass of :689-694: a line that is `None` or empty is skipped. -/
def bodyLineE (W : DWorld σ) (frozen locals : Ref) (selfName : String) (slots : Ref) (acc : List String) (f : Ref) :
    EM σ (List String) := do
  match ← fieldInitE W f frozen locals selfName slots with
  | none => pure acc
  | some l => pure (if l = "" then acc else acc ++ [l])

/-- The `__post_init__` line, :697-700. -/
def postInitE (W : DWorld σ) (fields : List Ref) (selfName : String) : EM σ String := do
  let names ← inGen (foldE (initVarNameE W) fields [])
  let p ← W.join names
  pure ("  " ++ selfName ++ ".__post_init__(" ++ p ++ ")")

/-- The parameters after `self`, :706-712. -/
def initParamsE (W : DWorld σ) (std kwOnly : List Ref) : EM σ (List String) := do
  let a ← mapE (initParamE W) std
  if kwOnly = [] then pure a
  else do
    let b ← mapE (initParamE W) kwOnly
    pure (a ++ "*" :: b)

/-- :702-718, with the lines of the body, the annotated names and the dict `locals` made before. -/
def addInitE (W : DWorld σ) (std kwOnly : List Ref) (selfName : String) (builder : Ref) (ann : List Ref) (locals : Ref)
    (lines : List String) : EM σ Unit := do
  let ps ← initParamsE W std kwOnly
  let add ← W.getattr builder "add_fn"
  let a1 ← W.make (.list ((selfName :: ps).map W.str))
  let a2 ← W.make (.list ((if lines = [] then ["  pass"] else lines).map W.str))
  let a3 ← W.make (.list ann)
  let _ ← W.call add [W.str "__init__", a1, a2] [("locals", locals), ("return_type", W.none), ("annotation_fields", a3)]
  pure ()

/-- `_init_fn(fields, std_fields, kw_only_fields, frozen, has_post_init, self_name, func_builder, slots)`: the three field
arguments are tuples of `_process_class`, `has_post_init` its `hasattr` answer. -/
def initFnE (W : DWorld σ) (fields std kwOnly : List Ref) (frozen : Ref) (hasPostInit : Bool) (selfName : String)
    (builder slots : Ref) : EM σ Unit := do
  let _ ← foldE (checkOrderE W) std none
  let ann ← foldE (initNameE W) fields []
  let locals ← W.make (.dict [("__dataclass_HAS_DEFAULT_FACTORY__", W.glob "_HAS_DEFAULT_FACTORY"),
    ("__dataclass_builtins_object__", W.glob "object")])
  let lines ← foldE (bodyLineE W frozen locals selfName slots) fields []
  if hasPostInit then do
    let l ← postInitE W fields selfName
    addInitE W std kwOnly selfName builder ann locals (lines ++ [l])
  else addInitE W std kwOnly selfName builder ann locals lines

/-! ### `_get_type_from_annotation`, Lib/dataclasses.py:759-817 -/

/-- `\w` and `\s` of a `str` pattern. -/
def isW (c : Char) : Bool := UnicodeObj.isAlnum c.toNat || c == '_'
def isS (c : Char) : Bool := UnicodeObj.isSpace c.toNat

/-- `(?:\s*\.\s*\w+)*`, what it matches at the start of `s`. `n` is fuel, the length of `s`. -/
def moreE : Nat → List Char → List Char
  | 0, _ => []
  | n + 1, s =>
    match s.dropWhile isS with
    | '.' :: r =>
      match (r.dropWhile isS).takeWhile isW with
      | [] => []
      | w => s.takeWhile isS ++ '.' :: (r.takeWhile isS ++ w ++ moreE n ((r.dropWhile isS).dropWhile isW))
    | _ => []

/-- `match[1]` of `re.compile(r'^\s*(\w+(?:\s*\.\s*\w+)*)').prefixmatch(s)`. -/
def identE (s : List Char) : Option (List Char) :=
  match (s.dropWhile isS).takeWhile isW with
  | [] => none
  | w => some (w ++ moreE s.length ((s.dropWhile isS).dropWhile isW))

/-- `s.split(".")`. -/
def splitDot : List Char → List (List Char)
  | [] => [[]]
  | c :: s =>
    if c = '.' then [] :: splitDot s
    else match splitDot s with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

/-- `s.strip()`. -/
def stripE (s : List Char) : List Char := ((s.dropWhile isS).reverse.dropWhile isS).reverse

/-- The names the loop reads, :806-810. -/
def pathE (s : List Char) : Option (List String) :=
  (identE s).map fun g => (splitDot g).map fun p => String.ofList (stripE p)

/-- The loop, :808-815. -/
def walkE (W : DWorld σ) : List String → Ref → EM σ Ref
  | [], root => pure root
  | p :: ps, root => do
    match ← tryE (do pure (some (← getD W root p W.none))) W.isExc (pure none) with
    | none => pure W.none
    | some r => if r = W.none then pure W.none else walkE W ps r

/-- `_get_type_from_annotation(annotation, cls)`. The pattern is compiled at the first call and kept, which no caller sees. -/
def getTypeE (W : DWorld σ) (annotation cls : Ref) : EM σ Ref := do
  match pathE (← lift (W.text annotation)) with
  | none => pure W.none
  | some path => do
    let root ← W.modules (← W.getattr cls "__module__")
    walkE W path root

/-! ### `_get_field`, Lib/dataclasses.py:820-913 -/

/-- `_is_classvar(a_type, typing)`, Lib/dataclasses.py:744-746. -/
def isClassvarE (W : DWorld σ) (aType typing : Ref) : EM σ Bool := do
  if aType = (← W.getattr typing "ClassVar") then pure true
  else do
    let g ← W.getattr typing "get_origin"
    let o ← W.call g [aType] []
    pure (decide (o = (← W.getattr typing "ClassVar")))

/-- `_is_initvar(a_type, dataclasses)`, Lib/dataclasses.py:749-753. -/
def isInitvarE (W : DWorld σ) (aType dataclasses : Ref) : EM σ Bool := do
  if aType = (← W.getattr dataclasses "InitVar") then pure true
  else do
    let t ← W.type aType
    pure (decide (t = (← W.getattr dataclasses "InitVar")))

/-- `o.a in (x, y)`. -/
def inPairE (W : DWorld σ) (o : Ref) (a : String) (x y : Ref) : EM σ Bool := do
  let v ← W.getattr o a
  if ← W.eq x v then pure true else W.eq y v

/-- The `Field` object, :828-835. -/
def pickFieldE (W : DWorld σ) (cls aName : Ref) : EM σ Ref := do
  let default ← getOD W cls aName (W.glob "MISSING")
  if ← W.isinst default "Field" then pure default
  else do
    if ← W.isinst default "MemberDescriptorType" then fieldE W [("default", W.glob "MISSING")]
    else fieldE W [("default", default)]

/-- `ClassVar`, `InitVar` or neither, :855-876. -/
def classifyE (W : DWorld σ) (f aType cls : Ref) : EM σ Unit := do
  let ann ← if ← W.isinst aType "str" then getTypeE W aType cls else pure aType
  let typing ← W.modules (W.str "typing")
  let cv ← if ← W.truth typing then isClassvarE W ann typing else pure false
  if cv then W.setattr f "_field_type" (W.glob "_FIELD_CLASSVAR") else pure ()
  if (← W.getattr f "_field_type") = W.glob "_FIELD" then do
    let dataclasses ← W.thisModule
    if ← isInitvarE W ann dataclasses then W.setattr f "_field_type" (W.glob "_FIELD_INITVAR") else pure ()
  else pure ()

/-- No default factory for `ClassVar` and `InitVar`, :883-886. -/
def checkFactoryE (W : DWorld σ) (f : Ref) : EM σ Unit := do
  if ← inPairE W f "_field_type" (W.glob "_FIELD_CLASSVAR") (W.glob "_FIELD_INITVAR") then do
    if (← W.getattr f "default_factory") ≠ W.glob "MISSING" then do
      let n ← fmtA W f "name"
      raise (.typeError ("field " ++ n ++ " cannot have a default factory"))
    else pure ()
  else pure ()

/-- `kw_only`, :894-904. -/
def checkKwOnlyE (W : DWorld σ) (f defaultKwOnly : Ref) : EM σ Unit := do
  if ← inPairE W f "_field_type" (W.glob "_FIELD") (W.glob "_FIELD_INITVAR") then do
    if (← W.getattr f "kw_only") = W.glob "MISSING" then W.setattr f "kw_only" defaultKwOnly else pure ()
  else do
    if (← W.getattr f "_field_type") ≠ W.glob "_FIELD_CLASSVAR" then raise (.assertionError "")
    else do
      if (← W.getattr f "kw_only") ≠ W.glob "MISSING" then do
        let n ← fmtA W f "name"
        raise (.typeError ("field " ++ n ++ " is a ClassVar but specifies kw_only"))
      else pure ()

/-- No unhashable default for a real field, :909-911. -/
def checkMutableE (W : DWorld σ) (f : Ref) : EM σ Unit := do
  if (← W.getattr f "_field_type") = W.glob "_FIELD" then do
    let d ← W.getattr f "default"
    let c ← W.getattr d "__class__"
    if (← W.getattr c "__hash__") = W.none then do
      let t ← W.type (← W.getattr f "default")
      let a ← W.format t
      let n ← fmtA W f "name"
      raise (.valueError ("mutable default " ++ a ++ " for field " ++ n ++ " is not allowed: use default_factory"))
    else pure ()
  else pure ()

/-- `_get_field(cls, a_name, a_type, default_kw_only)`. -/
def getFieldE (W : DWorld σ) (cls aName aType defaultKwOnly : Ref) : EM σ Ref := do
  let f ← pickFieldE W cls aName
  W.setattr f "name" aName
  W.setattr f "type" aType
  W.setattr f "_field_type" (W.glob "_FIELD")
  classifyE W f aType cls
  checkFactoryE W f
  checkKwOnlyE W f defaultKwOnly
  checkMutableE W f
  pure f

/-! ### `_AutoDocstring.__get__`, Lib/dataclasses.py:983-997 -/

/-- The `try` block. -/
def signatureE (W : DWorld σ) (cls : Ref) : EM σ Ref := do
  let inspect ← W.importInspect
  let sig ← W.getattr inspect "signature"
  let r ← W.call sig [cls] [("annotation_format", W.glob "Format.FORWARDREF")]
  let t ← W.call (W.glob "str") [r] []
  W.replace t " -> None" ""

/-- `__get__(self, _obj, cls)`; `self` and `_obj` are not used. -/
def autoDocE (W : DWorld σ) (cls : Ref) : EM σ Ref := do
  let sig ← tryE (signatureE W cls) (fun e => W.isType e || W.isValue e) (pure (W.str ""))
  let name ← W.getattr cls "__name__"
  let doc ← W.add name sig
  W.setattr cls "__doc__" doc
  pure doc

/-! ### `asdict` and `astuple`, Lib/dataclasses.py:1495-1646 -/

/-- `_ATOMIC_TYPES`, Lib/dataclasses.py:219-238. -/
def atomicTypes : List String :=
  ["NoneType", "bool", "int", "float", "str", "complex", "bytes", "EllipsisType", "NotImplementedType", "CodeType",
    "BuiltinFunctionType", "FunctionType", "type", "range", "property"]

def isAtomic (W : DWorld σ) (t : Ref) : Bool := decide (t ∈ atomicTypes.map W.glob)

/-- One pass of `(f for f in fields.values() if f._field_type is _FIELD)`. -/
def realFieldE (W : DWorld σ) (acc : List Ref) (f : Ref) : EM σ (List Ref) := do
  if (← W.getattr f "_field_type") = W.glob "_FIELD" then pure (acc ++ [f]) else pure acc

/-- `o.a()`. -/
def callA (W : DWorld σ) (o : Ref) (a : String) : EM σ Ref := do W.call (← W.getattr o a) [] []

/-- `fields(class_or_instance)`, Lib/dataclasses.py:1465-1480. -/
def fieldsE (W : DWorld σ) (fuel : Nat) (o : Ref) : EM σ (List Ref) := do
  let d ← tryE (W.getattr o "__dataclass_fields__") W.isAttr
    (raise (.typeError "must be called with a dataclass type or instance"))
  let it ← W.iter (← callA W d "values")
  inGen (pullE W it (realFieldE W) fuel [])

/-- `rec(getattr(obj, f.name))`. -/
def fieldValueE (W : DWorld σ) (rec : Ref → EM σ Ref) (obj f : Ref) : EM σ Ref := do
  rec (← W.getattrO obj (← W.getattr f "name"))

/-- `rec(k), rec(v)` for an item `k, v`, as a new tuple. -/
def pairE (W : DWorld σ) (rec : Ref → EM σ Ref) (item : Ref) : EM σ Ref := do
  let kv ← W.unpack2 item
  let k ← rec kv.1
  let v ← rec kv.2
  W.make (.tuple [k, v])

/-- The `defaultdict` branch: `result = cls(factory)`, then `result[rec(k)] = rec(v)` for each item, the value first. -/
def defaultdictE (W : DWorld σ) (rec : Ref → EM σ Ref) (fuel : Nat) (cls obj : Ref) : EM σ Ref := do
  let result ← W.call cls [← W.getattr obj "default_factory"] []
  let it ← W.iter (← callA W obj "items")
  pullE W it (fun _ item => do
    let kv ← W.unpack2 item
    let v ← rec kv.2
    let k ← rec kv.1
    W.setitem result k v) fuel ()
  pure result

/-- `cls((rec(k), rec(v)) for k, v in obj.items())`. -/
def itemsGenE (W : DWorld σ) (rec : Ref → EM σ Ref) (cls obj : Ref) : EM σ Ref := do
  let it ← W.iter (← callA W obj "items")
  W.callGen cls (genE W it (pairE W rec))

/-- `cls(rec(v) for v in obj)`. -/
def valuesGenE (W : DWorld σ) (rec : Ref → EM σ Ref) (cls obj : Ref) : EM σ Ref := do
  let it ← W.iter obj
  W.callGen cls (genE W it rec)

/-- `cls(*[rec(v) for v in obj])`. -/
def valuesStarE (W : DWorld σ) (rec : Ref → EM σ Ref) (fuel : Nat) (cls obj : Ref) : EM σ Ref := do
  let l ← listE W (← W.iter obj) rec fuel
  W.call cls l []

/-- The dataclass branch of `_asdict_inner`, :1525-1535. -/
def asdictInstE (W : DWorld σ) (rec : Ref → EM σ Ref) (fuel : Nat) (obj factory : Ref) : EM σ Ref := do
  if factory = W.glob "dict" then do
    let fl ← fieldsE W fuel obj
    let d ← W.make (.dict [])
    let _ ← foldE (fun _ f => do
      let k ← W.getattr f "name"
      let v ← fieldValueE W rec obj f
      W.setitem d k v) fl ()
    pure d
  else do
    let fl ← fieldsE W fuel obj
    let l ← foldE (fun acc f => do
      let k ← W.getattr f "name"
      let v ← fieldValueE W rec obj f
      pure (acc ++ [← W.make (.tuple [k, v])])) fl []
    let l ← W.make (.list l)
    W.call factory [l] []

/-- The branch for an exact dict, :1539-1543. -/
def asdictDictE (W : DWorld σ) (rec : Ref → EM σ Ref) (fuel : Nat) (obj : Ref) : EM σ Ref := do
  let it ← W.iter (← callA W obj "items")
  let d ← W.make (.dict [])
  pullE W it (fun _ item => do
    let kv ← W.unpack2 item
    let k ← rec kv.1
    let v ← rec kv.2
    W.setitem d k v) fuel ()
  pure d

/-- One call of `_asdict_inner(obj, dict_factory)`, Lib/dataclasses.py:1520-1585; `rec o` is the call
`_asdict_inner(o, dict_factory)` that it makes. -/
def asdictStep (W : DWorld σ) (rec : Ref → EM σ Ref) (fuel : Nat) (obj factory : Ref) : EM σ Ref := do
  let t ← W.type obj
  if isAtomic W t then pure obj
  else do
  if ← hasE W t "__dataclass_fields__" then asdictInstE W rec fuel obj factory
  else if t = W.glob "list" then do W.make (.list (← listE W (← W.iter obj) rec fuel))
  else if t = W.glob "dict" then asdictDictE W rec fuel obj
  else if t = W.glob "tuple" then do W.make (.tuple (← listE W (← W.iter obj) rec fuel))
  else do
  if ← W.sub t "tuple" then do
    if ← hasE W obj "_fields" then valuesStarE W rec fuel t obj else valuesGenE W rec t obj
  else do
  if ← (do if ← W.sub t "dict" then pure true else W.sub t "frozendict") then do
    if ← hasE W t "default_factory" then defaultdictE W rec fuel t obj else itemsGenE W rec t obj
  else do
  if ← W.sub t "list" then valuesGenE W rec t obj
  else W.call (W.glob "copy.deepcopy") [obj] []

/-- `_asdict_inner(obj, dict_factory)` with at most `depth` nested calls. -/
def asdictInnerE (W : DWorld σ) (fuel : Nat) (factory : Ref) : Nat → Ref → EM σ Ref
  | 0, _ => raise .modelFuel
  | n + 1, obj => asdictStep W (asdictInnerE W fuel factory n) fuel obj factory

/-- One call of `_astuple_inner(obj, tuple_factory)`, Lib/dataclasses.py:1613-1646. -/
def astupleStep (W : DWorld σ) (rec : Ref → EM σ Ref) (fuel : Nat) (obj factory : Ref) : EM σ Ref := do
  let t ← W.type obj
  if isAtomic W t then pure obj
  else do
  if ← hasE W t "__dataclass_fields__" then do
    let fl ← fieldsE W fuel obj
    let l ← foldE (fun acc f => do pure (acc ++ [← fieldValueE W rec obj f])) fl []
    let l ← W.make (.list l)
    W.call factory [l] []
  else do
  if ← (do if ← W.isinst obj "tuple" then hasE W obj "_fields" else pure false) then do
    let t ← W.type obj
    valuesStarE W rec fuel t obj
  else do
  if ← (do if ← W.isinst obj "list" then pure true else W.isinst obj "tuple") then do
    let t ← W.type obj
    valuesGenE W rec t obj
  else do
  if ← (do if ← W.isinst obj "dict" then pure true else W.isinst obj "frozendict") then do
    let t ← W.type obj
    if ← hasE W t "default_factory" then defaultdictE W rec fuel t obj else itemsGenE W rec t obj
  else W.call (W.glob "copy.deepcopy") [obj] []

/-- `_astuple_inner(obj, tuple_factory)` with at most `depth` nested calls. -/
def astupleInnerE (W : DWorld σ) (fuel : Nat) (factory : Ref) : Nat → Ref → EM σ Ref
  | 0, _ => raise .modelFuel
  | n + 1, obj => astupleStep W (astupleInnerE W fuel factory n) fuel obj factory

/-- `if not _is_dataclass_instance(obj): raise TypeError(...)`, then the rest; `_is_dataclass_instance` is
`hasattr(type(obj), "__dataclass_fields__")`, Lib/dataclasses.py:1483-1485. -/
def guardE (W : DWorld σ) (name : String) (obj : Ref) (k : EM σ Ref) : EM σ Ref := do
  let t ← W.type obj
  if ← hasE W t "__dataclass_fields__" then k
  else raise (.typeError (name ++ "() should be called on dataclass instances"))

/-- `asdict(obj, *, dict_factory=dict)`, :1495-1517, and `astuple(obj, *, tuple_factory=tuple)`, :1588-1610; `none` is the
argument left out. -/
def asdictE (W : DWorld σ) (fuel depth : Nat) (obj : Ref) (factory : Option Ref) : EM σ Ref :=
  guardE W "asdict" obj (asdictInnerE W fuel (factory.getD (W.glob "dict")) depth obj)
def astupleE (W : DWorld σ) (fuel depth : Nat) (obj : Ref) (factory : Option Ref) : EM σ Ref :=
  guardE W "astuple" obj (astupleInnerE W fuel (factory.getD (W.glob "tuple")) depth obj)

/-! ### `replace`, Lib/dataclasses.py:1776-1826 -/

/-- One pass of the loop of `_replace`, :1804-1819. -/
def replaceFieldE (W : DWorld σ) (self changes f : Ref) : EM σ Unit := do
  if (← W.getattr f "_field_type") = W.glob "_FIELD_CLASSVAR" then pure ()
  else do
  if ← truthA W f "init" then do
    if ← W.contains changes (← W.getattr f "name") then pure ()
    else do
      if ← (do
          if (← W.getattr f "_field_type") = W.glob "_FIELD_INITVAR" then do
            pure (decide ((← W.getattr f "default") = W.glob "MISSING"))
          else pure false) then do
        let n ← reprA W f "name"
        raise (.typeError ("InitVar " ++ n ++ " must be specified with replace()"))
      else do
        let v ← W.getattrO self (← W.getattr f "name")
        W.setitem changes (← W.getattr f "name") v
  else do
    if ← W.contains changes (← W.getattr f "name") then do
      let n ← fmtA W f "name"
      raise (.typeError ("field " ++ n ++ " is declared with init=False, it cannot be specified with replace()"))
    else pure ()

/-- `_replace(self, /, **changes)`; `changes` is the new dict of the call. -/
def replaceInnerE (W : DWorld σ) (fuel : Nat) (self changes : Ref) : EM σ Ref := do
  let fl ← W.getattr self "__dataclass_fields__"
  let it ← W.iter (← callA W fl "values")
  pullE W it (fun _ f => replaceFieldE W self changes f) fuel ()
  let c ← W.getattr self "__class__"
  W.callMap c changes

/-- `replace(obj, /, **changes)`: `changes` is its dict, and `_replace(obj, **changes)` gets a copy. -/
def replaceE (W : DWorld σ) (fuel : Nat) (obj changes : Ref) : EM σ Ref :=
  guardE W "replace" obj (do replaceInnerE W fuel obj (← W.make (.copy changes)))

end PyLean.CoreLibs.EnumDC.Eff
