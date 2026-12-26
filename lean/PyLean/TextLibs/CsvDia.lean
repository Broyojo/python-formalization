import PyLean.CoreLibs.Functools.Eff
import PyLean.TextLibs.CsvModel

/-!
`dialect_new`, `_call_dialect` and `csv_register_dialect` of Modules/_csv.c (CPython 3.15.2) as programs over the state that
user code can see. `EM σ` is that of CoreLibs/Functools/Eff.lean. An object is a value of any type `O`, and a `DWorld` says what
every operation on one does: each is any function of the state, so an attribute read, a truth test, the `__hash__` and `__eq__`
inside a dict operation and the `__init__` of a subclass can raise any exception and change anything, the registry included.

Out of scope: a new instance is written at the end of `dialect_new`, while the C code stores each field once it is converted.
Nobody holds the instance before that; what the `__del__` of a subclass sees when `dialect_new` fails half-way is
`textlibs-csv-lineterminator-not-null`.
-/

namespace PyLean.TextLibs.Csv.Dia

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM raise tryE)

/-- What the operations on objects do. -/
structure DWorld (σ O : Type) where
  /-- `PyUnicode_Check`, with the code points: a `str` or an instance of a subclass. -/
  text : O → Option (List Nat)
  isNone : O → Bool
  /-- `PyLong_CheckExact`, with the value. -/
  exactInt : O → Option Int
  /-- `PyObject_TypeCheck(o, module_state->dialect_type)`, which looks at `Py_TYPE(o)` and not at `__class__`. -/
  isDialect : O → Bool
  /-- `%T`: the module and qualified name of the type. -/
  tyName : O → String
  /-- `PyObject_IsTrue`. -/
  truth : O → EM σ Bool
  getattr : O → String → EM σ O
  /-- Is the exception an `AttributeError`, or an instance of a subclass of it? -/
  isAttr : PyExc → Bool
  /-- `PyDict_GetItemRef(module_state->dialects, name)`: `none` when there is no such key. -/
  find : O → EM σ (Option O)
  /-- `PyDict_SetItem(module_state->dialects, name, dialect)`. -/
  store : O → O → EM σ Unit
  /-- `type->tp_alloc(type, 0)`. -/
  alloc : O → EM σ O
  /-- The fields of a new instance: the C struct, and the object in the `lineterminator` slot, `none` for a new `'\r\n'`. -/
  fill : O → Dialect → Option O → σ → σ
  /-- `_csv.Dialect` itself. -/
  base : O
  /-- Has the type of the object a `tp_init` other than `object_init`? `object_init` does nothing here, because `dialect_new` is
  not `object_new` (Objects/typeobject.c, `object_init`). -/
  ownInit : O → Bool
  /-- That `tp_init`, with the arguments of the call. -/
  init : O → List O → List (String × O) → EM σ Unit
  /-- `None`. -/
  none : O
  /-- The end of the text about an unexpected keyword: empty, or `. Did you mean '...'?`. -/
  hint : String → String

section
variable {σ O : Type}

/-! ### The arguments -/

/-- `vgetargskeywords_impl`, Python/getargs.c:1671-1964, for the format `|OOOOOOOOO` and `dialect_kws`: the object of each
parameter by its number. The names in `kw` are the keys of a dict of exact strings. -/
def parseArgs (pos : List O) (kw : List (String × O)) (hint : String → String) : EM σ (Nat → Option O) :=
  let len := dialectKws.length
  let nargs := pos.length
  let nkw := kw.length
  let given (n : String) : Bool := (kw.lookup n).isSome
  if nargs + nkw > len then
    raise (.typeError s!"function takes at most {len} {if nargs = 0 then "keyword " else ""}arguments ({nargs + nkw} given)")
  else
    let used := (dialectKws.drop nargs).countP given
    if nkw - used > 0 then
      match (dialectKws.take nargs).zipIdx.find? fun p => given p.1 with
      | some (n, i) => raise (.typeError s!"argument for function given by name ('{n}') and position ({i + 1})")
      | .none =>
        match (kw.map (·.1)).find? fun n => !dialectKws.contains n with
        | some n => raise (.typeError s!"this function got an unexpected keyword argument '{n}'{hint n}")
        | .none => raise (.typeError "invalid keyword argument for this function")
    else pure fun i => if i < nargs then pos[i]? else (dialectKws[i]?).bind fun n => kw.lookup n

/-- The eight options, each `NULL` when absent. -/
structure Opts (O : Type) where
  delimiter : Option O
  doublequote : Option O
  escapechar : Option O
  lineterminator : Option O
  quotechar : Option O
  quoting : Option O
  skipinitialspace : Option O
  strict : Option O

def optsOf (a : Nat → Option O) : Opts O := ⟨a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8⟩

/-- The test of Modules/_csv.c:478-485. -/
def Opts.absent (o : Opts O) : Bool :=
  o.delimiter.isNone && o.doublequote.isNone && o.escapechar.isNone && o.lineterminator.isNone && o.quotechar.isNone &&
    o.quoting.isNone && o.skipinitialspace.isNone && o.strict.isNone

/-! ### The options of the dialect argument -/

/-- `DIALECT_GETATTR(v, n)`, Modules/_csv.c:505-512. -/
def attr (W : DWorld σ O) (d : O) (v : Option O) (n : String) : EM σ (Option O) :=
  match v with
  | some x => pure (some x)
  | .none => tryE (do let x ← W.getattr d n; pure (some x)) W.isAttr (pure .none)

/-- Modules/_csv.c:513-520. -/
def copyAttrs (W : DWorld σ O) (d : O) (o : Opts O) : EM σ (Opts O) := do
  let delimiter ← attr W d o.delimiter "delimiter"
  let doublequote ← attr W d o.doublequote "doublequote"
  let escapechar ← attr W d o.escapechar "escapechar"
  let lineterminator ← attr W d o.lineterminator "lineterminator"
  let quotechar ← attr W d o.quotechar "quotechar"
  let quoting ← attr W d o.quoting "quoting"
  let skipinitialspace ← attr W d o.skipinitialspace "skipinitialspace"
  let strict ← attr W d o.strict "strict"
  pure ⟨delimiter, doublequote, escapechar, lineterminator, quotechar, quoting, skipinitialspace, strict⟩

/-! ### The conversions -/

/-- `_set_bool`, Modules/_csv.c:218-229. -/
def setBool (W : DWorld σ O) (src : Option O) (dflt : Bool) : EM σ Bool :=
  match src with
  | .none => pure dflt
  | some o => W.truth o

/-- `_set_int`, Modules/_csv.c:232-250. -/
def setInt (W : DWorld σ O) (name : String) (src : Option O) (dflt : Int) : EM σ Int :=
  match src with
  | .none => pure dflt
  | some o =>
    match W.exactInt o with
    | .none => raise (.typeError s!"\"{name}\" must be an integer, not {W.tyName o}")
    | some n =>
      if n < -(2 ^ 31) ∨ n > 2 ^ 31 - 1 then raise (.overflowError "Python int too large to convert to C int") else pure n

/-- `_set_char_or_none`, Modules/_csv.c:253-283. -/
def setCharOrNone (W : DWorld σ O) (name : String) (src : Option O) (dflt : Nat) : EM σ Nat :=
  match src with
  | .none => pure dflt
  | some o =>
    if W.isNone o then pure NOT_SET
    else match W.text o with
      | .none => raise (.typeError s!"\"{name}\" must be a unicode character or None, not {W.tyName o}")
      | some [c] => pure c
      | some l => raise (.typeError s!"\"{name}\" must be a unicode character or None, not a string of length {l.length}")

/-- `_set_char`, Modules/_csv.c:286-313. -/
def setChar (W : DWorld σ O) (name : String) (src : Option O) (dflt : Nat) : EM σ Nat :=
  match src with
  | .none => pure dflt
  | some o =>
    match W.text o with
    | .none => raise (.typeError s!"\"{name}\" must be a unicode character, not {W.tyName o}")
    | some [c] => pure c
    | some l => raise (.typeError s!"\"{name}\" must be a unicode character, not a string of length {l.length}")

/-- `_set_str`, Modules/_csv.c:316-333. -/
def setStr (W : DWorld σ O) (name : String) (src : Option O) (dflt : List Nat) : EM σ (List Nat) :=
  match src with
  | .none => pure dflt
  | some o =>
    match W.text o with
    | .none => raise (.typeError s!"\"{name}\" must be a string, not {W.tyName o}")
    | some l => pure l

/-! ### The checks -/

/-- `quotechar == Py_None && quoting == NULL`, Modules/_csv.c:540. -/
def noneNoQuoting (W : DWorld σ O) (o : Opts O) : Bool :=
  (match o.quotechar with
    | some q => W.isNone q
    | .none => false) && o.quoting.isNone

/-- Modules/_csv.c:538-560: `none`, or the exception. `checkQuoting`, `checkChar` and `checkChars` mirror
`dialect_check_quoting`, `dialect_check_char` and `dialect_check_chars`. -/
def validate (forceNone : Bool) (d : Dialect) : Py Dialect := do
  checkQuoting d.quoting
  let d := if forceNone then { d with quoting := QUOTE_NONE } else d
  let _ ← (if d.quoting ≠ QUOTE_NONE ∧ d.quotechar = NOT_SET then
      (Except.error (.typeError "quotechar must be set if quoting enabled") : Py Unit)
    else .ok ())
  checkChar "delimiter" d.delimiter d.lineterminator true
  checkChar "escapechar" d.escapechar d.lineterminator (!d.skipinitialspace)
  checkChar "quotechar" d.quotechar d.lineterminator (!d.skipinitialspace)
  checkChars "delimiter" "escapechar" d.delimiter d.escapechar
  checkChars "delimiter" "quotechar" d.delimiter d.quotechar
  checkChars "escapechar" "quotechar" d.escapechar d.quotechar
  return d

def liftPy {α : Type} (r : Py α) : EM σ α := fun s => (r, s)

/-- Modules/_csv.c:527-560. -/
def convert (W : DWorld σ O) (o : Opts O) : EM σ Dialect := do
  let delimiter ← setChar W "delimiter" o.delimiter 44
  let doublequote ← setBool W o.doublequote true
  let escapechar ← setCharOrNone W "escapechar" o.escapechar NOT_SET
  let lineterminator ← setStr W "lineterminator" o.lineterminator [13, 10]
  let quotechar ← setCharOrNone W "quotechar" o.quotechar 34
  let quoting ← setInt W "quoting" o.quoting QUOTE_MINIMAL
  let skipinitialspace ← setBool W o.skipinitialspace false
  let strict ← setBool W o.strict false
  liftPy (validate (noneNoQuoting W o)
    { doublequote, skipinitialspace, strict, quoting, delimiter, quotechar, escapechar, lineterminator })

/-! ### `dialect_new` -/

/-- A new instance, Modules/_csv.c:489-562. -/
def fresh (W : DWorld σ O) (ty : O) (dia : Option O) (o : Opts O) : EM σ O := do
  let self ← W.alloc ty
  let o ← (match dia with
    | .none => pure o
    | some d => copyAttrs W d o)
  let d ← convert W o
  let _ ← (fun s => (.ok (), W.fill self d o.lineterminator s) : EM σ Unit)
  pure self

/-- `get_dialect_from_registry`, Modules/_csv.c:163-170. -/
def fromRegistry (W : DWorld σ O) (name : O) : EM σ O := do
  let r ← W.find name
  match r with
  | .none => raise (csvErr "unknown dialect")
  | some d => pure d

/-- `dialect_new`, Modules/_csv.c:435-575. `ty` is the type being instantiated. -/
def dialectNew (W : DWorld σ O) (ty : O) (pos : List O) (kw : List (String × O)) : EM σ O := do
  let a ← parseArgs pos kw W.hint
  let o := optsOf a
  match a 0 with
  | .none => fresh W ty .none o
  | some d =>
    let d ← (match W.text d with
      | some _ => fromRegistry W d
      | .none => pure d)
    if W.isDialect d && o.absent then pure d else fresh W ty (some d) o

/-! ### `_call_dialect` and `csv_register_dialect` -/

/-- `type_call`, Objects/typeobject.c:2471-2532, for `_csv.Dialect`: `tp_new` gives an instance of it, and then the `tp_init` of
the type of that instance runs, with the same arguments. -/
def typeCall (W : DWorld σ O) (pos : List O) (kw : List (String × O)) : EM σ O := do
  let d ← dialectNew W W.base pos kw
  if W.ownInit d then W.init d pos kw else pure ()
  pure d

/-- `_call_dialect`, Modules/_csv.c:643-652. -/
def callDialect (W : DWorld σ O) (inst : Option O) (kw : List (String × O)) : EM σ O :=
  match inst with
  | some o => typeCall W [o] kw
  | .none => typeCall W [] kw

/-- `csv_register_dialect`, Modules/_csv.c:1619-1641. -/
def registerDialect (W : DWorld σ O) (args : List O) (kw : List (String × O)) : EM σ O := do
  let (name, dia) ← (match args with
    | [] => raise (.typeError "register_dialect expected at least 1 argument, got 0")
    | [a] => pure (a, .none)
    | [a, b] => pure (a, some b)
    | l => raise (.typeError s!"register_dialect expected at most 2 arguments, got {l.length}") : EM σ (O × Option O))
  match W.text name with
  | .none => raise (.typeError "dialect name must be a string")
  | some _ => do
    let d ← callDialect W dia kw
    W.store name d
    pure W.none

end

end PyLean.TextLibs.Csv.Dia
