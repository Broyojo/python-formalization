import PyLean.CoreLibs.Blt.In

/-! eval(), exec(), compile(), __lazy_import__(), __build_class__() and the start of the module, Python/bltinmodule.c, CPython 3.15.2 -/

namespace PyLean.CoreLibs.Blt

variable {O E S α β : Type}

abbrev Flags := BitVec 32
/-! Include/cpython/compile.h:6-25, code.h:122-143 -/
def futureMask : Flags := 0x20000 ||| 0x40000 ||| 0x80000 ||| 0x100000 ||| 0x200000 ||| 0x400000 ||| 0x800000 ||| 0x1000000
def coNested : Flags := 0x10
def sourceIsUtf8 : Flags := 0x100
def onlyAst : Flags := 0x400
def ignoreCookie : Flags := 0x800
def optimizedAst : Flags := 0x8000 ||| onlyAst
def compileMask : Flags := onlyAst ||| 0x2000 ||| 0x1000 ||| 0x200 ||| 0x4000 ||| optimizedAst
/-- Py_file_input, Py_eval_input, Py_single_input, Py_func_type_input -/
inductive Start | file | eval | single | funcType
  deriving DecidableEq
structure RunEnv (O E S : Type) extends Env O E S where
  /-- PyMapping_Check(), PyAnyDict_Check(), PyDict_Check(), PyCode_Check(), PyType_Check(), PyFunction_Check(), PyCell_Check(), PyModule_Check(), PyTuple_Check() -/
  isMapping : O → Bool
  isAnyDict : O → Bool
  isDict : O → Bool
  isCode : O → Bool
  isType : O → Bool
  isFunction : O → Bool
  isCell : O → Bool
  isModule : O → Bool
  isTuple : O → Bool
  /-- `%T` -/
  fullName : O → S → String
  /-- _PyEval_EnsureBuiltins(), PyCode_GetNumFree(), PyEval_EvalCode(), PyEval_EvalCodeEx() with a closure, PyRun_StringFlags() -/
  ensureBuiltins : O → Op E S Unit
  numFree : O → Nat
  exactTuple : O → Option (List O)
  evalCode : O → O → O → Op E S O
  evalCodeEx : O → O → O → O → Op E S O
  runString : List Nat → Start → O → O → Option Flags → Op E S O
  /-- co_flags of the frame that calls, if there is one -/
  frameFlags : S → Option Flags
  /-- PyUnicode_AsUTF8AndSize(), PyObject_GetBuffer() -/
  utf8b : O → Op E S (List Nat)
  buffer : O → Op E S (List Nat)
  /-- PyAST_Check(), PyAST_obj2mod(), _PyAST_Validate(), _PyCompile_AstPreprocess(), PyAST_mod2obj(), _PyAST_Compile(), _Py_CompileString() -/
  isAst : O → Op E S Bool
  toMod : O → Start → Op E S O
  validate : O → Op E S Unit
  preprocess : O → O → Flags → Int → Int → Bool → Option O → Op E S Unit
  ofMod : O → Op E S O
  compileMod : O → O → Flags → Int → Int → Option O → Op E S O
  compileString : List Nat → O → Start → Flags → Int → Int → Option O → Op E S O
  /-- `globals['__builtins__']`, PyModule_GetDict(), _PyImport_LazyImportModuleLevelObject() -/
  getBuiltins : O → Op E S (Option O)
  moduleDict : O → S → O
  lazyImport : O → O → O → O → Option O → Int → Op E S O
  /-- the names `__mro_entries__` and `__prepare__`, and PyTuple_GET_ITEM or the iterator of a tuple as PyList_SetSlice() reads it -/
  mroEntries : O
  prepareName : O
  members : O → Op E S (List O)
  /-- a new tuple, a new dict -/
  mkTuple : List O → S → O × S
  mkDict : S → O × S
  typeType : O
  typeOf : O → S → O
  /-- _PyType_CalculateMetaclass(), the body of the class, `ns['__orig_bases__'] = …`, PyCell_GetRef() -/
  calcMeta : O → O → Op E S O
  runBody : O → O → Op E S O
  setOrigBases : O → O → Op E S Unit
  cellGet : O → S → Option O

/-- A step that cannot raise -/
def make (f : S → α × S) : L E S α := op fun s => (.ok (f s).1, (f s).2)

/-! ### eval (:1041-1143) and exec (:1167-1310) -/
/-- globals and locals, None for what is left out: those of the frame, or of `__main__` for C code without a frame -/
def scopeOf (N : Env O E S) [DecidableEq O] (missing : L E S O) (globals locals : O) : L E S (O × O) := do
  let gf ← (if globals ≠ N.none then return (globals, false) else withS fun s =>
    if N.frame s = true then do let g ← op N.globals; return (g, true) else do
      match ← op N.mainGlobals with
      | none => do let g ← missing; return (g, false)
      | some g => return (g, false))
  let l ← (if locals ≠ N.none then return locals else if gf.2 = true then op N.locals else return gf.1)
  return (gf.1, l)
/-- _Py_SourceAsString() (Python/pythonrun.c:1626-1672): the bytes and the flags -/
def sourceText (N : RunEnv O E S) (fn what : String) (x : O) (cf : Flags) : L E S (List Nat × Flags) := do
  let r ← (match N.chars x with
    | .str _ => do let t ← op (N.utf8b x); return (t, cf ||| ignoreCookie)
    | .bytes t => return (t, cf)
    | .bytearray t => return (t, cf)
    | .other => do match ← try_ (N.buffer x) with | .ok t => return (t, cf) | .error _ => fail "TypeError" s!"{fn}() arg 1 must be a {what} object")
  if 0 ∈ r.1 then fail "SyntaxError" "source code string cannot contain null bytes" else return r
/-- PyEval_MergeCompilerFlags() (Python/ceval.c:2895-2913) -/
def mergeFlags (N : RunEnv O E S) (cf : Flags) (s : S) : Flags × Bool :=
  let result := cf ≠ 0
  match N.frameFlags s with
  | none => (cf, result)
  | some co => let c := co &&& futureMask; if c ≠ 0 then (cf ||| c, true) else (cf, result)
def eval_ (N : RunEnv O E S) [DecidableEq O] (source : O) (globals locals : Option O) : L E S O := do
  let globals := globals.getD N.none
  let locals := locals.getD N.none
  if locals ≠ N.none ∧ ¬N.isMapping locals = true then fail "TypeError" "locals must be a mapping" else
  if globals ≠ N.none ∧ ¬N.isAnyDict globals = true then fail "TypeError" (if N.isMapping globals = true then "globals must be a real dict or a frozendict; try eval(expr, {}, mapping)" else "globals must be a dict or a frozendict") else do
  let gl ← scopeOf N.toEnv (fail "TypeError" "eval must be given globals and locals when called without a frame") globals locals
  let _ ← op (N.ensureBuiltins gl.1)
  if N.isCode source = true then do
    let _ ← op (N.audit "exec" source)
    if 0 < N.numFree source then fail "TypeError" "code object passed to eval() may not contain free variables" else op (N.evalCode source gl.1 gl.2)
  else do
    let r ← sourceText N "eval" "string, bytes or code" source sourceIsUtf8
    let str := r.1.dropWhile fun c => c == 32 || c == 9
    withS fun s => op (N.runString str .eval gl.1 gl.2 (some (mergeFlags N r.2 s).1))
/-- The loop over the closure -/
def allCells (N : RunEnv O E S) : List O → Bool | [] => true | c :: l => if ¬N.isCell c = true then false else allCells N l
def closureOk (N : RunEnv O E S) (free : Nat) (closure : Option O) : Bool := match closure.bind N.exactTuple with | some l => l.length == free && allCells N l | none => false
def exec_ (N : RunEnv O E S) [DecidableEq O] (source : O) (globals locals closure : Option O) : L E S O := do
  let gl ← scopeOf N.toEnv (fail "SystemError" "globals and locals cannot be NULL") (globals.getD N.none) (locals.getD N.none)
  if ¬N.isAnyDict gl.1 = true then withS fun s => fail "TypeError" s!"exec() globals must be a dict or a frozendict, not {N.fullName gl.1 s}" else
  if ¬N.isMapping gl.2 = true then withS fun s => fail "TypeError" s!"locals must be a mapping or None, not {String.ofList (cutUtf8 100 (N.tname gl.2 s).toList)}" else do
  let _ ← op (N.ensureBuiltins gl.1)
  let closure := if closure = some N.none then none else closure
  if N.isCode source = true then
    let free := N.numFree source
    if free = 0 ∧ closure ≠ none then fail "TypeError" "cannot use a closure with this code object" else
    if free ≠ 0 ∧ ¬closureOk N free closure = true then fail "TypeError" s!"code object requires a closure of exactly length {free}" else do
    let _ ← op (N.audit "exec" source)
    let _ ← (match closure with | none => op (N.evalCode source gl.1 gl.2) | some c => op (N.evalCodeEx source gl.1 gl.2 c))
    return N.none
  else
    if closure ≠ none then fail "TypeError" "closure can only be used when source is a code object" else do
    let r ← sourceText N "exec" "string, bytes or code" source sourceIsUtf8
    withS fun s => do
      let m := mergeFlags N r.2 s
      let _ ← (if m.2 = true then op (N.runString r.1 .file gl.1 gl.2 (some m.1)) else op (N.runString r.1 .file gl.1 gl.2 none))
      return N.none

/-! ### compile (:844-978) -/
structure CompileArgs (O : Type) where
  source : O
  filename : O
  mode : String
  flags : Option Flags := none
  dontInherit : Option Bool := none
  optimize : Option Int := none
  modname : Option O := none
  feature : Option Int := none
/-- PY_MINOR_VERSION, of _PyCompilerFlags_INIT -/
def minorVersion : Int := 15
def compileMode (mode : String) (flags : Flags) : L E S Start :=
  if mode = "exec" then return .file else if mode = "eval" then return .eval else if mode = "single" then return .single
  else if mode = "func_type" then (if flags &&& onlyAst = 0 then fail "ValueError" "compile() mode 'func_type' requires flag PyCF_ONLY_AST" else return .funcType)
  else fail "ValueError" (if flags &&& onlyAst ≠ 0 then "compile() mode must be 'exec', 'eval', 'single' or 'func_type'" else "compile() mode must be 'exec', 'eval' or 'single'")
def compile_ (N : RunEnv O E S) [DecidableEq O] (a : CompileArgs O) : L E S O := do
  let flags := a.flags.getD 0
  let optimize := a.optimize.getD (-1)
  let feature := a.feature.getD (-1)
  let modname := a.modname.getD N.none
  let cf := flags ||| sourceIsUtf8
  let version := if 0 ≤ feature ∧ flags &&& onlyAst ≠ 0 then feature else minorVersion
  if flags &&& ~~~(futureMask ||| coNested ||| compileMask) ≠ 0 then fail "ValueError" "compile(): unrecognised flags" else
  if optimize < -1 ∨ 2 < optimize then fail "ValueError" "compile(): invalid optimize value" else
  if modname ≠ N.none ∧ ¬isStr N.toEnv modname = true then withS fun s => fail "TypeError" s!"compile() argument 'module' must be str or None, not {N.fullName modname s}" else do
  let modname := if modname = N.none then none else some modname
  withS fun s => do
    let cf := if a.dontInherit.getD false = true then cf else (mergeFlags N cf s).1
    let start ← compileMode a.mode flags
    let ast ← op (N.isAst a.source)
    if ast = true then
      if flags &&& onlyAst ≠ 0 then do
        let mod ← op (N.toMod a.source start)
        let _ ← op (N.validate mod)
        let _ ← op (N.preprocess mod a.filename cf version optimize (flags &&& optimizedAst == onlyAst) modname)
        op (N.ofMod mod)
      else do
        let mod ← op (N.toMod a.source start)
        let _ ← op (N.validate mod)
        op (N.compileMod mod a.filename cf version optimize modname)
    else do
      let r ← sourceText N "compile" "string, bytes or AST" a.source cf
      op (N.compileString r.1 a.filename start r.2 version optimize modname)

/-! ### __lazy_import__ (:307-356) -/
/-- An argument that is left out is NULL, except the level, which is 0. -/
def lazyImport_ (N : RunEnv O E S) (name : O) (globals locals fromlist : Option O) (level : Option Int) : L E S O := do
  let globals ← (match globals with
    | some g => return g
    | none => withS fun s => if N.frame s = true then op N.globals else fail "TypeError" "__lazy_import__() missing globals when called without a frame")
  let locals := locals.getD globals
  if ¬N.isDict globals = true then withS fun s => fail "TypeError" s!"expect dict for globals, got {N.fullName globals s}" else do
  match ← op (N.getBuiltins globals) with
  | none => fail "ValueError" "unable to get builtins for lazy import"
  | some b => withS fun s => op (N.lazyImport name (if N.isModule b = true then N.moduleDict b s else b) globals locals fromlist (level.getD 0))

/-! ### __build_class__ (:102-247) and update_bases (:29-98) -/
/-- new_bases is NULL as long as nothing is replaced; `before` are the bases that are passed by then. The answer is `none` for `bases` itself, and else the new tuple with its members. -/
def basesLoop (N : RunEnv O E S) (bases : O) : List O → List O → Option (List O) → L E S (Option (O × List O))
  | [], _, none => return none
  | [], _, some new => do let r ← make (N.mkTuple new); return some (r, new)
  | base :: args, before, new =>
    if N.isType base = true then basesLoop N bases args (before ++ [base]) (new.map (· ++ [base])) else do
    match ← op (N.optAttr base N.mroEntries) with
    | none => basesLoop N bases args (before ++ [base]) (new.map (· ++ [base]))
    | some meth => do
      let r ← op (N.call meth [bases] [])
      if ¬N.isTuple r = true then fail "TypeError" "__mro_entries__ must return a tuple" else do
      let l ← op (N.members r)
      basesLoop N bases args (before ++ [base]) (some (new.getD before ++ l))
/-- The function by itself; __build_class__() uses the loop, because it reads the members of the new tuple too. -/
def updateBases_ (N : RunEnv O E S) (bases : O) (args : List O) : L E S O := do
  let new ← basesLoop N bases args [] none
  return (new.map (·.1)).getD bases
/-- `%.200R` -/
def repr200 (N : Env O E S) (x : O) : L E S String := do
  let r ← op (N.repr x)
  return String.ofList (((match N.chars r with | .str l => l | _ => []).take 200).map Char.ofNat)
def metaOf (N : RunEnv O E S) (said : Option O) (bases : O) (empty : Bool) (first : Option O) : L E S (O × Bool) := do
  let mt ← (match said with
    | some m => return (m, N.isType m)
    | none => withS fun s => return ((if empty = true then N.typeType else (first.map (N.typeOf · s)).getD N.typeType), true))
  if mt.2 = true then do let w ← op (N.calcMeta mt.1 bases); return (w, true) else return mt
/-- behind the call of the metaclass: the cell that the body gives has to hold the class. -/
def cellCheck (N : RunEnv O E S) [DecidableEq O] (name cell cls : O) : L E S O :=
  if N.isType cls = true ∧ N.isCell cell = true then withS fun s =>
    match (N.cellGet cell s) with
    | none => do
      let a ← repr200 N.toEnv name
      let b ← repr200 N.toEnv cls
      fail "RuntimeError" s!"__class__ not set defining {a} as {b}. Was __classcell__ propagated to type.__new__?"
    | some c => if c ≠ cls then do
        let z ← repr200 N.toEnv c
        let a ← repr200 N.toEnv name
        let b ← repr200 N.toEnv cls
        fail "TypeError" s!"__class__ set to {z} defining {a} as {b}"
      else return cls
  else return cls
/-- behind the namespace ns; mt is the metaclass and whether it is a class, and `replaced` is `bases != orig_bases`. -/
def classFrom (N : RunEnv O E S) [DecidableEq O] (func name bases orig : O) (replaced : Bool) (mkw : List (String × O)) (mt : O × Bool) (ns : O) : L E S O :=
  if ¬N.isMapping ns = true then withS fun s => fail "TypeError" s!"{if mt.2 = true then cut200 (N.tname mt.1 s) else "<metaclass>"}.__prepare__() must return a mapping, not {cut200 (N.tname ns s)}" else do
  let cell ← op (N.runBody func ns)
  let _ ← (if replaced = true then op (N.setOrigBases ns orig) else return ())
  let cls ← op (N.call mt.1 [name, bases, ns] mkw)
  cellCheck N name cell cls
def nsOf (N : RunEnv O E S) (name bases : O) (mkw : List (String × O)) (m : O) : L E S O := do
  match ← op (N.optAttr m N.prepareName) with
  | none => make N.mkDict
  | some prep => op (N.call prep [name, bases] mkw)
def buildClass_ (N : RunEnv O E S) [DecidableEq O] (args : List O) (kw : List (String × O)) : L E S O := do
  match args with
  | func :: name :: rest => do
    if ¬N.isFunction func = true then fail "TypeError" "__build_class__: func must be a function" else
    if ¬isStr N.toEnv name = true then fail "TypeError" "__build_class__: name is not a string" else do
    let orig ← make (N.mkTuple rest)
    let new ← basesLoop N orig rest [] none
    let bases := (new.map (·.1)).getD orig
    let first := (new.map (·.2)).getD rest
    let mkw := kw.filter fun p => p.1 ≠ "metaclass"
    let mt ← metaOf N (kw.lookup "metaclass") bases first.isEmpty first.head?
    let ns ← nsOf N name bases mkw mt.1
    classFrom N func name bases orig new.isSome mkw mt ns
  | _ => fail "TypeError" "__build_class__: not enough arguments"

/-! ### _PyBuiltin_Init (:3521-3596) -/
/-- The objects that the module gets besides its functions: a type by the name of its C object -/
inductive BuiltinObj | none | ellipsis | notImplemented | bool (b : Bool) | type (cname : String)
  deriving DecidableEq
/-- `create` is _PyModule_CreateInitialized() with the functions, and `set` stores a name in the dictionary of the module. -/
def init_ (obj : BuiltinObj → O) (create : Op E S O) (set : O → String → O → Op E S Unit) (optimization : Int) : L E S O := do
  let mod ← op create
  let _ ← op (set mod "None" (obj .none))
  let _ ← op (set mod "Ellipsis" (obj .ellipsis))
  let _ ← op (set mod "NotImplemented" (obj .notImplemented))
  let _ ← op (set mod "False" (obj (.bool false)))
  let _ ← op (set mod "True" (obj (.bool true)))
  let _ ← op (set mod "bool" (obj (.type "PyBool_Type")))
  let _ ← op (set mod "memoryview" (obj (.type "PyMemoryView_Type")))
  let _ ← op (set mod "bytearray" (obj (.type "PyByteArray_Type")))
  let _ ← op (set mod "bytes" (obj (.type "PyBytes_Type")))
  let _ ← op (set mod "classmethod" (obj (.type "PyClassMethod_Type")))
  let _ ← op (set mod "complex" (obj (.type "PyComplex_Type")))
  let _ ← op (set mod "dict" (obj (.type "PyDict_Type")))
  let _ ← op (set mod "enumerate" (obj (.type "PyEnum_Type")))
  let _ ← op (set mod "filter" (obj (.type "PyFilter_Type")))
  let _ ← op (set mod "float" (obj (.type "PyFloat_Type")))
  let _ ← op (set mod "frozendict" (obj (.type "PyFrozenDict_Type")))
  let _ ← op (set mod "frozenset" (obj (.type "PyFrozenSet_Type")))
  let _ ← op (set mod "property" (obj (.type "PyProperty_Type")))
  let _ ← op (set mod "int" (obj (.type "PyLong_Type")))
  let _ ← op (set mod "list" (obj (.type "PyList_Type")))
  let _ ← op (set mod "map" (obj (.type "PyMap_Type")))
  let _ ← op (set mod "object" (obj (.type "PyBaseObject_Type")))
  let _ ← op (set mod "range" (obj (.type "PyRange_Type")))
  let _ ← op (set mod "reversed" (obj (.type "PyReversed_Type")))
  let _ ← op (set mod "sentinel" (obj (.type "PySentinel_Type")))
  let _ ← op (set mod "set" (obj (.type "PySet_Type")))
  let _ ← op (set mod "slice" (obj (.type "PySlice_Type")))
  let _ ← op (set mod "staticmethod" (obj (.type "PyStaticMethod_Type")))
  let _ ← op (set mod "str" (obj (.type "PyUnicode_Type")))
  let _ ← op (set mod "super" (obj (.type "PySuper_Type")))
  let _ ← op (set mod "tuple" (obj (.type "PyTuple_Type")))
  let _ ← op (set mod "type" (obj (.type "PyType_Type")))
  let _ ← op (set mod "zip" (obj (.type "PyZip_Type")))
  let debug := obj (.bool (optimization == 0))
  let _ ← op (set mod "__debug__" debug)
  return mod
/-- What the names stand for, for the law and the difftest -/
def builtinNames (debug : Bool) : List (String × BuiltinObj) := [("None", .none), ("Ellipsis", .ellipsis), ("NotImplemented", .notImplemented), ("False", (.bool false)), ("True", (.bool true)), ("bool", (.type "PyBool_Type")), ("memoryview", (.type "PyMemoryView_Type")), ("bytearray", (.type "PyByteArray_Type")), ("bytes", (.type "PyBytes_Type")), ("classmethod", (.type "PyClassMethod_Type")), ("complex", (.type "PyComplex_Type")), ("dict", (.type "PyDict_Type")), ("enumerate", (.type "PyEnum_Type")), ("filter", (.type "PyFilter_Type")), ("float", (.type "PyFloat_Type")), ("frozendict", (.type "PyFrozenDict_Type")), ("frozenset", (.type "PyFrozenSet_Type")), ("property", (.type "PyProperty_Type")), ("int", (.type "PyLong_Type")), ("list", (.type "PyList_Type")), ("map", (.type "PyMap_Type")), ("object", (.type "PyBaseObject_Type")), ("range", (.type "PyRange_Type")), ("reversed", (.type "PyReversed_Type")), ("sentinel", (.type "PySentinel_Type")), ("set", (.type "PySet_Type")), ("slice", (.type "PySlice_Type")), ("staticmethod", (.type "PyStaticMethod_Type")), ("str", (.type "PyUnicode_Type")), ("super", (.type "PySuper_Type")), ("tuple", (.type "PyTuple_Type")), ("type", (.type "PyType_Type")), ("zip", (.type "PyZip_Type")), ("__debug__", .bool debug)]
end PyLean.CoreLibs.Blt
