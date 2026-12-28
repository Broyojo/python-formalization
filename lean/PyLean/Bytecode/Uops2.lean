import PyLean.Bytecode.Uops1

/-!
Step rules of `Python/bytecodes.c`, part 2: lines 1848-3120 (cells, builders,
`super`, attributes, comparison, imports, jumps, pattern matching). Conventions
as in `Uops1.lean`.
-/

namespace PyLean.Bytecode.Uop

open PyLean.Bytecode

/-! ### Lines 1848-1937: cells -/

/-- `:2354-2366`. -/
def DELETE_FAST (e : Env) : M Unit := stk 0 0 fun _ => do
  let v ← getLocal e.oparg
  if v == .null then
    let co ← getCode e.P
    (formatExcCheckArg "UnboundLocalError" (unboundLocalMsg (co.localsplusnames.getD e.oparg "")) (co.localsplusnames.getD e.oparg "") : RM _)
  setLocal e.oparg .null
  pure []

/-- `PyCell_New`. -/
def cellNew (v : Val) : RM Val := alloc (.cell v)

/-- The contents of the cell in a local. -/
def cellGet : Val → RM Val
  | .ref a => do
    match ← getObj a with
    | .cell v => pure v
    | _ => fault "not a cell"
  | _ => fault "not a cell"

def cellSet (c v : Val) : RM Unit :=
  match c with
  | .ref a => setObj a (.cell v)
  | _ => fault "not a cell"

/-- `:2368`. -/
def MAKE_CELL (e : Env) : M Unit := stk 0 0 fun _ => do
  let initial ← getLocal e.oparg
  let c ← (cellNew initial : RM Val)
  setLocal e.oparg c
  pure []

/-- `:2381`. -/
def DELETE_DEREF (e : Env) : M Unit := stk 0 0 fun _ => do
  let c ← getLocal e.oparg
  let old ← (cellGet c : RM Val)
  if old == .null then
    let co ← getCode e.P
    (formatExcUnbound co e.oparg : RM _)
  (cellSet c .null : RM Unit)
  pure []

/-- `:2393-2422`: `name` is `co_localsplusnames[oparg]` (`:2399`); `_PyMapping_GetOptionalItem2`
(`Objects/abstract.c:227-233`, which is `PyMapping_GetOptionalItem`, `optItem`) on the class dict,
its error `ERROR_NO_POP` (`:2401-2404`); absent, the cell in local `oparg` (`PyCell_GetRef`,
`:2405-2407`), empty raising through `_PyEval_FormatExcUnbound` (`:2408-2411`); found and a lazy
import placeholder (`PyLazyImport_CheckExact`), resolved by `_PyLazyImport_Reify` against the class
dict (`:2413-2419`, `reifyIfLazy`), its error `ERROR_NO_POP`; the class dict is popped only on
success (`:2420`). -/
def LOAD_FROM_DICT_OR_DEREF (e : Env) : M Unit := stkK 1 1 fun
  | [cd] => do
    let co ← getCode e.P
    let name := co.localsplusnames.getD e.oparg ""
    match ← (optItem e cd name : RM _) with
    | some v => pure [← (reifyIfLazy e v name cd : RM Val)]
    | none =>
      let c ← getLocal e.oparg
      let v ← (cellGet c : RM Val)
      if v == .null then (formatExcUnbound co e.oparg : RM _)
      pure [v]
  | _ => fault "arity"

/-- `:2424`. -/
def LOAD_DEREF (e : Env) : M Unit := stk 0 1 fun _ => do
  let c ← getLocal e.oparg
  let v ← (cellGet c : RM Val)
  if v == .null then
    let co ← getCode e.P
    (formatExcUnbound co e.oparg : RM _)
  pure [v]

/-- `:2433`. -/
def STORE_DEREF (e : Env) : M Unit := stk 1 0 fun
  | [v] => do
    let c ← getLocal e.oparg
    (cellSet c v : RM Unit)
    pure []
  | _ => fault "arity"

/-- `:2438-2450`: `localsplus[co_nlocalsplus - oparg + i] = closure[i]` for `i < oparg`; the
compiler emits it with `oparg == co_nfreevars` (asserted, `:2444`), and a function's closure has
exactly `co_nfreevars` cells (`PyFunction_SetClosure`, `_PyFunction_FromConstructor`). -/
def COPY_FREE_VARS (e : Env) : M Unit := stk 0 0 fun _ => do
  let f ← getFrame
  let co ← getCode e.P
  let func ← (getFunc f.funcobj : RM _)
  let closure ← (tupleItems func.closure : RM _)
  let offset := co.nlocalsplus - e.oparg
  for i in List.range e.oparg do
    setLocal (offset + i) (closure.getD i .null)
  pure []

/-! ### Lines 1939-2147: builders -/

/-- `:2452-2457`. -/
def BUILD_STRING (e : Env) : M Unit := stk e.oparg 1 fun pieces => do
  let strs := pieces.map fun
    | .str s => s
    | _ => ""
  pure [.str (String.join strs)]
/-- `_PyInterpolation_Build(value, str, conversion, format_spec)`,
`Objects/interpolationobject.c:188-225`: a new `Interpolation` whose members are `value`,
`expression`, `conversion` and `format_spec` (its four slots, in that order). `conversion` 0 is
`None`; `FVC_STR`, `FVC_REPR`, `FVC_ASCII` (1, 2, 3, `Include/ceval.h:129-132`) are `'s'`, `'r'`,
`'a'`; anything else (only bytecode built by hand) is `SystemError`. -/
def interpolationBuild (value str : Val) (conversion : Nat) (fmt : Val) : RM Val := do
  let conv ← if conversion == 0 then pure Val.none else
    match conversion with
    | 3 => pure (.str "a")
    | 2 => pure (.str "r")
    | 1 => pure (.str "s")
    | _ => raiseS "SystemError" "Interpolation() argument 'conversion' must be one of 's', 'a' or 'r'"
  alloc (.inst { cls := .cls "Interpolation", slots := #[value, str, conv, fmt] })

/-- `_PyTemplate_Build(strings, interpolations)`, `Objects/templateobject.c:406-418`: a new `Template`
holding both, unchecked. -/
def templateBuild (strings interpolations : Val) : RM Val :=
  alloc (.inst { cls := .cls "Template", slots := #[strings, interpolations] })

/-- `:2459-2481`: `conversion = oparg >> 2`; the format spec is the top input when `oparg & 1`, else
`''`. Every input is popped on success and on failure. -/
def BUILD_INTERPOLATION (e : Env) : M Unit := stk (2 + (e.oparg &&& 1)) 1 fun
  | v :: s :: rest => do
    let fmt := if e.oparg &&& 1 != 0 then rest.headD .null else .str ""
    pure [← (interpolationBuild v s (e.oparg >>> 2) fmt : RM Val)]
  | _ => fault "arity"
/-- `:2483-2491`. -/
def BUILD_TEMPLATE (e : Env) : M Unit := stk 2 1 fun
  | [a, b] => do pure [← (templateBuild a b : RM Val)]
  | _ => fault "arity"
/-- `:2493`. -/
def BUILD_TUPLE (e : Env) : M Unit := stk e.oparg 1 fun vs => do pure [← (mkTuple vs : RM Val)]
/-- `:2502`. -/
def BUILD_LIST (e : Env) : M Unit := stk e.oparg 1 fun vs => do pure [← (mkList vs : RM Val)]
/-- `:2511-2533`: `_LIST_EXTEND + POP_TOP`, `ERROR_NO_POP` on failure. A `TypeError` from
`_PyList_Extend` on a value with neither `tp_iter` nor the sequence protocol is replaced
(`_PyErr_Clear`, then `_PyErr_Format`); the `&&` reads the slots only after the match. -/
def LIST_EXTEND (e : Env) : M Unit := stkK (e.oparg + 1) e.oparg fun ins => do
  let it := ins.getLastD .null
  let rest := ins.dropLast
  let ext : RM Unit := tryExc (e.om.listExtend e.ctx (rest.headD .null) it) fun exc => do
    if ← givenMatches exc 8 (.cls "TypeError") then
      if !(← e.om.isIterable it) then
        typeError s!"Value after * must be an iterable, not {trunc200 (← tpName it)}"
      else throw (.exc exc)
    else throw (.exc exc)
  ext
  pure rest
/-- `:2535-2545`: `_SET_UPDATE + POP_TOP`, `ERROR_NO_POP` on failure. -/
def SET_UPDATE (e : Env) : M Unit := stkK (e.oparg + 1) e.oparg fun ins => do
  let it := ins.getLastD .null
  let rest := ins.dropLast
  e.om.setUpdate e.ctx (rest.headD .null) it
  pure rest
/-- The loop of `BUILD_SET`: `_PySet_AddTakeRef` on `values[0]`, `values[1]`, ... in order,
stopping at the first failure (`err` is set and the remaining values are only closed). -/
def setAddAll (e : Env) (s : Val) : List Val → RM Unit
  | [] => pure ()
  | v :: vs => do setAdd e.om e.ctx s v; setAddAll e s vs
/-- `:2547-2573`: `PySet_New(NULL)`, then the values from the bottom up. -/
def BUILD_SET (e : Env) : M Unit := stk e.oparg 1 fun vs => do
  let s ← (alloc (.set false #[]) : RM Val)
  (setAddAll e s vs : RM Unit)
  pure [s]
/-- The insert loop of `_PyDict_FromItems` (`Objects/dictobject.c:2362-2374`) over `keys = values`,
`values = values + 1`, both with stride 2: `setitem_lock_held(dict, key, value)` (`:2819-2825`) pair
by pair from the bottom up, stopping at the first failure (`:2368-2371`). -/
def dictFromItems (e : Env) : List Val → Val → RM Unit
  | k :: v :: rest, d => do dictSet e.om e.ctx d k v; dictFromItems e rest d
  | _, _ => pure ()
/-- The keys of `_PyDict_FromItems`'s pairs (`keys` with stride 2) are all exact str: the unicode
flag of `Objects/dictobject.c:2346-2355`. -/
def pairKeysStr : List Val → Bool
  | k :: _ :: rest => isExactStr k && pairKeysStr rest
  | _ => true
/-- `:2575-2581`: `_Py_BuildMap_StackRefSteal` (`Python/ceval.c:954-981`), `_PyDict_FromItems` of
the `oparg` pairs (`Objects/dictobject.c:2341-2377`): `dict_new_presized(length, unicode)`
(`:2357`, `presizedDict`), then the pairs inserted. -/
def BUILD_MAP (e : Env) : M Unit := stk (e.oparg * 2) 1 fun vs => do
  let ver ← (freshVersion : RM Nat)
  let d ← (alloc (.dict (presizedDict e.oparg (pairKeysStr vs) ver)) : RM Val)
  (dictFromItems e vs d : RM Unit)
  pure [d]
/-- `:2583-2604`. -/
def SETUP_ANNOTATIONS (e : Env) : M Unit := stk 0 0 fun _ => do
  let l := (← getFrame).locals
  if l == .null then (raiseS "SystemError" "no locals found when setting up annotations" : RM _)
  let r ← (optItem e l "__annotations__" : RM _)
  if r.isNone then
    let d ← (mkDict : RM Val)
    e.om.setItem e.ctx l (.str "__annotations__") d
  pure []
/-- `PyObject_GetOptionalAttr`: the attribute, `none` when the lookup raised `AttributeError`
(which is cleared), and any other exception propagates. -/
def optionalAttr (e : Env) (o : Val) (n : String) : RM (Option Val) :=
  tryExc (some <$> e.om.getAttr e.ctx o n) fun x => do
    if ← givenMatches x 8 (.cls "AttributeError") then pure none else throw (.exc x)

/-- `PyObject_HasAttrWithError(o, name)`: `1`, `0` or `-1` with an exception set. -/
def hasAttrWithError (e : Env) (o : Val) (n : String) : RM Bool := do
  pure (← optionalAttr e o n).isSome

/-- The text `%S` puts in a message: `PyObject_Str`. A `__str__` that raises propagates. `__str__`
returning a str subclass is not modelled. -/
def strText (e : Env) (v : Val) : RM String := do
  match ← e.om.str e.ctx v with
  | .str t => pure t
  | _ => fault "PyObject_Str returned a str subclass"

/-- `_PyErr_ChainExceptions1Tstate(tstate, exc)` after a call that raised `x`: `x` gets `exc` as
its `__context__` (`PyException_SetContext`) and propagates. -/
def chainAndRaise {α : Type} (x exc : Val) : RM α := do
  let d ← excData x
  setExcData x { d with context := exc }
  throw (.exc x)

/-- `:2610-2636`: `_DICT_UPDATE + POP_TOP`, `ERROR_NO_POP` on failure. When `PyDict_Update` raises
`AttributeError`, the exception is taken out and `PyObject_HasAttrWithError(update, "keys")` asked:
with no `keys`, `TypeError("'%T' object is not a mapping")` replaces it; with `keys` the original
`AttributeError` is restored as it was; when that lookup itself raises, its exception propagates with
the `AttributeError` as `__context__`. -/
def DICT_UPDATE (e : Env) : M Unit := stkK (e.oparg + 1) e.oparg fun ins => do
  let upd := ins.getLastD .null
  let rest := ins.dropLast
  let u : RM Unit := tryExc (e.om.dictUpdate e.ctx (rest.headD .null) upd) fun exc => do
    if ← givenMatches exc 8 (.cls "AttributeError") then
      let hk ← tryExc ((some <$> hasAttrWithError e upd "keys") : RM (Option Bool)) fun x =>
        chainAndRaise x exc
      match hk with
      | some false => typeError s!"'{← typeFullName upd}' object is not a mapping"
      | _ => throw (.exc exc)
    else throw (.exc exc)
  u
  pure rest

/-- `_PyObject_FunctionStr`, `Objects/object.c:976-1009`: `qualname()`, or `module.qualname()` when
`__module__` is present, not `None` and `!= "builtins"`; `str(x)` when there is no `__qualname__`.
`none` is the `NULL` return: an exception other than `AttributeError` from either lookup, from the
comparison, or from `str()`. -/
def functionStr (e : Env) (f : Val) : RM (Option String) :=
  tryExc (do
    match ← optionalAttr e f "__qualname__" with
    | none => pure (some (← strText e f))
    | some q =>
      -- `:987-1004`: both lookups and the comparison come before any formatting; `%S` calls
      -- `PyObject_Str` while `PyUnicode_FromFormat` runs, the module first
      match ← optionalAttr e f "__module__" with
      | some m =>
        if m != .none then
          -- `PyObject_RichCompareBool(module, "builtins", Py_NE)`: identity first
          let ne ← if m == .str "builtins" then pure false
            else e.om.isTrue e.ctx (← e.om.richCompare e.ctx m (.str "builtins") 3)
          if ne then
            let ms ← strText e m
            let qs ← strText e q
            pure (some s!"{ms}.{qs}()")
          else pure (some s!"{← strText e q}()")
        else pure (some s!"{← strText e q}()")
      | none => pure (some s!"{← strText e q}()"))
    fun _ => pure none

/-- `_PyEval_FormatKwargsError`, `Python/ceval.c:3414-3446`. With a `dupkey` it raises
`TypeError("%V got multiple values for keyword argument '%S'")`, `%V` being `_PyObject_FunctionStr`
or `"function"` when that failed (`_PyErr_Format` clears its error first); otherwise an
`AttributeError` is rewritten only when `kwargs` has no `keys` attribute, as in `DICT_UPDATE`, and
any other exception stays. -/
def formatKwargsError {α : Type} (e : Env) (func kwargs : Val) (dupkey : Option Val) (exc : Val) : RM α := do
  match dupkey with
  | some k =>
    let fs := (← functionStr e func).getD "function"
    typeError s!"{fs} got multiple values for keyword argument '{← strText e k}'"
  | none =>
    if ← givenMatches exc 8 (.cls "AttributeError") then
      let hk ← tryExc ((some <$> hasAttrWithError e kwargs "keys") : RM (Option Bool)) fun x =>
        chainAndRaise x exc
      match hk with
      | some false => typeError s!"Value after ** must be a mapping, not {← typeFullName kwargs}"
      | _ => throw (.exc exc)
    else throw (.exc exc)

/-- `:2638-2654`: `_DICT_MERGE + POP_TOP`, `ERROR_NO_POP` on failure. -/
def DICT_MERGE (e : Env) : M Unit := stkK (e.oparg + 4) (e.oparg + 3) fun ins => do
  let upd := ins.getLastD .null
  let rest := ins.dropLast
  let callable := rest.headD .null
  let d := rest.getD 3 .null
  let r : RM (Option Val) := tryExc (e.om.dictMerge e.ctx d upd) fun exc =>
    formatKwargsError e callable upd none exc
  match ← r with
  | none => pure rest
  | some k => (formatKwargsError e callable upd (some k) .null : RM _)
/-- `:2656-2667`. A failed `_PyDict_SetItem_Take2` pops `key` and `value` only (`pop_2_error`,
`generated_cases.c.h:10292-10293`): the dict and the items below it stay for the comprehension's
cleanup handler (`Python/codegen.c:4946-4950`). -/
def MAP_ADD (e : Env) : M Unit := stkE (e.oparg + 2) e.oparg 2 fun ins => do
  let rest := ins.dropLast.dropLast
  let key := ins.getD e.oparg .null
  let v := ins.getD (e.oparg + 1) .null
  (dictSet e.om e.ctx (rest.headD .null) key v : RM Unit)
  pure rest

/-! ### Lines 2149-2264: `super` -/

/-- `:2679`. Quickening is not modelled (the row is open). -/
def _SPECIALIZE_LOAD_SUPER_ATTR : M Unit := pure ()

/-- `PyCell_Check(o)`. -/
def isCell : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .cell _ => pure true
    | _ => pure false
  | _ => pure false

/-- `CO_FAST_CELL`, `Include/internal/pycore_code.h`. -/
def coFastCell : Nat := 0x40

/-- `super_init_without_args(frame, &type, &obj)` (`Objects/typeobject.c:12919-12998`) on the current
frame: `co_argcount == 0` raises `RuntimeError('super(): no arguments')` (`:12923-12927`); the first
local `NULL` raises `'super(): arg[0] deleted'` (`:12930-12934`); when local 0 is a cell variable
(`CO_FAST_CELL`) its contents, an empty cell raising the same (`:12938-12953`; the other condition,
`_PyInterpreterFrame_LASTI(cframe) >= 0`, holds in a frame that is executing an instruction); then
the free variables from `PyUnstable_Code_GetFirstFree(co)` are searched for `__class__`
(`:12955-12987`): a `NULL` or non-cell slot raises `'super(): bad __class__ cell'`, an empty cell
`'super(): empty __class__ cell'`, contents that are not a type `'super(): __class__ is not a type
(%s)'` with the `tp_name`, unshortened; no such variable raises `'super(): __class__ cell not found'`
(`:12988-12993`). `superFirstArg` is the first argument (`:12929-12953`). -/
def superFirstArg (co : Code) (first : Val) : RM Val :=
  if co.localspluskinds.getD 0 0 &&& coFastCell != 0 then do
    let v ← cellGet first
    if v == .null then raiseS "RuntimeError" "super(): arg[0] deleted"
    pure v
  else pure first

/-- The `__class__` search of `super_init_without_args` (`Objects/typeobject.c:12955-12993`) over the
free variables `fast[firstFree co ..]` of the current frame. -/
def superClassCell (co : Code) (fast : Array Val) : RM Val := do
  let ff := firstFree co
  match (List.range' ff (co.nlocalsplus - ff)).find? (fun i => co.localsplusnames.getD i "" == "__class__") with
  | none => raiseS "RuntimeError" "super(): __class__ cell not found"
  | some i =>
    let cell := fast.getD i .null
    if cell == .null then raiseS "RuntimeError" "super(): bad __class__ cell"
    if !(← isCell cell) then raiseS "RuntimeError" "super(): bad __class__ cell"
    let t ← cellGet cell
    if t == .null then raiseS "RuntimeError" "super(): empty __class__ cell"
    if !(← isType t) then
      let n ← tpName t
      raiseS "RuntimeError" s!"super(): __class__ is not a type ({n})"
    pure t

/-- `super_init_without_args` itself, on the code `co` and locals `fast` of the current frame: the
two checks of `:12923-12934`, the first argument (`superFirstArg`), then `__class__`
(`superClassCell`). -/
def superInitWithoutArgs (co : Code) (fast : Array Val) : RM (Val × Val) := do
  if co.argcount == 0 then raiseS "RuntimeError" "super(): no arguments"
  let first := fast.getD 0 .null
  if first == .null then raiseS "RuntimeError" "super(): arg[0] deleted"
  let obj ← superFirstArg co first
  let t ← superClassCell co fast
  pure (t, obj)

/-- `PyObject_Vectorcall(global_super, {class, self}, oparg & 2, NULL)` (`:2709-2714`). With two
arguments it is the object model's call. With none and `global_super` the `super` type itself, the
call is `super_vectorcall` (`Objects/typeobject.c:13090-13128`) with `nargs == 0`, which calls
`super_init_impl(su, NULL, NULL)` (`:13019-13059`, its `type == NULL` branch `:13022-13037`) and so `super_init_without_args` on the current
frame (`superInitWithoutArgs` on the frame's code and locals, which the object model cannot see); once that has
given `(type, obj)`, with `type` a type, the rest of `super_init_impl` is what
`super_vectorcall(super, {type, obj}, 2)` runs (`:13109-13123`: its `PyType_Check(arg0)` passes),
so the call is the object model's call with those two arguments. With none and any other callable
(a shadowing global, a `super` subclass) it is the object model's call with no arguments. -/
def callGlobalSuper (e : Env) (co : Code) (fast : Array Val) (gs c slf : Val) : RM Val := do
  if e.oparg &&& 2 != 0 then e.om.call e.ctx gs [c, slf] []
  else if gs == .cls "super" then do
    let (t, o) ← superInitWithoutArgs co fast
    e.om.call e.ctx gs [t, o] []
  else e.om.call e.ctx gs [] []

/-- `:2692-2738`, for `opcode != INSTRUMENTED_LOAD_SUPER_ATTR`: the monitoring calls of
`:2697-2706` and `:2715-2730` run only for the instrumented opcode, whose events the machine does
not model (it faults there). The call (`callGlobalSuper`), `DECREF_INPUTS` and `ERROR_IF` (the three
operands popped on failure, `:2731-2732`), then `PyObject_GetAttr(super, co_names[oparg >> 2])`,
`ERROR_IF` (`:2733-2736`). -/
def _LOAD_SUPER_ATTR (e : Env) : M Unit := stk 3 1 fun
  | [gs, c, slf] => do
    if e.opcode == .INSTRUMENTED_LOAD_SUPER_ATTR then fault "monitoring events are not modelled"
    let co ← getCode e.P
    let f ← getFrame
    let sup ← (callGlobalSuper e co f.fast gs c slf : RM Val)
    let name ← getName e (e.oparg >>> 2)
    pure [← (e.om.getAttr e.ctx sup name : RM Val)]
  | _ => fault "arity"
/-- `:2740-2743`. -/
def LOAD_SUPER_ATTR (e : Env) : M Unit := do
  _SPECIALIZE_LOAD_SUPER_ATTR; _LOAD_SUPER_ATTR e; _PUSH_NULL_CONDITIONAL e
/-- `:2669-2672`. Not modelled: its body is `_LOAD_SUPER_ATTR` with the monitoring events, which
fault. -/
def INSTRUMENTED_LOAD_SUPER_ATTR (e : Env) : M Unit := do _LOAD_SUPER_ATTR e; _PUSH_NULL_CONDITIONAL e
/-- `EXIT_IF(global_super != (PyObject *)&PySuper_Type)`, `EXIT_IF(!PyType_Check(class))`. -/
def superGuardBad (gs c : Val) : BM Bool := do
  if gs != .cls "super" then pure true else pure !(← (isType c : RM Bool))
/-- `:2745-2759`: the two exits (`:2751-2752`), then `_PySuper_Lookup(class, self, name, NULL)`
(`:2755`), `DECREF_INPUTS` and `ERROR_IF` (`:2756-2757`). -/
def LOAD_SUPER_ATTR_ATTR (e : Env) : M Unit := do
  guardTop 3 fun
    | [gs, c, _] => superGuardBad gs c
    | _ => fault "arity"
  stk 3 1 fun
    | [_, c, slf] => do
      let name ← getName e (e.oparg >>> 2)
      let (a, _) ← (e.om.superLookup e.ctx c slf name false : RM _)
      pure [a]
    | _ => fault "arity"
/-- `:2767-2772`, a tier-2 guard (`Python/optimizer_bytecodes.c:1075`): exits when the second item
is not a type or its `tp_version_tag` is not the cached one. -/
def _GUARD_NOS_TYPE_VERSION (e : Env) : M Unit := guardTop 2 fun
  | [nos, _] => do
    if !(← (isType nos : RM Bool)) then pure true
    else return (← tpVersionTag nos) != cacheNat e 0
  | _ => fault "arity"
/-- `:2774-2780`. -/
def _GUARD_LOAD_SUPER_ATTR_METHOD : M Unit := guardTop 3 fun
  | [gs, c, _] => superGuardBad gs c
  | _ => fault "arity"
/-- `:2782-2810`: `_PySuper_Lookup(cls, self, name, &method_found)` when
`Py_TYPE(self)->tp_getattro == PyObject_GenericGetAttr`, else with `NULL` (`:2794-2795`);
`ERROR_NO_POP` on failure (`:2797-2799`, the operands stay); then `(attr, self)` when a method was
found, `(attr, NULL)` otherwise (`:2800-2806`). -/
def _LOAD_SUPER_ATTR_METHOD (e : Env) : M Unit := stkK 3 2 fun
  | [_, c, slf] => do
    let name ← getName e (e.oparg >>> 2)
    let wantMethod ← (e.om.genericGetattr slf : RM Bool)
    let (a, found) ← (e.om.superLookup e.ctx c slf name wantMethod : RM _)
    pure [a, if found then slf else .null]
  | _ => fault "arity"
/-- `:2761-2765`: `_RECORD_NOS` (tier 2 only, `:6393`) + `unused/1` + the guard + the body. -/
def LOAD_SUPER_ATTR_METHOD (e : Env) : M Unit := do
  _GUARD_LOAD_SUPER_ATTR_METHOD; _LOAD_SUPER_ATTR_METHOD e

/-! ### Lines 2266-2644: attributes -/

/-- `:2828`. -/
def _SPECIALIZE_LOAD_ATTR : M Unit := pure ()
/-- `:2841`. -/
def _LOAD_ATTR (e : Env) : M Unit :=
  stk 1 (1 + (e.oparg &&& 1)) fun
    | [owner] => do
      let name ← getName e (e.oparg >>> 1)
      if e.oparg &&& 1 != 0 then
        let (a, s) ← e.om.getMethod e.ctx owner name
        pure [a, s]
      else
        pure [← e.om.getAttr e.ctx owner name]
    | _ => fault "arity"
/-- `:2857`. -/
def LOAD_ATTR (e : Env) : M Unit := do _SPECIALIZE_LOAD_ATTR; _LOAD_ATTR e
/-- `_GUARD_TYPE_VERSION_LOCKED`, `:2868-2876`: as `_GUARD_TYPE_VERSION`, with `UNLOCK_OBJECT(owner_o)`
before the exit (`:2873`), which is `((void)0)` on the GIL build (`Python/ceval_macros.h:322`). -/
def _GUARD_TYPE_VERSION_LOCKED (e : Env) : M Unit := guardTop 1 fun
  | [o] => do return (← typeVersionOf o) != cacheNat e 0
  | _ => fault "arity"

/-- `_GUARD_TYPE`, `:2878-2881`, a tier-2 guard (`Python/optimizer_bytecodes.c:1420`): exits unless
`Py_TYPE(owner)` is the type object in its `type/4` operand, read at cache position 0. Type objects
are compared by identity: a class by its address, a builtin type by its name. -/
def _GUARD_TYPE (e : Env) : M Unit := guardTop 1 fun
  | [o] => do return (← (typeOf o : RM Val)) != (e.cache[0]?).getD .null
  | _ => fault "arity"

/-- The instance record behind a value. -/
def instOf : Val → RM (Option (Addr × InstObj))
  | .ref a => do
    match ← getObj a with
    | .inst i => pure (some (a, i))
    | _ => pure none
  | _ => pure none

/-- `_CHECK_MANAGED_OBJECT_HAS_VALUES`, `:2883-2888`: `EXIT_IF(!_PyObject_InlineValues(owner_o)->valid)`.
The asserts before it (`tp_dictoffset < 0`, `Py_TPFLAGS_INLINE_VALUES`, `:2885-2886`) hold under the
type-version guard it follows; on a value that is no instance the machine exits. -/
def _CHECK_MANAGED_OBJECT_HAS_VALUES : M Unit := guardTop 1 fun
  | [o] => do
    match ← (instOf o : RM _) with
    | some (_, i) => pure !i.valid
    | none => pure true
  | _ => fault "arity"

/-- `_LOAD_ATTR_INSTANCE_VALUE`, `:2890-2906`, `(offset/1, owner -- attr, o)`: the inline value at the
cached slot (C caches the byte offset of `values[index]`, the machine the index), `DEOPT_IF(attr_o
== NULL)` (`:2894`), then the value with the owner above it. -/
def _LOAD_ATTR_INSTANCE_VALUE (e : Env) : M Unit := stk 1 2 fun
  | [o] => do
    let some (_, i) ← (instOf o : RM _) | throw .deopt
    let v := valueAt i.values (cacheNat e 1)
    deoptIf (v == .null)
    pure [v, o]
  | _ => fault "arity"
/-- `LOAD_ATTR_INSTANCE_VALUE`, `:2908-2916`: `unused/1 + _RECORD_TOS_TYPE + _GUARD_TYPE_VERSION +
_CHECK_MANAGED_OBJECT_HAS_VALUES + _LOAD_ATTR_INSTANCE_VALUE + POP_TOP + unused/5 +
_PUSH_NULL_CONDITIONAL`; `_RECORD_TOS_TYPE` records for tier 2 only. Cache `[type_version, index]`. -/
def LOAD_ATTR_INSTANCE_VALUE (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; _CHECK_MANAGED_OBJECT_HAS_VALUES; _LOAD_ATTR_INSTANCE_VALUE e; POP_TOP
  _PUSH_NULL_CONDITIONAL e
/-- `:2918`. -/
def _LOAD_ATTR_MODULE (e : Env) : M Unit := stk 1 1 fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .module _ d => pure [← dictSlot (.ref d) (cacheNat e 0) (cacheNat e 1)]
    | _ => throw .deopt
  | _ => throw .deopt
/-- `:2943`. -/
def LOAD_ATTR_MODULE (e : Env) : M Unit := do _LOAD_ATTR_MODULE e; _PUSH_NULL_CONDITIONAL e
/-- `ep->me_key == name` for a dict key and an attribute name: pointer identity of two strs, which the
runtime's `sameImmediate` oracle answers (as `pyIs` does for equal strs, `Rt.sameImmediate`). -/
def keyIsName (rt : Rt) (k : Val) (name : String) : Bool := k == .str name && rt.sameImmediate k (.str name)

/-- The entry at `DK_UNICODE_ENTRIES(dk) + hint` when it is live: its position among the live entries
and the entry. `none` for a deleted entry, whose `me_key` is `NULL` (`delitem_common`,
`Objects/dictobject.c:2908`), so no name is that key. The caller has checked `hint < dk_nentries`. -/
def hintEntry (d : DictObj) (hint : Nat) : Option (Nat × DictEntry) := do
  let st ← d.slots[hint]?
  let p ← d.entries.findIdx? (·.stamp == st)
  let en ← d.entries[p]?
  pure (p, en)

/-- `_LOAD_ATTR_WITH_HINT`, `:2950-2988`, `(hint/1, owner -- attr, o)`, GIL build: exit when the
managed dict is `NULL` (`:2954`), when `hint >= dk_nentries` (`:2961-2963`), when the keys are not
`DICT_KEYS_UNICODE` (`:2966-2968`), when the entry's key is not the name `co_names[oparg >> 1]`
(`:2970-2972`) or its value is `NULL` (`:2974-2976`); else the value with the owner above it. The
assert `Py_TPFLAGS_MANAGED_DICT` (`:2952`) holds under the type-version guard; on a value that is no
instance the machine exits. -/
def _LOAD_ATTR_WITH_HINT (e : Env) : M Unit := stk 1 2 fun
  | [o] => do
    let some (_, i) ← (instOf o : RM _) | throw .deopt
    deoptIf (i.dict == .null)
    let d ← (getDict i.dict : RM _)
    let hint := cacheNat e 1
    deoptIf (hint ≥ d.slots.size)
    let name ← getName e (e.oparg >>> 1)
    deoptIf !d.unicode
    let some (_, en) := hintEntry d hint | throw .deopt
    let rt ← (readRt : RM Rt)
    deoptIf !(keyIsName rt en.key name)
    deoptIf (en.value == .null)
    pure [en.value, o]
  | _ => fault "arity"
/-- `LOAD_ATTR_WITH_HINT`, `:2990-2997`: `unused/1 + _RECORD_TOS_TYPE + _GUARD_TYPE_VERSION +
_LOAD_ATTR_WITH_HINT + POP_TOP + unused/5 + _PUSH_NULL_CONDITIONAL`. Cache `[type_version, hint]`. -/
def LOAD_ATTR_WITH_HINT (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; _LOAD_ATTR_WITH_HINT e; POP_TOP; _PUSH_NULL_CONDITIONAL e
/-- `:2999`. -/
def _LOAD_ATTR_SLOT (e : Env) : M Unit := stk 1 1 fun
  | [o] => do
    match ← (instOf o : RM _) with
    | some (_, i) =>
      match i.slots[cacheNat e 1]? with
      | some v => if v == .null then throw .deopt else pure [v]
      | none => throw .deopt
    | none => throw .deopt
  | _ => fault "arity"
/-- `:3016`. -/
def LOAD_ATTR_SLOT (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; _LOAD_ATTR_SLOT e; _PUSH_NULL_CONDITIONAL e

/-- `tp_version_tag` of a type object. -/
def classVersion : Val → RM (Option Nat)
  | .ref a => do
    match ← getObj a with
    | .cls c => pure (some c.version)
    | _ => pure none
  | _ => pure none

/-- `_CHECK_ATTR_CLASS` (`:3025-3031`) reading its `type_version` at cache position `i`:
`EXIT_IF(!PyType_Check(owner))`, then the owner's own `tp_version_tag`. The machine's builtin types
carry no version, so they exit. -/
def checkAttrClassAt (e : Env) (i : Nat) : M Unit := guardTop 1 fun
  | [o] => do
    match ← (classVersion o : RM _) with
    | some v => pure (v != cacheNat e i)
    | none => pure true
  | _ => fault "arity"
/-- `:3025`. -/
def _CHECK_ATTR_CLASS (e : Env) : M Unit := checkAttrClassAt e 0
/-- `_LOAD_ATTR_CLASS` (`:3033-3038`) reading its `descr` at cache position `i`: the owner is
replaced by the cached object. -/
def loadAttrClassAt (e : Env) (i : Nat) : M Unit := stk 1 1 fun _ => pure [(e.cache[i]?).getD .null]
/-- `:3033`. -/
def _LOAD_ATTR_CLASS (e : Env) : M Unit := loadAttrClassAt e 1
/-- `:3040-3046`: the cache is `[type_version, descr]` (`unused/2` between them in C). -/
def LOAD_ATTR_CLASS (e : Env) : M Unit := do
  _CHECK_ATTR_CLASS e; _LOAD_ATTR_CLASS e; _PUSH_NULL_CONDITIONAL e
/-- `:3048-3054`: `_GUARD_TYPE_VERSION` on the metaclass first, then `_CHECK_ATTR_CLASS` on the class
itself; the cache is `[metaclass version, class version, descr]`. -/
def LOAD_ATTR_CLASS_WITH_METACLASS_CHECK (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; checkAttrClassAt e 1; loadAttrClassAt e 2; _PUSH_NULL_CONDITIONAL e

/-- Whether an address is on the heap. -/
def onHeap (v : Val) : RM Bool := fun rt =>
  .ok (match v with | .ref a => decide (a < rt.heap.size) | _ => true) rt

/-- The function in a `descr/4` cache entry, under its version guard. In C the entry cannot
dangle while the type version holds. The model's `quick` difftest rewrites a program from an
earlier run, and the two runs allocate differently once they diverge, so the entry can
name another object there, or none yet: that reads as a failed version guard, not a model fault. -/
def cachedFunc (f : Val) (version : Nat) : BM FuncObj := do
  deoptIf !(← (onHeap f : RM Bool))
  deoptIf !(← (isFunction f : RM Bool))
  let func ← (getFunc f : RM _)
  deoptIf (func.version != version)
  pure func

/-- `:3056`. On 3.15 the shape of the code object is the specializer's business, and at run
time only the function's version is guarded. The cache holds `[type version, fget, func
version]`. -/
def _LOAD_ATTR_PROPERTY_FRAME (e : Env) : M Frame := do
  let fget := (e.cache[1]?).getD .null
  let (func, co) ← BM.lift do
    let func ← cachedFunc fget (cacheNat e 2)
    let co ← (getCodeR e.P func.code : RM _)
    deoptIf !(← hasStackSpace)
    pure (func, co)
  let ins ← popN 1
  let nf := frameInitialize co func.code func fget .null
  pure { nf with fast := nf.fast.setIfInBounds 0 (ins.headD .null) }

/-- `:3070`. -/
def LOAD_ATTR_PROPERTY (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e
  _CHECK_PEP_523
  let nf ← _LOAD_ATTR_PROPERTY_FRAME e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf

/-- `:3079`: `(owner -- new_frame)`. The cache holds `[type version, func version, getattribute]`. -/
def _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME (e : Env) : M Frame := do
  let f := (e.cache[2]?).getD .null
  let (func, co) ← BM.lift do
    let func ← cachedFunc f (cacheNat e 1)
    let co ← (getCodeR e.P func.code : RM _)
    deoptIf !(← hasStackSpace)
    pure (func, co)
  let name ← BM.lift (getName e (e.oparg >>> 1))
  let ins ← popN 1
  let nf := frameInitialize co func.code func f .null
  pure { nf with fast := (nf.fast.setIfInBounds 0 (ins.headD .null)).setIfInBounds 1 (.str name) }

/-- `:3098`. On 3.15 this ends in `_SAVE_RETURN_OFFSET + _PUSH_FRAME`, where 3.14 went through
`DISPATCH_INLINED` and its `start_frame` recursion check. -/
def LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e
  _CHECK_PEP_523
  let nf ← _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf

/-- `_GUARD_DORV_NO_DICT`, `:3107-3117`: exit when the owner has a managed dict or its inline values are
not valid (`:3112-3113`), after `UNLOCK_OBJECT`, a no-op on the GIL build. The asserts of
`:3110-3111` hold under the type-version guard; on a value that is no instance the machine exits. -/
def _GUARD_DORV_NO_DICT : M Unit := guardTop 1 fun
  | [o] => do
    match ← (instOf o : RM _) with
    | some (_, i) => pure (i.dict != .null || !i.valid)
    | none => pure true
  | _ => fault "arity"

/-- The instance at `a` with `v` in inline slot `ix`, and `ix` added to the insertion order when the
slot was empty (`_PyDictValues_AddToInsertionOrder`, `:3128-3132`). -/
def storeValue (i : InstObj) (ix : Nat) (v : Val) : InstObj :=
  { i with values := setValueAt i.values ix v,
           order := if valueAt i.values ix == .null then i.order.push ix else i.order }

/-- `_STORE_ATTR_INSTANCE_VALUE`, `:3119-3136`, `(offset/1, value, owner -- o)`: the value goes into
the cached inline slot (C's byte offset, the machine's index), a slot that was empty joins the
insertion order, and the owner stays. The old value's `Py_XDECREF` is finalization scope. -/
def _STORE_ATTR_INSTANCE_VALUE (e : Env) : M Unit := stk 2 1 fun
  | [v, o] => do
    let some (a, i) ← (instOf o : RM _) | throw .deopt
    (setObj a (.inst (storeValue i (cacheNat e 1) v)) : RM Unit)
    pure [o]
  | _ => fault "arity"
/-- `_LOCK_OBJECT`, `:3138-3140`: `DEOPT_IF(!LOCK_OBJECT(value))`, where `LOCK_OBJECT(op)` is the
constant `1` on the GIL build (`Python/ceval_macros.h:321`). -/
def _LOCK_OBJECT : M Unit := pure ()
/-- `STORE_ATTR_INSTANCE_VALUE`, `:3142-3149`: `unused/1 + _RECORD_TOS_TYPE + _LOCK_OBJECT +
_GUARD_TYPE_VERSION_LOCKED + _GUARD_DORV_NO_DICT + _STORE_ATTR_INSTANCE_VALUE + POP_TOP`. Cache
`[type_version, index]`. -/
def STORE_ATTR_INSTANCE_VALUE (e : Env) : M Unit := do
  _LOCK_OBJECT; _GUARD_TYPE_VERSION_LOCKED e; _GUARD_DORV_NO_DICT; _STORE_ATTR_INSTANCE_VALUE e; POP_TOP

/-- `_STORE_ATTR_WITH_HINT`, `:3151-3184`, `(hint/1, value, owner -- o)`, GIL build: deopt when the
managed dict is `NULL` (`:3155`), when `hint >= dk_nentries` or the keys are not `DICT_KEYS_UNICODE`
(`:3159-3163`), when the entry's key is not the name `co_names[oparg]` (`:3165-3168`), or when its
value is `NULL` (`:3170-3173`); else the entry takes the value, the keys and so `dk_version`
unchanged, and the owner stays. `LOCK_OBJECT(dict)` (`:3156`) is `1` on the GIL build;
`_PyDict_NotifyEvent` (`:3174`) reaches only dict watchers, which the C API alone installs. -/
def _STORE_ATTR_WITH_HINT (e : Env) : M Unit := stk 2 1 fun
  | [v, o] => do
    let some (_, i) ← (instOf o : RM _) | throw .deopt
    deoptIf (i.dict == .null)
    let d ← (getDict i.dict : RM _)
    let name ← getName e e.oparg
    let hint := cacheNat e 1
    deoptIf (hint ≥ d.slots.size || !d.unicode)
    let some (p, en) := hintEntry d hint | throw .deopt
    let rt ← (readRt : RM Rt)
    deoptIf !(keyIsName rt en.key name)
    deoptIf (en.value == .null)
    (putDict i.dict { d with entries := d.entries.set! p { en with value := v } } : RM Unit)
    pure [o]
  | _ => fault "arity"
/-- `STORE_ATTR_WITH_HINT`, `:3186-3191`: `unused/1 + _RECORD_TOS_TYPE + _GUARD_TYPE_VERSION +
_STORE_ATTR_WITH_HINT + POP_TOP`. Cache `[type_version, hint]`. -/
def STORE_ATTR_WITH_HINT (e : Env) : M Unit := do _GUARD_TYPE_VERSION e; _STORE_ATTR_WITH_HINT e; POP_TOP
/-- `:3193`. -/
def _STORE_ATTR_SLOT (e : Env) : M Unit := stk 2 0 fun
  | [v, .ref a] => do
    match ← (getObj a : RM Obj) with
    | .inst i =>
      (setObj a (.inst { i with slots := i.slots.setIfInBounds (cacheNat e 1) v }) : RM Unit)
      pure []
    | _ => throw .deopt
  | _ => throw .deopt
/-- `:3207`. -/
def STORE_ATTR_SLOT (e : Env) : M Unit := do _GUARD_TYPE_VERSION e; _STORE_ATTR_SLOT e

/-! ### Lines 2646-2860: comparison -/

/-- `:3220`. -/
def _SPECIALIZE_COMPARE_OP : M Unit := pure ()
/-- `:3232`. -/
def _COMPARE_OP (e : Env) : M Unit := stk 2 1 fun
  | [l, r] => do
    let res ← e.om.richCompare e.ctx l r (e.oparg >>> 5)
    if e.oparg &&& 16 != 0 then pure [.bool (← e.om.isTrue e.ctx res)]
    else pure [res]
  | _ => fault "arity"
/-- `:3251`. -/
def COMPARE_OP (e : Env) : M Unit := do _SPECIALIZE_COMPARE_OP; _COMPARE_OP e

/-- `:3262`. `dleft >= dright` and `dleft <= dright` as C compares doubles: false when either
is NaN, which leaves `sign_ish` at 1. -/
def _COMPARE_OP_FLOAT (e : Env) : M Unit := stk 2 1 fun
  | [.float l, .float r] =>
    let signIsh := comparisonBit (Binary64.F64.ge (toF l) (toF r)) (Binary64.F64.le (toF l) (toF r))
    pure [.bool (signIsh &&& e.oparg != 0)]
  | _ => fault "not floats"
/-- `:3280`. -/
def _COMPARE_OP_INT (e : Env) : M Unit := stk 2 1 fun
  | [.int l, .int r] => do
    if !isCompact l then fault "assert(_PyLong_IsCompact(left_o))"
    if !isCompact r then fault "assert(_PyLong_IsCompact(right_o))"
    let signIsh := comparisonBit (decide (l ≥ r)) (decide (l ≤ r))
    pure [.bool (signIsh &&& e.oparg != 0)]
  | _ => fault "not ints"
/-- `:3302`. `COMPARISON_NOT_EQUALS` is 7 (`Include/internal/pycore_code.h:538`). -/
def _COMPARE_OP_STR (e : Env) : M Unit := stk 2 1 fun
  | [.str l, .str r] =>
    let eq : Nat := if l == r then 1 else 0
    pure [.bool ((7 + eq) &&& e.oparg != 0)]
  | _ => fault "not strs"
/-- `:3253`. -/
def COMPARE_OP_FLOAT (e : Env) : M Unit := do _GUARD_TOS_FLOAT; _GUARD_NOS_FLOAT; _COMPARE_OP_FLOAT e
/-- `:3256`. -/
def COMPARE_OP_INT (e : Env) : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_INT; _COMPARE_OP_INT e
/-- `:3259`. -/
def COMPARE_OP_STR (e : Env) : M Unit := do _GUARD_TOS_UNICODE; _GUARD_NOS_UNICODE; _COMPARE_OP_STR e

/-- Values of which the interpreter has one object per value: `None`, `NotImplemented`,
`Ellipsis`, `True`, `False`, and the machine's stateless builtins (types, functions, method
descriptors, code objects, by name or index). -/
def singletonVal : Val → Bool
  | .none | .notImpl | .ellipsis | .bool _ | .cls _ | .builtin _ | .methDescr .. | .code _ => true
  | _ => false

/-- The runtime itself. -/
def getRt : RM Rt := fun rt => .ok rt rt

/-- `Py_Is(left, right)` (`Include/object.h:187`), pointer equality. Heap objects are the same object
exactly when they have the same address; values that differ are different objects; equal
singletons are one object; for two equal ints, floats, strs or bytes the answer is the runtime's
`sameImmediate` oracle. -/
def pyIs (rt : Rt) : Val → Val → Bool
  | .ref a, .ref b => a == b
  | l, r => if l != r then false else if singletonVal l then true else rt.sameImmediate l r

/-- `:3320-3328`: `_IS_OP + POP_TOP + POP_TOP`, `Py_Is(left, right) ^ oparg`. -/
def IS_OP (e : Env) : M Unit := stk 2 1 fun
  | [l, r] => do
    let rt ← (getRt : RM _)
    pure [.bool (((if pyIs rt l r then 1 else 0) ^^^ e.oparg) != 0)]
  | _ => fault "arity"
/-- `:3335`. -/
def _CONTAINS_OP (e : Env) : M Unit := stkK 2 1 fun
  | [l, r] => do
    let res ← e.om.contains e.ctx r l
    pure [.bool (((if res then 1 else 0) ^^^ e.oparg) != 0)]
  | _ => fault "arity"
/-- `:3349`. The three `_CONTAINS_OP` forms leave their operands on the stack when the lookup
raises (`ERROR_NO_POP`), so they are `stkK`. -/
def _SPECIALIZE_CONTAINS_OP : M Unit := pure ()
/-- `:3361`. -/
def CONTAINS_OP (e : Env) : M Unit := do _SPECIALIZE_CONTAINS_OP; _CONTAINS_OP e

/-- `PyAnySet_CheckExact`, `PySet_CheckExact` (`frozen = some false`) and `PyFrozenSet_CheckExact`
(`some true`) (`Include/setobject.h`), negated: an instance of a subclass is an `inst`, not a `.set`. -/
def notSetKind (frozen : Option Bool) (v : Val) : BM Bool := do
  match v with
  | .ref a =>
    match ← (getObj a : RM Obj) with
    | .set fr _ => pure (match frozen with | some f => fr != f | none => false)
    | _ => pure true
  | _ => pure true
/-- `:3363-3366`: `EXIT_IF(!PyAnySet_CheckExact(o))`. -/
def _GUARD_TOS_ANY_SET : M Unit := guardTop 1 fun
  | [o] => notSetKind none o
  | _ => fault "arity"
/-- `:3368-3371`: `EXIT_IF(!PySet_CheckExact(o))`. -/
def _GUARD_TOS_SET : M Unit := guardTop 1 fun
  | [o] => notSetKind (some false) o
  | _ => fault "arity"
/-- `:3373-3376`: `EXIT_IF(!PyFrozenSet_CheckExact(o))`. -/
def _GUARD_TOS_FROZENSET : M Unit := guardTop 1 fun
  | [o] => notSetKind (some true) o
  | _ => fault "arity"
/-- `:3380-3395`: `(left, right -- b, l, r)`. `_PySet_Contains(right, left)` (`:3387`, the model's
`setContains`); a failure is `ERROR_NO_POP` (`:3388-3390`), both operands kept (`stkK`); otherwise
`b` is `True` exactly when `res ^ oparg` is nonzero (`:3391`), with both operands above it. -/
def _CONTAINS_OP_SET (e : Env) : M Unit := stkK 2 3 fun
  | [l, r] => do
    let res ← (setContains e.om e.ctx r l : RM Bool)
    pure [.bool (((if res then 1 else 0) ^^^ e.oparg) != 0), l, r]
  | _ => fault "arity"
/-- `:3378`: `_GUARD_TOS_ANY_SET + unused/1 + _CONTAINS_OP_SET + POP_TOP + POP_TOP`. -/
def CONTAINS_OP_SET (e : Env) : M Unit := do _GUARD_TOS_ANY_SET; _CONTAINS_OP_SET e; POP_TOP; POP_TOP

/-- `PyDict_Contains(op, key)` (`Objects/dictobject.c:5247-5256`) on what passed `PyAnyDict_Check`,
i.e. `dict_contains` (`:5235-5244`): `_PyObject_HashFast(key)`, a failure through
`dict_unhashable_type(op, key)` (`:5239-5240`, whose message names a frozendict for one), then
`_PyDict_Contains_KnownHash` (`:5271-5292`): the lookup, whose error is the result (`:5283-5284`),
found exactly when it gives a value (`:5285-5290`). -/
def anyDictContains (om : ObjModel) (ctx : Ctx) (op key : Val) : RM Bool := do
  let (st, frozen) ← anyDictStorage op
  let h ← hashFor om ctx (if frozen then "frozendict key" else "dict key") key
  return (← anyDictLookup om ctx st frozen key h).isSome
/-- `:3399-3413`: `PyDict_Contains(right, left)` (`:3405`); `ERROR_NO_POP` on failure (`:3406-3408`);
otherwise `b = res ^ oparg` (`:3409`) with both operands above it. -/
def _CONTAINS_OP_DICT (e : Env) : M Unit := stkK 2 3 fun
  | [l, r] => do
    let res ← (anyDictContains e.om e.ctx r l : RM Bool)
    pure [.bool (((if res then 1 else 0) ^^^ e.oparg) != 0), l, r]
  | _ => fault "arity"
/-- `:3397`: `_GUARD_TOS_ANY_DICT + unused/1 + _CONTAINS_OP_DICT + POP_TOP + POP_TOP`. -/
def CONTAINS_OP_DICT (e : Env) : M Unit := do _GUARD_TOS_ANY_DICT; _CONTAINS_OP_DICT e; POP_TOP; POP_TOP

/-- `:3415`. -/
def CHECK_EG_MATCH (e : Env) : M Unit := stk 2 2 fun
  | [ev, mt] => do
    (checkExceptStarTypeValid mt : RM Unit)
    let (m, rest) ← (exceptionGroupMatch e.om e.ctx ev mt : RM _)
    if m != .none then (setExcInfoTop m : RM Unit)
    pure [rest, m]
  | _ => fault "arity"
/-- `:3441`. -/
def CHECK_EXC_MATCH : M Unit := stkK 2 2 fun
  | [l, r] => do
    (checkExceptTypeValid r : RM Unit)
    let res ← (givenMatches l 8 r : RM Bool)
    pure [l, .bool res]
  | _ => fault "arity"
/-- `:3456`. -/
def IMPORT_NAME (e : Env) : M Unit := stk 2 1 fun
  | [level, fromlist] => do
    -- 3.15 (`:3456-3476`): the name is `co_names[oparg >> 2]`; without bit 1 the import goes to
    -- `_PyEval_LazyImportName` with bit 0 (`lazy import`) as `lazy`, with it (an import the
    -- compiler forces eager, in a function, a class or an exception handler) to `_PyEval_ImportName`
    let name ← getName e (e.oparg >>> 2)
    let f ← getFrame
    if e.oparg &&& 2 == 0 then
      pure [← e.om.lazyImportName e.ctx f name fromlist level (e.oparg &&& 1 != 0)]
    else
      pure [← e.om.importName e.ctx f name fromlist level]
  | _ => fault "arity"
/-- `:3478`. -/
def IMPORT_FROM (e : Env) : M Unit := stkK 1 2 fun
  | [from_] => do
    -- `:3478-3492`: a lazy import object (PEP 810) goes to `_PyEval_LazyImportFrom`
    let name ← getName e e.oparg
    if ← (e.om.isLazyImport from_ : RM Bool) then
      pure [from_, ← e.om.lazyImportFrom e.ctx (← getFrame) from_ name]
    else
      pure [from_, ← e.om.importFrom e.ctx from_ name]
  | _ => fault "arity"

/-! ### Lines 2879-3031: jumps -/

/-- `:3494`. -/
def JUMP_FORWARD (e : Env) : M Unit := BM.lift (jumpBy e.oparg)
/-- `:3656`. -/
def JUMP_BACKWARD_NO_INTERRUPT (e : Env) : M Unit := BM.lift (jumpBy (-(e.oparg : Int)))
/-- `:3503`. -/
def _SPECIALIZE_JUMP_BACKWARD : M Unit := pure ()
/-- `:3515`: tier 2 is not built. -/
def _JIT : M Unit := pure ()
/-- `:6604`: only reached while tracing for the JIT, which is not built. -/
def TRACE_RECORD : M Unit := fault "TRACE_RECORD without a JIT tracer"
/-- `:3544`. -/
def JUMP_BACKWARD (e : Env) : M Unit := do
  _SPECIALIZE_JUMP_BACKWARD; _CHECK_PERIODIC; JUMP_BACKWARD_NO_INTERRUPT e
/-- `:3550`. -/
def JUMP_BACKWARD_NO_JIT (e : Env) : M Unit := do _CHECK_PERIODIC; JUMP_BACKWARD_NO_INTERRUPT e
/-- `:3555`. -/
def JUMP_BACKWARD_JIT (e : Env) : M Unit := do _CHECK_PERIODIC; JUMP_BACKWARD_NO_INTERRUPT e; _JIT
/-- `:3579`: unreachable on a build without tier 2. -/
def ENTER_EXECUTOR : M Unit := fault "ENTER_EXECUTOR is not supported in this build"

/-- `next_instr->op.code == NOT_TAKEN`. -/
def nextIsNotTaken (e : Env) : BM Bool := do
  let co ← getCode e.P
  let n ← getNext
  pure ((co.instrs[n]?.map (·.op)) == some .NOT_TAKEN)

/-- Shared by `_POP_JUMP_IF_FALSE` and `_POP_JUMP_IF_TRUE`:
`JUMPBY(flag ? oparg : next_instr->op.code == NOT_TAKEN)`. -/
def jumpIf (e : Env) (flag : Bool) : BM Unit := do
  if flag then jumpBy e.oparg
  else if ← nextIsNotTaken e then jumpBy 1

/-- `:3621`. -/
def _POP_JUMP_IF_FALSE (e : Env) : M Unit := stk 1 0 fun
  | [.bool b] => do jumpIf e !b; pure []
  | _ => fault "POP_JUMP_IF_FALSE on a non-bool"
/-- `:3629`. -/
def _POP_JUMP_IF_TRUE (e : Env) : M Unit := stk 1 0 fun
  | [.bool b] => do jumpIf e b; pure []
  | _ => fault "POP_JUMP_IF_TRUE on a non-bool"
/-- `:3637`. -/
def _IS_NONE : M Unit := stk 1 1 fun
  | [v] => pure [.bool (v == .none)]
  | _ => fault "arity"
/-- `:3648`. -/
def POP_JUMP_IF_TRUE (e : Env) : M Unit := _POP_JUMP_IF_TRUE e
/-- `:3650`. -/
def POP_JUMP_IF_FALSE (e : Env) : M Unit := _POP_JUMP_IF_FALSE e
/-- `:3652`. -/
def POP_JUMP_IF_NONE (e : Env) : M Unit := do _IS_NONE; _POP_JUMP_IF_TRUE e
/-- `:3654`. -/
def POP_JUMP_IF_NOT_NONE (e : Env) : M Unit := do _IS_NONE; _POP_JUMP_IF_FALSE e

/-! ### Lines 3033-3119: `len`, pattern matching, iterators -/

/-- `:3666`. -/
def GET_LEN (e : Env) : M Unit := stkK 1 2 fun
  | [o] => do pure [o, .int (← e.om.length e.ctx o)]
  | _ => fault "arity"
/-- `:3675-3699`: `_MATCH_CLASS + POP_TOP + POP_TOP + POP_TOP`. `_PyEval_MatchClass` gives the tuple of
attributes on a match and `NULL` otherwise; `NULL` with an exception set leaves through
`ERROR_NO_POP` (new in 3.15) with the three operands kept, `NULL` without one is `None`. -/
def MATCH_CLASS (e : Env) : M Unit := stkK 3 1 fun
  | [s, t, names] => do
    match ← e.om.matchClass e.ctx s t e.oparg names with
    | some a => pure [a]
    | none => pure [.none]
  | _ => fault "arity"
/-- `:3701-3704`. -/
def MATCH_MAPPING (e : Env) : M Unit := stk 1 2 fun
  | [s] => do pure [s, .bool (← e.om.isMapping s)]
  | _ => fault "arity"
/-- `:3706-3709`. -/
def MATCH_SEQUENCE (e : Env) : M Unit := stk 1 2 fun
  | [s] => do pure [s, .bool (← e.om.isSequence s)]
  | _ => fault "arity"
/-- `:3711-3717`. -/
def MATCH_KEYS (e : Env) : M Unit := stkK 2 3 fun
  | [s, k] => do pure [s, k, ← e.om.matchKeys e.ctx s k]
  | _ => fault "arity"

/-- `PyCoro_CheckExact`/`PyGen_CheckExact` of a value. -/
def genKindOf : Val → RM (Option GenKind)
  | .ref a => do
    match ← getObj a with
    | .gen g => pure (some g.kind)
    | _ => pure none
  | _ => pure none

/-- `GET_ITER_YIELD_FROM_NO_CHECK`, `Include/internal/pycore_opcode_utils.h:96`. -/
def getIterYieldFromNoCheck : Nat := 2
/-- `GET_ITER_YIELD_FROM_CORO_CHECK`, `Include/internal/pycore_opcode_utils.h:97`. -/
def getIterYieldFromCoroCheck : Nat := 3

/-- `fixup_getiter`, `Python/specialize.c:46-59`, which `_PyCode_Quicken` runs on every
`GET_ITER`: a nonzero oparg becomes one of the two checked forms by the code's flags, so
`types.coroutine` is seen after compilation. Idempotent. -/
def fixupGetIter (oparg flags : Nat) : Nat :=
  if oparg == 0 then 0
  else if flagSet flags (coCoroutine ||| coIterableCoroutine) then getIterYieldFromNoCheck
  else getIterYieldFromCoroCheck

/-- `tp->tp_iter == PyObject_SelfIter`: the iterator types of the model and generators.
An instance of a Python class has `slot_tp_iter` there, whatever its `__iter__` does. -/
def isSelfIter : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .listIter .. | .tupleIter .. | .rangeIter .. | .longRangeIter .. | .strIter .. | .seqIter .. | .callIter ..
    | .dictIter .. | .setIter .. | .enumerate .. | .zip .. | .map .. | .filter .. | .reversed .. =>
      pure true
    | .gen g => pure (g.kind == .gen)
    | _ => pure false
  | _ => pure false

/-- `_PyEval_GetIter`, `Python/ceval.c:1131-1163`, without the failure of `PyStackRef_CLOSE`,
which has none: `(iter, index_or_null)`. -/
def getIterStack (e : Env) (co : Code) (iterable : Val) : RM (List Val) := do
  if ← hasIterItem iterable then return [iterable, .tagged 0]
  if ← isSelfIter iterable then return [iterable, .null]
  let yieldFrom := fixupGetIter e.oparg co.flags
  if yieldFrom != 0 then
    if (← genKindOf iterable) == some .coro then
      if yieldFrom == getIterYieldFromCoroCheck then
        typeError "cannot 'yield from' a coroutine object in a non-coroutine generator"
      return [iterable, .null]
  return [← e.om.getIter e.ctx iterable, .null]

/-- `:3736`: `(iterable -- iter, index_or_null)`. -/
def _GET_ITER (e : Env) : M Unit := stk 1 2 fun
  | [o] => do
    let co ← getCode e.P
    (getIterStack e co o : RM _)
  | _ => fault "arity"
/-- `:3724`. -/
def _SPECIALIZE_GET_ITER : M Unit := pure ()
/-- `:3743`. -/
def GET_ITER (e : Env) : M Unit := do _SPECIALIZE_GET_ITER; _GET_ITER e
/-- `:3748`. -/
def _GUARD_ITERATOR : M Unit := guardTop 1 fun
  | [o] => do return !(← (isSelfIter o : RM Bool))
  | _ => fault "arity"
/-- `:3754`. -/
def GET_ITER_SELF : M Unit := do _GUARD_ITERATOR; PUSH_NULL
/-- `:3760`. -/
def _GUARD_ITER_VIRTUAL : M Unit := guardTop 1 fun
  | [o] => do return !(← (hasIterItem o : RM Bool))
  | _ => fault "arity"
/-- `:3766`. -/
def _PUSH_TAGGED_ZERO : M Unit := stk 0 1 fun _ => pure [.tagged 0]
/-- `:3770`. -/
def GET_ITER_VIRTUAL : M Unit := do _GUARD_ITER_VIRTUAL; _PUSH_TAGGED_ZERO

end PyLean.Bytecode.Uop
