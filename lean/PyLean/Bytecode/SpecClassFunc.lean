import PyLean.Bytecode.SpecNames

/-!
Class bodies and function objects in `Python/bytecodes.c` (CPython 3.15.2): `LOAD_BUILD_CLASS`,
`SETUP_ANNOTATIONS`, `LOAD_FROM_DICT_OR_DEREF`, `_MAKE_FUNCTION`/`MAKE_FUNCTION` (with
`PyFunction_NewWithQualName` and `_PyDict_LoadBuiltinsFromGlobals`), `SET_FUNCTION_ATTRIBUTE`,
`EXIT_INIT_CHECK`, and the tier-2 `_UNPACK_SEQUENCE_UNIQUE_*` uops.

Every statement is for every object model: a builtins mapping, a locals mapping (from `exec` or a
metaclass `__prepare__`) and a class dict are asked through `PyMapping_GetOptionalItem`, which on
anything but an exact dict or frozendict is the model's `PyObject_GetItem` (Python code that may run,
change the heap and raise, `OptItemRules`); `PyObject_SetItem` is the model's slot; a lookup of a
str key in a dict may call a colliding key's `__eq__` and raise (`dictCheckGetStr`). Each clause says
which runtime the next step starts from, what is pushed, what stays on the stack on failure and
the exact exception text.
-/

namespace PyLean.Bytecode

open Uop

/-- The machine after a `(x -- v)` body that keeps its input on failure (`ERROR_NO_POP`) and whose
object work ended in `r`: `v` replaces the input, or the exception with the stack as it was. -/
def keepRes (regs : Regs) (keep rest : List Val) : EStateM.Result Err Rt Val → EStateM.Result Err St Unit
  | .ok v rt => .ok () ⟨{ regs with rt := rt }, v :: rest⟩
  | .error x rt => .error x ⟨{ regs with rt := rt }, keep⟩

/-! ## `LOAD_BUILD_CLASS` -/

/-- `LOAD_BUILD_CLASS` (`Python/bytecodes.c:1986-1996`): `_PyMapping_GetOptionalItem2(BUILTINS(),
"__build_class__")` (`optItem`: a plain lookup on an exact dict or frozendict, `__getitem__` with
`KeyError` meaning absent on anything else, so a dict subclass's `__missing__` runs); its exception
propagates (`ERROR_IF(err < 0)`, `:1989`); absent raises `NameError('__build_class__ not found')`
(`:1990-1994`); found, it is pushed. The stack is unchanged on failure. -/
def LoadBuildClassRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val),
  (∀ x rt, optItem e regs.frame.builtins "__build_class__" regs.rt = .error x rt →
    execOp e .LOAD_BUILD_CLASS ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩) ∧
  (∀ v rt, optItem e regs.frame.builtins "__build_class__" regs.rt = .ok (some v) rt →
    execOp e .LOAD_BUILD_CLASS ⟨regs, stack⟩ = .ok () ⟨{ regs with rt := rt }, v :: stack⟩) ∧
  (∀ rt, optItem e regs.frame.builtins "__build_class__" regs.rt = .ok none rt →
    ∀ x rt', (raiseS "NameError" "__build_class__ not found" : RM (List Val)) rt = .error x rt' →
    execOp e .LOAD_BUILD_CLASS ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt' }, stack⟩)

theorem loadBuildClassRules_proven : LoadBuildClassRules := by
  intro e regs stack
  refine ⟨fun x rt h => ?_, fun v rt h => ?_, fun rt h x rt' hr => ?_⟩
  · bc_simp [execOp, LOAD_BUILD_CLASS, getFrame, h]
  · bc_simp [execOp, LOAD_BUILD_CLASS, getFrame, h]
  · bc_simp [execOp, LOAD_BUILD_CLASS, getFrame, h, hr]

def LoadBuildClassFull : Prop := LoadBuildClassRules ∧ OptItemRules
theorem loadBuildClassFull_proven : LoadBuildClassFull := ⟨loadBuildClassRules_proven, optItemRules_proven⟩

/-! ## `SETUP_ANNOTATIONS` -/

/-- `PyDict_New()` is a new empty dict (`Py_EMPTY_KEYS`) at a fresh address, with a fresh version. -/
def MkDictFresh : Prop := ∀ rt : Rt,
  mkDict rt = .ok (.ref rt.heap.size)
    { rt with nextVersion := rt.nextVersion + 1,
              heap := rt.heap.push (.dict { version := rt.nextVersion }) }

theorem mkDictFresh_proven : MkDictFresh := by
  intro rt; simp [mkDict, freshVersion, alloc, bind, EStateM.bind, pure, EStateM.pure]

/-- `SETUP_ANNOTATIONS` (`Python/bytecodes.c:2583-2604`): with no locals `SystemError('no locals
found when setting up annotations')` (`:2584-2588`); otherwise `_PyMapping_GetOptionalItem2(LOCALS(),
"__annotations__")` (`optItem`), its error propagating (`:2592`); present, nothing else happens
(whatever the value is); absent, a new dict (`PyDict_New`, `MkDictFresh`) is stored with
`PyObject_SetItem` (even on an exact dict, `:2596-2597`), whose error propagates (`:2599`). The stack
is unchanged on every exit. -/
def SetupAnnotationsRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val),
  (regs.frame.locals = .null → ∀ x rt,
    (raiseS "SystemError" "no locals found when setting up annotations" : RM Unit) regs.rt = .error x rt →
    execOp e .SETUP_ANNOTATIONS ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩) ∧
  (regs.frame.locals ≠ .null →
    (∀ x rt, optItem e regs.frame.locals "__annotations__" regs.rt = .error x rt →
      execOp e .SETUP_ANNOTATIONS ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩) ∧
    (∀ v rt, optItem e regs.frame.locals "__annotations__" regs.rt = .ok (some v) rt →
      execOp e .SETUP_ANNOTATIONS ⟨regs, stack⟩ = .ok () ⟨{ regs with rt := rt }, stack⟩) ∧
    (∀ rt d rt1, optItem e regs.frame.locals "__annotations__" regs.rt = .ok none rt →
      mkDict rt = .ok d rt1 →
      execOp e .SETUP_ANNOTATIONS ⟨regs, stack⟩ =
        unitRes regs stack (e.om.setItem e.ctx regs.frame.locals (.str "__annotations__") d rt1)))

theorem setupAnnotationsRules_proven : SetupAnnotationsRules := by
  intro e regs stack
  refine ⟨fun hl x rt hr => ?_, fun hl => ⟨fun x rt h => ?_, fun v rt h => ?_, fun rt d rt1 h hd => ?_⟩⟩
  · bc_simp [execOp, SETUP_ANNOTATIONS, getFrame, hl, hr]
  all_goals have hb := ne_null_beq hl
  · bc_simp [execOp, SETUP_ANNOTATIONS, getFrame, hb, h]
  · bc_simp [execOp, SETUP_ANNOTATIONS, getFrame, hb, h]
  · cases hs : e.om.setItem e.ctx regs.frame.locals (.str "__annotations__") d rt1 <;>
    bc_simp [execOp, SETUP_ANNOTATIONS, getFrame, hb, h, hd, hs, unitRes]

def SetupAnnotationsFull : Prop := SetupAnnotationsRules ∧ OptItemRules ∧ MkDictFresh
theorem setupAnnotationsFull_proven : SetupAnnotationsFull :=
  ⟨setupAnnotationsRules_proven, optItemRules_proven, mkDictFresh_proven⟩

/-! ## `LOAD_FROM_DICT_OR_DEREF` -/

/-- `LOAD_FROM_DICT_OR_DEREF oparg` (`Python/bytecodes.c:2393-2422`, a free variable read in a class
body), with `name = co_localsplusnames[oparg]`, on the class dict `m` on top: `optItem m name`
(`PyMapping_GetOptionalItem`), whose error keeps `m` (`ERROR_NO_POP`, `:2402-2404`); found, the value
resolved by `_PyLazyImport_Reify` against `m` when it is a lazy import placeholder (`reifyIfLazy`,
`:2413-2419`), its error keeping `m`, replaces `m`; absent, the contents of the cell in local `oparg`
replace `m`, and an empty cell raises through `_PyEval_FormatExcUnbound` with `m` kept
(`:2405-2411`). The dict is asked first: a cell is read only on a miss. -/
def LoadFromDictOrDerefRules : Prop := ∀ (e : Env) (regs : Regs) (m : Val) (rest : List Val) (c : Code),
  e.P[regs.frame.code]? = some c →
  (∀ x rt, optItem e m (c.localsplusnames.getD e.oparg "") regs.rt = .error x rt →
    execOp e .LOAD_FROM_DICT_OR_DEREF ⟨regs, m :: rest⟩ = .error x ⟨{ regs with rt := rt }, m :: rest⟩) ∧
  (∀ v rt, optItem e m (c.localsplusnames.getD e.oparg "") regs.rt = .ok (some v) rt →
    execOp e .LOAD_FROM_DICT_OR_DEREF ⟨regs, m :: rest⟩ =
      keepRes regs (m :: rest) rest (reifyIfLazy e v (c.localsplusnames.getD e.oparg "") m rt)) ∧
  (∀ rt ca w, optItem e m (c.localsplusnames.getD e.oparg "") regs.rt = .ok none rt →
    regs.frame.fast[e.oparg]? = some (.ref ca) → rt.heap[ca]? = some (.cell w) →
    (w ≠ .null → execOp e .LOAD_FROM_DICT_OR_DEREF ⟨regs, m :: rest⟩ = .ok () ⟨{ regs with rt := rt }, w :: rest⟩) ∧
    (w = .null → ∀ x rt', (formatExcUnbound c e.oparg : RM Unit) rt = .error x rt' →
      execOp e .LOAD_FROM_DICT_OR_DEREF ⟨regs, m :: rest⟩ = .error x ⟨{ regs with rt := rt' }, m :: rest⟩))

theorem loadFromDictOrDerefRules_proven : LoadFromDictOrDerefRules := by
  intro e regs m rest c hc
  have hco := getCode_ok (P := e.P) (r := regs) hc
  simp only [Array.getD_eq_getD_getElem?]
  refine ⟨fun x rt h => ?_, fun v rt h => ?_, fun rt ca w h hf hw => ⟨fun hn => ?_, fun hn x rt' hr => ?_⟩⟩
  · bc_simp [execOp, LOAD_FROM_DICT_OR_DEREF, hco, h]
  · cases hr : reifyIfLazy e v (c.localsplusnames[e.oparg]?.getD "") m rt <;>
    bc_simp [execOp, LOAD_FROM_DICT_OR_DEREF, hco, h, hr, keepRes]
  · have hb := ne_null_beq hn
    bc_simp [execOp, LOAD_FROM_DICT_OR_DEREF, hco, h, getLocal, hf, cellGet, hw, hb, hn]
  · subst hn
    bc_simp [execOp, LOAD_FROM_DICT_OR_DEREF, hco, h, getLocal, hf, cellGet, hw, hr]

def LoadFromDictOrDerefFull : Prop := LoadFromDictOrDerefRules ∧ OptItemRules
theorem loadFromDictOrDerefFull_proven : LoadFromDictOrDerefFull :=
  ⟨loadFromDictOrDerefRules_proven, optItemRules_proven⟩

/-! ## `_MAKE_FUNCTION`, `MAKE_FUNCTION` -/

/-- `_PyDict_LoadBuiltinsFromGlobals` (`Objects/dictobject.c:2695-2726`): the lookup of
`__builtins__` in the globals' storage, its error propagating (`DKIX_ERROR`, `:2712-2714`); absent,
the current frame's builtins `cur` (`:2715-2717`); a module, its dict (`:2719-2722`); anything else,
itself. -/
def LoadBuiltinsRules : Prop := ∀ (g cur : Val) (rt : Rt),
  (∀ x rt1, dictCheckGetStr g "__builtins__" rt = .error x rt1 →
    loadBuiltinsFromGlobals g cur rt = .error x rt1) ∧
  (∀ rt1, dictCheckGetStr g "__builtins__" rt = .ok none rt1 →
    loadBuiltinsFromGlobals g cur rt = .ok cur rt1) ∧
  (∀ rt1 a n d, dictCheckGetStr g "__builtins__" rt = .ok (some (.ref a)) rt1 →
    rt1.heap[a]? = some (.module n d) → loadBuiltinsFromGlobals g cur rt = .ok (.ref d) rt1) ∧
  (∀ rt1 b, dictCheckGetStr g "__builtins__" rt = .ok (some b) rt1 →
    (∀ a n d, b = .ref a → rt1.heap[a]? ≠ some (.module n d)) → Live rt1 b →
    loadBuiltinsFromGlobals g cur rt = .ok b rt1)

theorem loadBuiltinsRules_proven : LoadBuiltinsRules := by
  intro g cur rt
  refine ⟨fun x rt1 h => ?_, fun rt1 h => ?_, fun rt1 a n d h ha => ?_, fun rt1 b h hb hl => ?_⟩
  · simp [loadBuiltinsFromGlobals, h, bind, EStateM.bind]
  · simp [loadBuiltinsFromGlobals, h, bind, EStateM.bind, pure, EStateM.pure]
  · simp [loadBuiltinsFromGlobals, h, bind, EStateM.bind, pure, EStateM.pure, getObj, ha]
  · cases b with
    | ref a =>
      obtain ⟨o, ho⟩ := live_obj hl
      cases o with
      | module n d => exact absurd ho (hb a n d rfl)
      | _ => simp [loadBuiltinsFromGlobals, h, bind, EStateM.bind, pure, EStateM.pure, getObj, ho]
    | _ => simp [loadBuiltinsFromGlobals, h, bind, EStateM.bind, pure, EStateM.pure]

/-- The docstring of `PyFunction_NewWithQualName` (`Objects/funcobject.c:175-188`): with
`CO_HAS_DOCSTRING` (`0x4000000`) and a str first constant, that str; with the flag and another
first constant, `None`; without the flag, `None`. -/
def CodeDocRules : Prop := ∀ (co : Code) (rt : Rt),
  (co.flags &&& coHasDocstring ≠ 0 → ∀ s, co.consts[0]? = some (.str s) → codeDoc co rt = .ok (.str s) rt) ∧
  (co.flags &&& coHasDocstring ≠ 0 → ∀ v, co.consts[0]? = some v → (∀ s, v ≠ .str s) →
    codeDoc co rt = .ok .none rt) ∧
  (co.flags &&& coHasDocstring = 0 → codeDoc co rt = .ok .none rt)

theorem codeDocRules_proven : CodeDocRules := by
  intro co rt
  refine ⟨fun hf s hs => ?_, fun hf v hv hns => ?_, fun hf => ?_⟩
  · simp [codeDoc, hf, hs, pure, EStateM.pure]
  · cases v with
    | str s => exact absurd rfl (hns s)
    | _ => simp [codeDoc, hf, hv, pure, EStateM.pure]
  · simp [codeDoc, hf, pure, EStateM.pure]

/-- `PyFunction_New(code, globals)` (`Objects/funcobject.c:376-379`, `PyFunction_NewWithQualName`
`:157-249`), with `cur` the current frame's builtins: after the docstring (`codeDoc`), the globals'
`__name__` (`PyDict_GetItemRef`, `:193`), whose error is the `NULL` return (`:193-195`), then the
builtins (`:197-200`, `loadBuiltinsFromGlobals`), whose error is the `NULL` return; then a new
function object holding the code, the globals, those builtins, the code's name and qualname, the
docstring, `__module__` (the `__name__` found, `NULL` when absent), no defaults, kwdefaults,
closure, annotations or annotate, and `func_version = FUNC_VERSION_UNSET` (`:209-225`). -/
def FuncNewRules : Prop := ∀ (P : Program) (i : Nat) (co : Code) (g cur doc : Val) (rt : Rt),
  P[i]? = some co → codeDoc co rt = .ok doc rt →
  (∀ x rt1, dictCheckGetStr g "__name__" rt = .error x rt1 → funcNew P i g cur rt = .error x rt1) ∧
  (∀ mo rt1, dictCheckGetStr g "__name__" rt = .ok mo rt1 →
    (∀ x rt2, loadBuiltinsFromGlobals g cur rt1 = .error x rt2 → funcNew P i g cur rt = .error x rt2) ∧
    (∀ b rt2, loadBuiltinsFromGlobals g cur rt1 = .ok b rt2 →
      funcNew P i g cur rt = .ok (.ref rt2.heap.size)
        { rt2 with heap := rt2.heap.push (.func
            { code := i, globals := g, builtins := b, name := co.name, qualname := co.qualname,
              doc := doc, module := mo.getD .null, version := 0 }) }))

theorem funcNewRules_proven : FuncNewRules := by
  intro P i co g cur doc rt hco hdoc
  have hc : getCodeR P i rt = .ok co rt := by simp [getCodeR, hco]
  refine ⟨fun x rt1 h => ?_, fun mo rt1 h => ⟨fun x rt2 hb => ?_, fun b rt2 hb => ?_⟩⟩
  · simp [funcNew, hc, hdoc, h, bind, EStateM.bind]
  · simp [funcNew, hc, hdoc, h, hb, bind, EStateM.bind]
  · simp [funcNew, hc, hdoc, h, hb, bind, EStateM.bind, alloc]

/-- `_MAKE_FUNCTION` and `MAKE_FUNCTION` (`Python/bytecodes.c:5807-5824`) on a code object on top,
for every object model: `PyFunction_New(codeobj, GLOBALS())` (`funcNew` with the frame's globals and
builtins); its error leaves the code object on the stack (`ERROR_NO_POP`, `:5813-5815`) for both;
otherwise `_PyFunction_SetVersion` writes `co_version` into the new function (`:5819-5820`) and
`_MAKE_FUNCTION` leaves `(func, co)`, which the `POP_TOP` of `MAKE_FUNCTION` (`:5824`) reduces to the
function. -/
def MakeFunctionRules : Prop := ∀ (e : Env) (regs : Regs) (i : Nat) (co : Code) (rest : List Val),
  e.P[i]? = some co →
  (∀ x rt, funcNew e.P i regs.frame.globals regs.frame.builtins regs.rt = .error x rt →
    _MAKE_FUNCTION e ⟨regs, .code i :: rest⟩ = .error x ⟨{ regs with rt := rt }, .code i :: rest⟩ ∧
    execOp e .MAKE_FUNCTION ⟨regs, .code i :: rest⟩ = .error x ⟨{ regs with rt := rt }, .code i :: rest⟩) ∧
  (∀ a f rt, funcNew e.P i regs.frame.globals regs.frame.builtins regs.rt = .ok (.ref a) rt →
    rt.heap[a]? = some (.func f) →
    _MAKE_FUNCTION e ⟨regs, .code i :: rest⟩ =
      .ok () ⟨{ regs with rt := { rt with heap := rt.heap.setIfInBounds a (.func { f with version := co.version }) } },
        .code i :: .ref a :: rest⟩ ∧
    execOp e .MAKE_FUNCTION ⟨regs, .code i :: rest⟩ =
      .ok () ⟨{ regs with rt := { rt with heap := rt.heap.setIfInBounds a (.func { f with version := co.version }) } },
        .ref a :: rest⟩)

theorem makeFunctionRules_proven : MakeFunctionRules := by
  intro e regs i co rest hco
  refine ⟨fun x rt h => ⟨?_, ?_⟩, fun a f rt h hf => ⟨?_, ?_⟩⟩
  · bc_simp [_MAKE_FUNCTION, getFrame, h]
  · bc_simp [execOp, MAKE_FUNCTION, _MAKE_FUNCTION, getFrame, h]
  · have hc : getCodeR e.P i rt = .ok co rt := by simp [getCodeR, hco]
    bc_simp [_MAKE_FUNCTION, getFrame, h, hc, setFuncVersion, hf, setObj]
  · have hc : getCodeR e.P i rt = .ok co rt := by simp [getCodeR, hco]
    bc_simp [execOp, MAKE_FUNCTION, _MAKE_FUNCTION, POP_TOP, getFrame, h, hc, setFuncVersion, hf, setObj]

def MakeFunctionFull : Prop := MakeFunctionRules ∧ FuncNewRules ∧ CodeDocRules ∧ LoadBuiltinsRules
theorem makeFunctionFull_proven : MakeFunctionFull :=
  ⟨makeFunctionRules_proven, funcNewRules_proven, codeDocRules_proven, loadBuiltinsRules_proven⟩

/-! ## `SET_FUNCTION_ATTRIBUTE` -/

/-- `SET_FUNCTION_ATTRIBUTE oparg` (`Python/bytecodes.c:5826-5837`) on `(attr, func)`, `func` a
function on top: the field `_Py_FunctionAttributeOffsets[oparg]` names (`Python/ceval.c:426-432`) is
set to `attr` in place and the same function is pushed back: `0x01` (`MAKE_FUNCTION_DEFAULTS`)
`__defaults__`, `0x02` `__kwdefaults__`, `0x04` `func_annotations`, `0x08` `__closure__`, `0x10`
`__annotate__` (`Include/internal/pycore_opcode_utils.h:64-68`); no other field changes. -/
def SetFunctionAttributeRules : Prop := ∀ (e : Env) (regs : Regs) (attr : Val) (a : Addr) (f : FuncObj)
    (rest : List Val),
  regs.rt.heap[a]? = some (.func f) →
  let run := execOp e .SET_FUNCTION_ATTRIBUTE ⟨regs, .ref a :: attr :: rest⟩
  let res := fun f' : FuncObj =>
    (EStateM.Result.ok () ⟨{ regs with rt := { regs.rt with heap := regs.rt.heap.setIfInBounds a (.func f') } },
      .ref a :: rest⟩ : EStateM.Result Err St Unit)
  (e.oparg = 0x01 → run = res { f with defaults := attr }) ∧
  (e.oparg = 0x02 → run = res { f with kwdefaults := attr }) ∧
  (e.oparg = 0x04 → run = res { f with annotations := attr }) ∧
  (e.oparg = 0x08 → run = res { f with closure := attr }) ∧
  (e.oparg = 0x10 → run = res { f with annotate := attr })

theorem setFunctionAttributeRules_proven : SetFunctionAttributeRules := by
  intro e regs attr a f rest hf
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  bc_simp [execOp, SET_FUNCTION_ATTRIBUTE, hf, setFuncAttr, h, setObj]

/-! ## `EXIT_INIT_CHECK` -/

/-- `EXIT_INIT_CHECK` (`Python/bytecodes.c:4825-4833`), the end of the `__init__` frame that
`CALL_ALLOC_AND_ENTER_INIT` pushes: `None` is popped; anything else raises `TypeError("__init__()
should return None, not '%.200s'")` with `tp_name` of its type cut at 200 bytes, and stays on the
stack (`ERROR_NO_POP`). -/
def ExitInitCheckRules : Prop := ∀ (e : Env) (regs : Regs) (v : Val) (rest : List Val),
  (v = .none → execOp e .EXIT_INIT_CHECK ⟨regs, v :: rest⟩ = .ok () ⟨regs, rest⟩) ∧
  (v ≠ .none → ∀ t rt1 x rt2, tpName v regs.rt = .ok t rt1 →
    typeError (α := Unit) s!"__init__() should return None, not '{trunc200 t}'" rt1 = .error x rt2 →
    execOp e .EXIT_INIT_CHECK ⟨regs, v :: rest⟩ = .error x ⟨{ regs with rt := rt2 }, v :: rest⟩)

theorem exitInitCheckRules_proven : ExitInitCheckRules := by
  intro e regs v rest
  refine ⟨fun h => ?_, fun h t rt1 x rt2 ht hx => ?_⟩
  · subst h; bc_simp [execOp, EXIT_INIT_CHECK]
  · have hb : (v != .none) = true := by simpa using h
    bc_simp [execOp, EXIT_INIT_CHECK, hb, ht, hx]

/-! ## `_UNPACK_SEQUENCE_UNIQUE_*` -/

/-- The tier-2 uops `_UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE` (`Python/bytecodes.c:2080-2087`),
`_UNPACK_SEQUENCE_UNIQUE_THREE_TUPLE` (`:2089-2097`) and `_UNPACK_SEQUENCE_UNIQUE_TUPLE`
(`:2114-2126`), which the optimizer puts in place of `_UNPACK_SEQUENCE_TWO_TUPLE` and
`_UNPACK_SEQUENCE_TUPLE` when the operand is a uniquely referenced tuple of known size
(`Python/optimizer_bytecodes.c:2133-2146`): on a tuple of 2, 3 or `oparg` items they replace it by
its items, item 0 on top, and the two- and `oparg`-item forms are the tier-1 uops they replace on the
same state (where those find the size they check). The only other difference is that the tuple is
freed after its references are stolen (`_PyStolenTuple_Free`) instead of released: it had no other
reference, so nothing can observe it, and the model's heap never frees. -/
def UnpackUniqueRules : Prop := ∀ (e : Env) (regs : Regs) (a : Addr) (items : Array Val) (rest : List Val),
  regs.rt.heap[a]? = some (.tuple items) →
  (items.size = 2 →
    _UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE ⟨regs, .ref a :: rest⟩ =
      .ok () ⟨regs, items.getD 0 .null :: items.getD 1 .null :: rest⟩ ∧
    _UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE ⟨regs, .ref a :: rest⟩ = _UNPACK_SEQUENCE_TWO_TUPLE ⟨regs, .ref a :: rest⟩) ∧
  (items.size = 3 →
    _UNPACK_SEQUENCE_UNIQUE_THREE_TUPLE ⟨regs, .ref a :: rest⟩ =
      .ok () ⟨regs, items.getD 0 .null :: items.getD 1 .null :: items.getD 2 .null :: rest⟩) ∧
  (items.size = e.oparg →
    _UNPACK_SEQUENCE_UNIQUE_TUPLE e ⟨regs, .ref a :: rest⟩ = .ok () ⟨regs, items.toList ++ rest⟩ ∧
    _UNPACK_SEQUENCE_UNIQUE_TUPLE e ⟨regs, .ref a :: rest⟩ = _UNPACK_SEQUENCE_TUPLE e ⟨regs, .ref a :: rest⟩)

theorem unpackUniqueRules_proven : UnpackUniqueRules := by
  intro e regs a items rest ha
  refine ⟨fun h2 => ⟨?_, ?_⟩, fun h3 => ?_, fun hn => ⟨?_, ?_⟩⟩
  · bc_simp [_UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE, ha, h2]
  · bc_simp [_UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE, _UNPACK_SEQUENCE_TWO_TUPLE, ha, h2]
  · bc_simp [_UNPACK_SEQUENCE_UNIQUE_THREE_TUPLE, ha, h3]
  · bc_simp [_UNPACK_SEQUENCE_UNIQUE_TUPLE, ha, hn]
  · bc_simp [_UNPACK_SEQUENCE_UNIQUE_TUPLE, _UNPACK_SEQUENCE_TUPLE, ha, hn]

end PyLean.Bytecode
