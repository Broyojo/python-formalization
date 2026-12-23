import PyLean.Bytecode.SpecDict
import PyLean.Bytecode.SpecLoadAttr
import PyLean.Bytecode.SpecFast

/-!
The name-namespace opcodes of `Python/bytecodes.c` (CPython 3.15.2): `STORE_NAME`, `DELETE_NAME`,
`LOAD_NAME`, `LOAD_LOCALS`, `DELETE_GLOBAL`, `LOAD_FROM_DICT_OR_GLOBALS`, the specialized
`LOAD_GLOBAL_MODULE`/`LOAD_GLOBAL_BUILTIN`, `COPY_FREE_VARS` and `LOAD_COMMON_CONSTANT`.

Every statement is for every object model: `PyObject_SetItem`, `PyObject_DelItem`,
`PyMapping_GetOptionalItem` on a namespace that is not an exact dict, `PyLazyImport_CheckExact` and
`_PyLazyImport_Reify` are the model's slots, so a locals mapping (from `exec(code, g, mapping)` or a
metaclass `__prepare__`) or a builtins mapping may run Python code, change the heap or raise at each
call. The statements say which namespace is asked in which runtime, what is pushed, what is popped
on each exit and the exact exception texts.
-/

namespace PyLean.Bytecode

open Uop

/-- The machine after a `(-- v)` body whose object work ended in `r`: `v` pushed, or the exception
with the stack as it was. -/
def pushRes (regs : Regs) (stack : List Val) : EStateM.Result Err Rt Val → EStateM.Result Err St Unit
  | .ok v rt => .ok () ⟨{ regs with rt := rt }, v :: stack⟩
  | .error x rt => .error x ⟨{ regs with rt := rt }, stack⟩

/-- The machine after a body whose object work ended in `r` and that leaves `stack`. -/
def unitRes (regs : Regs) (stack : List Val) : EStateM.Result Err Rt Unit → EStateM.Result Err St Unit
  | .ok _ rt => .ok () ⟨{ regs with rt := rt }, stack⟩
  | .error x rt => .error x ⟨{ regs with rt := rt }, stack⟩

theorem ne_null_beq {v : Val} (h : v ≠ .null) : (v == .null) = false := by
  simpa using h

/-- A computation whose continuation never returns never returns. -/
theorem bind_err {α β : Type} (m : RM α) (f : α → RM β) (rt : Rt)
    (hf : ∀ a rt, ∃ x rt', f a rt = .error x rt') : ∃ x rt', (m >>= f) rt = .error x rt' := by
  simp only [bind, EStateM.bind]
  cases h : m rt with
  | ok a rt1 => exact hf a rt1
  | error x rt1 => exact ⟨x, rt1, rfl⟩

/-- `_PyErr_SetObject` then `goto error` never returns normally. -/
theorem raiseVal_err {α : Type} (v : Val) (rt : Rt) : ∃ x rt', (raiseVal v : RM α) rt = .error x rt' := by
  unfold raiseVal
  exact bind_err _ _ _ fun e rt => ⟨.exc e, rt, rfl⟩

theorem raiseS_err {α : Type} (cls msg : String) (rt : Rt) :
    ∃ x rt', (raiseS cls msg : RM α) rt = .error x rt' := by
  unfold raiseS
  exact bind_err _ _ _ fun v rt => raiseVal_err v rt

theorem formatExcCheckArg_err {α : Type} (cls msg obj : String) (rt : Rt) :
    ∃ x rt', (formatExcCheckArg cls msg obj : RM α) rt = .error x rt' := by
  unfold formatExcCheckArg
  refine bind_err _ _ _ fun v rt => ?_
  split
  · exact bind_err _ _ _ fun _ rt => bind_err _ _ _ fun _ rt => raiseVal_err v rt
  · exact raiseVal_err v rt

/-! ## `LOAD_NAME` -/

/-- `PyDict_GetItemRef` on the globals (`dictCheckGetStr`, `Objects/dictobject.c:2564-2581`, which
accepts any `PyAnyDict_Check` object) reads the storage: of an exact dict, of an exact frozendict
(`exec` takes one as globals since 3.15), and of an instance of a dict or frozendict subclass, whose
`__getitem__` and `__missing__` are not called and which no object-model slot is asked about. -/
def DictCheckGetStorage : Prop := ∀ (name : String) (rt : Rt),
  (∀ a d, rt.heap[a]? = some (.dict d) → dictCheckGetStr (.ref a) name rt = .ok (lookupStr d name) rt) ∧
  (∀ a d, rt.heap[a]? = some (.frozenDict d) → dictCheckGetStr (.ref a) name rt = .ok (lookupStr d name) rt) ∧
  (∀ a i b d, rt.heap[a]? = some (.inst i) → i.base = .ref b → rt.heap[b]? = some (.dict d) →
    dictCheckGetStr (.ref a) name rt = .ok (lookupStr d name) rt) ∧
  (∀ a i b d, rt.heap[a]? = some (.inst i) → i.base = .ref b → rt.heap[b]? = some (.frozenDict d) →
    dictCheckGetStr (.ref a) name rt = .ok (lookupStr d name) rt)

theorem dictCheckGetStorage_proven : DictCheckGetStorage := by
  intro name rt
  refine ⟨fun a d h => ?_, fun a d h => ?_, fun a i b d h hb hd => ?_, fun a i b d h hb hd => ?_⟩
  · have := dictGetStr_ref a d name rt h
    simp [dictCheckGetStr, dictStorage, isExactFrozenDict, getObj, h, bind, EStateM.bind, pure,
      EStateM.pure, this]
  · have := frozenGetStr_ref a d name rt h
    simp [dictCheckGetStr, dictStorage, isExactFrozenDict, getObj, h, bind, EStateM.bind, pure,
      EStateM.pure, this]
  · have := dictGetStr_ref b d name rt hd
    simp [dictCheckGetStr, dictStorage, isExactFrozenDict, getObj, h, hb, hd, bind, EStateM.bind, pure,
      EStateM.pure, this]
  · have := frozenGetStr_ref b d name rt hd
    simp [dictCheckGetStr, dictStorage, isExactFrozenDict, getObj, h, hb, hd, bind, EStateM.bind, pure,
      EStateM.pure, this]

/-- `LOAD_NAME` (`Python/bytecodes.c:2244-2249`, `_PyEval_LoadName`, `Python/ceval.c:3669-3707`):
with no locals it raises `SystemError('no locals found')`; otherwise it asks the locals with
`PyMapping_GetOptionalItem` (a dict lookup on an exact dict, `__getitem__` with `KeyError` meaning
absent on any other mapping), on a miss the globals with `PyDict_GetItemRef` (the dict storage,
`DictCheckGetStorage`), on a miss the builtins with `PyMapping_GetOptionalItem`, each in the runtime
the previous one left; the first value found is resolved with `_PyLazyImport_Reify` against the
namespace that had it when it is a lazy import placeholder, and pushed; a miss everywhere raises
`NameError` through `_PyEval_FormatExcCheckArg`; any exception (a raising `__getitem__`, the
resolution) propagates; on every failure the stack is unchanged. -/
def LoadNameRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val) (c : Code) (name : String),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name →
  (regs.frame.locals = .null → ∀ x rt, (raiseS "SystemError" "no locals found" : RM Unit) regs.rt = .error x rt →
    execOp e .LOAD_NAME ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩) ∧
  (regs.frame.locals ≠ .null →
    (∀ x rt, optItem e regs.frame.locals name regs.rt = .error x rt →
      execOp e .LOAD_NAME ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩) ∧
    (∀ v rt, optItem e regs.frame.locals name regs.rt = .ok (some v) rt →
      execOp e .LOAD_NAME ⟨regs, stack⟩ = pushRes regs stack (reifyIfLazy e v name regs.frame.locals rt)) ∧
    (∀ rt, optItem e regs.frame.locals name regs.rt = .ok none rt →
      (∀ x rt', dictCheckGetStr regs.frame.globals name rt = .error x rt' →
        execOp e .LOAD_NAME ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt' }, stack⟩) ∧
      (∀ v rt', dictCheckGetStr regs.frame.globals name rt = .ok (some v) rt' →
        execOp e .LOAD_NAME ⟨regs, stack⟩ =
          pushRes regs stack (reifyIfLazy e v name regs.frame.globals rt')) ∧
      (∀ rt', dictCheckGetStr regs.frame.globals name rt = .ok none rt' →
        (∀ x rt'', optItem e regs.frame.builtins name rt' = .error x rt'' →
          execOp e .LOAD_NAME ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt'' }, stack⟩) ∧
        (∀ v rt'', optItem e regs.frame.builtins name rt' = .ok (some v) rt'' →
          execOp e .LOAD_NAME ⟨regs, stack⟩ =
            pushRes regs stack (reifyIfLazy e v name regs.frame.builtins rt'')) ∧
        (∀ rt'', optItem e regs.frame.builtins name rt' = .ok none rt'' →
          execOp e .LOAD_NAME ⟨regs, stack⟩ =
            pushRes regs stack ((formatExcCheckArg "NameError" (nameErrorMsg name) name : RM Val) rt'')))))

theorem loadNameRules_proven : LoadNameRules := by
  intro e regs stack c name hc hn
  have hco := getCode_ok (P := e.P) (r := regs) hc
  refine ⟨fun hl x rt hr => ?_, fun hl => ⟨fun x rt h => ?_, fun v rt h => ?_, fun rt h =>
    ⟨fun x rt' h2 => ?_, fun v rt' h2 => ?_, fun rt' h2 =>
      ⟨fun x rt'' h3 => ?_, fun v rt'' h3 => ?_, fun rt'' h3 => ?_⟩⟩⟩⟩
  · bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hl, hr]
  all_goals have hb := ne_null_beq hl
  · bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hb, h]
  · cases hr : reifyIfLazy e v name regs.frame.locals rt <;>
    bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hb, h, hr, pushRes]
  · bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hb, h, h2]
  · cases hr : reifyIfLazy e v name regs.frame.globals rt' <;>
    bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hb, h, h2, hr, pushRes]
  · bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hb, h, h2, h3]
  · cases hr : reifyIfLazy e v name regs.frame.builtins rt'' <;>
    bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hb, h, h2, h3, hr, pushRes]
  · cases hr : (formatExcCheckArg "NameError" (nameErrorMsg name) name : RM Val) rt'' <;>
    bc_simp [execOp, LOAD_NAME, loadName, getName, hco, hn, getFrame, hb, h, h2, h3, hr, pushRes]

def LoadNameFull : Prop := LoadNameRules ∧ DictCheckGetStorage ∧ OptItemRules ∧ NameErrorName
theorem loadNameFull_proven : LoadNameFull :=
  ⟨loadNameRules_proven, dictCheckGetStorage_proven, optItemRules_proven, nameErrorName_proven⟩

/-! ## `STORE_NAME`, `DELETE_NAME`, `LOAD_LOCALS` -/

/-- `STORE_NAME` (`Python/bytecodes.c:1998-2016`): with no locals it raises
`SystemError("no locals found when storing %R")` (`repr` of the name); on exact-dict locals it is
`PyDict_SetItem` (no `__setitem__`); on any other mapping `PyObject_SetItem`, whose exception
propagates. The value is popped on every exit. -/
def StoreNameRules : Prop := ∀ (e : Env) (regs : Regs) (v : Val) (rest : List Val) (c : Code) (name : String),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name →
  (regs.frame.locals = .null → ∀ x rt,
    (raiseS "SystemError" s!"no locals found when storing {reprName name}" : RM Unit) regs.rt = .error x rt →
    execOp e .STORE_NAME ⟨regs, v :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩) ∧
  (∀ l d, regs.frame.locals = .ref l → regs.rt.heap[l]? = some (.dict d) →
    execOp e .STORE_NAME ⟨regs, v :: rest⟩ = .ok () ⟨{ regs with rt := storedRt regs.rt l d name v }, rest⟩) ∧
  (regs.frame.locals ≠ .null → isExactDict regs.frame.locals regs.rt = .ok false regs.rt →
    execOp e .STORE_NAME ⟨regs, v :: rest⟩ =
      unitRes regs rest (e.om.setItem e.ctx regs.frame.locals (.str name) v regs.rt))

theorem storeNameRules_proven : StoreNameRules := by
  intro e regs v rest c name hc hn
  have hco := getCode_ok (P := e.P) (r := regs) hc
  refine ⟨fun hl x rt hr => ?_, fun l d hl hd => ?_, fun hl hx => ?_⟩
  · bc_simp [execOp, STORE_NAME, getName, hco, hn, getFrame, hl, hr]
  · have hset := dictSetStr_ref l d name v regs.rt hd
    have hb : (Val.ref l == Val.null) = false := rfl
    bc_simp [execOp, STORE_NAME, getName, hco, hn, getFrame, hl, hb, isExactDict, hd, hset]
  · have hb := ne_null_beq hl
    cases hr : e.om.setItem e.ctx regs.frame.locals (.str name) v regs.rt <;>
    bc_simp [execOp, STORE_NAME, getName, hco, hn, getFrame, hb, hx, hr, unitRes]

/-- `DELETE_NAME` (`Python/bytecodes.c:2018-2035`): with no locals it raises
`SystemError("no locals when deleting %R")`; otherwise it calls `PyObject_DelItem(locals, name)`
(`dict`'s own deletion on an exact dict, `__delitem__` on another mapping) and, when that raises
anything at all, replaces the exception with `NameError("name '...' is not defined")` through
`_PyEval_FormatExcCheckArg`, which clears the first one. The stack is unchanged on every exit. -/
def DeleteNameRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val) (c : Code) (name : String),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name →
  (regs.frame.locals = .null → ∀ x rt,
    (raiseS "SystemError" s!"no locals when deleting {reprName name}" : RM Unit) regs.rt = .error x rt →
    execOp e .DELETE_NAME ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩) ∧
  (regs.frame.locals ≠ .null →
    (∀ rt, e.om.delItem e.ctx regs.frame.locals (.str name) regs.rt = .ok () rt →
      execOp e .DELETE_NAME ⟨regs, stack⟩ = .ok () ⟨{ regs with rt := rt }, stack⟩) ∧
    (∀ x rt y rt', e.om.delItem e.ctx regs.frame.locals (.str name) regs.rt = .error (.exc x) rt →
      (formatExcCheckArg "NameError" (nameErrorMsg name) name : RM Unit) rt = .error y rt' →
      execOp e .DELETE_NAME ⟨regs, stack⟩ = .error y ⟨{ regs with rt := rt' }, stack⟩))

theorem deleteNameRules_proven : DeleteNameRules := by
  intro e regs stack c name hc hn
  have hco := getCode_ok (P := e.P) (r := regs) hc
  refine ⟨fun hl x rt hr => ?_, fun hl => ⟨fun rt h => ?_, fun x rt y rt' h hr => ?_⟩⟩
  · bc_simp [execOp, DELETE_NAME, getName, hco, hn, getFrame, hl, hr]
  all_goals have hb := ne_null_beq hl
  · bc_simp [execOp, DELETE_NAME, getName, hco, hn, getFrame, hb, tryExc, h]
  · bc_simp [execOp, DELETE_NAME, getName, hco, hn, getFrame, hb, tryExc, h, hr]

def DeleteNameFull : Prop := DeleteNameRules ∧ NameErrorName
theorem deleteNameFull_proven : DeleteNameFull := ⟨deleteNameRules_proven, nameErrorName_proven⟩

/-- `LOAD_LOCALS` (`Python/bytecodes.c:2212-2220`): pushes the frame's locals mapping itself, any
mapping, with nothing called; with none it raises `SystemError('no locals found')` and pushes
nothing. -/
def LoadLocalsRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val),
  (regs.frame.locals = .null → ∀ x rt, (raiseS "SystemError" "no locals found" : RM Unit) regs.rt = .error x rt →
    execOp e .LOAD_LOCALS ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩) ∧
  (regs.frame.locals ≠ .null →
    execOp e .LOAD_LOCALS ⟨regs, stack⟩ = .ok () ⟨regs, regs.frame.locals :: stack⟩)

theorem loadLocalsRules_proven : LoadLocalsRules := by
  intro e regs stack
  refine ⟨fun hl x rt hr => ?_, fun hl => ?_⟩
  · bc_simp [execOp, LOAD_LOCALS, getFrame, hl, hr]
  · have hb := ne_null_beq hl
    bc_simp [execOp, LOAD_LOCALS, getFrame, hb]

/-! ## `DELETE_GLOBAL` -/

/-- The runtime after `PyDict_Pop` removed entry `i` of the dict `d` stored at `a`
(`delitem_common`, `DictObj.removeAt`: the entry goes, its index slot becomes `DKIX_DUMMY`, the keys
get a new version). -/
def poppedRt (rt : Rt) (a : Addr) (d : DictObj) (i : Nat) : Rt :=
  let d' : DictObj := d.removeAt i rt.nextVersion
  { rt with heap := rt.heap.setIfInBounds a (.dict d'), nextVersion := rt.nextVersion + 1 }

/-- `DELETE_GLOBAL` (`Python/bytecodes.c:2198-2210`, `PyDict_Pop(GLOBALS(), name, NULL)`) on globals
that are a dict, or an instance of a dict subclass whose dict storage is `d` (no `__delitem__` is
called): when the name is stored at entry `i` that entry is removed and the keys version changes;
when it is absent it raises `NameError` through `_PyEval_FormatExcCheckArg`. The stack is unchanged.
`DeleteGlobalFrozen` states the frozendict globals. -/
def DeleteGlobalRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val) (c : Code) (name : String)
    (a : Addr) (d : DictObj),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name →
  ((regs.frame.globals = .ref a ∧ regs.rt.heap[a]? = some (.dict d)) ∨
    (∃ g i, regs.frame.globals = .ref g ∧ regs.rt.heap[g]? = some (.inst i) ∧ i.base = .ref a ∧
      regs.rt.heap[a]? = some (.dict d))) →
  (∀ i, findStr d.entries name (hashStr name) d.entries.size 0 = some i →
    execOp e .DELETE_GLOBAL ⟨regs, stack⟩ = .ok () ⟨{ regs with rt := poppedRt regs.rt a d i }, stack⟩) ∧
  (findStr d.entries name (hashStr name) d.entries.size 0 = none → ∀ x rt,
    (formatExcCheckArg "NameError" (nameErrorMsg name) name : RM Unit) regs.rt = .error x rt →
    execOp e .DELETE_GLOBAL ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩)

theorem deleteGlobalRules_proven : DeleteGlobalRules := by
  intro e regs stack c name a d hc hn hg
  have hco := getCode_ok (P := e.P) (r := regs) hc
  have hst : dictStorage regs.frame.globals regs.rt = .ok (.ref a) regs.rt := by
    rcases hg with ⟨hg, hd⟩ | ⟨g, i, hg, hi, hb, _⟩
    · simp [dictStorage, hg, getObj, hd, bind, EStateM.bind, pure, EStateM.pure]
    · simp [dictStorage, hg, getObj, hi, hb, bind, EStateM.bind, pure, EStateM.pure]
  have hd : regs.rt.heap[a]? = some (.dict d) := by
    rcases hg with ⟨_, hd⟩ | ⟨_, _, _, _, _, hd⟩ <;> exact hd
  refine ⟨fun i hf => ?_, fun hf x rt hr => ?_⟩
  · bc_simp [execOp, DELETE_GLOBAL, getName, hco, hn, getFrame, dictCheckPopStr, hst, isExactFrozenDict,
      dictPopStr, getDict, hd, dictFind_str, hf, dictRemoveAt, freshVersion, putDict, setObj, poppedRt]
  · bc_simp [execOp, DELETE_GLOBAL, getName, hco, hn, getFrame, dictCheckPopStr, hst, isExactFrozenDict,
      dictPopStr, getDict, hd, dictFind_str, hf, hr]

/-- `DELETE_GLOBAL` on globals that are a frozendict, or an instance of a frozendict subclass (both
accepted by `exec` since 3.15, `Python/bltinmodule.c:1211-1216`): `PyDict_Pop` raises
`TypeError('frozendict object does not support item deletion')` (`pop_lock_held`,
`Objects/dictobject.c:3280-3291`) before any lookup, so whether the name is there or not, and the
instruction exits with the stack unchanged (`err < 0`, `Python/bytecodes.c:2202-2204`); no
`NameError`, and the frozendict is untouched. -/
def DeleteGlobalFrozen : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val) (c : Code) (name : String)
    (a : Addr) (d : DictObj),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name →
  ((regs.frame.globals = .ref a ∧ regs.rt.heap[a]? = some (.frozenDict d)) ∨
    (∃ g i, regs.frame.globals = .ref g ∧ regs.rt.heap[g]? = some (.inst i) ∧ i.base = .ref a ∧
      regs.rt.heap[a]? = some (.frozenDict d))) →
  ∀ x rt, (typeError "frozendict object does not support item deletion" : RM Unit) regs.rt = .error x rt →
    execOp e .DELETE_GLOBAL ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩

theorem deleteGlobalFrozen_proven : DeleteGlobalFrozen := by
  intro e regs stack c name a d hc hn hg x rt hr
  have hco := getCode_ok (P := e.P) (r := regs) hc
  have hst : dictStorage regs.frame.globals regs.rt = .ok (.ref a) regs.rt := by
    rcases hg with ⟨hg, hd⟩ | ⟨g, i, hg, hi, hb, _⟩
    · simp [dictStorage, hg, getObj, hd, bind, EStateM.bind, pure, EStateM.pure]
    · simp [dictStorage, hg, getObj, hi, hb, bind, EStateM.bind, pure, EStateM.pure]
  have hd : regs.rt.heap[a]? = some (.frozenDict d) := by
    rcases hg with ⟨_, hd⟩ | ⟨_, _, _, _, _, hd⟩ <;> exact hd
  bc_simp [execOp, DELETE_GLOBAL, getName, hco, hn, getFrame, dictCheckPopStr, hst, isExactFrozenDict, hd, hr]

def DeleteGlobalFull : Prop := DeleteGlobalRules ∧ DeleteGlobalFrozen ∧ NameErrorName
theorem deleteGlobalFull_proven : DeleteGlobalFull :=
  ⟨deleteGlobalRules_proven, deleteGlobalFrozen_proven, nameErrorName_proven⟩

/-! ## `STORE_GLOBAL` -/

/-- `STORE_GLOBAL` (`Python/bytecodes.c:2191-2196`, `PyDict_SetItem(GLOBALS(), name, v)`,
`Objects/dictobject.c:2788-2806`) pops `v` on every exit and:
* on globals that are a dict, or an instance of a dict subclass whose dict storage is `d` at `a` (no
  `__setitem__` is called), stores `v` under the name in `d` (`storedRt`: the value replaced in
  place, or a new entry appended and the keys version changed);
* on globals that are a frozendict, or an instance of a frozendict subclass (`exec` accepts both
  since 3.15), raises `TypeError('frozendict object does not support item assignment')`
  (`:2794-2797`) and changes nothing else. -/
def StoreGlobalRules : Prop := ∀ (e : Env) (regs : Regs) (v : Val) (rest : List Val) (c : Code)
    (name : String) (a : Addr) (d : DictObj),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name →
  (((regs.frame.globals = .ref a ∧ regs.rt.heap[a]? = some (.dict d)) ∨
    (∃ g i, regs.frame.globals = .ref g ∧ regs.rt.heap[g]? = some (.inst i) ∧ i.base = .ref a ∧
      regs.rt.heap[a]? = some (.dict d))) →
    execOp e .STORE_GLOBAL ⟨regs, v :: rest⟩ = .ok () ⟨{ regs with rt := storedRt regs.rt a d name v }, rest⟩) ∧
  (((regs.frame.globals = .ref a ∧ regs.rt.heap[a]? = some (.frozenDict d)) ∨
    (∃ g i, regs.frame.globals = .ref g ∧ regs.rt.heap[g]? = some (.inst i) ∧ i.base = .ref a ∧
      regs.rt.heap[a]? = some (.frozenDict d))) →
    ∀ x rt, (typeError "frozendict object does not support item assignment" : RM Unit) regs.rt = .error x rt →
    execOp e .STORE_GLOBAL ⟨regs, v :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩)

theorem storeGlobalRules_proven : StoreGlobalRules := by
  intro e regs v rest c name a d hc hn
  have hco := getCode_ok (P := e.P) (r := regs) hc
  refine ⟨fun hg => ?_, fun hg x rt hr => ?_⟩
  · have hst : dictStorage regs.frame.globals regs.rt = .ok (.ref a) regs.rt := by
      rcases hg with ⟨hg, hd⟩ | ⟨g, i, hg, hi, hb, _⟩
      · simp [dictStorage, hg, getObj, hd, bind, EStateM.bind, pure, EStateM.pure]
      · simp [dictStorage, hg, getObj, hi, hb, bind, EStateM.bind, pure, EStateM.pure]
    have hd : regs.rt.heap[a]? = some (.dict d) := by
      rcases hg with ⟨_, hd⟩ | ⟨_, _, _, _, _, hd⟩ <;> exact hd
    have hset := dictSetStr_ref a d name v regs.rt hd
    bc_simp [execOp, STORE_GLOBAL, getName, hco, hn, getFrame, dictCheckSetStr, hst, isExactFrozenDict, hd,
      hset]
  · have hst : dictStorage regs.frame.globals regs.rt = .ok (.ref a) regs.rt := by
      rcases hg with ⟨hg, hd⟩ | ⟨g, i, hg, hi, hb, _⟩
      · simp [dictStorage, hg, getObj, hd, bind, EStateM.bind, pure, EStateM.pure]
      · simp [dictStorage, hg, getObj, hi, hb, bind, EStateM.bind, pure, EStateM.pure]
    have hd : regs.rt.heap[a]? = some (.frozenDict d) := by
      rcases hg with ⟨_, hd⟩ | ⟨_, _, _, _, _, hd⟩ <;> exact hd
    bc_simp [execOp, STORE_GLOBAL, getName, hco, hn, getFrame, dictCheckSetStr, hst, isExactFrozenDict, hd, hr]

/-! ## `LOAD_FROM_DICT_OR_GLOBALS` -/

/-- `LOAD_FROM_DICT_OR_GLOBALS` (`Python/bytecodes.c:2222-2242`, in class bodies under annotation
scopes and type parameters): asks the mapping below with `PyMapping_GetOptionalItem` (any mapping;
its `__getitem__` may raise or run code), resolves a lazy import placeholder found against that
mapping, and pushes the value in its place; on a miss it is `LOAD_GLOBAL` of the same name without
the call-form `NULL` (`_PyEval_LoadGlobalStackRef`), on the stack without the mapping. The mapping is
popped on every exit. -/
def LoadFromDictOrGlobalsRules : Prop := ∀ (e : Env) (regs : Regs) (m : Val) (rest : List Val) (c : Code)
    (name : String),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name →
  (∀ x rt, optItem e m name regs.rt = .error x rt →
    execOp e .LOAD_FROM_DICT_OR_GLOBALS ⟨regs, m :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩) ∧
  (∀ v rt, optItem e m name regs.rt = .ok (some v) rt →
    execOp e .LOAD_FROM_DICT_OR_GLOBALS ⟨regs, m :: rest⟩ = pushRes regs rest (reifyIfLazy e v name m rt)) ∧
  (∀ rt, optItem e m name regs.rt = .ok none rt →
    execOp e .LOAD_FROM_DICT_OR_GLOBALS ⟨regs, m :: rest⟩ =
      execOp { e with oparg := 2 * e.oparg } .LOAD_GLOBAL ⟨{ regs with rt := rt }, rest⟩)

theorem loadFromDictOrGlobalsRules_proven : LoadFromDictOrGlobalsRules := by
  intro e regs m rest c name hc hn
  have hco := getCode_ok (P := e.P) (r := regs) hc
  have hsh : (2 * e.oparg) >>> 1 = e.oparg := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hlo : (2 * e.oparg) &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
  have hopt : ∀ o n, optItem { e with oparg := 2 * e.oparg } o n = optItem e o n := fun _ _ => rfl
  have hrei : ∀ v n o, reifyIfLazy { e with oparg := 2 * e.oparg } v n o = reifyIfLazy e v n o :=
    fun _ _ _ => rfl
  refine ⟨fun x rt h => ?_, fun v rt h => ?_, fun rt h => ?_⟩
  · bc_simp [execOp, LOAD_FROM_DICT_OR_GLOBALS, getName, hco, hn, h]
  · cases hr : reifyIfLazy e v name m rt <;>
    bc_simp [execOp, LOAD_FROM_DICT_OR_GLOBALS, getName, hco, hn, h, hr, pushRes]
  · have hco' : getCode e.P { regs with rt := rt } = .ok c { regs with rt := rt } := getCode_ok hc
    cases h1 : optItem e regs.frame.globals name rt with
    | error x rt1 =>
      bc_simp [execOp, LOAD_FROM_DICT_OR_GLOBALS, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL,
        _PUSH_NULL_CONDITIONAL, getName, hco, hco', hn, h, hsh, hlo, loadGlobal, getFrame, hopt, hrei, h1]
    | ok o rt1 =>
      cases o with
      | some v =>
        cases hr : reifyIfLazy e v name regs.frame.globals rt1 <;>
        bc_simp [execOp, LOAD_FROM_DICT_OR_GLOBALS, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL,
          _PUSH_NULL_CONDITIONAL, getName, hco, hco', hn, h, hsh, hlo, loadGlobal, getFrame, hopt, hrei, h1, hr]
      | none =>
        cases h2 : optItem e regs.frame.builtins name rt1 with
        | error x rt2 =>
          bc_simp [execOp, LOAD_FROM_DICT_OR_GLOBALS, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL,
            _PUSH_NULL_CONDITIONAL, getName, hco, hco', hn, h, hsh, hlo, loadGlobal, getFrame, hopt, hrei, h1, h2]
        | ok o2 rt2 =>
          cases o2 with
          | some v =>
            cases hr : reifyIfLazy e v name regs.frame.builtins rt2 <;>
            bc_simp [execOp, LOAD_FROM_DICT_OR_GLOBALS, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL,
              _PUSH_NULL_CONDITIONAL, getName, hco, hco', hn, h, hsh, hlo, loadGlobal, getFrame, hopt, hrei, h1, h2, hr]
          | none =>
            cases hr : (formatExcCheckArg "NameError" (nameErrorMsg name) name : RM Val) rt2 <;>
            bc_simp [execOp, LOAD_FROM_DICT_OR_GLOBALS, LOAD_GLOBAL, _SPECIALIZE_LOAD_GLOBAL, _LOAD_GLOBAL,
              _PUSH_NULL_CONDITIONAL, getName, hco, hco', hn, h, hsh, hlo, loadGlobal, getFrame, hopt, hrei, h1, h2, hr]

/-- `LOAD_FROM_DICT_OR_GLOBALS` with the lookup it makes pinned: `optItem` is a plain lookup on an
exact dict or frozendict and the object model's `PyObject_GetItem` otherwise, and the miss path is
`LOAD_GLOBAL` as `LoadGlobalFull` states it. -/
def LoadFromDictOrGlobalsFull : Prop := LoadFromDictOrGlobalsRules ∧ OptItemRules ∧ LoadGlobalFull
theorem loadFromDictOrGlobalsFull_proven : LoadFromDictOrGlobalsFull :=
  ⟨loadFromDictOrGlobalsRules_proven, optItemRules_proven, loadGlobalFull_proven⟩

/-! ## `LOAD_GLOBAL_MODULE`, `LOAD_GLOBAL_BUILTIN` -/

/-- `LOAD_GLOBAL_MODULE` (`Python/bytecodes.c:2342-2346`, `_LOAD_GLOBAL_MODULE` `:2299-2317`), cache
`[keys version, index]`. Globals that are not an exact dict (`DEOPT_IF(!PyDict_CheckExact)`, `:2302`),
another keys version (`:2304`), or a `NULL` value or missing entry at the index (`:2309`) are the
generic `LOAD_GLOBAL` on the same state; otherwise the value at the index is pushed as it is (no
lazy-import resolution), with a `NULL` above it for the call form. -/
def LoadGlobalModuleRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val),
  ((¬ ∃ a d, regs.frame.globals = .ref a ∧ regs.rt.heap[a]? = some (.dict d)) → Live regs.rt regs.frame.globals →
    execOp e .LOAD_GLOBAL_MODULE ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩) ∧
  (∀ a d, regs.frame.globals = .ref a → regs.rt.heap[a]? = some (.dict d) →
    (d.version ≠ cacheNat e 0 →
      execOp e .LOAD_GLOBAL_MODULE ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩) ∧
    (d.version = cacheNat e 0 →
      (∀ en, d.entries[cacheNat e 1]? = some en → en.value ≠ .null →
        execOp e .LOAD_GLOBAL_MODULE ⟨regs, stack⟩ =
          .ok () ⟨regs, List.replicate (e.oparg &&& 1) .null ++ en.value :: stack⟩) ∧
      ((∀ en, d.entries[cacheNat e 1]? = some en → en.value = .null) →
        execOp e .LOAD_GLOBAL_MODULE ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩)))

theorem loadGlobalModuleRules_proven : LoadGlobalModuleRules := by
  intro e regs stack
  refine ⟨fun hn hl => ?_, fun a d hg hd => ⟨fun hne => ?_, fun heq => ⟨fun en hen hnn => ?_, fun hnull => ?_⟩⟩⟩
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    cases hgv : regs.frame.globals with
    | ref a =>
      rw [hgv] at hl
      obtain ⟨ob, hob⟩ := live_obj hl
      cases ob with
      | dict d => exact absurd ⟨a, d, hgv, hob⟩ hn
      | _ => bc_simp [LOAD_GLOBAL_MODULE, _LOAD_GLOBAL_MODULE, getFrame, hgv, dictSlot, isExactDict, hob]
    | _ => bc_simp [LOAD_GLOBAL_MODULE, _LOAD_GLOBAL_MODULE, getFrame, hgv, dictSlot, isExactDict]
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    have hb : (d.version != cacheNat e 0) = true := by simpa using hne
    bc_simp [LOAD_GLOBAL_MODULE, _LOAD_GLOBAL_MODULE, getFrame, hg, dictSlot, isExactDict, hd, getDict, hb]
  · simp only [execOp]
    apply withDeopt_ok
    have hb : (d.version != cacheNat e 0) = false := by simpa using heq
    have hb2 : (en.value == .null) = false := by simpa using hnn
    bc_simp [LOAD_GLOBAL_MODULE, _LOAD_GLOBAL_MODULE, getFrame, hg, dictSlot, isExactDict, hd, getDict, hb,
      hen, hb2, pushNull_eval]
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    have hb : (d.version != cacheNat e 0) = false := by simpa using heq
    cases hen : d.entries[cacheNat e 1]? with
    | none =>
      bc_simp [LOAD_GLOBAL_MODULE, _LOAD_GLOBAL_MODULE, getFrame, hg, dictSlot, isExactDict, hd, getDict, hb, hen]
    | some en =>
      have hv := hnull en hen
      bc_simp [LOAD_GLOBAL_MODULE, _LOAD_GLOBAL_MODULE, getFrame, hg, dictSlot, isExactDict, hd, getDict, hb,
        hen, hv]

/-- `LOAD_GLOBAL_BUILTIN` (`Python/bytecodes.c:2348-2352`: `_GUARD_GLOBALS_VERSION` `:2291-2297`, then
`_LOAD_GLOBAL_BUILTINS` `:2319-2336`), cache `[globals keys version, builtins keys version, index]`.
Globals that are not an exact dict or have another keys version, builtins that are not an exact dict
or have another keys version, or a `NULL` value or missing entry at the index are the generic
`LOAD_GLOBAL` on the same state; otherwise the builtins value at the index is pushed as it is, with a
`NULL` above it for the call form. -/
def LoadGlobalBuiltinRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val),
  ((¬ ∃ a d, regs.frame.globals = .ref a ∧ regs.rt.heap[a]? = some (.dict d)) → Live regs.rt regs.frame.globals →
    execOp e .LOAD_GLOBAL_BUILTIN ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩) ∧
  (∀ a d, regs.frame.globals = .ref a → regs.rt.heap[a]? = some (.dict d) →
    (d.version ≠ cacheNat e 0 →
      execOp e .LOAD_GLOBAL_BUILTIN ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩) ∧
    (d.version = cacheNat e 0 →
      ((¬ ∃ b bd, regs.frame.builtins = .ref b ∧ regs.rt.heap[b]? = some (.dict bd)) →
        Live regs.rt regs.frame.builtins →
        execOp e .LOAD_GLOBAL_BUILTIN ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩) ∧
      (∀ b bd, regs.frame.builtins = .ref b → regs.rt.heap[b]? = some (.dict bd) →
        (bd.version ≠ cacheNat e 1 →
          execOp e .LOAD_GLOBAL_BUILTIN ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩) ∧
        (bd.version = cacheNat e 1 →
          (∀ en, bd.entries[cacheNat e 2]? = some en → en.value ≠ .null →
            execOp e .LOAD_GLOBAL_BUILTIN ⟨regs, stack⟩ =
              .ok () ⟨regs, List.replicate (e.oparg &&& 1) .null ++ en.value :: stack⟩) ∧
          ((∀ en, bd.entries[cacheNat e 2]? = some en → en.value = .null) →
            execOp e .LOAD_GLOBAL_BUILTIN ⟨regs, stack⟩ = execOp e .LOAD_GLOBAL ⟨regs, stack⟩)))))

theorem guard_globals_ok (e : Env) (regs : Regs) (stack : List Val) (a : Addr) (d : DictObj)
    (hg : regs.frame.globals = .ref a) (hd : regs.rt.heap[a]? = some (.dict d)) (heq : d.version = cacheNat e 0) :
    _GUARD_GLOBALS_VERSION e ⟨regs, stack⟩ = .ok () ⟨regs, stack⟩ := by
  have hb : (d.version != cacheNat e 0) = false := by simpa using heq
  bc_simp [_GUARD_GLOBALS_VERSION, getFrame, hg, isExactDict, hd, getDict, hb]

theorem loadGlobalBuiltinRules_proven : LoadGlobalBuiltinRules := by
  intro e regs stack
  refine ⟨fun hn hl => ?_, fun a d hg hd => ⟨fun hne => ?_, fun heq => ⟨fun hn hl => ?_, fun b bd hb hbd =>
    ⟨fun hne => ?_, fun heq2 => ⟨fun en hen hnn => ?_, fun hnull => ?_⟩⟩⟩⟩⟩
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    cases hgv : regs.frame.globals with
    | ref a =>
      rw [hgv] at hl
      obtain ⟨ob, hob⟩ := live_obj hl
      cases ob with
      | dict d => exact absurd ⟨a, d, hgv, hob⟩ hn
      | _ => bc_simp [LOAD_GLOBAL_BUILTIN, _GUARD_GLOBALS_VERSION, getFrame, hgv, isExactDict, hob]
    | _ => bc_simp [LOAD_GLOBAL_BUILTIN, _GUARD_GLOBALS_VERSION, getFrame, hgv, isExactDict]
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    have hb : (d.version != cacheNat e 0) = true := by simpa using hne
    bc_simp [LOAD_GLOBAL_BUILTIN, _GUARD_GLOBALS_VERSION, getFrame, hg, isExactDict, hd, getDict, hb]
  all_goals have hgd := guard_globals_ok e regs stack a d hg hd heq
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    simp only [LOAD_GLOBAL_BUILTIN, bind, EStateM.bind, hgd]
    cases hbv : regs.frame.builtins with
    | ref b =>
      rw [hbv] at hl
      obtain ⟨ob, hob⟩ := live_obj hl
      cases ob with
      | dict d => exact absurd ⟨b, d, hbv, hob⟩ hn
      | _ => bc_simp [_LOAD_GLOBAL_BUILTINS, getFrame, hbv, dictSlot, isExactDict, hob]
    | _ => bc_simp [_LOAD_GLOBAL_BUILTINS, getFrame, hbv, dictSlot, isExactDict]
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    have hv : (bd.version != cacheNat e 1) = true := by simpa using hne
    simp only [LOAD_GLOBAL_BUILTIN, bind, EStateM.bind, hgd]
    bc_simp [_LOAD_GLOBAL_BUILTINS, getFrame, hb, dictSlot, isExactDict, hbd, getDict, hv]
  · simp only [execOp]
    apply withDeopt_ok
    have hv : (bd.version != cacheNat e 1) = false := by simpa using heq2
    have hv2 : (en.value == .null) = false := by simpa using hnn
    simp only [LOAD_GLOBAL_BUILTIN, bind, EStateM.bind, hgd]
    bc_simp [_LOAD_GLOBAL_BUILTINS, getFrame, hb, dictSlot, isExactDict, hbd, getDict, hv, hen, hv2,
      pushNull_eval]
  · simp only [execOp]
    refine withDeopt_of (s' := ⟨regs, stack⟩) ?_
    have hv : (bd.version != cacheNat e 1) = false := by simpa using heq2
    simp only [LOAD_GLOBAL_BUILTIN, bind, EStateM.bind, hgd]
    cases hen : bd.entries[cacheNat e 2]? with
    | none => bc_simp [_LOAD_GLOBAL_BUILTINS, getFrame, hb, dictSlot, isExactDict, hbd, getDict, hv, hen]
    | some en =>
      have hn0 := hnull en hen
      bc_simp [_LOAD_GLOBAL_BUILTINS, getFrame, hb, dictSlot, isExactDict, hbd, getDict, hv, hen, hn0]

/-! ## `LOAD_COMMON_CONSTANT` -/

/-- `opcode._common_constants` (`Lib/opcode.py:42-47`), the list the compiler indexes when it emits
`LOAD_COMMON_CONSTANT i` (and that `dis` prints), read as model values: builtin classes and functions
by name, then `None`, `''`, `True`, `False`, `-1`. -/
def pyCommonConstants : List Val :=
  [.cls "AssertionError", .cls "NotImplementedError", .cls "tuple", .builtin "all", .builtin "any",
   .cls "list", .cls "set", .none, .str "", .bool true, .bool false, .int (-1)]

/-- `LOAD_COMMON_CONSTANT i` (`Python/bytecodes.c:1980-1984`) pushes `common_consts[i]`, the table
`pycore_init_builtins` fills by the `CONSTANT_*` indices (`Python/pylifecycle.c:882-896`,
`Include/internal/pycore_opcode_utils.h:71-82`), and that is entry `i` of `opcode._common_constants`
for every `i` the list has: the C table and the Python list the compiler and `dis` use agree. Nothing
else changes. An `oparg` past the table (only bytecode built by hand; `assert(oparg <
NUM_COMMON_CONSTANTS)`) reads out of bounds in C and is outside the model. -/
def LoadCommonConstantRules : Prop := ∀ (e : Env) (s : St) (v : Val),
  pyCommonConstants[e.oparg]? = some v →
    execOp e .LOAD_COMMON_CONSTANT s = .ok () { s with stack := v :: s.stack }

theorem loadCommonConstantRules_proven : LoadCommonConstantRules := by
  intro e s v h
  obtain ⟨regs, stack⟩ := s
  rcases e with ⟨P, om, ctx, opc, oparg, this', cache⟩
  simp only at h ⊢
  match oparg, h with
  | 0, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 1, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 2, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 3, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 4, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 5, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 6, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 7, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 8, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 9, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 10, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | 11, h => simp [pyCommonConstants] at h; subst h; bc_simp [execOp, LOAD_COMMON_CONSTANT]
  | n + 12, h => simp [pyCommonConstants] at h

end PyLean.Bytecode
