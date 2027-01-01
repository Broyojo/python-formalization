/-! A code object goes away. Objects/codeobject.c:2398-2469, CPython 3.15.2, as it is written for the build with the GIL and without executors -/

namespace PyLean.CoreLibs.Cdl

/-- The fields that are read; an object is `none` for NULL, and X is the type of the pointers in co_extra. -/
structure Co (O X : Type) where
  version : Nat
  /-- co_extra: the ce_size pointers, or NULL -/
  extra : Option (List X)
  consts : Option O
  names : Option O
  lnames : Option O
  lkinds : Option O
  filename : Option O
  name : Option O
  qualname : Option O
  linetable : Option O
  exctable : Option O
  /-- _co_cached: _co_code, _co_cellvars, _co_freevars, _co_varnames, or NULL -/
  cached : Option (Option O × Option O × Option O × Option O)
  /-- co_weakreflist is not NULL. -/
  weak : Bool
/-- What is outside. Each call can run Python code, so it gives a state. S has all but the number of code objects that went away. -/
structure World (O X F S : Type) where
  /-- notify_code_watchers(PY_CODE_EVENT_DESTROY, co), entry codewatch-notify: the fields after it, and the reference count, which was 1 before -/
  destroy : Nat → Co O X → S → Co O X × Nat × S
  /-- _PyFunction_ClearCodeByVersion() -/
  clearVersion : Nat → S → S
  /-- interp->co_extra_freefuncs[i], and the call of such a function -/
  freefunc : Nat → S → Option F
  free : F → X → S → S
  /-- Py_DECREF() -/
  drop : O → S → S
  /-- PyObject_ClearWeakRefs(co), entry weakref-clear -/
  clearWeak : S → S

section
variable {O X F S : Type} (W : World O X F S)
/-- Py_XDECREF() -/
def xdrop (o : Option O) (s : S) : S := match o with | none => s | some o => W.drop o s
/-- The loop over co_extra (:2418-2424), from i on -/
def extras_ : List X → Nat → S → S
  | [], _, s => s
  | x :: l, i, s => match W.freefunc i s with
    | none => extras_ l (i + 1) s
    | some f => extras_ l (i + 1) (W.free f x s)
/-- code_dealloc(): whether the object is gone, _code_object_generation, and the state -/
def dealloc_ (co : Co O X) (generation : Nat) (s : S) : Bool × Nat × S :=
  let generation := (generation + 1) % 2 ^ 64
  let (co, refs, s) := W.destroy generation co s
  if refs - 1 ≠ 0 then (false, generation, s) else
  let s := W.clearVersion co.version s
  let s := match co.extra with | none => s | some l => extras_ W l 0 s
  let s := xdrop W co.consts s
  let s := xdrop W co.names s
  let s := xdrop W co.lnames s
  let s := xdrop W co.lkinds s
  let s := xdrop W co.filename s
  let s := xdrop W co.name s
  let s := xdrop W co.qualname s
  let s := xdrop W co.linetable s
  let s := xdrop W co.exctable s
  let s := match co.cached with
    | none => s
    | some (code, cellvars, freevars, varnames) => xdrop W varnames (xdrop W freevars (xdrop W cellvars (xdrop W code s)))
  let s := if co.weak = true then W.clearWeak s else s
  (true, generation, s)
end
end PyLean.CoreLibs.Cdl
