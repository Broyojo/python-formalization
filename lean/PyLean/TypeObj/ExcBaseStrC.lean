import PyLean.TypeObj.ExcCore

/-!
`BaseException_str`, `BaseException_repr` and `KeyError_str` at the level of C pointers and
reference counts (`Objects/exceptions.c:162-202`, `:3018-3035`, CPython 3.15.2).

`baseExceptionStr`, `baseExceptionRepr` and `keyErrorStr` in `ExcCore.lean` are what the
interpreter and the difftest run; their heap never frees anything. The C functions pass the
borrowed pointer `PyTuple_GET_ITEM(self->args, 0)` to `PyObject_Str` or `PyObject_Repr`
(`:174`, `:194-195`, `:3032`) and hold no reference of their own. The method of the item runs
with `self` held by its frame (`_PyEval_Vector` takes a reference to each argument); when the
method has replaced `e.args`, the frame's reference is the last one and the item is freed as
the method returns. If the method returned something other than a `str`, `PyObject_Str` and
`PyObject_Repr` then format `"%T.__str__() must return a str, not %T"` with the freed item
(`Objects/object.c:833-835`, `:791-793`): a read of freed memory.

## Scope

* Objects are numbered; `0` is `None`, immortal. A live object has a reference count and two
  methods, `__str__` and `__repr__`.
* What a method does to the exception is `e.args = (items)` (`setArgs`): the new tuple takes a
  reference to each item, and the old tuple, held only by `self->args`, is freed and drops its
  items (`BaseException_args_set_impl`, `:352-365`). Any other effect is outside the scope.
* A method's result is a `str`, a raise, or another object (`nonStr`).
* With two or more items, `PyObject_Str(self->args)` reaches `tuple_repr`, whose `Py_ReprEnter`
  holds the tuple and so its items (`Objects/tupleobject.c`): those conversions read live items.
-/

namespace PyLean.TypeObj.BaseStrC

/-- What Python code does to the exception while a method runs: `e.args = (items)`. -/
inductive Act where
  | setArgs (items : List Nat)
  deriving DecidableEq, Repr

/-- The result of a `__str__` or `__repr__`. -/
inductive MRes where
  | str (s : String)
  | raise
  | nonStr
  deriving DecidableEq, Repr

/-- A `__str__` or `__repr__`: its assignments in order, then its result. -/
structure Meth where
  acts : List Act := []
  result : MRes
  deriving DecidableEq, Repr

/-- A live object other than `None`. -/
structure CObj where
  rc : Nat
  str : Meth
  repr : Meth
  deriving DecidableEq, Repr

/-- The C heap and the items of `self->args`, a tuple held only by the exception. -/
structure St where
  objs : List (Nat × CObj)
  args : List Nat
  deriving DecidableEq, Repr

/-- Outcome of a C function: a value, a raised exception, or undefined behaviour. -/
inductive CR (α : Type) where
  | ok (a : α) (s : St)
  | raise (s : St)
  | ub (what : String) (s : St)
  deriving DecidableEq, Repr

def CR.isUb {α : Type} : CR α → Bool
  | .ub _ _ => true
  | _ => false

def find (s : St) (a : Nat) : Option CObj := (s.objs.find? (·.1 == a)).map (·.2)

def stepAt (a : Nat) (f : CObj → Option CObj) (p : Nat × CObj) : Option (Nat × CObj) :=
  if p.1 == a then (f p.2).map (p.1, ·) else some p

def mapObj (s : St) (a : Nat) (f : CObj → Option CObj) : St :=
  { s with objs := s.objs.filterMap (stepAt a f) }

/-- `Py_INCREF`; `None` is immortal. -/
def incref (s : St) (a : Nat) : St :=
  if a == 0 then s else mapObj s a fun o => some { o with rc := o.rc + 1 }

/-- `Py_DECREF`: the object is freed when its count reaches zero. -/
def decref (s : St) (a : Nat) : St :=
  if a == 0 then s else mapObj s a fun o => if o.rc ≤ 1 then none else some { o with rc := o.rc - 1 }

/-- `e.args = (items)`: the new tuple references its items, then `Py_XSETREF` frees the old
tuple, which drops its items. -/
def runAct (s : St) : Act → St
  | .setArgs xs =>
    let old := s.args
    let s := { (xs.foldl incref s) with args := xs }
    old.foldl decref s

/-- `PyObject_Str(v)` (`str := true`) or `PyObject_Repr(v)` on a borrowed `v`,
`Objects/object.c:760-841`: the method runs with `self` held by its frame; a non-`str` result is
formatted with `%T` of `v` after the frame let go of it. -/
def conv (str : Bool) (a : Nat) (s : St) : CR String :=
  if a == 0 then .ok "None" s
  else
    match find s a with
    | none => .ub s!"{if str then "PyObject_Str" else "PyObject_Repr"} of freed object {a}" s
    | some o =>
      let m := if str then o.str else o.repr
      let s := decref (m.acts.foldl runAct (incref s a)) a
      match m.result with
      | .str r => .ok r s
      | .raise => .raise s
      | .nonStr =>
        if (find s a).isSome then .raise s
        else .ub s!"%T of freed object {a}" s

/-- The reprs of the items of a tuple kept alive by `Py_ReprEnter`: each item is held by the
tuple while it is converted. -/
def reprHeld : List Nat → St → CR (List String)
  | [], s => .ok [] s
  | a :: rest, s =>
    match conv false a (incref s a) with
    | .ok r s => match reprHeld rest (decref s a) with
      | .ok rs s => .ok (r :: rs) s
      | .raise s => .raise s
      | .ub w s => .ub w s
    | .raise s => .raise (decref s a)
    | .ub w s => .ub w s

def tupleRepr (xs : List Nat) (s : St) : CR String :=
  match reprHeld xs s with
  | .ok rs s => .ok ("(" ++ ", ".intercalate rs ++ ")") s
  | .raise s => .raise s
  | .ub w s => .ub w s

/-- `BaseException_str`, `Objects/exceptions.c:162-182`. -/
def baseStrC (s : St) : CR String :=
  match s.args with
  | [] => .ok "" s
  | [x] => conv true x s
  | xs => tupleRepr xs s

/-- `BaseException_repr`, `Objects/exceptions.c:184-202`, for a class named `E`. -/
def baseReprC (s : St) : CR String :=
  match s.args with
  | [x] => match conv false x s with
    | .ok r s => .ok ("E(" ++ r ++ ")") s
    | .raise s => .raise s
    | .ub w s => .ub w s
  | xs => match tupleRepr xs s with
    | .ok r s => .ok ("E" ++ r) s
    | .raise s => .raise s
    | .ub w s => .ub w s

/-- `KeyError_str`, `Objects/exceptions.c:3018-3035`. -/
def keyStrC (s : St) : CR String :=
  match s.args with
  | [x] => conv false x s
  | _ => baseStrC s

/-- A state Python code can reach: addresses distinct and not `0`, live counts at least one,
and each item of `args` `None` or live with a count covering its occurrences there. -/
def wf (s : St) : Bool :=
  decide (s.objs.map (·.1)).Nodup && s.objs.all (fun p => p.1 != 0 && 1 ≤ p.2.rc) &&
  s.args.all fun a =>
    a == 0 || match find s a with
      | some o => decide (s.args.count a ≤ o.rc)
      | none => false

/-! ## Properties -/

/-- **`str(e)` never reads freed memory**, from every reachable state and for every method that
assigns `e.args`. -/
def BaseExceptionStrNoCrash : Prop := ∀ s : St, wf s = true → (baseStrC s).isUb = false

/-- **`repr(e)` never reads freed memory.** -/
def BaseExceptionReprNoCrash : Prop := ∀ s : St, wf s = true → (baseReprC s).isUb = false

/-- **`str(KeyError(k))` never reads freed memory.** -/
def KeyErrorStrNoCrash : Prop := ∀ s : St, wf s = true → (keyStrC s).isUb = false

/-- `e = Exception(S())`, where `S.__str__` and `S.__repr__` run `e.args = ()` and return `1`:
the item is held only by the args tuple. The reproducer of `typeobj-exc-str-borrowed-arg-free`. -/
def uafArg : St :=
  { objs := [(1, ⟨1, { acts := [.setArgs []], result := .nonStr },
                     { acts := [.setArgs []], result := .nonStr }⟩)],
    args := [1] }

theorem uafArg_wf : wf uafArg = true := by decide +kernel

theorem baseExceptionStrNoCrash_refuted : ¬BaseExceptionStrNoCrash := by
  intro h
  have := h uafArg uafArg_wf
  have hu : (baseStrC uafArg).isUb = true := by decide +kernel
  rw [hu] at this
  exact Bool.noConfusion this

theorem baseExceptionReprNoCrash_refuted : ¬BaseExceptionReprNoCrash := by
  intro h
  have := h uafArg uafArg_wf
  have hu : (baseReprC uafArg).isUb = true := by decide +kernel
  rw [hu] at this
  exact Bool.noConfusion this

theorem keyErrorStrNoCrash_refuted : ¬KeyErrorStrNoCrash := by
  intro h
  have := h uafArg uafArg_wf
  have hu : (keyStrC uafArg).isUb = true := by decide +kernel
  rw [hu] at this
  exact Bool.noConfusion this

/-- **The same state with a method that returns a `str` is fine**: the item is freed as the
method returns, but nothing reads it afterwards, so `str(e)` is the method's result. This is
what 3.15.2 prints when `__str__` returns `"s"`; only the `%T` error path reads the freed item. -/
def StrResultOnUafArgOk : Prop :=
  ∃ s', baseStrC { uafArg with objs := [(1, ⟨1, { acts := [.setArgs []], result := .str "s" },
      { result := .str "r" }⟩)] } = .ok "s" s'

theorem strResultOnUafArgOk_proven : StrResultOnUafArgOk := ⟨_, rfl⟩

end PyLean.TypeObj.BaseStrC
