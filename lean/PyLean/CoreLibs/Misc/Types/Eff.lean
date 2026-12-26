import PyLean.CoreLibs.Functools.EffUnique

/-!
The bodies of `Lib/types.py` (CPython 3.15.2, lines 85-353) that run user code, and `update_bases` of
Python/bltinmodule.c, as programs over the state user code can see. `EM σ`, `EWorld σ` and `Then` are those of
CoreLibs/Functools/Eff.lean: every operation on an object is any function of the state, so it can raise any exception
and change anything, and a read done twice can give two answers. Objects are identities (`Ref`).

A `for` loop has fuel; `PyExc.modelFuel` is never an outcome of Python.
-/

namespace PyLean.CoreLibs.Misc.Types.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

/-- The two classes of `_collections_abc` that `coroutine` tests with. -/
inductive Abc where
  | generator | coroutine
  deriving DecidableEq, Repr

/-- `s.replace('GEN_', 'CORO_')`: from the left, on what is left after each match. -/
def genToCoro : List Char → List Char
  | 'G' :: 'E' :: 'N' :: '_' :: r => 'C' :: 'O' :: 'R' :: 'O' :: '_' :: genToCoro r
  | c :: r => c :: genToCoro r
  | [] => []

/-- `EWorld` with the operations that only `types.py` and `update_bases` use. -/
structure TWorld (σ : Type) extends EWorld σ where
  /-- `issubclass(a, b)`. -/
  subclass : Ref → Ref → EM σ Bool
  /-- `isinstance(o, _collections_abc.Generator)` and `isinstance(o, _collections_abc.Coroutine)`. -/
  isAbc : Ref → Abc → EM σ Bool
  /-- `list(o)`. -/
  listOf : Ref → EM σ (List Ref)
  /-- `PySequence_Fast(o)`: the items that an assignment `l[i:j] = o` stores. -/
  sliceItems : Ref → EM σ (List Ref)
  /-- `dict(o)`, its items in order. Keyword arguments, so the keys are `str`; they are distinct. -/
  dictOf : Ref → EM σ (List (String × Ref))
  /-- The function `wrapped` that `coroutine(func)` makes, Lib/types.py:337-351, over the variable `func`. -/
  newWrapped : Ref → σ → Ref × σ
  /-- `PyType_Check(o)`, which looks at the type of `o` and not at `o.__class__`. -/
  isTypeC : Ref → σ → Bool
  /-- `PyTuple_Check(o)`. -/
  isTupleC : Ref → σ → Bool
  /-- The items of an exact `tuple`, which never change; `none` for any other object. -/
  tupleItems : Ref → Option (List Ref)
  listOf_tuple : ∀ o l s, tupleItems o = some l → listOf o s = (.ok l, s)
  sliceItems_tuple : ∀ o l s, tupleItems o = some l → sliceItems o s = (.ok l, s)
  len_tuple : ∀ o l s, tupleItems o = some l → len o s = (.ok l.length, s)
  isinst_tuple : ∀ o l s, tupleItems o = some l → isinst o .tuple s = (.ok true, s)
  truth_none : ∀ s, truth none s = (.ok false, s)
  truth_bool : ∀ b s, truth (bool b) s = (.ok b, s)
  truth_int : ∀ (n : Nat) s, truth (int n) s = (.ok (decide (n ≠ 0)), s)
  and_int : ∀ (a b : Nat) s, binop "&" (int a) (int b) s = (.ok (int (a &&& b : Nat)), s)
  or_int : ∀ (a b : Nat) s, binop "|" (int a) (int b) s = (.ok (int (a ||| b : Nat)), s)

section
variable {σ : Type}

/-! ### `for x in o` -/

/-- Where a `for` loop is: the items left of an exact tuple, or an iterator. -/
inductive Cur where
  | items (l : List Ref)
  | iter (it : Ref)

/-- `iter(o)`. -/
def startE (W : TWorld σ) (o : Ref) : EM σ Cur :=
  match W.tupleItems o with
  | some l => pure (.items l)
  | none => do let it ← W.iter o; pure (.iter it)

/-- The next item of the loop, `none` at its end. -/
def nextE (W : TWorld σ) : Cur → EM σ (Option (Ref × Cur))
  | .items [] => pure none
  | .items (x :: l) => pure (some (x, .items l))
  | .iter it => do
    let x ← W.next it
    pure (x.map fun x => (x, .iter it))

/-- `for base in <cur>: acc = step(acc, base)`. -/
def loopE {β : Type} (W : TWorld σ) (step : β → Ref → EM σ β) : Nat → Cur → β → EM σ β
  | 0, _, _ => raise .modelFuel
  | fuel + 1, cur, acc => do
    match ← nextE W cur with
    | none => return acc
    | some (base, cur) => do
      let acc ← step acc base
      loopE W step fuel cur acc

/-! ### `resolve_bases` and `update_bases` -/

/-- `l[i:j] = items`, with the bounds of a slice: a negative one counts from the end, and both are cut to the list. -/
def sliceAssign (l : List Ref) (i j : Int) (items : List Ref) : List Ref :=
  let adj (k : Int) : Nat := if k < 0 then (k + l.length).toNat else min k.toNat l.length
  l.take (adj i) ++ items ++ l.drop (max (adj i) (adj j))

def mroTupleMsg : String := "__mro_entries__ must return a tuple"

/-- One pass of the loop of `resolve_bases` up to the assignment, Lib/types.py:102-112: `none` for a `continue`, otherwise
the items that go into the list and `len(new_base)`. -/
def entryE (W : TWorld σ) (bases base : Ref) : EM σ (Option (List Ref × Int)) := do
  if ← W.isinst base .cls then return none
  if !(← hasattr W.toEWorld base "__mro_entries__") then return none
  let m ← W.getattr base "__mro_entries__"
  let newBase ← W.call m [bases] []
  if !(← W.isinst newBase .tuple) then raise (.typeError mroTupleMsg)
  else do
    let items ← W.sliceItems newBase
    let n ← W.len newBase
    return some (items, n)

/-- The variables of the loop of `resolve_bases`: `i` counts the passes. -/
structure RS where
  i : Int
  new : List Ref
  updated : Bool
  shift : Int
  deriving DecidableEq, Repr

/-- `new_bases[i+shift:i+shift+1] = new_base; shift += len(new_base) - 1`, for the outcome of `entryE`. -/
def RS.absorb (a : RS) : Option (List Ref × Int) → RS
  | none => { a with i := a.i + 1 }
  | some (items, n) =>
    ⟨a.i + 1, sliceAssign a.new (a.i + a.shift) (a.i + a.shift + 1) items, true, a.shift + (n - 1)⟩

/-- One pass of the loop of `resolve_bases`, Lib/types.py:101-112. -/
def resolveStep (W : TWorld σ) (bases : Ref) (a : RS) (base : Ref) : EM σ RS := do
  let out ← entryE W bases base
  return a.absorb out

/-- `resolve_bases`, Lib/types.py:96-115. -/
def resolveBases (W : TWorld σ) (fuel : Nat) (bases : Ref) : EM σ Ref := do
  let new ← W.listOf bases
  let cur ← startE W bases
  let a ← loopE W (resolveStep W bases) fuel cur ⟨0, new, false, 0⟩
  if !a.updated then return bases
  W.make (.tuple a.new)

def TWorld.typeCheck (W : TWorld σ) (o : Ref) : EM σ Bool := fun s => (.ok (W.isTypeC o s), s)
def TWorld.tupleCheck (W : TWorld σ) (o : Ref) : EM σ Bool := fun s => (.ok (W.isTupleC o s), s)

/-- One pass of the loop of `update_bases`, Python/bltinmodule.c:35-85: `none` where the base stays, otherwise the items
of the tuple that replaces it. `PyList_SetSlice` reads them with `PySequence_Fast`. -/
def entryC (W : TWorld σ) (bases base : Ref) : EM σ (Option (List Ref)) := do
  if ← W.typeCheck base then return none
  match ← tryE (do let m ← W.getattr base "__mro_entries__"; pure (some m)) W.isAttr (pure none) with
  | none => return none
  | some m => do
    let newBase ← W.call m [bases] []
    if !(← W.tupleCheck newBase) then raise (.typeError mroTupleMsg)
    else do
      let items ← W.sliceItems newBase
      return some items

/-- The loop of `update_bases`: `before` are the bases passed so far, `new` is `new_bases` once there is one. -/
def updateLoop (W : TWorld σ) (bases : Ref) : List Ref → List Ref → Option (List Ref) → EM σ (Option (List Ref))
  | [], _, new => pure new
  | base :: rest, before, new => do
    match ← entryC W bases base with
    | none => updateLoop W bases rest (before ++ [base]) (new.map (· ++ [base]))
    | some items => updateLoop W bases rest (before ++ [base]) (some (new.getD before ++ items))

/-- `update_bases(bases, args, nargs)`, Python/bltinmodule.c:28-98, `args` being the items of the tuple `bases`. -/
def updateBases (W : TWorld σ) (bases : Ref) (args : List Ref) : EM σ Ref := do
  match ← updateLoop W bases args [] none with
  | none => return bases
  | some new => W.make (.tuple new)

/-! ### `_calculate_meta`, `prepare_class` and `new_class` -/

def conflictMsg : String :=
  "metaclass conflict: the metaclass of a derived class " ++
    "must be a (non-strict) subclass of the metaclasses of all its bases"

/-- One pass of the loop of `_calculate_meta`, Lib/types.py:153-163: the new winner. -/
def winnerE (W : TWorld σ) (winner base : Ref) : EM σ Ref := do
  let baseMeta ← W.type base
  if ← W.subclass winner baseMeta then return winner
  if ← W.subclass baseMeta winner then return baseMeta
  raise (.typeError conflictMsg)

/-- `_calculate_meta`, Lib/types.py:149-164. -/
def calculateMeta (W : TWorld σ) (fuel : Nat) (mcs bases : Ref) : EM σ Ref := do
  let cur ← startE W bases
  loopE W (winnerE W) fuel cur mcs

/-- Lib/types.py:132-138: the candidate, before `_calculate_meta`. -/
def candidateE (W : TWorld σ) (bases : Ref) (kwds : List (String × Ref)) : EM σ Ref :=
  match kwds.lookup "metaclass" with
  | some m => pure m
  | none => do
    if ← W.truth bases then
      let b ← W.item bases (W.int 0)
      W.type b
    else return W.glob "type"

/-- `prepare_class`, Lib/types.py:117-147. The new dict `kwds` is its items; `pop('metaclass')` takes the one item with
that key out. -/
def prepareClass (W : TWorld σ) (fuel : Nat) (name bases kwds : Ref) : EM σ (Ref × Ref × List (String × Ref)) := do
  let kw ← if kwds = W.none then pure [] else W.dictOf kwds
  let mcs ← candidateE W bases kw
  let kw := kw.filter fun p => p.1 ≠ "metaclass"
  let mcs ← if ← W.isinst mcs .cls then calculateMeta W fuel mcs bases else pure mcs
  if ← hasattr W.toEWorld mcs "__prepare__" then
    let p ← W.getattr mcs "__prepare__"
    let ns ← W.call p [name, bases] kw
    return (mcs, ns, kw)
  else
    let ns ← W.make .dict
    return (mcs, ns, kw)

/-- `new_class`, Lib/types.py:86-94. -/
def newClass (W : TWorld σ) (fuel : Nat) (name bases kwds execBody : Ref) : EM σ Ref := do
  let resolved ← resolveBases W fuel bases
  let (mcs, ns, kw) ← prepareClass W fuel name resolved kwds
  if execBody ≠ W.none then
    let _ ← W.call execBody [ns] []
  if resolved ≠ bases then W.setitem ns (W.str "__orig_bases__") bases
  W.call mcs [name, resolved, ns] kw

/-! ### `get_original_bases` -/

/-- `get_original_bases`, Lib/types.py:167-192. `{type(cls).__name__!r}` is `repr` of the name. -/
def getOriginalBases (W : TWorld σ) (cls : Ref) : EM σ Ref :=
  tryE (do
    let d ← W.getattr cls "__dict__"
    let get ← W.getattr d "get"
    let b ← W.getattr cls "__bases__"
    W.call get [W.str "__orig_bases__", b] []) W.isAttr
  (do
    let t ← W.type cls
    let n ← W.getattr t "__name__"
    let r ← W.repr n
    raise (.typeError ("Expected an instance of type, not " ++ r)))

/-! ### `DynamicClassAttribute`

`self` is any object: an instance of the class or of a subclass, which may define its own attributes. -/

def attrErr (msg : String) : PyExc := .named "AttributeError" msg

/-- `DynamicClassAttribute.__init__`, Lib/types.py:213-221. -/
def dcaInit (W : TWorld σ) (self fget fset fdel doc : Ref) : EM σ Unit := do
  W.setattr self "fget" fget
  W.setattr self "fset" fset
  W.setattr self "fdel" fdel
  let d ← if ← W.truth doc then pure doc else W.getattr fget "__doc__"
  W.setattr self "__doc__" d
  W.setattr self "overwrite_doc" (W.bool (decide (doc = W.none)))
  let a ← getattrD W.toEWorld fget "__isabstractmethod__" (W.bool false)
  let b ← W.truth a
  W.setattr self "__isabstractmethod__" (W.bool b)

/-- `DynamicClassAttribute.__get__`, Lib/types.py:223-230. -/
def dcaGet (W : TWorld σ) (self inst : Ref) : EM σ Ref := do
  if inst = W.none then
    let a ← W.getattr self "__isabstractmethod__"
    if ← W.truth a then return self
    raise (attrErr "")
  else
    if (← W.getattr self "fget") = W.none then raise (attrErr "unreadable attribute")
    else do
      let f ← W.getattr self "fget"
      W.call f [inst] []

/-- `DynamicClassAttribute.__set__`, Lib/types.py:232-235. -/
def dcaSet (W : TWorld σ) (self inst value : Ref) : EM σ Unit := do
  if (← W.getattr self "fset") = W.none then raise (attrErr "can't set attribute")
  else do
    let f ← W.getattr self "fset"
    let _ ← W.call f [inst, value] []

/-- `DynamicClassAttribute.__delete__`, Lib/types.py:237-240. -/
def dcaDelete (W : TWorld σ) (self inst : Ref) : EM σ Unit := do
  if (← W.getattr self "fdel") = W.none then raise (attrErr "can't delete attribute")
  else do
    let f ← W.getattr self "fdel"
    let _ ← W.call f [inst] []

/-- `result.overwrite_doc = self.overwrite_doc; return result`. -/
def copyOverwrite (W : TWorld σ) (self result : Ref) : EM σ Ref := do
  let ow ← W.getattr self "overwrite_doc"
  W.setattr result "overwrite_doc" ow
  return result

/-- `DynamicClassAttribute.getter`, Lib/types.py:242-246. -/
def dcaGetter (W : TWorld σ) (self fget : Ref) : EM σ Ref := do
  let ow ← W.getattr self "overwrite_doc"
  let fdoc ← if ← W.truth ow then W.getattr fget "__doc__" else pure W.none
  let cls ← W.type self
  let fset ← W.getattr self "fset"
  let fdel ← W.getattr self "fdel"
  let d ← if ← W.truth fdoc then pure fdoc else W.getattr self "__doc__"
  let result ← W.call cls [fget, fset, fdel, d] []
  copyOverwrite W self result

/-- `DynamicClassAttribute.setter`, Lib/types.py:248-251. -/
def dcaSetter (W : TWorld σ) (self fset : Ref) : EM σ Ref := do
  let cls ← W.type self
  let fget ← W.getattr self "fget"
  let fdel ← W.getattr self "fdel"
  let d ← W.getattr self "__doc__"
  let result ← W.call cls [fget, fset, fdel, d] []
  copyOverwrite W self result

/-- `DynamicClassAttribute.deleter`, Lib/types.py:253-256. -/
def dcaDeleter (W : TWorld σ) (self fdel : Ref) : EM σ Ref := do
  let cls ← W.type self
  let fget ← W.getattr self "fget"
  let fset ← W.getattr self "fset"
  let d ← W.getattr self "__doc__"
  let result ← W.call cls [fget, fset, fdel, d] []
  copyOverwrite W self result

/-! ### `_GeneratorWrapper` and `coroutine` -/

/-- The attributes that `_GeneratorWrapper.__init__` stores. -/
structure GW where
  wrapped : Ref
  isgen : Bool
  name : Ref
  qualname : Ref
  deriving DecidableEq, Repr

/-- `_GeneratorWrapper.__init__`, Lib/types.py:260-264. -/
def wrapperInit (W : TWorld σ) (gen : Ref) : EM σ GW := do
  let c ← W.getattr gen "__class__"
  let n ← getattrD W.toEWorld gen "__name__" W.none
  let q ← getattrD W.toEWorld gen "__qualname__" W.none
  return ⟨gen, decide (c = W.glob "GeneratorType"), n, q⟩

/-- `_GeneratorWrapper.__iter__`, Lib/types.py:299-302, of the wrapper object `self` with the attributes `w`. -/
def wrapperIter (self : Ref) (w : GW) : Ref := if w.isgen then w.wrapped else self

/-- `_GeneratorWrapper.cr_state`, Lib/types.py:289-291. -/
def crState (W : TWorld σ) (w : GW) : EM σ Ref := do
  let st ← W.getattr w.wrapped "gi_state"
  let rep ← W.getattr st "replace"
  W.call rep [W.str "GEN_", W.str "CORO_"] []

/-- `functools.wraps(func)(wrapped)`, Lib/types.py:336-351. `functools.wraps` with its defaults calls `update_wrapper`
(entries of Lib/functools.py). -/
def wrapFunc (W : TWorld σ) (func : Ref) : EM σ Ref := do
  let w ← (fun s => (.ok (W.newWrapped func s).1, (W.newWrapped func s).2) : EM σ Ref)
  updateWrapper W.toEWorld w func (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES")

/-- `coroutine`, Lib/types.py:305-353. The two imports find the modules loaded. -/
def coroutine (W : TWorld σ) (func : Ref) : EM σ Ref := do
  if !(← W.isCallable func) then raise (.typeError "types.coroutine() expects a callable")
  else if (← W.getattr func "__class__") = W.glob "FunctionType" then do
    let co ← getattrD W.toEWorld func "__code__" W.none
    if (← W.getattr co "__class__") = W.glob "CodeType" then do
      let co ← W.getattr func "__code__"
      let flags ← W.getattr co "co_flags"
      if ← W.truth (← W.binop "&" flags (W.int 0x180)) then return func
      else if ← W.truth (← W.binop "&" flags (W.int 0x20)) then do
        let co ← W.getattr func "__code__"
        let rep ← W.getattr co "replace"
        let flags ← W.getattr co "co_flags"
        let flags ← W.binop "|" flags (W.int 0x100)
        let new ← W.call rep [] [("co_flags", flags)]
        W.setattr func "__code__" new
        return func
      else wrapFunc W func
    else wrapFunc W func
  else wrapFunc W func

/-- What a call of `wrapped` returns: an object there was, or a new `_GeneratorWrapper`. -/
inductive CoOut where
  | obj (o : Ref)
  | wrapper (w : GW)
  deriving DecidableEq, Repr

/-- Lib/types.py:339-340, the test for a native coroutine or an iterable coroutine. -/
def awaitableE (W : TWorld σ) (coro : Ref) : EM σ Bool := do
  if (← W.getattr coro "__class__") = W.glob "CoroutineType" then return true
  else if (← W.getattr coro "__class__") = W.glob "GeneratorType" then do
    let code ← W.getattr coro "gi_code"
    let flags ← W.getattr code "co_flags"
    let x ← W.binop "&" flags (W.int 0x100)
    W.truth x
  else return false

/-- `wrapped(*args, **kwargs)`, Lib/types.py:337-351. -/
def wrappedCall (W : TWorld σ) (func : Ref) (args : List Ref) (kw : List (String × Ref)) : EM σ CoOut := do
  let coro ← W.call func args kw
  if ← awaitableE W coro then return .obj coro
  if ← W.isAbc coro .generator then
    if ← W.isAbc coro .coroutine then return .obj coro
    let w ← wrapperInit W coro
    return .wrapper w
  return .obj coro

end

end PyLean.CoreLibs.Misc.Types.Eff
