import PyLean.CoreLibs.EnumDC.EnumTypeG2

/-!
`d.update(arg)` for an exact `dict` `d` with one positional argument and no keywords (CPython 3.15.2,
Objects/dictobject.c): `dict_update` (:4033-4039) through `dict_update_common` (:4007-4028), which with one argument
and no keywords is `dict_update_arg(d, arg)` (:3991-4005), then `dict_merge` (:4258-4354) with `override = 1`,
`dict_dict_merge` (:4170-4256), `PyMapping_Keys` (Objects/abstract.c:2459-2469) through `method_output_as_list`
(Objects/abstract.c:2432-2457), and `dict_merge_from_seq2` (:4140-4149, `merge_from_seq2_lock_held` :4051-4138) with
`PySequence_Fast` (Objects/abstract.c:2103-2129).

Reusable by any caller that runs `dict.update` on a dict with `str` keys.

Scope, stated: the dicts in the state (the target `d` and a dict or `frozendict` argument) have exact `str` keys, so
`insertdict` runs no Python code (a key that is a `str` subclass or another object in such a dict is out of scope);
a key given to the target by `keys()`, by a pair, or by a mapping's `__getitem__` path may be any object (a non-`str`
one is stored by `setOther`, whose `__hash__`/`__eq__` are Python code). Replacing a value drops a reference, which can
run `__del__`; finalization is out of scope (AGENTS.md policy), so `dict_dict_merge`'s
`RuntimeError("dict mutated during update")` (:4249-4253), which needs the argument to change during the copy, is not
reached. The note `PySequence_Fast`'s `TypeError` gets (`Cannot convert dictionary update sequence element #i to a
sequence`, :4083-4088) is not modelled (`PyExc` has no notes); its message is.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O D : Type}

/-- `d[k] = v` on the items of a dict with `str` keys, in insertion order: an existing key keeps its place. -/
def nsStore (l : List (Name × O)) (k : Name) (v : O) : List (Name × O) :=
  if l.any (fun p => p.1 == k) then l.map (fun p => if p.1 == k then (k, v) else p) else l ++ [(k, v)]

/-- What `dict.update` reads and runs. `O` are objects, `D` dicts whose items live in the state `σ`. -/
structure DUEnv (σ O D : Type) where
  /-- The items of a dict in a state, in insertion order, and the state with them replaced. -/
  nsGet : σ → D → List (Name × O)
  nsSet : D → List (Name × O) → σ → σ
  /-- The text of an exact `str`, and the `str` with a text. -/
  asStr : O → Option Name
  ofStr : Name → O
  /-- For a `dict` or `frozendict`, or an instance of a subclass of either (`PyAnyDict_Check`): its storage, whether its
  type is exactly `dict` or `frozendict` (`PyAnyDict_CheckExact`), and whether `Py_TYPE(o)->tp_iter == dict_iter` (the
  type does not override `__iter__`; `dict` and `frozendict` themselves have `dict_iter`, :5484, :8567). -/
  anyDict : O → Option (D × Bool × Bool)
  /-- `a is b` for two dicts. -/
  sameD : D → D → Bool
  /-- `getattr(o, name)` (`PyObject_GetAttr`, also what `PyObject_GetOptionalAttr` and the method lookup of
  `PyObject_CallMethodNoArgs` run): Python code; a missing name is an `AttributeError`. -/
  getattrO : O → Name → PyS σ O
  /-- `f(*args)`: Python code. -/
  call : O → List O → PyS σ O
  /-- `PyList_CheckExact(o)`, and the items of a list in a state (a list is mutable: its items are read live). -/
  isExactList : O → Bool
  listItems : σ → O → List O
  /-- `PyTuple_CheckExact(o)` with its items. -/
  exactTuple : O → Option (List O)
  /-- `PyObject_GetIter(o)` (`iter(o)`), `PyIter_Next(it)` (`none` at exhaustion, `StopIteration` swallowed) and
  `PySequence_List(o)` (`list(o)`), each Python code. -/
  getIter : O → PyS σ O
  iterNext : O → PyS σ (Option O)
  seqList : O → PyS σ (List O)
  /-- `PyObject_GetItem(o, key)` (`o[key]`): Python code. -/
  getitem : O → O → PyS σ O
  /-- `d[key] = value` for a key that is not an exact `str`: its `__hash__` and `__eq__` are Python code. -/
  setOther : D → O → O → PyS σ Unit
  /-- `%T` of an object: `_PyType_GetFullyQualifiedName(type(o), '.')` (Objects/typeobject.c:1694-1724). -/
  typeFQName : O → String
  /-- The bases of each exception class, for `PyErr_ExceptionMatches`. -/
  excParent : String → List String

/-- `setitem_lock_held(d, key, value)` (Objects/dictobject.c): an exact `str` key is stored by its text (no Python
code); any other key through `setOther`. -/
def setItem (X : DUEnv σ O D) (d : D) (k v : O) : PyS σ Unit :=
  match X.asStr k with
  | some n => modify fun s => X.nsSet d (nsStore (X.nsGet s d) n v) s
  | none => X.setOther d k v

/-- `PyObject_HasAttrWithError(o, name)` (Objects/object.c:1485-1492) through `PyObject_GetOptionalAttr`: the
attribute lookup runs; an `AttributeError` (or subclass) is `False`, any other exception goes out. -/
def hasAttrE (X : DUEnv σ O D) (o : O) (n : Name) : PyS σ Bool := fun s =>
  match X.getattrO o n s with
  | .ok _ s1 => .ok true s1
  | .error e s1 => if excIs X.excParent e "AttributeError" then .ok false s1 else .error e s1

/-- `PyObject_GetIter(o)` whose `TypeError` (or subclass, `PyErr_ExceptionMatches`) is replaced by `te`; any other
exception goes out as it is. -/
def getIterOr (X : DUEnv σ O D) (o : O) (te : PyExc) : PyS σ O := fun s =>
  match X.getIter o s with
  | .ok it s1 => .ok it s1
  | .error e s1 => if excIs X.excParent e "TypeError" then .error te s1 else .error e s1

/-- The message of :2446-2448. -/
def mustIterMsg (X : DUEnv σ O D) (o : O) (meth : Name) (out : O) : String :=
  s!"{X.typeFQName o}.{String.ofList meth}() must return an iterable, " ++ s!"not {X.typeFQName out}"

/-- The state after `dict_dict_merge(d, src, override=1)` (Objects/dictobject.c:4170-4256): `d.update(d)` or an empty
`src` changes nothing (:4175-4177); otherwise every item of `src`, in its order, is stored into `d` (`insertdict`, the
clone of :4178-4205 for an empty `d` giving the same items). -/
def ddmState (X : DUEnv σ O D) (d src : D) (s : σ) : σ :=
  if X.sameD src d || (X.nsGet s src).isEmpty then s
  else X.nsSet d ((X.nsGet s src).foldl (fun acc p => nsStore acc p.1 p.2) (X.nsGet s d)) s

/-- The list `PyMapping_Keys` gives: a fresh one (`PyDict_Keys`, `PySequence_List`), whose items nothing else can
change, or the exact list `keys()` itself returned, whose items are read live. -/
inductive KeySrc (O : Type) where
  | fresh (l : List O)
  | live (o : O)

def KeySrc.items (X : DUEnv σ O D) (s : σ) : KeySrc O → List O
  | .fresh l => l
  | .live o => X.listItems s o

/-- `method_output_as_list(o, meth)` (Objects/abstract.c:2432-2457): `o.meth()` (`PyObject_CallMethodNoArgs`: the
lookup, then the call), an exact list returned as it is (:2439-2441); otherwise `iter()` of the result, a `TypeError`
(or subclass) becoming `TypeError("%T.%U() must return an iterable, not %T")` (:2443-2451), then `list()` of the
iterator (:2454). -/
def methodOutputAsList (X : DUEnv σ O D) (o : O) (meth : Name) : PyS σ (KeySrc O) := do
  let f ← X.getattrO o meth
  let out ← X.call f []
  if X.isExactList out then pure (.live out)
  else do
    let it ← getIterOr X out (.typeError (mustIterMsg X o meth out))
    let l ← X.seqList it
    pure (.fresh l)

/-- `PyMapping_Keys(o)` (Objects/abstract.c:2459-2469): for an exact `dict`/`frozendict` the list of its keys
(`PyDict_Keys`, no Python code); otherwise `method_output_as_list(o, 'keys')`. -/
def mappingKeys (X : DUEnv σ O D) (o : O) : PyS σ (KeySrc O) :=
  match X.anyDict o with
  | some (src, true, _) => fun s => .ok (.fresh ((X.nsGet s src).map (fun p => X.ofStr p.1))) s
  | _ => methodOutputAsList X o "keys".toList

/-- The loop of `dict_merge`'s generic path (Objects/dictobject.c:4305-4341) with `override = 1`: the list iterator
over the keys (`listiter_next`: the item at the next index of the list as it is now, the end when the index reaches
its length), `PyObject_GetItem(b, key)` (exception out, the items stored so far kept), then the store. -/
def mergeKeysLoop (X : DUEnv σ O D) (d : D) (b : O) (ks : KeySrc O) : Nat → Nat → PyS σ Unit
  | 0, _ => throw .modelFuel
  | fuel + 1, i => fun s =>
    match (ks.items X s)[i]? with
    | none => .ok () s
    | some k => (do
        let v ← X.getitem b k
        setItem X d k v
        mergeKeysLoop X d b ks fuel (i + 1)) s

/-- The fuel of the model's loops: a loop over a list that the callbacks keep growing, which CPython runs forever, is
`modelFuel` after `2 ^ 64` steps. -/
def duFuel : Nat := 2 ^ 64

/-- `dict_merge`'s generic path (Objects/dictobject.c:4278-4353): `PyMapping_Keys(b)` (exception out), its iterator
(a list's, which cannot fail), then the loop. -/
def dictMergeGeneric (X : DUEnv σ O D) (d : D) (b : O) : PyS σ Unit := do
  let ks ← mappingKeys X b
  mergeKeysLoop X d b ks duFuel 0

/-- `dict_merge(d, b, override=1)` (Objects/dictobject.c:4258-4354): `PyAnyDict_Check(b) && Py_TYPE(b)->tp_iter ==
dict_iter` (:4268) copies `b`'s stored items (`dict_dict_merge`), never calling `b.keys()` or `b[key]`, whatever the
subclass overrides; otherwise the generic path. -/
def dictMerge (X : DUEnv σ O D) (d : D) (b : O) : PyS σ Unit :=
  match X.anyDict b with
  | some (src, _, true) => modify (ddmState X d src)
  | _ => dictMergeGeneric X d b

/-- `PySequence_Fast(item, "object is not iterable")` (Objects/abstract.c:2103-2129): an exact list (its items now) or
exact tuple is itself; otherwise `iter(item)`, a `TypeError` (or subclass) becoming `TypeError("object is not
iterable")`, then `list()` of the iterator. -/
def seqFast (X : DUEnv σ O D) (item : O) : PyS σ (List O) := fun s =>
  if X.isExactList item then .ok (X.listItems s item) s
  else match X.exactTuple item with
    | some l => .ok l s
    | none => (do
        let it ← getIterOr X item (.typeError "object is not iterable")
        X.seqList it) s

/-- The message of :4098-4104. -/
def seq2LenMsg (i n : Nat) : String :=
  s!"dictionary update sequence element #{i} has length {n}; 2 is required"

/-- The loop of `merge_from_seq2_lock_held` (Objects/dictobject.c:4068-4126) with `override = 1`: `PyIter_Next`
(exception out; the end stops), `PySequence_Fast` of the item (exception out), a length other than 2 the `ValueError`
naming the index, otherwise `d[key] = value`; the items stored so far are kept on every exception. -/
def seq2Loop (X : DUEnv σ O D) (d : D) (it : O) : Nat → Nat → PyS σ Unit
  | 0, _ => throw .modelFuel
  | fuel + 1, i => do
    let item? ← X.iterNext it
    match item? with
    | none => pure ()
    | some item => do
      let fast ← seqFast X item
      match fast with
      | [k, v] => do
        setItem X d k v
        seq2Loop X d it fuel (i + 1)
      | l => throw (.valueError (seq2LenMsg i l.length))

/-- `dict_merge_from_seq2(d, seq2, override=1)` (Objects/dictobject.c:4140-4149, :4051-4138): `iter(seq2)` (exception
out), then the loop from index 0. -/
def mergeSeq2 (X : DUEnv σ O D) (d : D) (seq2 : O) : PyS σ Unit := do
  let it ← X.getIter seq2
  seq2Loop X d it duFuel 0

/-- `d.update(arg)`, `dict_update_arg` (Objects/dictobject.c:3991-4005): an exact `dict`/`frozendict` goes to
`dict_merge` (:3994-3996); otherwise `PyObject_HasAttrWithError(arg, 'keys')` (exception out, :3997-4000), and with
`keys` `dict_merge` (:4001-4003), without it `dict_merge_from_seq2` (:4004). -/
def dictUpdate (X : DUEnv σ O D) (d : D) (arg : O) : PyS σ Unit :=
  match X.anyDict arg with
  | some (_, true, _) => dictMerge X d arg
  | _ => do
    let hk ← hasAttrE X arg "keys".toList
    if hk then dictMerge X d arg else mergeSeq2 X d arg

end PyLean.CoreLibs.EnumDC
