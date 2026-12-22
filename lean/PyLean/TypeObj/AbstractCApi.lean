import PyLean.TypeObj.Reduce
import PyLean.UnicodeObj.CodecUtf8

/-!
The C-API entry points of `Objects/abstract.c` (CPython 3.15.2) that take C strings, `NULL`
arguments or out-parameters: the mapping protocol (`PyMapping_Check`,
`PyMapping_GetOptionalItem`, the `*String` variants, `PyMapping_HasKey*`, `PyMapping_Keys`,
`PyMapping_Items`, `PyMapping_Values` with `method_output_as_list`), `PyObject_Type`,
`PyObject_DelItemString`, `PySequence_List`, `PySequence_Fast`, `PyIter_Send`, and the
shorthands `type_error` and `null_error`.

## Conventions

* A `PyObject *` argument that may be `NULL` is `Option Val`. `NULL` together with the thread's
  pending exception is how C code propagates a failed call into these functions, so a function
  that tests for `NULL` also takes `pending : Option PyErr`, the exception set on entry
  (`PyErr_Occurred()`). Calling the C API with an exception set and non-`NULL` arguments is not
  allowed, so `pending` only matters on a `NULL` path.
* A `const char *` is the list of its bytes before the terminating NUL (`List Nat`), or `none`
  for `NULL`. Such a string becomes a `str` through `PyUnicode_FromString` (`unicodeFromString`),
  which decodes it as strict UTF-8 and can raise `UnicodeDecodeError`.
* `PyErr_FormatUnraisable` calls `sys.unraisablehook`. The model logs one event
  `unraisable <type name>: <message>` and drops the exception; what a replaced hook does beyond
  that is out of scope (as for `__release_buffer__`, `Protocol.lean`).
-/

namespace PyLean.TypeObj

/-! ## Shorthands, `Objects/abstract.c:24-39` -/

/-- `type_error(msg, obj)`, `Objects/abstract.c:24-28`: `PyErr_Format(PyExc_TypeError, msg,
Py_TYPE(obj)->tp_name)` and `NULL`. Every `msg` of `abstract.c` has one `%.200s`; `pre` and `post`
are the text around it. -/
def typeError {α : Type} (pre post : String) (o : Val) : M α := do
  let w ← getW
  typeErr (pre ++ trunc 200 (typeName w o) ++ post)

/-- `null_error()`, `Objects/abstract.c:31-39`: with no exception set, the `SystemError`
`null argument to internal routine`; otherwise the pending exception stays and the caller returns
`NULL`, which is raising it. -/
def nullError {α : Type} (pending : Option PyErr) : M α :=
  match pending with
  | some e => raise e
  | none => systemErr "null argument to internal routine"

/-- `PyErr_FormatUnraisable(msg)`, `Python/errors.c`: the pending exception goes to
`sys.unraisablehook` with `msg` and is cleared. A model gap or fuel exhaustion is not an
exception and ends everything. -/
def formatUnraisable (e : PyErr) (msg : String) : M Unit := do
  match e with
  | .exc c _ _ =>
    let w ← getW
    logEvent s!"unraisable {tpName w c}: {msg}"
  | e => raise e

/-- `PyObject_Type`, `Objects/abstract.c:44-54`. -/
def pyObjectTypeC (pending : Option PyErr) (o : Option Val) : M Val := do
  match o with
  | none => nullError pending
  | some v =>
    let w ← getW
    pure (.obj (typeOf w v))

/-! ## `PyUnicode_FromString` -/

/-- The strict branch of `unicode_decode_utf8`, `Objects/unicodeobject.c:5310-5399` with `unicode_decode_utf8_impl`, `:5187-5306`, over the
reviewed `utf8_decode` step (`UnicodeObj.utf8Step`, `Objects/stringlib/codecs.h:22-252`):
characters until the first error, which is `(start, end, reason)` as `make_decode_exception`
receives them. `len` is the length of the whole input; `fuel` bounds the loop (each step consumes
at least one byte, so `len + 1` suffices). `none` is fuel exhaustion. -/
def utf8StrictLoop (len : Nat) : Nat → Nat → List Nat → List Char →
    Option (Except (Nat × Nat × String) (List Char))
  | 0, _, _, _ => none
  | _ + 1, _, [], out => some (.ok out)
  | fuel + 1, pos, rest@(_ :: _), out =>
    match UnicodeObj.utf8Step rest with
    | .char c n => utf8StrictLoop len fuel (pos + n) (rest.drop n) (out ++ [Char.ofNat c])
    | .stop => some (.error (pos, len, "unexpected end of data"))
    | .err 1 => some (.error (pos, pos + 1, "invalid start byte"))
    | .err code => some (.error (pos, pos + code - 1, "invalid continuation byte"))

/-- `PyUnicode_FromString(u)`, `Objects/unicodeobject.c:2043-2051`: the `OverflowError` for a
length above `PY_SSIZE_T_MAX`, then `PyUnicode_DecodeUTF8Stateful(u, size, NULL, NULL)`. With
`errors == NULL` the first malformed sequence builds the exception
(`PyUnicodeDecodeError_Create("utf-8", u, size, start, end, reason)`) and the `strict` handler
raises it. -/
def unicodeFromString (rt : Rt) (u : List Nat) : M Val :=
  if (u.length : Int) > PyLean.ssizeMax then overflowErr "input too long" else
  match utf8StrictLoop u.length (u.length + 1) 0 u [] with
  | none => raise .fuel
  | some (.ok cs) => pure (.str (String.ofList cs))
  | some (.error (s, e, r)) => do
    let x ← pyUnicodeDecodeErrorCreate rt "utf-8" u s e r
    let w ← getW
    raise (.exc (typeOf w x) "" (some x))

/-! ## Mapping protocol -/

/-- `PyMapping_Check`, `Objects/abstract.c:2269-2273`, on a non-`NULL` object: `tp_as_mapping`
with `mp_subscript`. -/
def pyMappingCheckC (w : World) (o : Option Val) : Bool :=
  match o with
  | none => false
  | some v => (slotIn w v .mp_subscript).isSome

/-- `PyAnyDict_CheckExact`, `Include/cpython/dictobject.h:40-41`. -/
def anyDictCheckExact (w : World) (o : Val) : Bool :=
  typeOf w o == B.dict || typeOf w o == B.frozendict

/-- `_PyObject_HashFast(key)` and, on failure, `dict_unhashable_type(op, key)`,
`Objects/dictobject.c:2442-2460`: an exception whose type is exactly `TypeError` is replaced by
`cannot use '%T' as a dict key (%S)` (`frozendict key` for a `frozendict`); any other propagates. -/
def anyDictHashKey (rt : Rt) (frozen : Bool) (key : Val) : M Int := do
  tryM (rt.hash key) fun e => do
    let w ← getW
    match e with
    | .exc c m v =>
      if c == B.TypeError then
        let t ← match v with
          | some x => rt.str x
          | none => pure m
        let kind := if frozen then "frozendict" else "dict"
        typeErr s!"cannot use '{typeFQN w (typeOf w key)}' as a {kind} key ({t})"
      else raise e
    | _ => raise e

/-- `PyDict_GetItemRef(op, key, &result)`, `Objects/dictobject.c:2565-2581`, on a `dict` or
`frozendict` at `a` (the `PyAnyDict_Check` refusal cannot happen from `PyMapping_*`): the hash,
then `_Py_dict_lookup` (`dictProbe`, which calls `__eq__`), `none` for a missing key. -/
def dictGetItemRef (rt : Rt) (a : Addr) (frozen : Bool) (key : Val) : M (Option Val) := do
  let h ← anyDictHashKey rt frozen key
  match ← dictProbe rt a key h iterFuel 0 with
  | some i =>
    let w ← getW
    pure (((dictEntries w a)[i]?).map (·.2))
  | none => pure none

/-- `PyMapping_GetOptionalItem(obj, key, &result)`, `Objects/abstract.c:209-225`: an exact `dict`
or `frozendict` goes to `PyDict_GetItemRef`, where every exception propagates; anything else is
`PyObject_GetItem`, a `KeyError` (or subclass) from it is cleared into "missing" (`none`), any
other exception propagates. `some v` is `1` with `*result = v`. -/
def pyMappingGetOptionalItemC (rt : Rt) (obj key : Val) : M (Option Val) := do
  let w ← getW
  if anyDictCheckExact w obj then
    match obj with
    | .obj a => dictGetItemRef rt a (typeOf w obj == B.frozendict) key
    | _ => gap%
  else
    catchMatch B.KeyError (some <$> pyGetItem rt obj key) (pure none)

/-- `PyMapping_GetItemString(o, key)`, `Objects/abstract.c:2308-2322`. -/
def pyMappingGetItemStringC (rt : Rt) (pending : Option PyErr) (o : Val)
    (key : Option (List Nat)) : M Val := do
  match key with
  | none => nullError pending
  | some k =>
    let okey ← unicodeFromString rt k
    pyGetItem rt o okey

/-- `PyMapping_GetOptionalItemString(obj, key, &result)`, `Objects/abstract.c:2325-2340`. -/
def pyMappingGetOptionalItemStringC (rt : Rt) (pending : Option PyErr) (obj : Val)
    (key : Option (List Nat)) : M (Option Val) := do
  match key with
  | none => nullError pending
  | some k =>
    let okey ← unicodeFromString rt k
    pyMappingGetOptionalItemC rt obj okey

/-- `PyMapping_SetItemString(o, key, value)`, `Objects/abstract.c:2343-2359`, with a non-`NULL`
`value` (a `NULL` value is `PyObject_SetItem`'s own `null_error`, out of scope as there). -/
def pyMappingSetItemStringC (rt : Rt) (pending : Option PyErr) (o : Val)
    (key : Option (List Nat)) (value : Val) : M Unit := do
  match key with
  | none => nullError pending
  | some k =>
    let okey ← unicodeFromString rt k
    pySetItem rt o okey (some value)

/-- `PyObject_DelItemString(o, key)`, `Objects/abstract.c:304-319`. -/
def pyDelItemStringC (rt : Rt) (pending : Option PyErr) (o : Option Val)
    (key : Option (List Nat)) : M Unit := do
  match o, key with
  | some ov, some k =>
    let okey ← unicodeFromString rt k
    pySetItem rt ov okey none
  | _, _ => nullError pending

/-- `PyMapping_HasKeyWithError(obj, key)`, `Objects/abstract.c:2371-2377`: the return code of
`PyMapping_GetOptionalItem`, `1` present, `0` missing, `-1` (raise) on error. -/
def pyMappingHasKeyWithErrorC (rt : Rt) (obj key : Val) : M Bool := do
  let r ← pyMappingGetOptionalItemC rt obj key
  pure r.isSome

/-- `PyMapping_HasKeyStringWithError(obj, key)`, `Objects/abstract.c:2362-2368`. -/
def pyMappingHasKeyStringWithErrorC (rt : Rt) (pending : Option PyErr) (obj : Val)
    (key : Option (List Nat)) : M Bool := do
  let r ← pyMappingGetOptionalItemStringC rt pending obj key
  pure r.isSome

/-- The message `PyMapping_HasKeyString` reports, `Objects/abstract.c:2394-2397`. -/
def hasKeyStringMsg : String :=
  "Exception ignored in PyMapping_HasKeyString(); consider using " ++
  "PyMapping_HasKeyStringWithError(), " ++
  "PyMapping_GetOptionalItemString() or PyMapping_GetItemString()"

/-- The message `PyMapping_HasKey` reports, `Objects/abstract.c:2419-2422`. -/
def hasKeyMsg : String :=
  "Exception ignored in PyMapping_HasKey(); consider using " ++
  "PyMapping_HasKeyWithError(), " ++
  "PyMapping_GetOptionalItem() or PyObject_GetItem()"

/-- `rc < 0` of the two `PyMapping_HasKey*` functions: the exception goes to
`PyErr_FormatUnraisable(msg)` and the result is `0`. -/
def unraisableFalse (msg : String) (x : M Bool) : M Bool :=
  tryM x fun e => do
    formatUnraisable e msg
    pure false

/-- `PyMapping_HasKeyString(obj, key)`, `Objects/abstract.c:2380-2402`: `NULL` `obj` is
`null_error`, otherwise `PyMapping_GetOptionalItemString`; any exception is reported as
unraisable and gives `0`. -/
def pyMappingHasKeyStringC (rt : Rt) (pending : Option PyErr) (obj : Option Val)
    (key : Option (List Nat)) : M Bool :=
  unraisableFalse hasKeyStringMsg (do
    match obj with
    | none => nullError pending
    | some o =>
      let r ← pyMappingGetOptionalItemStringC rt pending o key
      pure r.isSome)

/-- `PyMapping_HasKey(obj, key)`, `Objects/abstract.c:2405-2427`. -/
def pyMappingHasKeyC (rt : Rt) (pending : Option PyErr) (obj key : Option Val) : M Bool :=
  unraisableFalse hasKeyMsg (do
    match obj, key with
    | some o, some k =>
      let r ← pyMappingGetOptionalItemC rt o k
      pure r.isSome
    | _, _ => nullError pending)

/-- `PyObject_CallMethodNoArgs(o, name)`, `Include/cpython/abstract.h:61-66`:
`PyObject_VectorcallMethod`, `Objects/call.c:887-934`, over `_PyObject_GetMethod` (`pyGetMethod`):
an unbound method descriptor gets `o` as its first argument, anything else is called with none. -/
def callMethodNoArgs (rt : Rt) (o : Val) (n : Name) : M Val := do
  let (m, unbound) ← pyGetMethod rt o n
  if unbound then rt.call m [o] [] else rt.call m [] []

/-- `PySequence_List(v)` on a non-`NULL` `v`, `Objects/abstract.c:2088-2100` (`:2081-2101`): a new empty list
(`PyList_New(0)`), then `_PyList_Extend(result, v)`, which is `_list_extend`
(`Objects/listobject.c:1554-1557`, `listExtend`); on failure the new list is dropped. -/
def pySequenceListObj (rt : Rt) (v : Val) : M Val := do
  let r ← alloc B.list (.list [])
  match r with
  | .obj a =>
    listExtend rt r a v
    pure r
  | _ => gap%

/-- `PySequence_List`, `Objects/abstract.c:2081-2101`. -/
def pySequenceListC (rt : Rt) (pending : Option PyErr) (v : Option Val) : M Val := do
  match v with
  | none => nullError pending
  | some x => pySequenceListObj rt x

/-- `method_output_as_list(o, meth)`, `Objects/abstract.c:2433-2457`: call `o.meth()`; its error
propagates and an exact list is returned as it is; otherwise `PyObject_GetIter` of the result,
where a `TypeError` (or subclass) becomes `%T.%U() must return an iterable, not %T` (the types read
after `GetIter` ran) and any other error propagates; then `PySequence_List` of the iterator. -/
def methodOutputAsListC (rt : Rt) (o : Val) (meth : Name) : M Val := do
  let out ← callMethodNoArgs rt o meth
  let w ← getW
  if typeOf w out == B.list then pure out
  else
    let it ← tryM (rt.getIter out) fun e => do
      let w ← getW
      if excMatches w e B.TypeError then
        typeErr s!"{objFQN w o}.{meth}() must return an iterable, not {objFQN w out}"
      else raise e
    pySequenceListObj rt it

/-- The three `PyDict_Keys`/`PyDict_Values`/`PyDict_Items` of an exact `dict` or `frozendict`
(`keys_lock_held` etc., `Objects/dictobject.c:3812-3970`): a new list built from the entries with
no Python code run. -/
inductive DictView where
  | keys | values | items
  deriving DecidableEq, Repr

/-- The method `method_output_as_list` calls for each view. -/
def DictView.meth : DictView → Name
  | .keys => "keys"
  | .values => "values"
  | .items => "items"

/-- One list item of each view. -/
def DictView.item : DictView → Val × Val → Val
  | .keys, (k, _) => k
  | .values, (_, v) => v
  | .items, (k, v) => .tuple [k, v]

/-- `PyMapping_Keys`, `PyMapping_Values`, `PyMapping_Items`, `Objects/abstract.c:2460-2493`:
`NULL` is `null_error`; an exact `dict` or `frozendict` is `PyDict_Keys` (etc.); anything else is
`method_output_as_list(o, "keys")` (etc.). -/
def pyMappingViewC (rt : Rt) (view : DictView) (pending : Option PyErr) (o : Option Val) :
    M Val := do
  match o with
  | none => nullError pending
  | some v =>
    let w ← getW
    if anyDictCheckExact w v then
      alloc B.list (.list (((anyDictOf w v).getD []).map view.item))
    else methodOutputAsListC rt v view.meth

/-! ## Sequences -/

/-- `PySequence_Fast(v, m)`, `Objects/abstract.c:2104-2129`: an exact list or tuple is returned as
it is (`Py_NewRef`); otherwise `PyObject_GetIter`, where a `TypeError` (or subclass) is replaced by
`_PyErr_SetString(TypeError, m)` and any other error propagates; then `PySequence_List` of the
iterator. `m` is the message text: `_PyErr_SetString` decodes it with `PyUnicode_FromString`
while the `TypeError` is still set, so a message that is not UTF-8 is a caller error (CPython then
raises a `SystemError` from the call that builds the `UnicodeDecodeError`); it is out of scope. -/
def pySequenceFastC (rt : Rt) (pending : Option PyErr) (v : Option Val) (m : String) :
    M Val := do
  match v with
  | none => nullError pending
  | some x =>
    let w ← getW
    if typeOf w x == B.list || typeOf w x == B.tuple then pure x
    else
      let it ← tryM (rt.getIter x) fun e => do
        let w ← getW
        if excMatches w e B.TypeError then typeErr m else raise e
      pySequenceListObj rt it

/-! ## `PyIter_Send` -/

/-- `PySendResult` without `PYGEN_ERROR`, which is an exception: `PYGEN_RETURN` with the return
value, `PYGEN_NEXT` with the yielded value. -/
inductive SendResult where
  | ret (v : Val)
  | next (v : Val)
  deriving Repr, Inhabited

/-- The `am_send` slot of a type, as a function of `(iter, arg)`. No type of this model has one:
`am_send` is not a `slotdefs` slot (a class cannot define it), and the builtins that fill it
(generators, coroutines, `async_generator_asend`, `_asyncio` futures) are outside the model. It is
a parameter, so the theorems hold for every `am_send`. -/
abbrev AmSend := Addr → Option (Val → Val → M SendResult)

/-- `_PyGen_FetchStopIterationValue(&result)`, `Objects/genobject.c:811-826`, after a `NULL`
result: a `StopIteration` (or subclass) is cleared and its C `value` field returned (`NULL` reads
as `None`); `NULL` with no exception is `None`; any other exception stays (`-1`). A `StopIteration`
set from C with a message and no object is normalised to `StopIteration(msg)`, whose `value` is
the message. -/
def fetchStopIterationValue (e : Option PyErr) : M Val := do
  match e with
  | none => pure .none
  | some e =>
    let w ← getW
    if excMatches w e B.StopIteration then
      match e with
      | .exc _ _ (some x) => pure ((memGet (excDataOf w x) "value").getD .none)
      | .exc _ m none => pure (.str m)
      | e => raise e
    else raise e

/-- The end of `PyIter_Send` after the fallback call (`Objects/abstract.c:2946-2952`): a result
is `PYGEN_NEXT`; `NULL` goes through `_PyGen_FetchStopIterationValue`, whose `0` is
`PYGEN_RETURN` and whose `-1` (any other exception) is `PYGEN_ERROR`. -/
def sendTail (call : M (Option Val)) : M SendResult := do
  let r ← tryM (do let r ← call; pure (Sum.inl r)) fun e => pure (Sum.inr e)
  match r with
  | .inl (some v) => pure (.next v)
  | .inl none => .ret <$> fetchStopIterationValue none
  | .inr e => .ret <$> fetchStopIterationValue (some e)

/-- `PyIter_Send(iter, arg, &result)`, `Objects/abstract.c:2931-2953`: a type with `am_send`
answers alone (its `PYGEN_ERROR` is an exception); otherwise `tp_iternext(iter)` when `arg` is
`None` and `PyIter_Check(iter)`, else `iter.send(arg)` (`PyObject_CallMethodOneArg`); a result is
`PYGEN_NEXT`, and `NULL` goes through `_PyGen_FetchStopIterationValue`. -/
def pyIterSendC (rt : Rt) (amSend : AmSend) (iter arg : Val) : M SendResult := do
  let w ← getW
  let t := typeOf w iter
  match (if hasGroup w t .async then amSend t else none) with
  | some f => f iter arg
  | none =>
    let call : M (Option Val) :=
      if arg.is .none && pyIterCheck w iter then
        match slotOf w t .tp_iternext with
        | some f => callIterNext rt f iter
        | none => gap%
      else do
        let (m, unbound) ← pyGetMethod rt iter "send"
        let r ← if unbound then rt.call m [iter, arg] [] else rt.call m [arg] []
        pure (some r)
    sendTail call

/-! ## The buffer test functions, `Objects/abstract.c:322-373` -/

/-- `PyObject_CheckBuffer(obj)`, `Objects/abstract.c:324-328`: `1` iff the type has
`tp_as_buffer` with a `bf_getbuffer`; nothing is called. A class gets `bf_getbuffer` from a
`__buffer__` in its MRO (`slot_bf_getbuffer`), read through the type, not the instance. -/
def pyObjectCheckBufferC (w : World) (o : Val) : Bool :=
  (slotIn w o .bf_getbuffer).isSome

/-- `PyObject_CheckReadBuffer(obj)`, `Objects/abstract.c:341-355`: no `bf_getbuffer` is `0`;
otherwise `bf_getbuffer(obj, &view, PyBUF_SIMPLE)`, whose failure is cleared (`PyErr_Clear`, any
exception) into `0`; on success `PyBuffer_Release(&view)` and `1`. -/
def pyObjectCheckReadBufferC (rt : Rt) (o : Val) : M Bool := do
  let w ← getW
  match slotIn w o .bf_getbuffer with
  | none => pure false
  | some _ =>
    let r ← tryM (some <$> pyObjectGetBuffer rt o) fun e => match e with
      | .exc _ _ _ => pure none
      | e => raise e
    match r with
    | none => pure false
    | some b =>
      pyBufferRelease rt o b
      pure true

/-- `as_read_buffer(obj, &buffer, &buffer_len)`, `Objects/abstract.c:358-373`, the body of
`PyObject_AsCharBuffer` and `PyObject_AsReadBuffer`: a `NULL` object or out-pointer (`outsNull`)
is `null_error`; then `PyObject_GetBuffer(obj, &view, PyBUF_SIMPLE)`, whose error propagates;
`buffer_len` is `view.len` (the result here; `buffer` is the address, not modelled), and the view
is released before returning `0`. -/
def asReadBufferC (rt : Rt) (pending : Option PyErr) (o : Option Val) (outsNull : Bool) :
    M Nat := do
  match o with
  | none => nullError pending
  | some v =>
    if outsNull then nullError pending
    else
      let b ← pyObjectGetBuffer rt v
      pyBufferRelease rt v b
      pure b.data.length

end PyLean.TypeObj
