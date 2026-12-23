import PyLean.UnicodeObj.CapiWide

/-!
`str(...)` construction, Objects/unicodeobject.c (CPython 3.15.2): `unicode_new_impl`
(:13893-13913) behind its Argument Clinic wrapper `unicode_new`
(Objects/clinic/unicodeobject.c.h:1829-1918), `arg_as_utf8` (:13915-13925), the vectorcall
`unicode_vectorcall` (:13927-13972) that `str(...)` takes for the exact type, and
`unicode_subtype_new` (:13974-14049), which copies the result into a subclass instance.

Objects are modelled by what these functions read of them:
* an exact `str` by its code points;
* any other object by its type's `tp_name` and fully qualified name (`%T`,
  `_PyType_GetFullyQualifiedName`), whether it is `None`, whether it is a `str` (a subclass
  instance: `PyUnicode_Check`) and its text, and the outcome of its `tp_str` slot (a user
  `__str__`, or `unicode_str`'s copy for a `str` subclass that does not override it): an exception,
  or the object returned, which may be a `str` of any class or anything else. That outcome is an
  arbitrary `Py` value, so the theorems hold for a `__str__` that raises or re-enters.
* `PyUnicode_FromEncodedObject` (:3467-3517, modelled in `EncApi.lean` with the codec registry) is
  the parameter `fromEnc`: these functions only decide whether to call it and with which C strings,
  so the theorems hold for every decoder.

Identity is tracked: a result is the argument itself, the object `tp_str` returned, the empty
singleton, or a new object (`Src`).

Scope: `PyErr_CheckSignals` and the recursion guard of `PyObject_Str` (object.c:804-805, :824-826)
are not modelled (a signal handler or a C stack limit); allocator refusals are the oracle `Alloc`
(`MemoryError`); the keyword path of the clinic parser (`_PyArg_UnpackKeywords` with keywords,
Python/getargs.c:2518-2695) is the parameter `kwPath`, so a call with keywords is stated as its two
allocations (`PyTuple_FromArray`, with its size check and its empty singleton, and `_PyStack_AsDict`)
and then "`unicode_vectorcall` hands it to `unicode_new`"; keyword names are exact `str`.
-/

namespace PyLean.UnicodeObj.CtorNew

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiWide

/-- A type as messages print it: `tp_name` and the fully qualified name of `%T`. -/
structure Ty where
  tpName : String
  fq : String
  deriving Repr, DecidableEq

/-- Where a result object comes from: the argument itself, the object `tp_str` returned, the empty
singleton, the static LATIN1 singleton of the result's one code point (`LATIN1(ch)`,
unicodeobject.c:184, the object `chr(ch)` returns for `ch < 256`), or a new object. -/
inductive Src where
  | arg | ret | empty | latin1 | new
  deriving Repr, DecidableEq

/-- A result: its text, its class (`none`: exact `str`), and its identity. -/
structure RObj where
  val : Str
  tp : Option Ty
  src : Src
  deriving Repr, DecidableEq

/-- What `tp_str` returns: a `str` (class `tp`, `none` for exact, identity `src`), or an object of
another type. -/
inductive StrRet where
  | str (s : Str) (tp : Option Ty) (src : Src)
  | nonStr (tp : Ty)
  deriving Repr, DecidableEq

/-- An argument. -/
inductive CObj where
  /-- An exact `str`. -/
  | str (s : Str)
  /-- An instance of a `str` subclass, with its `tp_str` outcome. -/
  | sub (s : Str) (tp : Ty) (strSlot : Py StrRet)
  /-- `None`. -/
  | none
  /-- Anything else, with its `tp_str` outcome and the buffer it exports, if any (read only by
  `PyUnicode_FromEncodedObject`). -/
  | other (tp : Ty) (strSlot : Py StrRet) (buf : Option Bytes)
  deriving Repr

def noneTy : Ty := { tpName := "NoneType", fq := "NoneType" }

def CObj.ty : CObj → Ty
  | .str _ => { tpName := "str", fq := "str" }
  | .sub _ tp _ => tp
  | .none => noneTy
  | .other tp _ _ => tp

/-- The allocations of these functions that an allocator can refuse (`MemoryError`), as explicit
inputs: `tuple n` refuses the `n`-item tuple of `PyTuple_FromArray` (:13936, `tuple_alloc`,
tupleobject.c:36-62: an empty free list for that size and a refused `PyObject_GC_NewVar`), `dict n`
refuses the dictionary `_PyStack_AsDict` builds for `n` keyword names (:13940, `_PyDict_FromItems`,
dictobject.c:2341-2377: the presized dict and its keys), `tpAlloc` refuses `type->tp_alloc`
(:13986) and `malloc n` the `PyMem_Malloc(n)` of the copy (:14027). -/
structure Alloc where
  tuple : Nat → Bool
  dict : Nat → Bool
  tpAlloc : Bool
  malloc : Nat → Bool

def memoryErr : PyExc := .named "MemoryError" ""

/-- `_PyUnicode_GetEmpty()`, the empty singleton. -/
def emptyObj : RObj := ⟨[], none, .empty⟩

/-- `PyObject_Str(v)`, Objects/object.c:800-841: an exact `str` is returned itself (:808-810);
otherwise `tp_str` (:827, every type has one, `object.__str__` included, so :811-812 is not
reached for these objects), its exception passed on (:830-832), a non-`str` refused with
`"%T.__str__() must return a str, not %T"` (:833-838). -/
def pyObjectStr (v : CObj) : Py RObj :=
  let call (r : Py StrRet) : Py RObj :=
    match r with
    | .error e => .error e
    | .ok (.str s tp src) => .ok ⟨s, tp, src⟩
    | .ok (.nonStr t) => .error (.typeError s!"{v.ty.fq}.__str__() must return a str, not {t.fq}")
  match v with
  | .str s => .ok ⟨s, none, .arg⟩
  | .sub _ _ slot => call slot
  | .none => .ok ⟨lit "None", none, .new⟩
  | .other _ slot _ => call slot

/-- `PyUnicode_Check(obj)` and the text. -/
def CObj.asStr : CObj → Option Str
  | .str s => some s
  | .sub s _ _ => some s
  | _ => Option.none

/-- `_PyUnicode_AsUTF8NoNUL(obj)` (:4193-4203) on a `str`: `CapiWide.asUtf8NoNUL`, the UTF-8 bytes
(`UnicodeEncodeError` for a surrogate) and `ValueError('embedded null character')`. -/
def noNul (s : Str) : Py Bytes := (asUtf8NoNUL (.str s false)).1

/-- `arg_as_utf8(obj, name)`, :13915-13925. -/
def argAsUtf8 (obj : CObj) (name : String) : Py Bytes :=
  match obj.asStr with
  | Option.none => .error (.typeError s!"str() argument '{name}' must be str, not {obj.ty.fq}")
  | some s => noNul s

/-! ## `unicode_subtype_new`, :13974-14049 -/

/-- `PyUnicode_KIND` of a `str` in canonical form, as bytes per character (`char_size`,
:14008-14021). -/
def charSize (s : Str) : Nat := (canonicalKind s).width

/-- `unicode_subtype_new(type, unicode)`, :13974-14049: `tp_alloc` (:13986-13989); the length
check `length > PY_SSIZE_T_MAX / char_size - 1` (:14023-14026); `PyMem_Malloc((length + 1) *
char_size)` (:14027-14031); the copy of the units (:14039). The result is a new instance of
`type` with the same text. -/
def subtypeNew (A : Alloc) (type : Ty) (u : RObj) : Py RObj :=
  if A.tpAlloc then .error memoryErr
  else
    let length := u.val.length
    let cs := charSize u.val
    if (length : Int) > ssizeMax / cs - 1 then .error memoryErr
    else if A.malloc ((length + 1) * cs) then .error memoryErr
    else .ok ⟨u.val, some type, .new⟩

/-! ## `unicode_new_impl`, :13893-13913 -/

/-- `if (unicode != NULL && type != &PyUnicode_Type) Py_SETREF(unicode, unicode_subtype_new(type,
unicode));`, :13909-13911. -/
def newFinish (A : Alloc) (type : Option Ty) (unicode : Py RObj) : Py RObj :=
  match unicode, type with
  | .ok u, some t => subtypeNew A t u
  | r, _ => r

/-- `unicode_new_impl(type, x, encoding, errors)`, :13893-13913. `type` is `none` for `str` itself
(`type == &PyUnicode_Type`), `some t` for a subclass; `encoding`/`errors` are the C strings the
clinic wrapper made (`none`: NULL). -/
def unicodeNewImpl (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (type : Option Ty) (x : Option CObj) (encoding errors : Option Bytes) : Py RObj :=
  let unicode : Py RObj :=
    match x with
    | Option.none => .ok emptyObj                                  -- :13899-13901
    | some x =>
      if encoding.isNone && errors.isNone then pyObjectStr x       -- :13902-13904
      else fromEnc x encoding errors                               -- :13905-13907
  newFinish A type unicode                                         -- :13909-13911

/-! ## The clinic wrapper `unicode_new`, Objects/clinic/unicodeobject.c.h:1829-1918 -/

/-- `_PyArg_BadArgument("str", displayname, "str", arg)`, Python/getargs.c:662-670. -/
def badArgument (display : String) (arg : CObj) : PyExc :=
  .typeError s!"str() {display} must be str, not {match arg with | .none => "None" | a => tpCutS 50 a.ty.tpName}"

/-- The conversion of one `str` argument, clinic :1882-1899 and :1900-1912. -/
def clinicStr (display : String) (arg : CObj) : Py Bytes :=
  match arg.asStr with
  | Option.none => .error (badArgument display arg)
  | some s => noNul s

/-- `unicode_new(type, args, kwargs)` with no keyword (`kwargs` NULL or empty): the
`_PyArg_UnpackKeywords` fast path for 0 to 3 arguments (pycore_modsupport.h:87-92,
getargs.c:2568-2571), its `"%.200s%s takes at most %d %sargument%s (%zd given)"` refusal above 3
(getargs.c:2572-2584), then the converters in order and `unicode_new_impl`. -/
def unicodeNewPos (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (type : Option Ty) (args : List CObj) : Py RObj :=
  if args.length > 3 then
    .error (.typeError s!"str() takes at most 3 arguments ({args.length} given)")
  else
    match args with
    | [] => unicodeNewImpl A fromEnc type Option.none Option.none Option.none
    | [x] => unicodeNewImpl A fromEnc type (some x) Option.none Option.none
    | [x, e] => do
      let enc ← clinicStr "argument 'encoding'" e
      unicodeNewImpl A fromEnc type (some x) (some enc) Option.none
    | x :: e :: r :: _ => do
      let enc ← clinicStr "argument 'encoding'" e
      let err ← clinicStr "argument 'errors'" r
      unicodeNewImpl A fromEnc type (some x) (some enc) (some err)

/-! ## `unicode_vectorcall`, :13927-13972 -/

/-- `sizeof(PyTupleObject) - sizeof(PyObject *)`, the header of a tuple before its items
(Include/cpython/tupleobject.h:5-13: `PyObject_VAR_HEAD`, `ob_hash`; `tuple.__basicsize__` is 32 on
3.15.2). -/
def tupleHeader : Int := 32

/-- `PyTuple_FromArray(args, n)`, tupleobject.c:445-469: the empty-tuple singleton for `n == 0`
(:448-450), which cannot fail; otherwise `tuple_alloc(n)` (:452-455, tupleobject.c:36-62): the free
list for `n <= PyTuple_MAXSAVESIZE` (20, :45-51), the overflow check `n > (PY_SSIZE_T_MAX -
(sizeof(PyTupleObject) - sizeof(PyObject *))) / sizeof(PyObject *)` (`PyErr_NoMemory`, :53-56;
it cannot fire for `n <= 20`, so its place after the free list does not matter), then
`PyObject_GC_NewVar` (:57), the oracle `A.tuple n`. The items are copied with new references
(:456-467), which cannot fail. -/
def tupleFromArray (A : Alloc) (n : Nat) : Py Unit :=
  if n = 0 then .ok ()
  else if (n : Int) > (ssizeMax - tupleHeader) / 8 then .error memoryErr
  else if A.tuple n then .error memoryErr
  else .ok ()

/-- `_PyStack_AsDict(args + nargs, kwnames)`, Objects/call.c:986-995: `_PyDict_FromItems` over the
`nkwargs` names and values (dictobject.c:2341-2377): `dict_new_presized(nkwargs)` (:2357-2360,
capped at 2**17 slots, :2322-2324, so no size check can fire), then `setitem_lock_held` per name
(:2365-2374). The names are exact `str` (scope: a `str`-subclass keyword name, possible through
`**{S('object'): x}`, has its own `__hash__`/`__eq__`, which `setitem` would call; such names are
not modelled), whose hash and comparison cannot fail, so every failure is an allocation, the oracle
`A.dict nkwargs`. -/
def stackAsDict (A : Alloc) (nkw : Nat) : Py Unit :=
  if A.dict nkw then .error memoryErr else .ok ()

/-- `unicode_vectorcall(type, args, nargsf, kwnames)` for `type == &PyUnicode_Type` (the assert of
:13931): with keywords (:13934), the positional tuple (:13936-13939) and the keyword dict
(:13940-13944), each failure returned as it is, then `unicode_new` (:13945, `kwPath`); otherwise
`_PyArg_CheckPositional("str", nargs, 0, 3)` (:13950-13952, getargs.c:2835-2877), then 0, 1, 2 or
3 arguments (:13953-13971). -/
def unicodeVectorcall (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (kwPath : List CObj → List (Str × CObj) → Py RObj) (args : List CObj) (kw : List (Str × CObj)) :
    Py RObj :=
  if kw.length ≠ 0 then
    match tupleFromArray A args.length with
    | .error e => .error e
    | .ok () =>
      match stackAsDict A kw.length with
      | .error e => .error e
      | .ok () => kwPath args kw
  else if args.length > 3 then
    .error (.typeError s!"str expected at most 3 arguments, got {args.length}")
  else
    match args with
    | [] => .ok emptyObj
    | [x] => pyObjectStr x
    | [x, e] => do
      let enc ← argAsUtf8 e "encoding"
      fromEnc x (some enc) Option.none
    | x :: e :: r :: _ => do
      let enc ← argAsUtf8 e "encoding"
      let err ← argAsUtf8 r "errors"
      fromEnc x (some enc) (some err)

/-! ## Properties -/

/-- The documented meaning of `str(object='', encoding=..., errors=...)` (Doc/library/stdtypes.rst,
"str"): no argument is `''`; one is `object.__str__()` through `PyObject_Str`, the argument itself
for an exact `str`; with an encoding or errors, the object is decoded (`fromEnc`); for a subclass
`type`, that `str` is copied into a new instance of `type` with the same text, refused only by the
allocator (`tp_alloc`, `PyMem_Malloc`) or by a length above `PY_SSIZE_T_MAX / char_size - 1`. -/
def newSpec (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (type : Option Ty) (x : Option CObj) (encoding errors : Option Bytes) : Py RObj :=
  let base : Py RObj :=
    match x, encoding, errors with
    | Option.none, _, _ => .ok emptyObj
    | some x, Option.none, Option.none => pyObjectStr x
    | some x, e, r => fromEnc x e r
  match type with
  | Option.none => base
  | some t =>
    match base with
    | .error e => .error e
    | .ok u =>
      if A.tpAlloc then .error memoryErr
      else if (u.val.length : Int) > ssizeMax / charSize u.val - 1 then .error memoryErr
      else if A.malloc ((u.val.length + 1) * charSize u.val) then .error memoryErr
      else .ok ⟨u.val, some t, .new⟩

/-- `unicode_new_impl` and `unicode_subtype_new`, for every allocator, decoder, type, argument
(any `tp_str` outcome) and C strings: the result is `newSpec`; in particular `str(s)` is `s`
itself for an exact `str`, `str(x)` for a `__str__` returning a `str` subclass instance is that
instance (only `PyUnicode_Check`), a `__str__` returning a non-`str` is the `%T` `TypeError`, and a
subclass instance never shares identity with its source. -/
def NewImplExact : Prop :=
  ∀ (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj) (type : Option Ty)
    (x : Option CObj) (encoding errors : Option Bytes),
    unicodeNewImpl A fromEnc type x encoding errors = newSpec A fromEnc type x encoding errors

theorem newFinish_eq (A : Alloc) (type : Option Ty) (r : Py RObj) :
    newFinish A type r = match type with
      | Option.none => r
      | some t => match r with
        | .error e => .error e
        | .ok u => subtypeNew A t u := by
  cases r <;> cases type <;> rfl

@[simp] theorem newFinish_none (A : Alloc) (r : Py RObj) : newFinish A Option.none r = r := by
  cases r <;> rfl

theorem newImplExact_proven : NewImplExact := by
  intro A fromEnc type x encoding errors
  unfold unicodeNewImpl
  rw [newFinish_eq]
  unfold newSpec subtypeNew
  cases x <;> cases encoding <;> cases errors <;> cases type <;> simp

/-- The twin, as one might expect it: `str(*args)` through `unicode_vectorcall` gives what
`str.__new__(str, *args)` (the clinic wrapper and `unicode_new_impl`) gives, exception text
included, for every positional argument list. -/
def VectorcallMatchesNew : Prop :=
  ∀ (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (kwPath : List CObj → List (Str × CObj) → Py RObj) (args : List CObj),
    unicodeVectorcall A fromEnc kwPath args [] = unicodeNewPos A fromEnc Option.none args

/-- `str(b'x', None)` raises `"str() argument 'encoding' must be str, not NoneType"` through the
vectorcall and `"... not None"` through `str.__new__`; and four arguments give
`"str expected at most 3 arguments, got 4"` against `"str() takes at most 3 arguments (4 given)"`. -/
theorem vectorcallMatchesNew_refuted : ¬ VectorcallMatchesNew := by
  intro h
  have := h ⟨fun _ => false, fun _ => false, false, fun _ => false⟩ (fun _ _ _ => .ok emptyObj) (fun _ _ => .ok emptyObj)
    [.other ⟨"bytes", "bytes"⟩ (.ok (.str (lit "b'x'") Option.none .new)) (some (lit "x")), .none]
  simp [unicodeVectorcall, unicodeNewPos, argAsUtf8, clinicStr, badArgument, CObj.asStr, CObj.ty,
    noneTy, bind, Except.bind] at this
  exact absurd this (by decide)

/-- Same outcome class. -/
def sameUpToTypeErrorText : Py RObj → Py RObj → Prop
  | .ok a, .ok b => a = b
  | .error (.typeError _), .error (.typeError _) => True
  | .error e, .error f => e = f
  | _, _ => False

/-- The twin, narrowed to what holds: for every allocator, decoder (`PyUnicode_FromEncodedObject`)
and positional argument list (any objects, any `tp_str` outcome), `unicode_vectorcall` and
`str.__new__(str, *args)` return the same object (same text, class and identity) or raise the same
exception, except that where one raises `TypeError` the other raises `TypeError` too, with
possibly different text (the arity message, and `%T` against `tp_name`/`None` for a non-`str`
encoding or errors). With keywords (exact `str` names), for every allocator: `MemoryError` when
there are positional arguments and their tuple is refused (by the allocator, or past `(PY_SSIZE_T_MAX
- 32) / 8` items), else `MemoryError` when the keyword dict is refused, else the call is handed to
`unicode_new` (`kwPath`) with the same arguments; with no positional argument the tuple is the
empty singleton and is never refused, whatever the allocator says. -/
def VectorcallTwin : Prop :=
  ∀ (A : Alloc) (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj)
    (kwPath : List CObj → List (Str × CObj) → Py RObj) (args : List CObj),
    sameUpToTypeErrorText (unicodeVectorcall A fromEnc kwPath args [])
      (unicodeNewPos A fromEnc Option.none args) ∧
    ∀ kw : List (Str × CObj), kw ≠ [] →
      unicodeVectorcall A fromEnc kwPath args kw =
        (if args ≠ [] ∧ ((args.length : Int) > (ssizeMax - 32) / 8 ∨ A.tuple args.length = true)
         then .error memoryErr
         else if A.dict kw.length = true then .error memoryErr
         else kwPath args kw) ∧
      unicodeVectorcall A fromEnc kwPath [] kw =
        (if A.dict kw.length = true then .error memoryErr else kwPath [] kw)

theorem same_refl (r : Py RObj) : sameUpToTypeErrorText r r := by
  rcases r with e | a
  · cases e <;> simp [sameUpToTypeErrorText]
  · rfl

theorem conv_same (o : CObj) (n d : String) (k : Bytes → Py RObj) :
    sameUpToTypeErrorText (argAsUtf8 o n >>= k) (clinicStr d o >>= k) := by
  unfold argAsUtf8 clinicStr
  cases o.asStr with
  | none => simp [bind, Except.bind, sameUpToTypeErrorText, badArgument]
  | some s => exact same_refl _

theorem conv2_same (o p : CObj) (k : Bytes → Bytes → Py RObj) :
    sameUpToTypeErrorText (argAsUtf8 o "encoding" >>= fun a => argAsUtf8 p "errors" >>= fun b => k a b)
      (clinicStr "argument 'encoding'" o >>= fun a => clinicStr "argument 'errors'" p >>= fun b => k a b) := by
  unfold argAsUtf8 clinicStr
  cases ho : o.asStr with
  | none => simp [bind, Except.bind, sameUpToTypeErrorText, badArgument]
  | some s =>
    simp only [bind, Except.bind]
    cases hn : noNul s with
    | error e => exact same_refl _
    | ok a =>
      simp only
      cases hp : p.asStr with
      | none => simp [sameUpToTypeErrorText, badArgument]
      | some t => exact same_refl _

theorem vectorcallTwin_proven : VectorcallTwin := by
  intro A fromEnc kwPath args
  refine ⟨?_, ?_⟩
  · unfold unicodeVectorcall unicodeNewPos
    simp only [List.length_nil, ne_eq, not_true_eq_false, ite_false]
    by_cases h3 : args.length > 3
    · simp [h3, sameUpToTypeErrorText]
    · simp only [h3, ite_false]
      match args with
      | [] => exact same_refl _
      | [x] =>
        simp only [unicodeNewImpl, Option.isNone_none, Bool.and_self, ite_true, newFinish_none]
        exact same_refl _
      | [x, e] =>
        have := conv_same e "encoding" "argument 'encoding'" (fun enc => fromEnc x (some enc) Option.none)
        simpa [unicodeNewImpl] using this
      | x :: e :: r :: rest =>
        have := conv2_same e r (fun enc err => fromEnc x (some enc) (some err))
        simpa [unicodeNewImpl] using this
  · intro kw hkw
    have hk : kw.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hkw
    refine ⟨?_, ?_⟩
    · unfold unicodeVectorcall tupleFromArray stackAsDict tupleHeader
      simp only [hk, ne_eq, not_false_eq_true, ite_true]
      by_cases h0 : args = []
      · subst h0
        cases hd : A.dict kw.length <;> simp [hd]
      · have hl : args.length ≠ 0 := by simpa [List.length_eq_zero_iff] using h0
        simp only [hl, ite_false, h0, not_false_eq_true, true_and]
        by_cases h1 : (args.length : Int) > (ssizeMax - 32) / 8
        · simp [h1]
        · cases ht : A.tuple args.length <;> cases hd : A.dict kw.length <;> simp [h1, ht, hd]
    · unfold unicodeVectorcall tupleFromArray stackAsDict
      cases hd : A.dict kw.length <;> simp [hk, hd]

/-- Wrong functions the twin rejects, as instances: a vectorcall that ignores the refusals (with
keywords and an allocator refusing everything, `str(b'x', encoding='ascii')` raises `MemoryError`,
not the decoded text); one that lets the empty positional tuple be refused (`str(object=b'x')` with
that allocator still depends only on the dict); one that reports a refused tuple as anything but
`MemoryError`. -/
theorem vectorcallTwin_wrong (kwPath : List CObj → List (Str × CObj) → Py RObj)
    (fromEnc : CObj → Option Bytes → Option Bytes → Py RObj) (x e : CObj) (v : CObj) :
    unicodeVectorcall ⟨fun _ => true, fun _ => true, true, fun _ => true⟩ fromEnc kwPath [x]
      [(lit "encoding", e)] = .error memoryErr ∧
    unicodeVectorcall ⟨fun _ => true, fun _ => false, true, fun _ => true⟩ fromEnc kwPath []
      [(lit "object", v)] = kwPath [] [(lit "object", v)] ∧
    unicodeVectorcall ⟨fun _ => true, fun _ => false, false, fun _ => false⟩ fromEnc kwPath [x]
      [(lit "encoding", e)] = .error memoryErr := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [unicodeVectorcall, tupleFromArray, stackAsDict]

end PyLean.UnicodeObj.CtorNew
