import PyLean.Pickle.PSave

/-!
`_Pickler.save_reduce` (`Lib/pickle.py:652-805`, 3.15.2) over user callbacks, as in
`PModel.lean`: objects by identity, everything user code answers (`callable`, `isinstance`,
attribute lookups, `==`, `repr`, indexing, slicing, unpacking, building the `partial`) any
action on the state, and the methods `save_reduce` calls on `self` (`save`,
`_batch_appends`, `_batch_setitems`) parameters, since a subclass may override them; each has
its own row.

Scope (stated, not proven), besides `PModel.lean`'s: `self.save` and `self.write` are not
rebound by the `callable`/`isinstance` checks that run before `save_reduce` binds them
(`:663-664`); `None` is object `0`.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- What `save_reduce` asks of `self`, the objects and Python. -/
structure REnv where
  /-- `self.save(x)` (bound at :663, called with `save_persistent_id=True`). -/
  sv : Nat → PM Unit
  /-- `callable(x)`: the type's `tp_call` slot, in the state it is read in. -/
  callable : PS → Nat → Bool
  /-- `isinstance(x, tuple)` (`PyObject_TypeCheck`, else the `__class__` lookup: user code). -/
  isTuple : Nat → PM Bool
  /-- `getattr(x, name)` (user code). -/
  ga : Nat → List Nat → PM Nat
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- `func_name == s` and its truth value (`str.__eq__`, or user code for another object). -/
  eqName : Nat → String → PM Bool
  /-- `iter(x)` for `cls, args, kwargs = args` (`UNPACK_SEQUENCE`'s generic path,
  `Python/ceval.c:2368-2427`): user code for a `tuple` subclass overriding `__iter__`. -/
  iterOf : Nat → PM Nat
  /-- `next(it)` (`PyIter_Next`): `none` when exhausted; any action (a generator runs user
  code, may raise or re-enter). -/
  nextOf : Nat → PM (Option Nat)
  /-- `PyTuple_CheckExact(x)` and `Py_SIZE(x)` (`Python/ceval.c:2415-2416`): no user code. -/
  exactTuple : Nat → Bool
  size : Nat → Nat
  /-- `repr(x)` (user code). -/
  repr : Nat → PM String
  /-- `partial(cls.__new__, cls, *args, **kwargs)`: the `__new__` lookup, the unpacking and the
  call (any action), the new object. -/
  mkPartial : Nat → Nat → Nat → PM Nat
  /-- `args[0]` and `args[1:]` (user code for a `tuple` subclass; `IndexError` on `()`). -/
  item0 : Nat → PM Nat
  tail : Nat → PM Nat
  /-- `self._batch_appends(items, obj)` and `self._batch_setitems(items, obj)`. -/
  batchAppends : Nat → Nat → PM Unit
  batchSetitems : Nat → Nat → PM Unit
  /-- `_T(x)` in the state it is formatted in. -/
  tname : PS → Nat → String
  /-- The `()` object `save(())` is given (:691). -/
  emptyTuple : Nat
  /-- The `""` default of `getattr(func, "__name__", "")`. -/
  emptyStr : Nat

def nameDunderName : List Nat := "__name__".toList.map Char.toNat
def nameDunderNew : List Nat := "__new__".toList.map Char.toNat

/-- `getattr(x, name, default)` / `hasattr(x, name)`: an `AttributeError` (any subclass) is
swallowed and freed, anything else propagates. -/
def rGetOpt (R : REnv) (x : Nat) (nm : List Nat) : PM (Option Nat) := fun s =>
  match R.ga x nm s with
  | .ok v s1 => .ok (some v) s1
  | .error e s1 => if R.isAttr e.exc then .ok none (dropErr e s1) else .error e s1

/-- `try: body except BaseException as exc: exc.add_note(f'when serializing {_T(obj)} <what>');
raise`: the note formatted when the `except` runs. -/
def withNote (R : REnv) (obj : Nat) (what : String) (body : PM Unit) : PM Unit := fun s =>
  match body s with
  | .ok u s1 => .ok u s1
  | .error e s1 => .error (addNote s!"when serializing {R.tname s1 obj} {what}" e) s1

/-- Run two actions in order. -/
def seq2 (a b : PM Unit) : PM Unit := fun s =>
  match a s with
  | .error e s1 => .error e s1
  | .ok _ s1 => b s1

/-- `hasattr(cls, "__new__")` then `obj is not None and cls is not obj.__class__` (:669-673,
:715-719): `PicklingError` when `__new__` is missing; for an object, `obj.__class__` is looked up
(user code), and when it is not `cls` the message looks it up again and formats both `repr`s. -/
def rCheckCls (R : REnv) (fname : String) (cls obj : Nat) : PM Unit := fun s =>
  match rGetOpt R cls nameDunderNew s with
  | .error e s1 => .error e s1
  | .ok none s1 => .error ⟨picklingError s!"first argument to {fname}() has no __new__", [], []⟩ s1
  | .ok (some _) s1 =>
    if obj = noneId then .ok () s1
    else
      match R.ga obj nameClassP s1 with
      | .error e s2 => .error e s2
      | .ok c s2 =>
        if cls = c then .ok () s2
        else
          match R.ga obj nameClassP s2 with
          | .error e s3 => .error e s3
          | .ok c' s3 =>
            match R.repr c' s3 with
            | .error e s4 => .error e s4
            | .ok rc s4 =>
              match R.repr cls s4 with
              | .error e s5 => .error e s5
              | .ok rk s5 =>
                .error ⟨picklingError s!"first argument to {fname}() must be {rc}, not {rk}", [], []⟩ s5

/-- `cls, args, kwargs = args` (`Lib/pickle.py:667`), `UNPACK_SEQUENCE 3` on an object that
passed `isinstance(args, tuple)`. For an exact tuple of three items the specialized
`UNPACK_SEQUENCE_TUPLE` runs no code; any other object goes through `_PyEval_UnpackIterable`
(`Python/ceval.c:2358-2427`): `iter(args)`, three `next`s (`not enough values to unpack
(expected 3, got i)` when one is exhausted), and a fourth: exhausted is success, else
`too many values to unpack (expected 3, got n)` only for an exact tuple (`n` its size, when
`n > 3`), and `too many values to unpack (expected 3)` for anything else (a `tuple`
subclass, an object faking `__class__`). An error from `iter` or `next` propagates. The exact
3-tuple fast path agrees with this generic path (its `iter`/`next` run no code). -/
def rUnpack3 (R : REnv) (args : Nat) : PM (Nat × Nat × Nat) := fun s =>
  let short (i : Nat) : PErr := ⟨.valueError s!"not enough values to unpack (expected 3, got {i})", [], []⟩
  match R.iterOf args s with
  | .error e s1 => .error e s1
  | .ok it s1 =>
    match R.nextOf it s1 with
    | .error e s2 => .error e s2
    | .ok none s2 => .error (short 0) s2
    | .ok (some a) s2 =>
      match R.nextOf it s2 with
      | .error e s3 => .error e s3
      | .ok none s3 => .error (short 1) s3
      | .ok (some b) s3 =>
        match R.nextOf it s3 with
        | .error e s4 => .error e s4
        | .ok none s4 => .error (short 2) s4
        | .ok (some c) s4 =>
          match R.nextOf it s4 with
          | .error e s5 => .error e s5
          | .ok none s5 => .ok (a, b, c) s5
          | .ok (some _) s5 =>
            if R.exactTuple args ∧ R.size args > 3 then
              .error ⟨.valueError s!"too many values to unpack (expected 3, got {R.size args})", [], []⟩ s5
            else .error ⟨.valueError "too many values to unpack (expected 3)", [], []⟩ s5

/-- The reduction itself (:666-726): the `__newobj_ex__` branch (from protocol 2, by
`func.__name__`), the `__newobj__` branch, or `func`, `args` and `REDUCE`. `self.proto` is read
where each condition reads it. -/
def rCore (R : REnv) (fw : FileW) (func args obj : Nat) : PM Unit := fun s =>
  match rGetOpt R func nameDunderName s with
  | .error e s1 => .error e s1
  | .ok fn s1 =>
    let fname := fn.getD R.emptyStr
    let isEx : EStateM.Result PErr PS Bool := if s1.proto ≥ 2 then R.eqName fname "__newobj_ex__" s1 else .ok false s1
    match isEx with
    | .error e s2 => .error e s2
    | .ok true s2 =>
      match rUnpack3 R args s2 with
      | .error e s3 => .error e s3
      | .ok (cls, a, k) s3 =>
          match rCheckCls R "__newobj_ex__" cls obj s3 with
          | .error e s4 => .error e s4
          | .ok _ s4 =>
            if s4.proto ≥ 4 then
              seq2 (withNote R obj "class" (R.sv cls))
                (seq2 (withNote R obj "__new__ arguments" (seq2 (R.sv a) (R.sv k)))
                  (fWrite fw [oNEWOBJ_EX])) s4
            else
              match R.mkPartial cls a k s4 with
              | .error e s5 => .error e s5
              | .ok pf s5 =>
                seq2 (withNote R obj "reconstructor" (R.sv pf))
                  (seq2 (R.sv R.emptyTuple) (fWrite fw [oREDUCE])) s5
    | .ok false s2 =>
      let isNew : EStateM.Result PErr PS Bool := if s2.proto ≥ 2 then R.eqName fname "__newobj__" s2 else .ok false s2
      match isNew with
      | .error e s3 => .error e s3
      | .ok true s3 =>
        match R.item0 args s3 with
        | .error e s4 => .error e s4
        | .ok cls s4 =>
          match rCheckCls R "__newobj__" cls obj s4 with
          | .error e s5 => .error e s5
          | .ok _ s5 =>
            match R.tail args s5 with
            | .error e s6 => .error e s6
            | .ok rest s6 =>
              seq2 (withNote R obj "class" (R.sv cls))
                (seq2 (withNote R obj "__new__ arguments" (R.sv rest)) (fWrite fw [oNEWOBJ])) s6
      | .ok false s3 =>
        seq2 (withNote R obj "reconstructor" (R.sv func))
          (seq2 (withNote R obj "reconstructor arguments" (R.sv args)) (fWrite fw [oREDUCE])) s3

/-- After the reduction (:728-735): for an object, `POP` and a `get` of its memo index when it
is already in the memo (recursive), else `self.memoize(obj)`. -/
def rMemo (fw : FileW) (obj : Nat) : PM Unit := fun s =>
  if obj = noneId then .ok () s
  else
    match s.memo.lookup obj with
    | some idx =>
      match pGet s idx with
      | .ok d => fWrite fw (oPOP :: d) s
      | .error e => .error ⟨e, [], []⟩ s
    | none => pMemoize fw obj s

/-- The state (:747-781): `save(state)` and `BUILD`, or with a `state_setter`: the setter,
`save(obj)` (no note), the state, `TUPLE2`, `REDUCE`, `POP`, as three writes. -/
def rState (R : REnv) (fw : FileW) (obj state setter : Nat) : PM Unit :=
  if setter = noneId then
    seq2 (withNote R obj "state" (R.sv state)) (fWrite fw [oBUILD])
  else
    seq2 (withNote R obj "state setter" (R.sv setter))
      (seq2 (R.sv obj)
        (seq2 (withNote R obj "state" (R.sv state))
          (seq2 (fWrite fw [oTUPLE2]) (seq2 (fWrite fw [oREDUCE]) (fWrite fw [oPOP])))))

/-- `_Pickler.save_reduce(func, args, state, listitems, dictitems, state_setter, *, obj)`
(:652-781): `callable(func)`, else `PicklingError`; `isinstance(args, tuple)`, else
`PicklingError` (both naming `_T` of the culprit, neither noted); the reduction; the memo;
`_batch_appends(listitems, obj)` and `_batch_setitems(dictitems, obj)` when not `None`; the
state when not `None`. -/
def pSaveReduce (R : REnv) (fw : FileW) (func args state listitems dictitems setter obj : Nat) :
    PM Unit := fun s =>
  if ¬ R.callable s func then
    .error ⟨picklingError s!"first item of the tuple returned by __reduce__ must be callable, not {R.tname s func}", [], []⟩ s
  else
    match R.isTuple args s with
    | .error e s1 => .error e s1
    | .ok false s1 =>
      .error ⟨picklingError s!"second item of the tuple returned by __reduce__ must be a tuple, not {R.tname s1 args}", [], []⟩ s1
    | .ok true s1 =>
      seq2 (rCore R fw func args obj)
        (seq2 (rMemo fw obj)
          (seq2 (if listitems = noneId then fun s => .ok () s else R.batchAppends listitems obj)
            (seq2 (if dictitems = noneId then fun s => .ok () s else R.batchSetitems dictitems obj)
              (if state = noneId then fun s => .ok () s else rState R fw obj state setter)))) s1

/-! ## Properties -/

/-- The items `R1`'s tuples iterate over. -/
def r1Items (x : Nat) : List Nat :=
  if x = 42 then [50, 61, 62] else if x = 43 then [50, 61] else if x = 45 then [50, 61, 62, 63, 64]
  else if x = 48 then [50, 61, 62, 63] else []

/-- A concrete environment: `7` is a callable whose `__name__` is `33` (a `str` equal to `nm`
only); `8` is a non-callable `int`; `40`, `42` (3 items `50, 61, 62`), `43` (2 items) and `48`
(4 items) are exact tuples, `45` a `tuple` subclass of 5 items whose `__iter__` logs each item it
yields (`next`), `41` a `list`; the iterator's position is the user state `pos`;
`__new__` is found on `50` when `hasNew`; `obj.__class__` answers `objCls` (logged); `args[0]` is `50` and `args[1:]` is `44`; `save` logs its argument and raises
`KeyError` on `failOn`; `==` on the name logs `eq`; object `5` is of class `X`. -/
def R1 (nm : String) (hasNew : Bool) (objCls failOn : Nat) : REnv where
  sv x := fun s =>
    if x = failOn then .error ⟨.named "KeyError" "k", [], []⟩ { s with log := s.log ++ [("save", [x])] }
    else .ok () { s with log := s.log ++ [("save", [x])] }
  callable _ x := x = 7 ∨ x = 9
  isTuple x := fun s => .ok (x = 40 ∨ x = 42 ∨ x = 43 ∨ x = 45 ∨ x = 48) s
  ga x n := fun s =>
    if n = nameDunderName then (if x = 7 then .ok 33 s else .error ⟨attributeError "a", [], []⟩ s)
    else if n = nameDunderNew then (if hasNew then .ok 34 s else .error ⟨attributeError "a", [], []⟩ s)
    else if n = nameClassP then .ok objCls { s with log := s.log ++ [("cls", [x])] }
    else .error ⟨attributeError "a", [], []⟩ s
  isAttr e := e.className == "AttributeError"
  eqName x t := fun s => .ok (x = 33 ∧ t = nm) { s with log := s.log ++ [("eq", [])] }
  iterOf x := fun s => .ok x { s with user := [("pos", 0)] }
  nextOf it := fun s =>
    let pos := (s.user.lookup "pos").getD 0
    match (r1Items it)[pos]? with
    | none => .ok none s
    | some v => .ok (some v) { s with user := [("pos", pos + 1)],
                                      log := if it = 45 then s.log ++ [("next", [v])] else s.log }
  exactTuple x := x ≠ 45
  size x := (r1Items x).length
  repr x := fun s => .ok (if x = 50 then "<class 'X'>" else "<class 'Z'>") s
  mkPartial c a k := fun s => .ok 77 { s with log := s.log ++ [("partial", [c, a, k])] }
  item0 _ := fun s => .ok 50 s
  tail _ := fun s => .ok 44 s
  batchAppends l o := fun s => .ok () { s with log := s.log ++ [("ba", [l, o])] }
  batchSetitems l o := fun s => .ok () { s with log := s.log ++ [("bs", [l, o])] }
  tname _ x := if x = 5 then "X" else if x = 8 then "int" else if x = 41 then "list" else "?"
  emptyTuple := 46
  emptyStr := 47

/-- `R1 nm true 50 40` where `getattr(x, name)` raises `RuntimeError('n')` for the names in
`errOn` (a property that fails with something other than `AttributeError`), and whose failing
`save(40)` assigns `obj.__class__` (the user flag `cls`) that `_T` then reads: `Y` after, `X`
before. -/
def R2 (nm : String) (errOn : List (List Nat)) : REnv :=
  { R1 nm true 50 40 with
    ga := fun x n s => if n ∈ errOn then .error ⟨.named "RuntimeError" "n", [], []⟩ s else (R1 nm true 50 40).ga x n s
    sv := fun x s =>
      let s' := { s with log := s.log ++ [("save", [x])] }
      if x = 40 then .error ⟨.named "KeyError" "k", [], []⟩ { s' with user := ("cls", 1) :: s'.user }
      else .ok () s'
    tname := fun s x => if x = 5 then (if s.user.lookup "cls" = some 1 then "Y" else "X") else "?" }

def rExcR (r : EStateM.Result PErr PS Unit) : Option PErr :=
  match r with | .ok _ _ => none | .error e _ => some e

/-- **`_Pickler.save_reduce(func, args, state, listitems, dictitems, state_setter, *, obj)`**
(`Lib/pickle.py:652-781`), for every `self.save`, `_batch_appends`, `_batch_setitems`, file
`write`, and every answer of user code (`callable`, `isinstance`, `getattr`, `==`, `repr`,
indexing, slicing, unpacking, building the `partial`; each any action: raising, re-entering)
and state: the exact outcome (the body as `pSaveReduce`, `rMemo` and `rState`); a non-callable
`func` raises `PicklingError('first item of the tuple returned by __reduce__ must be callable,
not <_T(func)>')` before anything runs, the state untouched. Pinned on `R1`, at protocol 2
unless said: a plain reduction writes `save(func)`, `save(args)`, `R`, then memoizes (`q\x00`);
`__newobj__` (from protocol 2 only: at 1 the same function is a plain reduction, with no `==`
run) looks up `obj.__class__`, saves `cls` and `args[1:]` and writes `\x81`; `__newobj_ex__`
unpacks three items and at protocol 4 saves them and writes `\x92` then `\x94`, below 4 builds
the `partial`, saves it and `()` and writes `R`; `listitems`, `dictitems`, then a `state_setter`
give `save(setter)`, `save(obj)`, `save(state)`, `\x86`, `R`, `0`, a plain state `save(state)`
and `b`; an object already in the memo gives `0h\x03`; no object, no memo write; the
messages: not callable (checked before the tuple test), not a tuple, no `__new__`, the class
mismatch (`obj.__class__` looked up twice, both `repr`s), the unpacking `ValueError`; a
`save(args)` failure gets the note `when serializing X reconstructor arguments`, a `save(cls)`
failure `when serializing X class`. -/
def SaveReduceSpec : Prop :=
  (∀ (R : REnv) (fw : FileW) (func args state li di ss obj : Nat) (s : PS),
    pSaveReduce R fw func args state li di ss obj s =
    if ¬ R.callable s func then
      .error ⟨picklingError s!"first item of the tuple returned by __reduce__ must be callable, not {R.tname s func}", [], []⟩ s
    else
      match R.isTuple args s with
      | .error e s1 => .error e s1
      | .ok false s1 =>
        .error ⟨picklingError s!"second item of the tuple returned by __reduce__ must be a tuple, not {R.tname s1 args}", [], []⟩ s1
      | .ok true s1 =>
        seq2 (rCore R fw func args obj)
          (seq2 (rMemo fw obj)
            (seq2 (if li = 0 then fun s => .ok () s else R.batchAppends li obj)
              (seq2 (if di = 0 then fun s => .ok () s else R.batchSetitems di obj)
                (if state = 0 then fun s => .ok () s else rState R fw obj state ss)))) s1) ∧
  (∀ (R : REnv) (fw : FileW) (func args state li di ss obj : Nat) (s : PS), R.callable s func = false →
    pSaveReduce R fw func args state li di ss obj s =
      .error ⟨picklingError s!"first item of the tuple returned by __reduce__ must be callable, not {R.tname s func}", [], []⟩ s) ∧
  (∀ (fw : FileW) (obj : Nat) (s : PS), rMemo fw obj s =
    if obj = 0 then .ok () s
    else match s.memo.lookup obj with
      | some idx =>
        match pGet s idx with
        | .ok d => fWrite fw (0x30 :: d) s
        | .error e => .error ⟨e, [], []⟩ s
      | none => pMemoize fw obj s) ∧
  (∀ (R : REnv) (fw : FileW) (obj state ss : Nat), rState R fw obj state ss =
    if ss = 0 then seq2 (withNote R obj "state" (R.sv state)) (fWrite fw [0x62])
    else seq2 (withNote R obj "state setter" (R.sv ss))
      (seq2 (R.sv obj) (seq2 (withNote R obj "state" (R.sv state))
        (seq2 (fWrite fw [0x86]) (seq2 (fWrite fw [0x52]) (fWrite fw [0x30])))))) ∧
  -- the reduction, every branch, for all inputs
  (∀ (R : REnv) (fw : FileW) (func args obj : Nat) (s : PS), rCore R fw func args obj s =
    match rGetOpt R func nameDunderName s with
    | .error e s1 => .error e s1
    | .ok fn s1 =>
      match (if s1.proto ≥ 2 then R.eqName (fn.getD R.emptyStr) "__newobj_ex__" s1 else .ok false s1 :
          EStateM.Result PErr PS Bool) with
      | .error e s2 => .error e s2
      | .ok true s2 =>
        match rUnpack3 R args s2 with
        | .error e s3 => .error e s3
        | .ok (cls, a, k) s3 =>
          match rCheckCls R "__newobj_ex__" cls obj s3 with
          | .error e s4 => .error e s4
          | .ok _ s4 =>
            if s4.proto ≥ 4 then
              seq2 (withNote R obj "class" (R.sv cls))
                (seq2 (withNote R obj "__new__ arguments" (seq2 (R.sv a) (R.sv k))) (fWrite fw [0x92])) s4
            else
              match R.mkPartial cls a k s4 with
              | .error e s5 => .error e s5
              | .ok pf s5 =>
                seq2 (withNote R obj "reconstructor" (R.sv pf)) (seq2 (R.sv R.emptyTuple) (fWrite fw [0x52])) s5
      | .ok false s2 =>
        match (if s2.proto ≥ 2 then R.eqName (fn.getD R.emptyStr) "__newobj__" s2 else .ok false s2 :
            EStateM.Result PErr PS Bool) with
        | .error e s3 => .error e s3
        | .ok true s3 =>
          match R.item0 args s3 with
          | .error e s4 => .error e s4
          | .ok cls s4 =>
            match rCheckCls R "__newobj__" cls obj s4 with
            | .error e s5 => .error e s5
            | .ok _ s5 =>
              match R.tail args s5 with
              | .error e s6 => .error e s6
              | .ok rest s6 =>
                seq2 (withNote R obj "class" (R.sv cls))
                  (seq2 (withNote R obj "__new__ arguments" (R.sv rest)) (fWrite fw [0x81])) s6
        | .ok false s3 =>
          seq2 (withNote R obj "reconstructor" (R.sv func))
            (seq2 (withNote R obj "reconstructor arguments" (R.sv args)) (fWrite fw [0x52])) s3) ∧
  -- the class checks, each with its own branch's name in both messages
  (∀ (R : REnv) (cls obj : Nat) (s : PS), rCheckCls R "__newobj_ex__" cls obj s =
    match rGetOpt R cls nameDunderNew s with
    | .error e s1 => .error e s1
    | .ok none s1 => .error ⟨picklingError "first argument to __newobj_ex__() has no __new__", [], []⟩ s1
    | .ok (some _) s1 =>
      if obj = 0 then .ok () s1
      else match R.ga obj nameClassP s1 with
        | .error e s2 => .error e s2
        | .ok c s2 =>
          if cls = c then .ok () s2
          else match R.ga obj nameClassP s2 with
            | .error e s3 => .error e s3
            | .ok c' s3 => match R.repr c' s3 with
              | .error e s4 => .error e s4
              | .ok rc s4 => match R.repr cls s4 with
                | .error e s5 => .error e s5
                | .ok rk s5 =>
                  .error ⟨picklingError ("first argument to __newobj_ex__() must be " ++ rc ++ ", not " ++ rk), [], []⟩ s5) ∧
  (∀ (R : REnv) (cls obj : Nat) (s : PS), rCheckCls R "__newobj__" cls obj s =
    match rGetOpt R cls nameDunderNew s with
    | .error e s1 => .error e s1
    | .ok none s1 => .error ⟨picklingError "first argument to __newobj__() has no __new__", [], []⟩ s1
    | .ok (some _) s1 =>
      if obj = 0 then .ok () s1
      else match R.ga obj nameClassP s1 with
        | .error e s2 => .error e s2
        | .ok c s2 =>
          if cls = c then .ok () s2
          else match R.ga obj nameClassP s2 with
            | .error e s3 => .error e s3
            | .ok c' s3 => match R.repr c' s3 with
              | .error e s4 => .error e s4
              | .ok rc s4 => match R.repr cls s4 with
                | .error e s5 => .error e s5
                | .ok rk s5 =>
                  .error ⟨picklingError ("first argument to __newobj__() must be " ++ rc ++ ", not " ++ rk), [], []⟩ s5) ∧
  -- `cls, args, kwargs = args`: four reads at most; "got n" only for an exact tuple
  (∀ (R : REnv) (args : Nat) (s : PS), rUnpack3 R args s =
    match R.iterOf args s with
    | .error e s1 => .error e s1
    | .ok it s1 =>
      match R.nextOf it s1 with
      | .error e s2 => .error e s2
      | .ok none s2 => .error ⟨.valueError "not enough values to unpack (expected 3, got 0)", [], []⟩ s2
      | .ok (some a) s2 =>
        match R.nextOf it s2 with
        | .error e s3 => .error e s3
        | .ok none s3 => .error ⟨.valueError "not enough values to unpack (expected 3, got 1)", [], []⟩ s3
        | .ok (some b) s3 =>
          match R.nextOf it s3 with
          | .error e s4 => .error e s4
          | .ok none s4 => .error ⟨.valueError "not enough values to unpack (expected 3, got 2)", [], []⟩ s4
          | .ok (some c) s4 =>
            match R.nextOf it s4 with
            | .error e s5 => .error e s5
            | .ok none s5 => .ok (a, b, c) s5
            | .ok (some _) s5 =>
              if R.exactTuple args ∧ R.size args > 3 then
                .error ⟨.valueError ("too many values to unpack (expected 3, got " ++ toString (R.size args) ++ ")"), [], []⟩ s5
              else .error ⟨.valueError "too many values to unpack (expected 3)", [], []⟩ s5) ∧
  -- a plain reduction
  (pSaveReduce (R1 "f" true 50 0) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, memo := [(5, 0)],
             log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0])] }) ∧
  -- __newobj__
  (pSaveReduce (R1 "__newobj__" true 50 0) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, memo := [(5, 0)],
             log := [("eq", []), ("eq", []), ("cls", [5]), ("save", [50]), ("save", [44]), ("w", [0x81]), ("w", [0x71, 0])] }) ∧
  (pSaveReduce (R1 "__newobj__" true 50 0) logFw 7 40 0 0 0 0 5 { proto := 1, bin := true } =
    .ok () { proto := 1, bin := true, memo := [(5, 0)],
             log := [("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0])] }) ∧
  -- __newobj_ex__ at protocols 4 and 2
  (pSaveReduce (R1 "__newobj_ex__" true 50 0) logFw 7 42 0 0 0 0 5 { proto := 4, bin := true } =
    .ok () { proto := 4, bin := true, memo := [(5, 0)], user := [("pos", 3)],
             log := [("eq", []), ("cls", [5]), ("save", [50]), ("save", [61]), ("save", [62]), ("w", [0x92]), ("w", [0x94])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 0) logFw 7 42 0 0 0 0 5 { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, memo := [(5, 0)], user := [("pos", 3)],
             log := [("eq", []), ("cls", [5]), ("partial", [50, 61, 62]), ("save", [77]), ("save", [46]), ("w", [0x52]),
              ("w", [0x71, 0])] }) ∧
  -- listitems, dictitems, state with a setter; state alone
  (pSaveReduce (R1 "f" true 50 0) logFw 7 40 60 63 64 9 5 { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, memo := [(5, 0)],
             log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0]),
              ("ba", [63, 5]), ("bs", [64, 5]), ("save", [9]), ("save", [5]), ("save", [60]), ("w", [0x86]),
              ("w", [0x52]), ("w", [0x30])] }) ∧
  (pSaveReduce (R1 "f" true 50 0) logFw 7 40 60 0 0 0 5 { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true, memo := [(5, 0)],
             log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0]),
              ("save", [60]), ("w", [0x62])] }) ∧
  -- recursive object; no object
  (pSaveReduce (R1 "f" true 50 0) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true, memo := [(5, 3)] } =
    .ok () { proto := 2, bin := true, memo := [(5, 3)],
             log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x30, 0x68, 3])] }) ∧
  (pSaveReduce (R1 "f" true 50 0) logFw 7 40 0 0 0 0 0 { proto := 2, bin := true } =
    .ok () { proto := 2, bin := true,
             log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52])] }) ∧
  -- the messages
  (pSaveReduce (R1 "f" true 50 0) logFw 8 41 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨picklingError "first item of the tuple returned by __reduce__ must be callable, not int", [], []⟩
      { proto := 2, bin := true }) ∧
  (pSaveReduce (R1 "f" true 50 0) logFw 7 41 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨picklingError "second item of the tuple returned by __reduce__ must be a tuple, not list", [], []⟩
      { proto := 2, bin := true }) ∧
  (pSaveReduce (R1 "__newobj__" false 50 0) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨picklingError "first argument to __newobj__() has no __new__", [], []⟩
      { proto := 2, bin := true, log := [("eq", []), ("eq", [])] }) ∧
  (pSaveReduce (R1 "__newobj__" true 51 0) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨picklingError "first argument to __newobj__() must be <class 'Z'>, not <class 'X'>", [], []⟩
      { proto := 2, bin := true, log := [("eq", []), ("eq", []), ("cls", [5]), ("cls", [5])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 0) logFw 7 43 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.valueError "not enough values to unpack (expected 3, got 2)", [], []⟩
      { proto := 2, bin := true, user := [("pos", 2)], log := [("eq", [])] }) ∧
  -- the notes
  (pSaveReduce (R1 "f" true 50 40) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X reconstructor arguments"], []⟩
      { proto := 2, bin := true, log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40])] }) ∧
  (pSaveReduce (R1 "__newobj__" true 50 50) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X class"], []⟩
      { proto := 2, bin := true, log := [("eq", []), ("eq", []), ("cls", [5]), ("save", [50])] }) ∧
  -- __newobj_ex__: its own messages and notes
  (pSaveReduce (R1 "__newobj_ex__" false 50 0) logFw 7 42 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨picklingError "first argument to __newobj_ex__() has no __new__", [], []⟩
      { proto := 2, bin := true, user := [("pos", 3)], log := [("eq", [])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 51 0) logFw 7 42 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨picklingError "first argument to __newobj_ex__() must be <class 'Z'>, not <class 'X'>", [], []⟩
      { proto := 2, bin := true, user := [("pos", 3)], log := [("eq", []), ("cls", [5]), ("cls", [5])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 50) logFw 7 42 0 0 0 0 5 { proto := 4, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X class"], []⟩
      { proto := 4, bin := true, user := [("pos", 3)], log := [("eq", []), ("cls", [5]), ("save", [50])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 62) logFw 7 42 0 0 0 0 5 { proto := 4, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X __new__ arguments"], []⟩
      { proto := 4, bin := true, user := [("pos", 3)],
        log := [("eq", []), ("cls", [5]), ("save", [50]), ("save", [61]), ("save", [62])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 77) logFw 7 42 0 0 0 0 5 { proto := 3, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X reconstructor"], []⟩
      { proto := 3, bin := true, user := [("pos", 3)],
        log := [("eq", []), ("cls", [5]), ("partial", [50, 61, 62]), ("save", [77])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 46) logFw 7 42 0 0 0 0 5 { proto := 3, bin := true } =
    .error ⟨.named "KeyError" "k", [], []⟩
      { proto := 3, bin := true, user := [("pos", 3)],
        log := [("eq", []), ("cls", [5]), ("partial", [50, 61, 62]), ("save", [77]), ("save", [46])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 0) logFw 7 42 0 0 0 0 5 { proto := 3, bin := true } =
    .ok () { proto := 3, bin := true, memo := [(5, 0)], user := [("pos", 3)],
             log := [("eq", []), ("cls", [5]), ("partial", [50, 61, 62]), ("save", [77]), ("save", [46]),
              ("w", [0x52]), ("w", [0x71, 0])] }) ∧
  -- the unpacking: an exact 4-tuple; a tuple subclass of 5 items (read four times)
  (pSaveReduce (R1 "__newobj_ex__" true 50 0) logFw 7 48 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.valueError "too many values to unpack (expected 3, got 4)", [], []⟩
      { proto := 2, bin := true, user := [("pos", 4)], log := [("eq", [])] }) ∧
  (pSaveReduce (R1 "__newobj_ex__" true 50 0) logFw 7 45 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.valueError "too many values to unpack (expected 3)", [], []⟩
      { proto := 2, bin := true, user := [("pos", 4)],
        log := [("eq", []), ("next", [50]), ("next", [61]), ("next", [62]), ("next", [63])] }) ∧
  -- the plain branch's first note; __newobj__'s second
  (pSaveReduce (R1 "f" true 50 7) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X reconstructor"], []⟩
      { proto := 2, bin := true, log := [("eq", []), ("eq", []), ("save", [7])] }) ∧
  (pSaveReduce (R1 "__newobj__" true 50 44) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X __new__ arguments"], []⟩
      { proto := 2, bin := true, log := [("eq", []), ("eq", []), ("cls", [5]), ("save", [50]), ("save", [44])] }) ∧
  -- the state notes: plain; the setter; save(obj) (none); the state after a setter
  (pSaveReduce (R1 "f" true 50 60) logFw 7 40 60 0 0 0 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X state"], []⟩
      { proto := 2, bin := true, memo := [(5, 0)],
        log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0]),
          ("save", [60])] }) ∧
  (pSaveReduce (R1 "f" true 50 9) logFw 7 40 60 0 0 9 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X state setter"], []⟩
      { proto := 2, bin := true, memo := [(5, 0)],
        log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0]),
          ("save", [9])] }) ∧
  (pSaveReduce (R1 "f" true 50 5) logFw 7 40 60 0 0 9 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", [], []⟩
      { proto := 2, bin := true, memo := [(5, 0)],
        log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0]),
          ("save", [9]), ("save", [5])] }) ∧
  (pSaveReduce (R1 "f" true 50 60) logFw 7 40 60 0 0 9 5 { proto := 2, bin := true } =
    .error ⟨.named "KeyError" "k", ["when serializing X state"], []⟩
      { proto := 2, bin := true, memo := [(5, 0)],
        log := [("eq", []), ("eq", []), ("save", [7]), ("save", [40]), ("w", [0x52]), ("w", [0x71, 0]),
          ("save", [9]), ("save", [5]), ("save", [60])] }) ∧
  -- `getattr(func, '__name__', '')` and `hasattr(cls, '__new__')`: only `AttributeError` is swallowed
  (∀ (R : REnv) (x : Nat) (nm : List Nat) (s : PS), rGetOpt R x nm s =
    match R.ga x nm s with
    | .ok v s1 => .ok (some v) s1
    | .error e s1 => if R.isAttr e.exc then .ok none (dropErr e s1) else .error e s1) ∧
  -- the note: `_T(obj)` formatted after the failing save ran
  (∀ (R : REnv) (obj : Nat) (what : String) (body : PM Unit) (s : PS), withNote R obj what body s =
    match body s with
    | .ok u s1 => .ok u s1
    | .error e s1 => .error { e with notes := e.notes ++ ["when serializing " ++ R.tname s1 obj ++ " " ++ what] } s1) ∧
  rExcR (pSaveReduce (R2 "f" [nameDunderName]) logFw 7 42 0 0 0 0 5 { proto := 2, bin := true }) =
    some ⟨.named "RuntimeError" "n", [], []⟩ ∧
  rExcR (pSaveReduce (R2 "__newobj__" [nameDunderNew]) logFw 7 42 0 0 0 0 5 { proto := 2, bin := true }) =
    some ⟨.named "RuntimeError" "n", [], []⟩ ∧
  rExcR (pSaveReduce (R2 "f" []) logFw 7 40 0 0 0 0 5 { proto := 2, bin := true }) =
    some ⟨.named "KeyError" "k", ["when serializing Y reconstructor arguments"], []⟩

theorem saveReduceSpec_proven : SaveReduceSpec := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩
  intro R fw func args state li di ss obj s h
  simp [pSaveReduce, h]

end PyLean.Pickle.P
