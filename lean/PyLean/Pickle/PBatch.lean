import PyLean.Pickle.PReduce

/-!
The container savers of `_Pickler` (`Lib/pickle.py:959-1161`, 3.15.2) over user callbacks, as
in `PModel.lean` and `PReduce.lean`: `save_tuple`, `save_list`, `_batch_appends`, `save_dict`,
`_batch_setitems`, `save_set` and `save_frozenset`. Objects are by identity; iteration is
`iter` then `next` (each any action: a list's iterator sees the list as `save` left it, a
user iterator runs code, raises, re-enters, or yields again after it was exhausted); the
methods these call on `self` (`save`, `_batch_appends`, `_batch_setitems`, `save_reduce`) are
parameters, since a subclass may override them; each has its own row.

`itertools.batched(items, n)` is mirrored from `Modules/itertoolsmodule.c:138-250`: `n < 1`
raises `ValueError('n must be at least one')` before `iter(items)`; each batch reads up to `n`
items eagerly (an error drops the partial batch and propagates); a short batch is returned
without marking the `batched` object exhausted, so the next batch calls `next` on the
underlying iterator again; a batch of none ends it.

Scope (stated, not proven), besides `PModel.lean`'s: `self.save` and `self.write` keep the
values they had when the method bound them; `self._BATCHSIZE` is an `int` whose `PyTuple_New`
succeeds; `save_tuple` is given an exact `tuple` (its items need no code to read: it is what
`dispatch[tuple]` receives); `dict.items()` of the exact `dict` `dispatch[dict]` receives and
`list(obj)` of the exact `set`/`frozenset` run no user code (the set's items in iteration order
are a function of the state); `None` is object `0`.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- What the container savers ask of `self`, the objects and Python. -/
structure CEnv where
  /-- `self.save(x)`, bound on entry. -/
  sv : Nat → PM Unit
  /-- `iter(x)` and `next(it)` (`none`: exhausted). -/
  iterOf : Nat → PM Nat
  nextOf : Nat → PM (Option Nat)
  /-- `PyList_CheckExact(x) || PyTuple_CheckExact(x) || PyDict_CheckExact(x)` and its size
  (`Python/ceval.c:2415-2416`), for the unpacking's message. -/
  exactSeq : Nat → Bool
  size : Nat → Nat
  /-- `self._BATCHSIZE` in the state it is read in. -/
  batchSize : PS → Int
  /-- `repr(k)` (user code). -/
  repr : Nat → PM String
  /-- `_T(obj)` in the state it is formatted in. -/
  tname : PS → Nat → String
  /-- The items of an exact `tuple`. -/
  tupItems : Nat → List Nat
  /-- `self._batch_appends(items, obj)`, `self._batch_setitems(items, obj)`. -/
  batchAppends : Nat → Nat → PM Unit
  batchSetitems : Nat → Nat → PM Unit
  /-- `obj.items()`: the new view. -/
  itemsView : Nat → Nat
  /-- `self.save_reduce(cls, (list(obj),), obj=obj)`: the class, the items of the new list,
  the object. -/
  saveReduce : Nat → List Nat → Nat → PM Unit
  /-- The items of a `set`/`frozenset` in iteration order. -/
  setItems : PS → Nat → List Nat
  /-- The objects `set` and `frozenset`. -/
  setCls : Nat
  frozensetCls : Nat

/-- `try: body except BaseException as exc: exc.add_note(f'when serializing {_T(obj)} <what>');
raise`. -/
def cNote (C : CEnv) (obj : Nat) (what : String) (body : PM Unit) : PM Unit := fun s =>
  match body s with
  | .ok u s1 => .ok u s1
  | .error e s1 => .error (addNote s!"when serializing {C.tname s1 obj} {what}" e) s1

def fuelErr : PErr := ⟨.modelFuel, [], []⟩

def batchedErr : PErr := ⟨.valueError "n must be at least one", [], []⟩

/-! ## `save_tuple` (:959-1014) -/

/-- `for i, element in enumerate(obj): try: save(element) except: note 'item {i}'`. -/
def tupleSaves (C : CEnv) (obj : Nat) : Nat → List Nat → PM Unit
  | _, [] => fun s => .ok () s
  | i, x :: xs => seq2 (cNote C obj s!"item {i}" (C.sv x)) (tupleSaves C obj (i + 1) xs)

def popN (n : Nat) : Bytes := List.replicate n oPOP

/-- `_tuplesize2code[n]` for `n` in 1..3. -/
def tupleCode (n : Nat) : Bytes := if n = 1 then [oTUPLE1] else if n = 2 then [oTUPLE2] else [oTUPLE3]

/-- `_Pickler.save_tuple(obj)`: `()` is `EMPTY_TUPLE` (binary) or `MARK TUPLE`; up to three
items from protocol 2 are saved (noted `item i`) then `TUPLE1-3` and memoized, or, when
`memo` (the `dict` `self.memo` was on entry) now holds the tuple, `POP * n` and a `get`;
otherwise `MARK`, the items, and `TUPLE` and memoize, or `POP_MARK` (binary, read after the
items) / `POP * (n+1)` and a `get`. -/
def pSaveTuple (C : CEnv) (fw : FileW) (obj : Nat) : PM Unit := fun s =>
  let xs := C.tupItems obj
  if xs = [] then
    if s.bin then fWrite fw [oEMPTY_TUPLE] s else fWrite fw [oMARK, oTUPLE] s
  else
    let n := xs.length
    let m := s.memoId
    if n ≤ 3 ∧ s.proto ≥ 2 then
      match tupleSaves C obj 0 xs s with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        match (dictOf s1 m).lookup obj with
        | some idx =>
          match pGet s1 idx with
          | .ok g => fWrite fw (popN n ++ g) s1
          | .error e => .error ⟨e, [], []⟩ s1
        | none => seq2 (fWrite fw (tupleCode n)) (pMemoize fw obj) s1
    else
      match fWrite fw [oMARK] s with
      | .error e s1 => .error e s1
      | .ok _ s1 =>
        match tupleSaves C obj 0 xs s1 with
        | .error e s2 => .error e s2
        | .ok _ s2 =>
          match (dictOf s2 m).lookup obj with
          | some idx =>
            match pGet s2 idx with
            | .ok g => fWrite fw ((if s2.bin then [oPOP_MARK] else popN (n + 1)) ++ g) s2
            | .error e => .error ⟨e, [], []⟩ s2
          | none => seq2 (fWrite fw [oTUPLE]) (pMemoize fw obj) s2

/-! ## `save_list` (:1018-1025) and `_batch_appends` (:1031-1065) -/

/-- `_Pickler.save_list(obj)`: `EMPTY_LIST` (binary) or `MARK LIST`, memoize,
`self._batch_appends(obj, obj)`. -/
def pSaveList (C : CEnv) (fw : FileW) (obj : Nat) : PM Unit := fun s =>
  seq2 (if s.bin then fWrite fw [oEMPTY_LIST] else fWrite fw [oMARK, oLIST])
    (seq2 (pMemoize fw obj) (C.batchAppends obj obj)) s

/-- One batch of `batched`: up to `k` items of `it`. -/
def takeN (C : CEnv) (it : Nat) : Nat → PM (List Nat)
  | 0 => fun s => .ok [] s
  | k + 1 => fun s =>
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok [] s1
    | .ok (some x) s1 =>
      match takeN C it k s1 with
      | .error e s2 => .error e s2
      | .ok xs s2 => .ok (x :: xs) s2

/-- The protocol 0 loop: `for i, x in enumerate(items)`: `save(x)` (noted `item i`), `APPEND`. -/
def appendsLoop0 (C : CEnv) (fw : FileW) (obj it : Nat) : Nat → Nat → PM Unit
  | 0, _ => fun s => .error fuelErr s
  | f + 1, i => fun s =>
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 =>
      seq2 (cNote C obj s!"item {i}" (C.sv x)) (seq2 (fWrite fw [oAPPEND]) (appendsLoop0 C fw obj it f (i + 1))) s1

/-- The batched loop: a batch of one is `save` (noted `item start`) and `APPEND`; a longer one
`MARK`, the items (noted `item i`, counting from `start`), `APPENDS`. -/
def appendsLoop (C : CEnv) (fw : FileW) (obj it n : Nat) : Nat → Nat → PM Unit
  | 0, _ => fun s => .error fuelErr s
  | f + 1, start => fun s =>
    match takeN C it n s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .ok () s1
    | .ok [x] s1 =>
      seq2 (cNote C obj s!"item {start}" (C.sv x))
        (seq2 (fWrite fw [oAPPEND]) (appendsLoop C fw obj it n f (start + 1))) s1
    | .ok batch s1 =>
      seq2 (fWrite fw [oMARK])
        (seq2 (tupleSaves C obj start batch)
          (seq2 (fWrite fw [oAPPENDS]) (appendsLoop C fw obj it n f (start + batch.length)))) s1

/-- `_Pickler._batch_appends(items, obj)` with `f` loop fuel: `self.bin` read once; protocol 0
appends one by one; otherwise `batched(items, self._BATCHSIZE)`. -/
def pBatchAppends (C : CEnv) (fw : FileW) (items obj f : Nat) : PM Unit := fun s =>
  if ¬ s.bin then
    match C.iterOf items s with
    | .error e s1 => .error e s1
    | .ok it s1 => appendsLoop0 C fw obj it f 0 s1
  else
    let n := C.batchSize s
    if n < 1 then .error batchedErr s
    else
      match C.iterOf items s with
      | .error e s1 => .error e s1
      | .ok it s1 => appendsLoop C fw obj it n.toNat f 0 s1

/-! ## `save_dict` (:1067-1074) and `_batch_setitems` (:1078-1113) -/

/-- `_Pickler.save_dict(obj)`: `EMPTY_DICT` (binary) or `MARK DICT`, memoize,
`self._batch_setitems(obj.items(), obj)`. -/
def pSaveDict (C : CEnv) (fw : FileW) (obj : Nat) : PM Unit := fun s =>
  seq2 (if s.bin then fWrite fw [oEMPTY_DICT] else fWrite fw [oMARK, oDICT])
    (seq2 (pMemoize fw obj) (C.batchSetitems (C.itemsView obj) obj)) s

/-- `k, v = x` (`UNPACK_SEQUENCE 2`, `Python/ceval.c:2358-2427`): `iter`, two `next`s, a
third; `got n` only for an exact list, tuple or dict. -/
def pUnpack2 (C : CEnv) (x : Nat) : PM (Nat × Nat) := fun s =>
  match C.iterOf x s with
  | .error e s1 => .error e s1
  | .ok it s1 =>
    match C.nextOf it s1 with
    | .error e s2 => .error e s2
    | .ok none s2 => .error ⟨.valueError "not enough values to unpack (expected 2, got 0)", [], []⟩ s2
    | .ok (some k) s2 =>
      match C.nextOf it s2 with
      | .error e s3 => .error e s3
      | .ok none s3 => .error ⟨.valueError "not enough values to unpack (expected 2, got 1)", [], []⟩ s3
      | .ok (some v) s3 =>
        match C.nextOf it s3 with
        | .error e s4 => .error e s4
        | .ok none s4 => .ok (k, v) s4
        | .ok (some _) s4 =>
          if C.exactSeq x ∧ C.size x > 2 then
            .error ⟨.valueError s!"too many values to unpack (expected 2, got {C.size x})", [], []⟩ s4
          else .error ⟨.valueError "too many values to unpack (expected 2)", [], []⟩ s4

/-- One pair: `k, v = x`, `save(k)` (no note), `save(v)` noted `item {k!r}` (`_T(obj)` then
`repr(k)`, user code, formatted in the `except`; its own exception replaces the first). -/
def setitemOne (C : CEnv) (obj x : Nat) : PM Unit := fun s =>
  match pUnpack2 C x s with
  | .error e s1 => .error e s1
  | .ok (k, v) s1 =>
    match C.sv k s1 with
    | .error e s2 => .error e s2
    | .ok _ s2 =>
      match C.sv v s2 with
      | .error e s3 =>
        let t := C.tname s3 obj
        match C.repr k s3 with
        | .error e' s4 => .error e' s4
        | .ok r s4 => .error (addNote s!"when serializing {t} item {r}" e) s4
      | .ok _ s3 => .ok () s3

/-- The pairs of one batch, no opcode after each. -/
def setitemsAll (C : CEnv) (fw : FileW) (obj : Nat) : List Nat → PM Unit
  | [] => fun s => .ok () s
  | x :: xs => seq2 (setitemOne C obj x) (setitemsAll C fw obj xs)

def setitemsLoop0 (C : CEnv) (fw : FileW) (obj it : Nat) : Nat → PM Unit
  | 0 => fun s => .error fuelErr s
  | f + 1 => fun s =>
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 =>
      seq2 (setitemOne C obj x) (seq2 (fWrite fw [oSETITEM]) (setitemsLoop0 C fw obj it f)) s1

def setitemsLoop (C : CEnv) (fw : FileW) (obj it n : Nat) : Nat → PM Unit
  | 0 => fun s => .error fuelErr s
  | f + 1 => fun s =>
    match takeN C it n s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .ok () s1
    | .ok [x] s1 => seq2 (setitemOne C obj x) (seq2 (fWrite fw [oSETITEM]) (setitemsLoop C fw obj it n f)) s1
    | .ok batch s1 =>
      seq2 (fWrite fw [oMARK])
        (seq2 (setitemsAll C fw obj batch)
          (seq2 (fWrite fw [oSETITEMS]) (setitemsLoop C fw obj it n f))) s1

/-- `_Pickler._batch_setitems(items, obj)` with `f` loop fuel. -/
def pBatchSetitems (C : CEnv) (fw : FileW) (items obj f : Nat) : PM Unit := fun s =>
  if ¬ s.bin then
    match C.iterOf items s with
    | .error e s1 => .error e s1
    | .ok it s1 => setitemsLoop0 C fw obj it f s1
  else
    let n := C.batchSize s
    if n < 1 then .error batchedErr s
    else
      match C.iterOf items s with
      | .error e s1 => .error e s1
      | .ok it s1 => setitemsLoop C fw obj it n.toNat f s1

/-! ## `save_set` (:1115-1134) and `save_frozenset` (:1137-1161) -/

/-- `for item in batch: save(item)` (a batch is a tuple: no code to iterate). -/
def saveAll (C : CEnv) : List Nat → PM Unit
  | [] => fun s => .ok () s
  | x :: xs => seq2 (C.sv x) (saveAll C xs)

def additemsLoop (C : CEnv) (fw : FileW) (obj it n : Nat) : Nat → PM Unit
  | 0 => fun s => .error fuelErr s
  | f + 1 => fun s =>
    match takeN C it n s with
    | .error e s1 => .error e s1
    | .ok [] s1 => .ok () s1
    | .ok batch s1 =>
      seq2 (fWrite fw [oMARK])
        (seq2 (cNote C obj "element" (saveAll C batch))
          (seq2 (fWrite fw [oADDITEMS]) (additemsLoop C fw obj it n f))) s1

/-- `_Pickler.save_set(obj)` with `f` loop fuel: below protocol 4
`self.save_reduce(set, (list(obj),), obj=obj)`; else `EMPTY_SET`, memoize, and for every
batch `MARK`, its items (one note `element` for the batch), `ADDITEMS`. -/
def pSaveSet (C : CEnv) (fw : FileW) (obj f : Nat) : PM Unit := fun s =>
  if s.proto < 4 then C.saveReduce C.setCls (C.setItems s obj) obj s
  else
    seq2 (fWrite fw [oEMPTY_SET])
      (seq2 (pMemoize fw obj) (fun s' =>
        let n := C.batchSize s'
        if n < 1 then .error batchedErr s'
        else
          match C.iterOf obj s' with
          | .error e s1 => .error e s1
          | .ok it s1 => additemsLoop C fw obj it n.toNat f s1)) s

def iterSaves (C : CEnv) (it : Nat) : Nat → PM Unit
  | 0 => fun s => .error fuelErr s
  | f + 1 => fun s =>
    match C.nextOf it s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok () s1
    | .ok (some x) s1 => seq2 (C.sv x) (iterSaves C it f) s1

/-- `_Pickler.save_frozenset(obj)` with `f` loop fuel: below protocol 4 the reduction; else
`MARK`, then `for item in obj: save(item)` inside one `try` (the iteration too: one note
`element`), then `POP_MARK` and a `get` when `self.memo` now holds it, else `FROZENSET` and
memoize. -/
def pSaveFrozenset (C : CEnv) (fw : FileW) (obj f : Nat) : PM Unit := fun s =>
  if s.proto < 4 then C.saveReduce C.frozensetCls (C.setItems s obj) obj s
  else
    match fWrite fw [oMARK] s with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      match cNote C obj "element" (fun t =>
          match C.iterOf obj t with
          | .error e t1 => .error e t1
          | .ok it t1 => iterSaves C it f t1) s1 with
      | .error e s2 => .error e s2
      | .ok _ s2 =>
        match s2.memo.lookup obj with
        | some idx =>
          match pGet s2 idx with
          | .ok g => fWrite fw (oPOP_MARK :: g) s2
          | .error e => .error ⟨e, [], []⟩ s2
        | none => seq2 (fWrite fw [oFROZENSET]) (pMemoize fw obj) s2

end PyLean.Pickle.P
