import PyLean.Pickle.Enc
import PyLean.Binary64.Dtoa

/-!
`_Framer` and the `_Pickler` methods around `save()` (`Lib/pickle.py`, 3.15.2) over a user
file and user callbacks.

`Enc.lean` runs the pickler on an `io.BytesIO` with plain data only. Here the file's `write`
is any action on the pickler state (`FileW`): it may raise, and it may re-enter the pickler
(call `clear_memo()`, set `fast` or `proto`, write through the framer, commit or start a
frame). Objects are by identity (`Nat`; `0` is `None`, `1` is `NotImplemented`); what user
code answers about them (`persistent_id`, `reducer_override`, `dispatch_table.get`,
attribute lookups, `__reduce_ex__`/`__reduce__` calls, `len`, unpacking) is any action, and
the methods `save()` calls on `self` (`save_pers`, `save_reduce`, `save_global`, the
`dispatch` entries) are parameters, as a subclass may override them; each has its own row.

Exceptions carry their `__notes__` (`PErr`), since `save()` adds one.

What `save()` reads off `self`, the object's class and the dispatch tables
(`reducer_override`, `type(obj)`, `self.dispatch`, `issubclass`, `_T`) is a function of the
state at the point the source reads it, so a callback that rebinds `self.reducer_override`,
assigns `obj.__class__` or edits `dispatch` changes the later reads (`PS.user` is where user
code keeps such changes).

The export of a frame (`data = f.getbuffer()` in `commit_frame`) outlives a raising write:
`data` is a local of `commit_frame`'s frame, which the exception's traceback keeps alive, so
the export lasts as long as the exception (`PErr.held`); `dropErr` is the exception being
freed (its handler finished and nothing keeps it), which releases it. `getattr(obj, name,
default)` and `isinstance`'s `__class__` lookup free the `AttributeError` they swallow;
`save_pers` chains its `UnicodeEncodeError` as the `__context__` of the `PicklingError`, which
keeps it alive.

Scope (stated, not proven): the frame is an `io.BytesIO` (always true, written at its end);
`self.write`, `self.framer` and `self.framer.file_write` keep the values `__init__` gave them;
the file does not keep the `memoryview` it is handed past the call; `self.memo` is a `dict`
(user code may hold it, so it is by identity); `reducer_override` and `dispatch_table` are
plain attributes (no property runs code on lookup); an exception is freed exactly when the
model says so (`dropErr`): something else holding it (a stored reference, `sys.last_exc`, a
reference cycle awaiting the collector) keeps the export; `assert` statements run (no `-O`);
classes are by identity, and `_T` is a parameter (`tname`, a pure function of the state): `_T`
(:422-427) reads `type(obj)`, `cls.__module__` and `cls.__qualname__`, tests `module in (None,
'builtins', '__main__')` (identity, then `module.__eq__` on each item and the truth of its
answer) and formats `f'{module}.{cls.__qualname__}'` (`module.__format__`), and here none of
these is assumed to raise or re-enter. Any class, with or without a metaclass, can set
`__module__` to an object whose `__eq__`, `__bool__` or `__format__` raises or runs code; such
classes, and a metaclass whose attribute lookup runs code, are out of scope here
(`PAtoms.lean`'s `pT` models those operations as actions).
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- An exception with its `__notes__`. -/
structure PErr where
  exc : PyExc
  notes : List String := []
  /-- Frames whose `getbuffer()` export this exception keeps alive: `commit_frame`'s local
  `data`, in a frame its traceback holds (a multiset). -/
  held : List Nat := []
  deriving Repr, DecidableEq

/-- The pickler while it runs. -/
structure PS where
  /-- `self.framer.current_frame`: the `BytesIO` (by id) and its contents, or `None`. -/
  frame : Option (Nat × Bytes) := none
  /-- Next id for a new `BytesIO`. -/
  fid : Nat := 0
  /-- Frames with a live export (`f.getbuffer()` inside `commit_frame`), as a multiset. -/
  exp : List Nat := []
  /-- The contents of the `dict` that `self.memo` refers to: `id(obj)` to the memo index, in
  insertion order. -/
  memo : List (Nat × Nat) := []
  /-- The identity of that `dict` (`__init__` made it; user code may hold it). -/
  memoId : Nat := 0
  /-- Other `dict`s by identity (one `self.memo` referred to before user code rebound it). -/
  dicts : List (Nat × List (Nat × Nat)) := []
  /-- What user code changed that `save()` reads: attributes of the pickler, its class and the
  objects (by name; the environment's reads interpret it). -/
  user : List (String × Nat) := []
  /-- `self.proto`. -/
  proto : Nat := 0
  /-- `self.bin`. -/
  bin : Bool := false
  /-- `self.fast` (its truth value). -/
  fast : Bool := false
  /-- `hasattr(self, "_file_write")`: `__init__` ran. -/
  inited : Bool := true
  /-- What the test's callbacks record; no method touches it. -/
  log : List (String × List Nat) := []
  /-- The contents of the `io.BytesIO` that `_dumps` creates (`PGlobal.lean`); only its
  `write` touches it. -/
  out : Bytes := []

abbrev PM := EStateM PErr PS

def throwE {α : Type} (e : PyExc) : PM α := throw ⟨e, [], []⟩

def liftE {α : Type} : Py α → PM α
  | .ok a => pure a
  | .error e => throwE e

/-- `self.framer.file_write(data)`: the user file's `write`. -/
abbrev FileW := Bytes → PM Unit

def noneId : Nat := 0
def notImplId : Nat := 1

/-! ## `_Framer` (`Lib/pickle.py:195-257`) -/

/-- `BytesIO.write` on a buffer with a live export (`Modules/_io/bytesio.c`, `CHECK_EXPORTS`). -/
def bufferErr : PyExc := .named "BufferError" "Existing exports of data: object cannot be re-sized"

/-- `_Framer.write` (:238-242): into the frame (a `BytesIO`, always true), else
`self.file_write(data)`. -/
def fWrite (fw : FileW) (d : Bytes) : PM Unit := fun s =>
  match s.frame with
  | some (i, f) => if i ∈ s.exp then .error ⟨bufferErr, [], []⟩ s else .ok () { s with frame := some (i, f ++ d) }
  | none => fw d s

/-- `data` (the `memoryview` of `f`) is released. -/
def unexp (i : Nat) (s : PS) : PS := { s with exp := s.exp.erase i }

/-- The exception is freed (its handler finished and nothing else refers to it): the exports
its traceback kept alive are released. -/
def dropErr (e : PErr) (s : PS) : PS := { s with exp := e.held.foldl (fun x i => x.erase i) s.exp }

/-- An exception leaving `commit_frame` while `data` exports frame `i`: the traceback keeps the
frame, so the export lives on with the exception. -/
def holdErr (i : Nat) (e : PErr) : PErr := { e with held := i :: e.held }

/-- The `FRAME` header: `FRAME + pack("<Q", n)`. -/
def frameHdr (n : Nat) : Bytes := oFRAME :: leBytes n 8

/-- `_Framer.commit_frame(force)` (:214-236): `if self.current_frame` (a `BytesIO`, always
true); `f.tell()` is the frame's length; `data = f.getbuffer()` exports `f`; the header (only
at 4 bytes or more) and the data go to the file in two calls; then `self.current_frame =
io.BytesIO()` and the return releases `data`. When a write raises, `data` stays in the frame
the traceback holds: the export lives on with the exception (`holdErr`), and the frame is
kept. -/
def fCommit (fw : FileW) (force : Bool) : PM Unit := fun s =>
  match s.frame with
  | none => .ok () s
  | some (i, f) =>
    if f.length ≥ frameSizeTarget ∨ force = true then
      let s1 := { s with exp := i :: s.exp }
      let r1 : EStateM.Result PErr PS Unit :=
        if f.length ≥ frameSizeMin then fw (frameHdr f.length) s1 else .ok () s1
      match r1 with
      | .error e s2 => .error (holdErr i e) s2
      | .ok _ s2 =>
        match fw f s2 with
        | .error e s3 => .error (holdErr i e) s3
        | .ok _ s3 => .ok () { unexp i s3 with frame := some (s3.fid, []), fid := s3.fid + 1 }
    else .ok () s

/-- `_Framer.start_framing` (:206-207): a new `BytesIO`. -/
def fStart : PM Unit := fun s => .ok () { s with frame := some (s.fid, []), fid := s.fid + 1 }

/-- `_Framer.end_framing` (:209-212): only a non-empty frame is committed and dropped. -/
def fEnd (fw : FileW) : PM Unit := fun s =>
  match s.frame with
  | some (_, f) =>
    if f.length > 0 then
      match fCommit fw true s with
      | .error e s1 => .error e s1
      | .ok _ s1 => .ok () { s1 with frame := none }
    else .ok () s
  | none => .ok () s

/-- `_Framer.write_large_bytes(header, payload)` (:244-257): `write = self.file_write`; with a
frame, `commit_frame(force=True)`; then the header and the payload in two calls. -/
def fLarge (fw : FileW) (hdr payload : Bytes) : PM Unit := fun s =>
  let r1 : EStateM.Result PErr PS Unit := if s.frame.isSome then fCommit fw true s else .ok () s
  match r1 with
  | .error e s1 => .error e s1
  | .ok _ s1 =>
    match fw hdr s1 with
    | .error e s2 => .error e s2
    | .ok _ s2 => fw payload s2

/-! ## Memo (`Lib/pickle.py:493-560`) -/

/-- `self.memo[k] = v` on a dict: in place when present, else at the end. -/
def memoStore (k v : Nat) (m : List (Nat × Nat)) : List (Nat × Nat) :=
  if m.any (·.1 == k) then m.map (fun p => if p.1 == k then (k, v) else p) else m ++ [(k, v)]

/-- `_Pickler.put(idx)` (:541-550), reading `self.proto` and `self.bin`. -/
def pPut (s : PS) (idx : Nat) : Py Bytes :=
  if s.proto ≥ 4 then .ok [oMEMOIZE]
  else if s.bin then
    if idx < 256 then .ok [oBINPUT, idx.toUInt8]
    else (oLONG_BINPUT :: ·) <$> packU32 idx
  else .ok (oPUT :: decDigits idx ++ [nl])

/-- `_Pickler.get(i)` (:553-560). -/
def pGet (s : PS) (i : Nat) : Py Bytes :=
  if s.bin then
    if i < 256 then .ok [oBINGET, i.toUInt8]
    else (oLONG_BINGET :: ·) <$> packU32 i
  else .ok (oGET :: decDigits i ++ [nl])

/-- `_Pickler.memoize(obj)` (:518-538): `self.fast` returns at once; `assert id(obj) not in
self.memo` (`AssertionError()`); `idx = len(self.memo)`; `self.write(self.put(idx))`; then
`self.memo[id(obj)] = idx, obj` into the memo as the write left it. -/
def pMemoize (fw : FileW) (o : Nat) : PM Unit := fun s =>
  if s.fast then .ok () s
  else if (s.memo.lookup o).isSome then .error ⟨.assertionError "", [], []⟩ s
  else
    let idx := s.memo.length
    match pPut s idx with
    | .error e => .error ⟨e, [], []⟩ s
    | .ok d =>
      match fWrite fw d s with
      | .error e s1 => .error e s1
      | .ok _ s1 => .ok () { s1 with memo := memoStore o idx s1.memo }

/-- `dict.clear()` on the `dict` with identity `d`: in place, so every reference to it sees
it empty. -/
def dictClear (d : Nat) (s : PS) : PS :=
  if d = s.memoId then { s with memo := [] }
  else { s with dicts := s.dicts.map fun p => if p.1 = d then (d, []) else p }

/-- The `dict` with identity `d`, as user code holding it sees it. -/
def dictOf (s : PS) (d : Nat) : List (Nat × Nat) :=
  if d = s.memoId then s.memo else (s.dicts.lookup d).getD []

/-- `_Pickler.clear_memo()` (:493-501): `self.memo.clear()`, the `dict` `self.memo` refers to
cleared in place. -/
def pClearMemo : PM Unit := fun s => .ok () (dictClear s.memoId s)

/-! ## `dump` (:503-516) -/

/-- `pack("<B", n)`. -/
def packB (n : Nat) : Py Bytes :=
  if n ≤ 255 then .ok [n.toUInt8] else .error (structError "'B' format requires 0 <= number <= 255")

/-- `_Pickler.dump(obj)` (:503-516); `sv` is `self.save` (a method a subclass may override),
`cls` is `self.__class__.__name__`. `self.proto` is read where each line reads it. -/
def pDump (fw : FileW) (cls : String) (sv : Nat → Bool → PM Unit) (o : Nat) : PM Unit := fun s =>
  if ¬ s.inited then .error ⟨picklingError s!"Pickler.__init__() was not called by {cls}.__init__()", [], []⟩ s
  else
    let r1 : EStateM.Result PErr PS Unit :=
      if s.proto ≥ 2 then
        match packB s.proto with
        | .ok b => fWrite fw (oPROTO :: b) s
        | .error e => .error ⟨e, [], []⟩ s
      else .ok () s
    match r1 with
    | .error e s1 => .error e s1
    | .ok _ s1 =>
      let r2 : EStateM.Result PErr PS Unit := if s1.proto ≥ 4 then fStart s1 else .ok () s1
      match r2 with
      | .error e s2 => .error e s2
      | .ok _ s2 =>
        match sv o true s2 with
        | .error e s3 => .error e s3
        | .ok _ s3 =>
          match fWrite fw [oSTOP] s3 with
          | .error e s4 => .error e s4
          | .ok _ s4 => fEnd fw s4

/-! ## `save_pers` (:640-650) -/

/-- The `UnicodeEncodeError` of `str.encode('ascii')` (caught, so its message never shows). -/
def asciiUEE : PyExc := .named "UnicodeEncodeError" "'ascii' codec can't encode"

/-- `isinstance(e, UnicodeEncodeError)`: the class itself or a user subclass (`sub`). -/
def isUEE (sub : PyExc → Bool) (e : PyExc) : Bool := e.className == "UnicodeEncodeError" || sub e

/-- `_Pickler.save_pers(pid)` (:640-650): `self.bin` gives `self.save(pid,
save_persistent_id=False)` then `BINPERSID`; else, inside `try`, `str(pid)` (any action),
`.encode("ascii")`, and the write, where a `UnicodeEncodeError` from any of them becomes
`PicklingError("persistent IDs in protocol 0 must be ASCII strings")`. -/
def pSavePers (fw : FileW) (sv : Nat → Bool → PM Unit) (strOf : Nat → PM (List Nat))
    (sub : PyExc → Bool) (pid : Nat) : PM Unit := fun s =>
  if s.bin then
    match sv pid false s with
    | .error e s1 => .error e s1
    | .ok _ s1 => fWrite fw [oBINPERSID] s1
  else
    let r : EStateM.Result PErr PS Unit :=
      match strOf pid s with
      | .error e s1 => .error e s1
      | .ok t s1 =>
        if t.all (· < 128) then fWrite fw (oPERSID :: t.map Nat.toUInt8 ++ [nl]) s1
        else .error ⟨asciiUEE, [], []⟩ s1
    match r with
    | .ok _ s1 => .ok () s1
    | .error e s1 =>
      if isUEE sub e.exc then .error ⟨picklingError "persistent IDs in protocol 0 must be ASCII strings", [], e.held⟩ s1
      else .error e s1

/-! ## `persistent_id` (:636-638) -/

/-- `_Pickler.persistent_id(obj)` (:636-638): `return None`, for every object, the state
untouched. -/
def pPersistentId : Nat → PM Nat := fun _ s => .ok noneId s

/-! ## `save` (:562-634) -/

/-- What `save()` asks of `self`, the object and what reductions return. -/
structure SEnv where
  /-- `self.persistent_id(obj)` (default `None`; a subclass may override). -/
  pid : Nat → PM Nat
  /-- `self.save_pers(pid)`. -/
  savePers : Nat → PM Unit
  /-- `getattr(self, "reducer_override", _NoValue)` in the state it is read in: absent, or the
  bound method. -/
  ro : PS → Option (Nat → PM Nat)
  /-- `type(obj)` (by identity) in the state it is read in. -/
  ty : PS → Nat → Nat
  /-- `self.dispatch.get(t)` in the state it is read in: the unbound `save_*` method of an
  exact type, called as `f(self, obj)`. -/
  disp : PS → Nat → Option (Nat → PM Unit)
  /-- `getattr(self, 'dispatch_table', copyreg.dispatch_table).get(t, _NoValue)` (any action;
  `none` is `_NoValue`). -/
  dtGet : Nat → PM (Option Nat)
  /-- `issubclass(t, type)` (a read of the MRO) in the state it is read in. -/
  isMeta : PS → Nat → Bool
  /-- `getattr(obj, name)`. -/
  ga : Nat → List Nat → PM Nat
  /-- `isinstance(e, AttributeError)`. -/
  isAttr : PyExc → Bool
  /-- `reduce(obj)` for a `reducer_override` or `dispatch_table` entry. -/
  call1 : Nat → Nat → PM Nat
  /-- `reduce(self.proto)` (`__reduce_ex__`). -/
  callP : Nat → Nat → PM Nat
  /-- `reduce()` (`__reduce__`). -/
  call0 : Nat → PM Nat
  /-- `PyObject_TypeCheck` against `str` and `tuple`, in the state it is read in. -/
  tyStr : PS → Nat → Bool
  tyTuple : PS → Nat → Bool
  /-- `object_isinstance`'s test of a `__class__` answer against `str` and `tuple`. -/
  clsStr : Nat → Nat → Bool
  clsTuple : Nat → Nat → Bool
  /-- `len(rv)`. -/
  len : Nat → PM Nat
  /-- `*rv` (the items, by iteration). -/
  items : Nat → PM (List Nat)
  /-- `self.save_reduce(*args, obj=obj)`. -/
  saveReduce : List Nat → Nat → PM Unit
  /-- `self.save_global(obj)` and `self.save_global(obj, rv)`. -/
  saveGlobal : Nat → Option Nat → PM Unit
  /-- `_T(x)` (:422-427): the name of `type(x)`, in the state it is formatted in. -/
  tname : PS → Nat → String

def nameReduceEx : List Nat := "__reduce_ex__".toList.map Char.toNat
def nameReduce : List Nat := "__reduce__".toList.map Char.toNat
def nameClassP : List Nat := "__class__".toList.map Char.toNat

/-- `getattr(obj, name, default)`: an `AttributeError` (any subclass) gives the default
(`none`), anything else propagates. -/
def getOpt (E : SEnv) (o : Nat) (nm : List Nat) : PM (Option Nat) := fun s =>
  match E.ga o nm s with
  | .ok v s1 => .ok (some v) s1
  | .error e s1 => if E.isAttr e.exc then .ok none (dropErr e s1) else .error e s1

/-- `isinstance(o, cls)` for `cls` a built-in type whose type is exactly `type`
(`Objects/abstract.c:2603-2647`): the type check, else the `__class__` lookup (user code; an
`AttributeError` means `False`). -/
def isInst (E : SEnv) (tyOk : PS → Nat → Bool) (clsOk : Nat → Nat → Bool) (o : Nat) : PM Bool := fun s =>
  if tyOk s o then .ok true s
  else
    match getOpt E o nameClassP s with
    | .error e s1 => .error e s1
    | .ok none s1 => .ok false s1
    | .ok (some c) s1 => .ok (clsOk o c) s1

/-- The note `save()` adds (:633). -/
def addNote (n : String) (e : PErr) : PErr := { e with notes := e.notes ++ [n] }

/-- `save()` from the reduce value on (:617-634): `isinstance(rv, str)` outside the `try`;
inside it the tuple check, `len(rv)`, the 2-6 check, `*rv` and `self.save_reduce(obj=obj,
*rv)`, every exception getting the note `when serializing <_T(obj)> object`. -/
def pReduceValue (E : SEnv) (o rv : Nat) : PM Unit := fun s =>
  match isInst E E.tyStr E.clsStr rv s with
  | .error e s1 => .error e s1
  | .ok true s1 => E.saveGlobal o (some rv) s1
  | .ok false s1 =>
    let r : EStateM.Result PErr PS Unit :=
      match isInst E E.tyTuple E.clsTuple rv s1 with
      | .error e s2 => .error e s2
      | .ok false s2 =>
        .error ⟨picklingError s!"__reduce__ must return a string or tuple, not {E.tname s2 rv}", [], []⟩ s2
      | .ok true s2 =>
        match E.len rv s2 with
        | .error e s3 => .error e s3
        | .ok l s3 =>
          if ¬ (2 ≤ l ∧ l ≤ 6) then
            .error ⟨picklingError "tuple returned by __reduce__ must contain 2 through 6 elements", [], []⟩ s3
          else
            match E.items rv s3 with
            | .error e s4 => .error e s4
            | .ok args s4 => E.saveReduce args o s4
    match r with
    | .ok u s5 => .ok u s5
    | .error e s5 => .error (addNote s!"when serializing {E.tname s5 o} object" e) s5

/-- `save()` after `rv is NotImplemented` (:585-614): the `dispatch` entry of the exact type;
else the dispatch table's reduction; else `save_global` for a class (a type subclass of
`type`); else `__reduce_ex__(self.proto)`, else `__reduce__()`, else `PicklingError`. -/
def pSaveByType (E : SEnv) (o : Nat) : PM Unit := fun s =>
  let t := E.ty s o
  match E.disp s t with
  | some f => f o s
  | none =>
    match E.dtGet t s with
    | .error e s1 => .error e s1
    | .ok (some r) s1 =>
      match E.call1 r o s1 with
      | .error e s2 => .error e s2
      | .ok rv s2 => pReduceValue E o rv s2
    | .ok none s1 =>
      if E.isMeta s1 t then E.saveGlobal o none s1
      else
        match getOpt E o nameReduceEx s1 with
        | .error e s2 => .error e s2
        | .ok (some r) s2 =>
          match E.callP r s2.proto s2 with
          | .error e s3 => .error e s3
          | .ok rv s3 => pReduceValue E o rv s3
        | .ok none s2 =>
          match getOpt E o nameReduce s2 with
          | .error e s3 => .error e s3
          | .ok (some r) s3 =>
            match E.call0 r s3 with
            | .error e s4 => .error e s4
            | .ok rv s4 => pReduceValue E o rv s4
          | .ok none s3 => .error ⟨picklingError s!"Can't pickle {E.tname s3 t} object", [], []⟩ s3

/-- `save()` past the memo (:576-634): `getattr(self, "reducer_override", _NoValue)` read in
the state the memo check left, called with the object when present; `NotImplemented` (or
none) goes by type, anything else is the reduce value. -/
def pSaveFresh (E : SEnv) (o : Nat) : PM Unit := fun s =>
  let rr : EStateM.Result PErr PS Nat :=
    match E.ro s with
    | some r => r o s
    | none => .ok notImplId s
  match rr with
  | .error e s3 => .error e s3
  | .ok rv s3 => if rv = notImplId then pSaveByType E o s3 else pReduceValue E o rv s3

/-- `_Pickler.save(obj, save_persistent_id)` (:562-634): `self.framer.commit_frame()`; the
persistent id; the memo (`self.memo.get(id(obj))`, the `dict` as the calls before left it;
`self.get` of the stored index through the framer); then `pSaveFresh`. -/
def pSave (fw : FileW) (E : SEnv) (o : Nat) (spid : Bool) : PM Unit := fun s =>
  match fCommit fw false s with
  | .error e s1 => .error e s1
  | .ok _ s1 =>
    let rp : EStateM.Result PErr PS Nat := if spid then E.pid o s1 else .ok noneId s1
    match rp with
    | .error e s2 => .error e s2
    | .ok pid s2 =>
      if pid ≠ noneId then E.savePers pid s2
      else
        match s2.memo.lookup o with
        | some idx =>
          match pGet s2 idx with
          | .ok d => fWrite fw d s2
          | .error e => .error ⟨e, [], []⟩ s2
        | none => pSaveFresh E o s2

/-! ## `save_float` (:853-857) -/

/-- `pack('>d', x)`: the bits big-endian. -/
def beBits (x : Binary64.F64) : Bytes := (leBytes x.bits 8).reverse

/-- `_Pickler.save_float(obj)` (:853-857): `BINFLOAT` and the big-endian bits with `self.bin`,
else `FLOAT`, `repr(obj)` and a newline. `float_repr` is total on binary64 (`none` is the
model's fuel only). -/
def pSaveFloat (fw : FileW) (x : Binary64.F64) : PM Unit := fun s =>
  if s.bin then fWrite fw (oBINFLOAT :: beBits x) s
  else
    match Binary64.float_repr x with
    | some r => fWrite fw (oFLOAT :: r.map Nat.toUInt8 ++ [nl]) s
    | none => .error ⟨.modelFuel, [], []⟩ s

end PyLean.Pickle.P
