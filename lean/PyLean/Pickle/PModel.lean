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

Scope (stated, not proven): the frame is an `io.BytesIO` (always true, written at its end);
`self.write`, `self.framer` and `self.framer.file_write` keep the values `__init__` gave them;
the file does not keep the `memoryview` it is handed past the call; `assert` statements run
(no `-O`); classes are by identity (a metaclass overriding `__eq__`/`__hash__`/`__qualname__`
is out of scope), so `_T` is a parameter (`tname`).
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- An exception with its `__notes__`. -/
structure PErr where
  exc : PyExc
  notes : List String := []
  deriving Repr, DecidableEq

/-- The pickler while it runs. -/
structure PS where
  /-- `self.framer.current_frame`: the `BytesIO` (by id) and its contents, or `None`. -/
  frame : Option (Nat × Bytes) := none
  /-- Next id for a new `BytesIO`. -/
  fid : Nat := 0
  /-- Frames with a live export (`f.getbuffer()` inside `commit_frame`), as a multiset. -/
  exp : List Nat := []
  /-- `self.memo`: `id(obj)` to the memo index, in insertion order. -/
  memo : List (Nat × Nat) := []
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

abbrev PM := EStateM PErr PS

def throwE {α : Type} (e : PyExc) : PM α := throw ⟨e, []⟩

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
  | some (i, f) => if i ∈ s.exp then .error ⟨bufferErr, []⟩ s else .ok () { s with frame := some (i, f ++ d) }
  | none => fw d s

/-- `data` (the `memoryview` of `f`) is released. -/
def unexp (i : Nat) (s : PS) : PS := { s with exp := s.exp.erase i }

/-- The `FRAME` header: `FRAME + pack("<Q", n)`. -/
def frameHdr (n : Nat) : Bytes := oFRAME :: leBytes n 8

/-- `_Framer.commit_frame(force)` (:214-236): `if self.current_frame` (a `BytesIO`, always
true); `f.tell()` is the frame's length; `data = f.getbuffer()` exports `f` until the method
returns or raises; the header (only at 4 bytes or more) and the data go to the file in two
calls; then `self.current_frame = io.BytesIO()`. -/
def fCommit (fw : FileW) (force : Bool) : PM Unit := fun s =>
  match s.frame with
  | none => .ok () s
  | some (i, f) =>
    if f.length ≥ frameSizeTarget ∨ force = true then
      let s1 := { s with exp := i :: s.exp }
      let r1 : EStateM.Result PErr PS Unit :=
        if f.length ≥ frameSizeMin then fw (frameHdr f.length) s1 else .ok () s1
      match r1 with
      | .error e s2 => .error e (unexp i s2)
      | .ok _ s2 =>
        match fw f s2 with
        | .error e s3 => .error e (unexp i s3)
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
  else if (s.memo.lookup o).isSome then .error ⟨.assertionError "", []⟩ s
  else
    let idx := s.memo.length
    match pPut s idx with
    | .error e => .error ⟨e, []⟩ s
    | .ok d =>
      match fWrite fw d s with
      | .error e s1 => .error e s1
      | .ok _ s1 => .ok () { s1 with memo := memoStore o idx s1.memo }

/-- `_Pickler.clear_memo()` (:493-501): `self.memo.clear()`. -/
def pClearMemo : PM Unit := fun s => .ok () { s with memo := [] }

/-! ## `dump` (:503-516) -/

/-- `pack("<B", n)`. -/
def packB (n : Nat) : Py Bytes :=
  if n ≤ 255 then .ok [n.toUInt8] else .error (structError "'B' format requires 0 <= number <= 255")

/-- `_Pickler.dump(obj)` (:503-516); `sv` is `self.save` (a method a subclass may override),
`cls` is `self.__class__.__name__`. `self.proto` is read where each line reads it. -/
def pDump (fw : FileW) (cls : String) (sv : Nat → Bool → PM Unit) (o : Nat) : PM Unit := fun s =>
  if ¬ s.inited then .error ⟨picklingError s!"Pickler.__init__() was not called by {cls}.__init__()", []⟩ s
  else
    let r1 : EStateM.Result PErr PS Unit :=
      if s.proto ≥ 2 then
        match packB s.proto with
        | .ok b => fWrite fw (oPROTO :: b) s
        | .error e => .error ⟨e, []⟩ s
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
        else .error ⟨asciiUEE, []⟩ s1
    match r with
    | .ok _ s1 => .ok () s1
    | .error e s1 =>
      if isUEE sub e.exc then .error ⟨picklingError "persistent IDs in protocol 0 must be ASCII strings", []⟩ s1
      else .error e s1

/-! ## `save` (:562-634) -/

/-- What `save()` asks of `self`, the object and what reductions return. -/
structure SEnv where
  /-- `self.persistent_id(obj)` (default `None`; a subclass may override). -/
  pid : Nat → PM Nat
  /-- `self.save_pers(pid)`. -/
  savePers : Nat → PM Unit
  /-- `getattr(self, "reducer_override", _NoValue)`: absent, or the bound method. -/
  ro : Option (Nat → PM Nat)
  /-- `type(obj)` (by identity). -/
  ty : Nat → Nat
  /-- `self.dispatch.get(t)`: the unbound `save_*` method of an exact type, called as
  `f(self, obj)`. -/
  disp : Nat → Option (Nat → PM Unit)
  /-- `getattr(self, 'dispatch_table', copyreg.dispatch_table).get(t, _NoValue)` (any action;
  `none` is `_NoValue`). -/
  dtGet : Nat → PM (Option Nat)
  /-- `issubclass(t, type)` (a read of the MRO). -/
  isMeta : Nat → Bool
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
  /-- `PyObject_TypeCheck` against `str` and `tuple`. -/
  tyStr : Nat → Bool
  tyTuple : Nat → Bool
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
  /-- `_T(x)` (:422-427): the name of `type(x)`. -/
  tname : Nat → String

def nameReduceEx : List Nat := "__reduce_ex__".toList.map Char.toNat
def nameReduce : List Nat := "__reduce__".toList.map Char.toNat
def nameClassP : List Nat := "__class__".toList.map Char.toNat

/-- `getattr(obj, name, default)`: an `AttributeError` (any subclass) gives the default
(`none`), anything else propagates. -/
def getOpt (E : SEnv) (o : Nat) (nm : List Nat) : PM (Option Nat) := fun s =>
  match E.ga o nm s with
  | .ok v s1 => .ok (some v) s1
  | .error e s1 => if E.isAttr e.exc then .ok none s1 else .error e s1

/-- `isinstance(o, cls)` for `cls` a built-in type whose type is exactly `type`
(`Objects/abstract.c:2603-2647`): the type check, else the `__class__` lookup (user code; an
`AttributeError` means `False`). -/
def isInst (E : SEnv) (tyOk : Nat → Bool) (clsOk : Nat → Nat → Bool) (o : Nat) : PM Bool := fun s =>
  if tyOk o then .ok true s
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
        .error ⟨picklingError s!"__reduce__ must return a string or tuple, not {E.tname rv}", []⟩ s2
      | .ok true s2 =>
        match E.len rv s2 with
        | .error e s3 => .error e s3
        | .ok l s3 =>
          if ¬ (2 ≤ l ∧ l ≤ 6) then
            .error ⟨picklingError "tuple returned by __reduce__ must contain 2 through 6 elements", []⟩ s3
          else
            match E.items rv s3 with
            | .error e s4 => .error e s4
            | .ok args s4 => E.saveReduce args o s4
    match r with
    | .ok u s5 => .ok u s5
    | .error e s5 => .error (addNote s!"when serializing {E.tname o} object" e) s5

/-- `save()` after `rv is NotImplemented` (:585-614): the `dispatch` entry of the exact type;
else the dispatch table's reduction; else `save_global` for a class (a type subclass of
`type`); else `__reduce_ex__(self.proto)`, else `__reduce__()`, else `PicklingError`. -/
def pSaveByType (E : SEnv) (o : Nat) : PM Unit := fun s =>
  let t := E.ty o
  match E.disp t with
  | some f => f o s
  | none =>
    match E.dtGet t s with
    | .error e s1 => .error e s1
    | .ok (some r) s1 =>
      match E.call1 r o s1 with
      | .error e s2 => .error e s2
      | .ok rv s2 => pReduceValue E o rv s2
    | .ok none s1 =>
      if E.isMeta t then E.saveGlobal o none s1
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
          | .ok none s3 => .error ⟨picklingError s!"Can't pickle {E.tname t} object", []⟩ s3

/-- `_Pickler.save(obj, save_persistent_id)` (:562-634): `self.framer.commit_frame()`; the
persistent id; the memo (`self.get` of the stored index through the framer); the
`reducer_override`; then by type or by the reduce value. -/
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
          | .error e => .error ⟨e, []⟩ s2
        | none =>
          let rr : EStateM.Result PErr PS Nat :=
            match E.ro with
            | some r => r o s2
            | none => .ok notImplId s2
          match rr with
          | .error e s3 => .error e s3
          | .ok rv s3 => if rv = notImplId then pSaveByType E o s3 else pReduceValue E o rv s3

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
    | none => .error ⟨.modelFuel, []⟩ s

end PyLean.Pickle.P
