import PyLean.Pickle.PBatchProps

/-!
The `_Pickler` savers of `bytes`, `bytearray`, `PickleBuffer` and `str`, and `_T`
(`Lib/pickle.py:422-427`, `:860-956`, 3.15.2), over a user file and user callbacks as in
`PModel.lean`. Objects are by identity; the methods these call on `self` (`save_reduce`,
`_save_bytes_no_memo`, `_save_bytearray_no_memo`) are parameters, since a subclass may
override them (each has its own row); `self.memoize` and `self.write` are the methods of
`_Pickler` and `_Framer` (`pMemoize`, `fWrite`, `fLarge`).

Scope (stated, not proven), besides `PModel.lean`'s: `self._buffer_callback`, `self.proto` and
`self.bin` are read from the state where the source reads them; `str(obj, 'latin1')` and
`bytes(obj)` run no user code and give an object whose identity is a function of the state (a
one-character `str` or one-byte `bytes` may be a cached singleton, which the memo then sees);
the file reads a large payload while `write` runs (it does not keep the object past the call);
there is no recursion bound here (the frame counts of `EncRec.lean` are a separate model), so
the codec lookup `tmp.encode('raw-unicode-escape')` makes on first use is not visible; the
class of `_T` is by identity, with `__qualname__` a `str` (the `type` setter enforces it) and
the lookups `type(obj)`, `cls.__module__` and `cls.__qualname__` running no code (a metaclass
whose attribute lookup runs code is out of scope); the `__module__` object's `__eq__`, the
truth of its answers and its `__format__` are actions (`TEnv.eqLit`, `TEnv.fmt`), so a class
that sets `__module__` to an object whose comparisons or formatting raise is in scope.
-/

namespace PyLean.Pickle.P

open PyLean PyLean.Pickle

/-- `pack("<Q", n)`. -/
def packQ (n : Nat) : Py Bytes :=
  if n ≤ 18446744073709551615 then .ok (leBytes n 8)
  else .error (structError "'Q' format requires 0 <= number <= 18446744073709551615")

/-- Lift a `Py` result into the pickler. -/
def liftR {α : Type} (r : Py α) (k : α → PM Unit) : PM Unit := fun s =>
  match r with
  | .ok a => k a s
  | .error e => .error ⟨e, [], []⟩ s

/-- `self._write_large_bytes(header, payload)` where the payload is the object itself, read when
`write(payload)` runs (after the frame commit and the header, both of which call the file). -/
def fLargeObj (fw : FileW) (hdr : Bytes) (payload : PS → Bytes) : PM Unit := fun s =>
  let r1 : EStateM.Result PErr PS Unit := if s.frame.isSome then fCommit fw true s else .ok () s
  match r1 with
  | .error e s1 => .error e s1
  | .ok _ s1 =>
    match fw hdr s1 with
    | .error e s2 => .error e s2
    | .ok _ s2 => fw (payload s2) s2

/-! ## `bytes` and `bytearray` (:860-904) -/

/-- What the `bytes`/`bytearray` savers ask of `self` and Python. -/
structure BEnv where
  /-- `self.save_reduce(func, args, obj=obj)`: the function, the items of the new `args`
  tuple, the object. -/
  saveReduce : Nat → List Nat → Nat → PM Unit
  /-- `self._save_bytes_no_memo(obj)` / `self._save_bytearray_no_memo(obj)`. -/
  noMemo : Nat → PM Unit
  /-- The contents of a `bytes` or `bytearray` object, in the state they are read in. -/
  data : PS → Nat → Bytes
  /-- `str(obj, 'latin1')`: the new `str`'s identity. -/
  latin1Str : PS → Bytes → Nat
  /-- `bytes(obj)`: the new `bytes`' identity. -/
  bytesCopy : PS → Bytes → Nat
  /-- The objects `bytes`, `bytearray`, `codecs.encode` and the constant `'latin1'`. -/
  bytesCls : Nat
  bytearrayCls : Nat
  codecsEncode : Nat
  latin1Name : Nat

/-- `_Pickler._save_bytes_no_memo(obj)` (:860-872): `assert self.proto >= 3`; up to 255 bytes
`SHORT_BINBYTES`; past `0xffffffff` from protocol 4 `BINBYTES8` outside the frame; from 64 KiB
`BINBYTES` outside the frame; else `BINBYTES` (the `pack("<I", n)` raising `struct.error` past
`0xffffffff`). -/
def pBytesNoMemo (B : BEnv) (fw : FileW) (o : Nat) : PM Unit := fun s =>
  if ¬ s.proto ≥ 3 then .error ⟨.assertionError "", [], []⟩ s
  else
    let b := B.data s o
    let n := b.length
    if n ≤ 0xff then fWrite fw (oSHORT_BINBYTES :: n.toUInt8 :: b) s
    else if n > 0xffffffff ∧ s.proto ≥ 4 then liftR (packQ n) (fun h => fLarge fw (oBINBYTES8 :: h) b) s
    else if n ≥ frameSizeTarget then liftR (packU32 n) (fun h => fLarge fw (oBINBYTES :: h) b) s
    else liftR (packU32 n) (fun h => fWrite fw (oBINBYTES :: h ++ b)) s

/-- `_Pickler.save_bytes(obj)` (:874-883): below protocol 3 `save_reduce(bytes, (), obj=obj)`
for an empty object, else `save_reduce(codecs.encode, (str(obj, 'latin1'), 'latin1'),
obj=obj)`; from 3 `self._save_bytes_no_memo(obj)` then `self.memoize(obj)`. -/
def pSaveBytes (B : BEnv) (fw : FileW) (o : Nat) : PM Unit := fun s =>
  if s.proto < 3 then
    if B.data s o = [] then B.saveReduce B.bytesCls [] o s
    else B.saveReduce B.codecsEncode [B.latin1Str s (B.data s o), B.latin1Name] o s
  else seq2 (B.noMemo o) (pMemoize fw o) s

/-- `_Pickler._save_bytearray_no_memo(obj)` (:886-894): `assert self.proto >= 5`; `BYTEARRAY8`
and `pack("<Q", n)`, outside the frame from 64 KiB (the payload is the `bytearray` itself, read
when the file's `write` gets it), else in one write. -/
def pBytearrayNoMemo (B : BEnv) (fw : FileW) (o : Nat) : PM Unit := fun s =>
  if ¬ s.proto ≥ 5 then .error ⟨.assertionError "", [], []⟩ s
  else
    let n := (B.data s o).length
    if n ≥ frameSizeTarget then liftR (packQ n) (fun h => fLargeObj fw (oBYTEARRAY8 :: h) (fun t => B.data t o)) s
    else liftR (packQ n) (fun h => fWrite fw (oBYTEARRAY8 :: h ++ B.data s o)) s

/-- `_Pickler.save_bytearray(obj)` (:896-904): below protocol 5 `save_reduce(bytearray, (),
obj=obj)` for an empty object, else `save_reduce(bytearray, (bytes(obj),), obj=obj)`; from 5
`self._save_bytearray_no_memo(obj)` then `self.memoize(obj)`. -/
def pSaveBytearray (B : BEnv) (fw : FileW) (o : Nat) : PM Unit := fun s =>
  if s.proto < 5 then
    if B.data s o = [] then B.saveReduce B.bytearrayCls [] o s
    else B.saveReduce B.bytearrayCls [B.bytesCopy s (B.data s o)] o s
  else seq2 (B.noMemo o) (pMemoize fw o) s

/-! ## `str` (:936-956) -/

/-- `_Pickler.save_str(obj)` (:936-956): with `self.bin`, the UTF-8 (`surrogatepass`) bytes as
`SHORT_BINUNICODE` (to 255 bytes from protocol 4), `BINUNICODE8` outside the frame (past
`0xffffffff` from 4), `BINUNICODE` outside the frame (from 64 KiB; `pack("<I")` raises past
`0xffffffff`) or `BINUNICODE` in one write; else `UNICODE`, the text with `\`, NUL, `\n`, `\r`
and `\x1a` replaced by `\uXXXX` and encoded `raw-unicode-escape`, and a newline; then
`self.memoize(obj)`. -/
def pSaveStr (fw : FileW) (o : Nat) (str : List Nat) : PM Unit := fun s =>
  let r : EStateM.Result PErr PS Unit :=
    if s.bin then
      let enc := utf8Enc str
      let n := enc.length
      if n ≤ 0xff ∧ s.proto ≥ 4 then fWrite fw (oSHORT_BINUNICODE :: n.toUInt8 :: enc) s
      else if n > 0xffffffff ∧ s.proto ≥ 4 then liftR (packQ n) (fun h => fLarge fw (oBINUNICODE8 :: h) enc) s
      else if n ≥ frameSizeTarget then liftR (packU32 n) (fun h => fLarge fw (oBINUNICODE :: h) enc) s
      else liftR (packU32 n) (fun h => fWrite fw (oBINUNICODE :: h ++ enc)) s
    else fWrite fw (oUNICODE :: rueEncode (pyStrEscape str) ++ [nl]) s
  match r with
  | .error e s1 => .error e s1
  | .ok _ s1 => pMemoize fw o s1

/-! ## `PickleBuffer` (:908-932) -/

/-- What `save_picklebuffer` asks of the object and `self`. -/
structure PBEnv where
  /-- `obj.raw()`: a new `memoryview` (any action: a released buffer or a non-contiguous one
  raises). -/
  raw : Nat → PM Nat
  /-- `m.contiguous`, `m.readonly` (fixed when the view is made). -/
  contig : Nat → Bool
  readonly : Nat → Bool
  /-- `m.tobytes()`: the bytes the view sees in the state it is called in. -/
  tobytes : PS → Nat → Bytes
  /-- Leaving `with obj.raw() as m` (`m.release()`, any action). -/
  release : Nat → PM Unit
  /-- `self._buffer_callback` in the state it is read in (`none` is `None`). -/
  bufCb : PS → Option Nat
  /-- `bool(self._buffer_callback(obj))`. -/
  callCb : Nat → Nat → PM Bool
  /-- `self._save_bytes_no_memo(buf)`, `self._save_bytearray_no_memo(buf)` on the new copy. -/
  noMemoB : Bytes → PM Unit
  noMemoBA : Bytes → PM Unit

/-- `with ... as m: body`: the body, then `release`; when the body raised, `release` runs and
its own exception replaces the body's (else the body's is re-raised). -/
def withRelease (P : PBEnv) (m : Nat) (body : PM Unit) : PM Unit := fun s =>
  match body s with
  | .ok _ s1 => P.release m s1
  | .error e s1 =>
    match P.release m s1 with
    | .ok _ s2 => .error e s2
    | .error e2 s2 => .error e2 s2

def pbProtoMsg : String := "PickleBuffer can only be pickled with protocol >= 5"
def pbContigMsg : String := "PickleBuffer can not be pickled when pointing to a non-contiguous buffer"

/-- `_Pickler.save_picklebuffer(obj)` (:908-932). -/
def pSavePicklebuffer (P : PBEnv) (fw : FileW) (o : Nat) : PM Unit := fun s =>
  if s.proto < 5 then .error ⟨picklingError pbProtoMsg, [], []⟩ s
  else
    match P.raw o s with
    | .error e s1 => .error e s1
    | .ok m s1 =>
      withRelease P m (fun t =>
        if ¬ P.contig m then .error ⟨picklingError pbContigMsg, [], []⟩ t
        else
          let r : EStateM.Result PErr PS Bool :=
            match P.bufCb t with
            | none => .ok true t
            | some cb => P.callCb cb o t
          match r with
          | .error e t1 => .error e t1
          | .ok inBand t1 =>
            if inBand then
              let buf := P.tobytes t1 m
              seq2 (if P.readonly m then P.noMemoB buf else P.noMemoBA buf) (pMemoize fw o) t1
            else
              seq2 (fWrite fw [oNEXT_BUFFER])
                (fun t2 => if P.readonly m then fWrite fw [oREADONLY_BUFFER] t2 else .ok () t2) t1) s1

/-! ## `_T` (:422-427) -/

/-- What `_T` reads. -/
structure TEnv where
  /-- `type(obj)` in the state it is read in. -/
  ty : PS → Nat → Nat
  /-- `cls.__module__` (any object: a class body or an assignment may set it). -/
  modOf : PS → Nat → Nat
  /-- `cls.__qualname__`. -/
  qualOf : PS → Nat → String
  /-- `PyObject_RichCompareBool(item, module, Py_EQ)` for the tuple items `None`,
  `'builtins'`, `'__main__'` (identity first, then `__eq__` both ways and `bool`: user code). -/
  eqLit : Nat → Nat → PM Bool
  /-- `format(module, '')` (user `__format__`). -/
  fmt : Nat → PM String
  /-- The objects `None`, `'builtins'`, `'__main__'` (the tuple's items). -/
  litNone : Nat
  litBuiltins : Nat
  litMain : Nat

/-- `module in (None, 'builtins', '__main__')`: the items in order, stopping at the first
equal one. -/
def inLits (T : TEnv) (m : Nat) : PM Bool := fun s =>
  match T.eqLit T.litNone m s with
  | .error e s1 => .error e s1
  | .ok true s1 => .ok true s1
  | .ok false s1 =>
    match T.eqLit T.litBuiltins m s1 with
    | .error e s2 => .error e s2
    | .ok true s2 => .ok true s2
    | .ok false s2 => T.eqLit T.litMain m s2

/-- `_T(obj)` (:422-427): `cls = type(obj)`, `module = cls.__module__`; the qualified name when
`module in (None, 'builtins', '__main__')`, else `f'{module}.{cls.__qualname__}'`. -/
def pT (T : TEnv) (o : Nat) : EStateM PErr PS String := fun s =>
  let cls := T.ty s o
  let m := T.modOf s cls
  match inLits T m s with
  | .error e s1 => .error e s1
  | .ok true s1 => .ok (T.qualOf s1 cls) s1
  | .ok false s1 =>
    match T.fmt m s1 with
    | .error e s2 => .error e s2
    | .ok ms s2 => .ok (ms ++ "." ++ T.qualOf s2 cls) s2

end PyLean.Pickle.P
