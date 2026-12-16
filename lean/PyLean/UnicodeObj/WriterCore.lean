import PyLean.UnicodeObj.ObjectWriter

/-!
The private `_PyUnicodeWriter`, field by field: Objects/unicode_writer.c:66-616, CPython 3.15.2,
with the macros `_PyUnicodeWriter_Prepare` and `_PyUnicodeWriter_PrepareKind`
(Include/cpython/unicodeobject.h:561-567, 581-584) and `_PyUnicodeWriter_WriteCharInline`
(Include/internal/pycore_unicodeobject.h:126-135).

`UWriter` in `ObjectWriter.lean` keeps only the text and `writer->maxchar`. This file has every field
of the struct (Include/cpython/unicodeobject.h:527-547): `buffer`, `kind`, `maxchar`, `size`, `pos`,
`min_length`, `min_char`, `overallocate`, `readonly`; `data` is `PyUnicode_DATA(buffer)`, so it is
the buffer itself here. `WriterCoreProps.lean` shows the two agree.

Scope and representation:
* A `str` object is `SObj`: all `PyUnicode_GET_LENGTH` characters, its
  `PyUnicode_MAX_CHAR_VALUE`, and where it comes from, which decides identity and whether
  `_PyUnicode_IsModifiable` (unicodeobject.c:1748-1764) holds: only a str this writer allocated is
  referenced once. The caller's str of a readonly `WriteStr`, and the empty and `LATIN1` singletons
  (immortal), are not.
* `PyUnicode_New` leaves the characters uninitialised; the model fills them with 0. No theorem
  depends on the fill: every one says what was written.
* A write the C code makes without being allowed to (into a str that is not this writer's own, past
  the end of the buffer, a character wider than the buffer's kind, or through a `writer->kind`
  that is not the buffer's) is the result `ub`. It is not a Python outcome; the theorems show no
  valid script reaches it.
* Allocation is an oracle `Alloc`, as in `PyIO/StringState.lean`: any `PyObject_Malloc`,
  `PyObject_Realloc` or `PyMem_Malloc` may fail, and then raises `MemoryError`. The size limits of
  `PyUnicode_New` and `_PyUnicode_ResizeCompact` are written out; the struct sizes are those of a
  64-bit default build (`sys.getsizeof('') == 41`, `sys.getsizeof('\xe9\xe9') == 59` on 3.15.2).
* `int` fields are `Int`, as `Py_ssize_t`; every arithmetic step in the source is checked against
  `PY_SSIZE_T_MAX` before it is made, and `WriterCoreProps.lean` proves no field leaves the range.
-/

namespace PyLean.UnicodeObj.WCore

open PyLean PyLean.UnicodeObj

/-- `PyErr_NoMemory()`. -/
def noMem : PyExc := .named "MemoryError" ""

/-- Not a Python outcome: a write the C code may not make (see the module docstring). -/
def ub : PyExc := .named "UndefinedBehavior" "~a write outside the writer's own buffer or kind"

/-- Where a str object comes from. -/
inductive Origin where
  /-- Made by `PyUnicode_New` for this writer: referenced once, modifiable. -/
  | fresh
  /-- The caller's str, kept by the readonly branch of `_PyUnicodeWriter_WriteStr`. -/
  | arg
  /-- `_PyUnicode_GetEmpty()`, immortal. -/
  | empty
  /-- A `LATIN1(ch)` singleton, immortal. -/
  | latin1
  deriving Repr, DecidableEq

/-- A str object: its characters, `PyUnicode_MAX_CHAR_VALUE`, and its origin. -/
structure SObj where
  chars : Str
  maxv : Nat
  origin : Origin
  deriving Repr, DecidableEq

/-- `_PyUnicode_IsModifiable`, unicodeobject.c:1748-1764, for the objects a writer can hold. -/
def SObj.modifiable (o : SObj) : Bool := o.origin == .fresh

/-- `PyUnicode_MAX_CHAR_VALUE` (Include/cpython/unicodeobject.h:386-403) of the str that
`PyUnicode_New(n, m)` makes, unicodeobject.c:1295-1316. -/
def limitOf (m : Nat) : Nat := capOf (kindOfMax m)

/-- `PyUnicode_KIND` of a str with that `PyUnicode_MAX_CHAR_VALUE`. -/
def kindOf (maxv : Nat) : Nat := if maxv < 256 then 1 else if maxv < 65536 then 2 else 4

/-- `PyUnicode_MAX_CHAR_VALUE` of an exact str. A str's kind is the canonical one (its type
invariant, checked by `_PyUnicode_CheckConsistency`). -/
def strMaxv (s : Str) : Nat := limitOf (maxCharOf s)

def emptyObj : SObj := ⟨[], 127, .empty⟩

/-- `LATIN1(ch)`, unicodeobject.c:1827-1831. -/
def latin1Obj (c : Nat) : SObj := ⟨[c], limitOf c, .latin1⟩

/-- An allocation the oracle may refuse: `bytes` asked of `PyObject_Malloc`/`PyObject_Realloc`, or
the `PyMem_Malloc` of `PyUnicodeWriter_Create`. -/
inductive AReq where
  | obj (bytes : Nat)
  | writer
  deriving Repr, DecidableEq

/-- `true`: the allocation fails. -/
abbrev Alloc := AReq → Bool

def noFail : Alloc := fun _ => false

/-- `sizeof(PyASCIIObject)` and `sizeof(PyCompactUnicodeObject)`. -/
def asciiStruct : Int := 40
def compactStruct : Int := 56

def structOf (maxv : Nat) : Int := if maxv < 128 then asciiStruct else compactStruct

/-- `PyUnicode_New(size, maxchar)`, unicodeobject.c:1277-1371. -/
def pyNew (A : Alloc) (size : Int) (maxchar : Nat) : Py SObj :=
  -- :1281-1283
  if size = 0 then .ok emptyObj
  -- :1309-1313
  else if maxchar > maxUnicode then
    .error (.named "SystemError" "invalid maximum character passed to PyUnicode_New")
  -- :1320-1324
  else if size < 0 then .error (.named "SystemError" "Negative size passed to PyUnicode_New")
  else
    let m := limitOf maxchar
    let cs : Int := kindOf m
    -- :1325-1326
    if size > (ssizeMax - structOf m) / cs - 1 then .error noMem
    -- :1332-1335
    else if A (.obj (structOf m + (size + 1) * cs).toNat) then .error noMem
    else .ok ⟨List.replicate size.toNat 0, m, .fresh⟩

/-- Write `s` into `b` from index `i`: `PyUnicode_WRITE`, `memcpy`, `_PyUnicode_CONVERT_BYTES`.
`none` is a write the C code may not make. -/
def store (b : SObj) (i : Nat) (s : Str) : Option SObj :=
  if b.modifiable && decide (i + s.length ≤ b.chars.length) && s.all (· ≤ b.maxv) then
    some { b with chars := b.chars.take i ++ s ++ b.chars.drop (i + s.length) }
  else none

/-- `_PyUnicode_FastCopyCharacters(to, 0, from, 0, n)`, unicodeobject.c:1528-1533, which is
`_copy_characters` (:1384-1525): nothing is written when `how_many` is 0 (:1401-1403). -/
def fastCopy (to frm : SObj) (n : Nat) : Option SObj :=
  if n = 0 then some to else store to 0 (frm.chars.take n)

/-- `resize_copy`, unicodeobject.c:1059-1071. -/
def resizeCopy (A : Alloc) (u : SObj) (length : Int) : Py SObj :=
  match pyNew A length u.maxv with
  | .error e => .error e
  | .ok copy =>
    match fastCopy copy u (min length.toNat u.chars.length) with
    | some c => .ok c
    | none => .error ub

/-- `_PyUnicode_ResizeCompact`, unicodeobject.c:1074-1127. In place, the characters past the old
end are uninitialised (0 here) and the one at `length` is the NUL terminator. -/
def resizeCompact (A : Alloc) (u : SObj) (length : Int) : Py SObj :=
  -- :1083-1090
  if !u.modifiable then resizeCopy A u length
  else
    let cs : Int := kindOf u.maxv
    -- :1097-1100
    if length > (ssizeMax - structOf u.maxv) / cs - 1 then .error noMem
    -- :1111-1116
    else if A (.obj (structOf u.maxv + (length + 1) * cs).toNat) then .error noMem
    else .ok { u with
      chars := u.chars.take length.toNat ++ List.replicate (length.toNat - u.chars.length) 0 }

/-- `_PyUnicode_FromASCII`, unicodeobject.c:2138-2153, for `size > 0`. -/
def fromASCII (A : Alloc) (s : Bytes) : Py SObj :=
  if s.length = 1 then .ok (latin1Obj (s.headD 0))
  else
    match pyNew A s.length 127 with
    | .error e => .error e
    | .ok u =>
      match store u 0 s with
      | some u => .ok u
      | none => .error ub

/-- `_PyUnicode_Result`, unicodeobject.c:718-746. -/
def unicodeResult (u : SObj) : SObj :=
  if u.chars.length = 0 then emptyObj
  else if u.chars.length = 1 ∧ kindOf u.maxv = 1 then latin1Obj (u.chars.headD 0)
  else u

/-- `ucs1lib_find_max_char`, Objects/stringlib/find_max_char.h:20-43: 255 if a byte has its high
bit set, else 127. -/
def ucs1FindMax (s : Bytes) : Nat := if s.any (· ≥ 128) then 255 else 127

/-- `_PyUnicode_FindMaxChar`, unicodeobject.c:2353-2386. The `stringlib` scans return the limit of
the kind the range needs, never less than 127 (find_max_char.h:20-43, 61-133). -/
def findMaxChar (s : Str) (start stop : Nat) : Nat :=
  if start = 0 ∧ stop = s.length then strMaxv s
  else if start = stop then 127
  else if strMaxv s = 127 then 127
  else limitOf (maxCharOf ((s.drop start).take (stop - start)))

/-- `_PyUnicodeWriter`, Include/cpython/unicodeobject.h:527-547. -/
structure CW where
  buffer : Option SObj := none
  kind : Nat := 0
  maxchar : Nat := 0
  size : Int := 0
  pos : Int := 0
  minLength : Int := 0
  minChar : Nat := 0
  overallocate : Bool := false
  readonly : Bool := false
  deriving Repr, DecidableEq

/-! ## The bodies

Each function takes the functions of this file it calls as parameters, so that
`WriterCoreProps.lean` can put a wrong one in their place and watch a theorem fail. `Bodies.real`
holds the source's bodies and `Bodies.link` ties them together. -/

abbrev Upd := CW → CW
abbrev PrepI := Alloc → CW → Int → Nat → CW × Py Unit

/-- `_PyUnicodeWriter_Update`, unicode_writer.c:66-86. Every caller has set `buffer`; with none the
C code would dereference NULL, and the model leaves the writer as it is. -/
def update (w : CW) : CW :=
  match w.buffer with
  | none => w
  | some b =>
    -- :68-69
    let w := { w with maxchar := b.maxv }
    -- :71-73
    if !w.readonly then { w with kind := kindOf b.maxv, size := b.chars.length }
    -- :75-84
    else { w with kind := 0, size := 0 }

/-- `_PyUnicodeWriter_Init`, unicode_writer.c:90-101: `memset` to 0, then `min_char = 127`. -/
def init : CW := { minChar := 127 }

/-- The overallocation of unicode_writer.c:183-187 and 196-200: `OVERALLOCATE_FACTOR` is 4 off
Windows (:50-53). Scope limit (platform): on Windows it is 2 (:47-49), 50% more; that build is not
modelled, and the difftest runs on Linux. -/
def overalloc (w : CW) (newlen : Int) : Int :=
  if w.overallocate && decide (newlen ≤ ssizeMax - newlen / 4) then newlen + newlen / 4 else newlen

/-- unicode_writer.c:188-189 and 201-202. -/
def atLeastMin (w : CW) (newlen : Int) : Int := if newlen < w.minLength then w.minLength else newlen

/-- `_PyUnicodeWriter_PrepareInternal`, unicode_writer.c:160-235. -/
def prepareInternalB (upd : Upd) (A : Alloc) (w : CW) (length : Int) (maxchar : Nat) :
    CW × Py Unit :=
  -- :173-176
  if length > ssizeMax - w.pos then (w, .error noMem) else
  -- :177
  let newlen := w.pos + length
  -- :179
  let maxchar := max maxchar w.minChar
  match w.buffer with
  | none =>
    -- :181-194
    let newlen := atLeastMin w (overalloc w newlen)
    match pyNew A newlen maxchar with
    | .error e => ({ w with buffer := none }, .error e)
    | .ok b => (upd { w with buffer := some b }, .ok ())
  | some old =>
    if newlen > w.size then
      -- :195-203
      let newlen := atLeastMin w (overalloc w newlen)
      if maxchar > w.maxchar || w.readonly then
        -- :204-214, resize + widen
        let maxchar := max maxchar w.maxchar
        match pyNew A newlen maxchar with
        | .error e => (w, .error e)
        | .ok nb =>
          match fastCopy nb old w.pos.toNat with
          | none => (w, .error ub)
          | some nb => (upd { w with buffer := some nb, readonly := false }, .ok ())
      else
        -- :215-220
        match resizeCompact A old newlen with
        | .error e => (w, .error e)
        | .ok nb => (upd { w with buffer := some nb }, .ok ())
    else if maxchar > w.maxchar then
      -- :222-230; :223 asserts `!readonly`
      if w.readonly then (w, .error ub) else
      match pyNew A w.size maxchar with
      | .error e => (w, .error e)
      | .ok nb =>
        match fastCopy nb old w.pos.toNat with
        | none => (w, .error ub)
        | some nb => (upd { w with buffer := some nb }, .ok ())
    -- :231-232
    else (upd w, .ok ())

/-- The `_PyUnicodeWriter_Prepare` macro, Include/cpython/unicodeobject.h:561-567. -/
def prepareM (pi : PrepI) (A : Alloc) (w : CW) (length : Int) (maxchar : Nat) : CW × Py Unit :=
  if maxchar ≤ w.maxchar ∧ length ≤ w.size - w.pos then (w, .ok ())
  else if length = 0 then (w, .ok ())
  else pi A w length maxchar

/-- `_PyUnicodeWriter_PrepareKindInternal`, unicode_writer.c:238-256. -/
def prepareKindInternalB (pi : PrepI) (A : Alloc) (w : CW) (kind : Nat) : CW × Py Unit :=
  match kind with
  | 1 => pi A w 0 0xff
  | 2 => pi A w 0 0xffff
  | 4 => pi A w 0 maxUnicode
  -- :251-252 `Py_UNREACHABLE()`
  | _ => (w, .error ub)

/-- The `_PyUnicodeWriter_PrepareKind` macro, Include/cpython/unicodeobject.h:581-584. -/
def prepareKindM (pki : Alloc → CW → Nat → CW × Py Unit) (A : Alloc) (w : CW) (kind : Nat) :
    CW × Py Unit :=
  if kind ≤ w.kind then (w, .ok ()) else pki A w kind

/-- Write `s` at `writer->pos` through `writer->kind` and `writer->data`, then advance `pos`. -/
def put (w : CW) (s : Str) : CW × Py Unit :=
  match w.buffer with
  | none => (w, .error ub)
  | some b =>
    if w.kind = kindOf b.maxv then
      match store b w.pos.toNat s with
      | some b' => ({ w with buffer := some b', pos := w.pos + s.length }, .ok ())
      | none => (w, .error ub)
    else (w, .error ub)

/-- `_PyUnicodeWriter_WriteCharInline`, Include/internal/pycore_unicodeobject.h:126-135, which
`_PyUnicodeWriter_WriteChar` (unicode_writer.c:259-263) is. -/
def writeCharB (pi : PrepI) (A : Alloc) (w : CW) (ch : Nat) : CW × Py Unit :=
  match prepareM pi A w 1 ch with
  | (w, .error e) => (w, .error e)
  | (w, .ok ()) => put w [ch]

/-- `_PyUnicodeWriter_WriteStr`, unicode_writer.c:279-309, for an exact str. -/
def writeStrB (upd : Upd) (pi : PrepI) (A : Alloc) (w : CW) (str : Str) : CW × Py Unit :=
  -- :287-289
  let len : Int := str.length
  if len = 0 then (w, .ok ()) else
  -- :290
  let maxchar := strMaxv str
  -- :291
  if maxchar > w.maxchar ∨ len > w.size - w.pos then
    -- :292-299
    if w.buffer.isNone && !w.overallocate then
      let w := upd { w with readonly := true, buffer := some ⟨str, maxchar, .arg⟩ }
      ({ w with pos := w.pos + len }, .ok ())
    else
      -- :300-301
      match pi A w len maxchar with
      | (w, .error e) => (w, .error e)
      -- :304-307
      | (w, .ok ()) => put w str
  else put w str

/-- `_PyUnicodeWriter_WriteSubstring`, unicode_writer.c:358-389. Its asserts are its precondition:
`0 <= start <= end <= len(str)`. -/
def writeSubstringB (ws : Alloc → CW → Str → CW × Py Unit) (pi : PrepI) (A : Alloc) (w : CW)
    (str : Str) (start stop : Nat) : CW × Py Unit :=
  -- :365-366
  if start = 0 ∧ stop = str.length then ws A w str else
  -- :368-371
  let len : Int := (stop : Int) - start
  if len = 0 then (w, .ok ()) else
  -- :373-379
  let maxchar := if strMaxv str > w.maxchar then findMaxChar str start stop else w.maxchar
  -- :380-382
  match prepareM pi A w len maxchar with
  | (w, .error e) => (w, .error e)
  -- :385-387
  | (w, .ok ()) => put w ((str.drop start).take (stop - start))

/-- `_PyUnicodeWriter_WriteASCIIString`, unicode_writer.c:415-478. `len == -1` means `strlen`; the
assert at :425 is the precondition that every byte is below 128. -/
def writeASCIIB (upd : Upd) (pi : PrepI) (A : Alloc) (w : CW) (ascii : Bytes) (len : Int) :
    CW × Py Unit :=
  -- :418-419
  let bytes := if len = -1 then ascii.takeWhile (· != 0) else ascii.take len.toNat
  let len : Int := if len = -1 then bytes.length else len
  -- :421-423
  if len = 0 then (w, .ok ()) else
  -- :427-439
  if w.buffer.isNone && !w.overallocate then
    match fromASCII A bytes with
    | .error e => (w, .error e)
    | .ok str =>
      let w := upd { w with readonly := true, buffer := some str }
      ({ w with pos := w.pos + len }, .ok ())
  else
    -- :441-443
    match prepareM pi A w len 127 with
    | (w, .error e) => (w, .error e)
    | (w, .ok ()) =>
      -- :446-474, then :476: `memcpy` or `_PyUnicode_CONVERT_BYTES` by `writer->kind`; any other kind is
      -- `Py_UNREACHABLE()`
      if w.kind = 1 ∨ w.kind = 2 ∨ w.kind = 4 then put w bytes else (w, .error ub)

/-- `_PyUnicodeWriter_WriteLatin1String`, unicode_writer.c:540-583. Its precondition is
`0 <= len <= ` the bytes at `str`. -/
def writeLatin1B (pi : PrepI) (A : Alloc) (w : CW) (str : Bytes) (len : Nat) : CW × Py Unit :=
  -- :544-546
  if len = 0 then (w, .ok ()) else
  -- :548-552
  let bytes := str.take len
  let maxchar := ucs1FindMax bytes
  match prepareM pi A w len maxchar with
  | (w, .error e) => (w, .error e)
  | (w, .ok ()) =>
    -- :555-578
    if w.kind = 1 ∨ w.kind = 2 ∨ w.kind = 4 then put w bytes else (w, .error ub)

/-- `_PyUnicodeWriter_Finish`, unicode_writer.c:586-616. -/
def finish (A : Alloc) (w : CW) : CW × Py SObj :=
  -- :591-594
  if w.pos = 0 then ({ w with buffer := none }, .ok emptyObj) else
  match w.buffer with
  | none => (w, .error ub)
  | some str =>
    -- :596-597
    let w := { w with buffer := none }
    -- :599-602
    if w.readonly then (w, .ok str)
    -- :604-612
    else if (str.chars.length : Int) ≠ w.pos then
      match resizeCompact A str w.pos with
      | .error e => (w, .error e)
      | .ok str2 => (w, .ok (unicodeResult str2))
    -- :614-615
    else (w, .ok (unicodeResult str))

/-- `PyUnicodeWriter_Create`, unicode_writer.c:104-132. The free list may hand back a writer
without `PyMem_Malloc`; the oracle covers both. -/
def createB (ini : CW) (pi : PrepI) (A : Alloc) (length : Int) : Py CW :=
  -- :107-111
  if length < 0 then .error (.valueError "length must be positive")
  -- :114-120
  else if A .writer then .error noMem
  else
    -- :123-128
    match prepareM pi A ini length 127 with
    | (_, .error e) => .error e
    -- :129
    | (w, .ok ()) => .ok { w with overallocate := true }

/-- `_PyUnicodeWriter_InitWithBuffer`, unicode_writer.c:146-156. Its assert is its precondition:
the buffer is referenced only by the caller, which hands it over. -/
def initWithBufferB (upd : Upd) (buffer : SObj) : CW :=
  -- :151-153
  let w := upd { buffer := some buffer }
  -- :154
  { w with minLength := w.size }

/-- The functions of this file, each taking the ones it calls. -/
structure Bodies where
  update : Upd
  init : CW
  create : CW → PrepI → Alloc → Int → Py CW
  initWithBuffer : Upd → SObj → CW
  prepareInternal : Upd → PrepI
  prepareKindInternal : PrepI → Alloc → CW → Nat → CW × Py Unit
  writeStr : Upd → PrepI → Alloc → CW → Str → CW × Py Unit
  writeASCII : Upd → PrepI → Alloc → CW → Bytes → Int → CW × Py Unit
  writeLatin1 : PrepI → Alloc → CW → Bytes → Nat → CW × Py Unit
  finish : Alloc → CW → CW × Py SObj

/-- The bodies of the source. -/
def Bodies.real : Bodies where
  update := WCore.update
  init := WCore.init
  create := createB
  initWithBuffer := initWithBufferB
  prepareInternal := prepareInternalB
  prepareKindInternal := prepareKindInternalB
  writeStr := writeStrB
  writeASCII := writeASCIIB
  writeLatin1 := writeLatin1B
  finish := WCore.finish

/-- The functions, linked. -/
structure Fns where
  update : Upd
  init : CW
  create : Alloc → Int → Py CW
  initWithBuffer : SObj → CW
  prepareInternal : PrepI
  prepareKindInternal : Alloc → CW → Nat → CW × Py Unit
  writeStr : Alloc → CW → Str → CW × Py Unit
  writeASCII : Alloc → CW → Bytes → Int → CW × Py Unit
  writeLatin1 : Alloc → CW → Bytes → Nat → CW × Py Unit
  finish : Alloc → CW → CW × Py SObj

def Bodies.link (B : Bodies) : Fns :=
  let pi := B.prepareInternal B.update
  { update := B.update
    init := B.init
    create := B.create B.init pi
    initWithBuffer := B.initWithBuffer B.update
    prepareInternal := pi
    prepareKindInternal := B.prepareKindInternal pi
    writeStr := B.writeStr B.update pi
    writeASCII := B.writeASCII B.update pi
    writeLatin1 := B.writeLatin1 pi
    finish := B.finish }

/-- One call a caller of the writer makes. `setOverallocate` and `setMinLength` are the
assignments to `writer.overallocate` and `writer.min_length` that callers make directly
(e.g. unicodeobject.c:4652, Objects/unicode_format.c:1050). -/
inductive CwOp where
  /-- `_PyUnicodeWriter_Prepare(writer, len, maxchar)`. -/
  | prepare (len : Nat) (maxchar : Nat)
  /-- `_PyUnicodeWriter_PrepareKind(writer, kind)`. -/
  | prepareKind (kind : Nat)
  | char (c : Nat)
  | str (s : Str)
  | sub (s : Str) (start stop : Nat)
  /-- `_PyUnicodeWriter_WriteASCIIString(writer, ascii, len)`. -/
  | ascii (b : Bytes) (len : Int)
  /-- `_PyUnicodeWriter_WriteLatin1String(writer, str, len)`. -/
  | latin1 (b : Bytes) (len : Nat)
  | setOverallocate (v : Bool)
  | setMinLength (n : Nat)
  deriving Repr, DecidableEq

def Fns.step (F : Fns) (A : Alloc) (w : CW) : CwOp → CW × Py Unit
  | .prepare n m => prepareM F.prepareInternal A w n m
  | .prepareKind k => prepareKindM F.prepareKindInternal A w k
  | .char c => writeCharB F.prepareInternal A w c
  | .str s => F.writeStr A w s
  | .sub s a b => writeSubstringB F.writeStr F.prepareInternal A w s a b
  | .ascii b n => F.writeASCII A w b n
  | .latin1 b n => F.writeLatin1 A w b n
  | .setOverallocate v => ({ w with overallocate := v }, .ok ())
  | .setMinLength n => ({ w with minLength := n }, .ok ())

def Fns.run (F : Fns) (A : Alloc) : CW → List CwOp → CW × List (Py Unit)
  | w, [] => (w, [])
  | w, op :: t =>
    let r := F.step A w op
    let rest := F.run A r.1 t
    (rest.1, r.2 :: rest.2)

/-- How a writer comes to be. -/
inductive Start where
  | init
  | create (n : Int)
  /-- `_PyUnicodeWriter_InitWithBuffer` with a new str of these characters and kind limit. -/
  | buffer (chars : Str) (maxv : Nat)
  deriving Repr, DecidableEq

def Fns.start (F : Fns) (A : Alloc) : Start → Py CW
  | .init => .ok F.init
  | .create n => F.create A n
  | .buffer cs m => .ok (F.initWithBuffer ⟨cs, m, .fresh⟩)

/-- What the writer holds: the first `pos` characters of its buffer. -/
def text (w : CW) : Str :=
  match w.buffer with
  | none => []
  | some b => b.chars.take w.pos.toNat

/-- The characters an operation adds when it succeeds. -/
def written : CwOp → Str
  | .char c => [c]
  | .str s => s
  | .sub s a b => (s.drop a).take (b - a)
  | .ascii b n => if n = -1 then b.takeWhile (· != 0) else b.take n.toNat
  | .latin1 b n => b.take n
  | _ => []

/-- The loop of `PyUnicode_DecodeASCII`, unicodeobject.c:7490-7539, for the handlers `replace`,
`surrogateescape` and `ignore`, which never call back into Python. An ASCII byte is written
through the kind and data the loop caches (:7486-7487, 7492-7497), with no `Prepare`: the buffer has one
character per input byte. -/
def decodeAsciiLoop (F : Fns) (A : Alloc) (h : String) : CW → Bytes → CW × Py Unit
  | w, [] => (w, .ok ())
  | w, c :: rest =>
    if c < 128 then
      match put w [c] with
      | (w, .ok ()) => decodeAsciiLoop F A h w rest
      | r => r
    else if h = "ignore" then decodeAsciiLoop F A h w rest
    else
      -- :7506-7525
      match prepareKindM F.prepareKindInternal A w 2 with
      | (w, .error e) => (w, .error e)
      | (w, .ok ()) =>
        let ch := if h = "replace" then 0xfffd else c + 0xdc00
        match put w [ch] with
        | (w, .ok ()) => decodeAsciiLoop F A h w rest
        | r => r

/-- `PyUnicode_DecodeASCII`, unicodeobject.c:7452-7549, for `replace`, `surrogateescape` and
`ignore`: the caller of `_PyUnicodeWriter_InitWithBuffer` the difftest drives. `ascii_decode`
copies the ASCII prefix into the new str (:7476); the writer starts after it (:7481-7483). -/
def decodeAscii (F : Fns) (A : Alloc) (b : Bytes) (h : String) : Py SObj :=
  -- :7463-7469
  if b.length = 0 then .ok emptyObj
  else if b.length = 1 ∧ b.headD 0 < 128 then .ok (latin1Obj (b.headD 0))
  else
    -- :7472-7475
    match pyNew A b.length 127 with
    | .error e => .error e
    | .ok u =>
      let pre := b.takeWhile (· < 128)
      let u := { u with chars := pre ++ u.chars.drop pre.length }
      -- :7477-7479
      if pre.length = b.length then .ok u
      else
        -- :7481-7483
        let w := F.initWithBuffer u
        let w := { w with pos := pre.length }
        match decodeAsciiLoop F A h w (b.drop pre.length) with
        -- :7544-7548, `_PyUnicodeWriter_Dealloc`
        | (_, .error e) => .error e
        -- :7542
        | (w, .ok ()) => (F.finish A w).2

end PyLean.UnicodeObj.WCore
