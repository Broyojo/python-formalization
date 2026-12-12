import PyLean.TextLibs.PlistWriteObjSpec
import PyLean.TextLibs.PlistXmlWrite

/-!
The binary writer of `Lib/plistlib.py` (CPython 3.15.2) against its file object, and the two
`__init__`s of the binary parser and writer.

## The file

`_BinaryPlistWriter` calls `self._fp.write(b)` and `self._fp.tell()` (:692, :700, :703, :711,
:760-772, :776-866) and nothing else on the file. A file is any state `σ` with those two methods
(`WFile`), each given the frames left at its call (a C `BytesIO` ignores them, a Python method
needs one), each able to raise. Scope limits: `tell()` returns a non-negative `int` (every `io`
class does), and `write` does not change the objects being written.

`writeObjectF` is `_write_object(value)` (:774-869) on such a file: `_getrefnum` (:775), then
`self._object_offsets[ref] = self._fp.tell()` (:776), then the branch for the value's type. Each
branch computes everything that can raise before its first `fp.write` (the int range, the date
conversion, `value.encode('ascii')`/`'utf-16be'`, `_getrefnum` of the elements, `_dict_items` and
the key check, the `_write_size` call), so the model computes the branch's list of writes first
(`objChunks`: each with the frames left at that `fp.write`, one fewer inside `_write_size`) and
then makes them in order (`runWrites`); a write that raises stops there.
-/

namespace PyLean.TextLibs.Plist

open PyLean PyLean.TextLibs PyLean.Binary64 PyLean.UnicodeObj

/-- A writable file: `write(x)` and `tell()`, called with the frames left at the call. -/
structure WFile (σ : Type) where
  write : σ → Nat → Chunk → Py σ
  tell : σ → Nat → Py (Nat × σ)

/-- The `fp.write(b)` calls `cs`, in order, each with its frames: the first that raises ends it. -/
def runWrites {σ : Type} (F : WFile σ) : σ → List (Nat × List Nat) → Py σ
  | s, [] => .ok s
  | s, (r, b) :: cs =>
    match F.write s r (.bytes b) with
    | .error e => .error e
    | .ok s' => runWrites F s' cs

/-- The `fp.write` calls of `_write_object`'s branch for cell `c` (:777-869), with `r` frames
left in its body: each call's frames and bytes, or the exception raised before the first. -/
def objChunks (r : Nat) (H : WHeap) (cfg : WCfg) (refSize : Nat) (st : WState) (c : Nat) :
    Py (List (Nat × List Nat)) :=
  match H.getD c .none with
  | .none => .ok [(r, [0x00])]
  | .bool false => .ok [(r, [0x08])]
  | .bool true => .ok [(r, [0x09])]
  | .int v => do .ok [(r, ← writeInt v)]
  | .float bits => .ok [(r, 0x23 :: beBytes bits 8)]
  | .date us off => do
    let f ← dateSeconds cfg us off
    .ok [(r, 0x33 :: beBytes f 8)]
  | .bytes b | .bytearray b => do .ok [(r - 1, ← writeSizeR r 0x40 b.length), (r, b)]
  | .str s =>
    match UnicodeObj.ucs1Encode s 128 .strict (fun _ => none) with
    | .ok t => do .ok [(r - 1, ← writeSizeR r 0x50 s.length), (r, t)]
    | .error e =>
      if isInst e "UnicodeEncodeError" then do
        let t ← UnicodeObj.utf16EncodeFull s 1 .strict (fun _ => none)
        .ok [(r - 1, ← writeSizeR r 0x60 (t.length / 2)), (r, t)]
      else .error e
  | .uid d =>
    -- struct.pack(..., value) calls UID.__index__
    if d < 0 then .error (.valueError "UIDs must be positive")
    else if d < 2 ^ 8 then call r fun _ => .ok [(r, [0x80, d.toNat])]
    else if d < 2 ^ 16 then call r fun _ => .ok [(r, 0x81 :: beBytes d.toNat 2)]
    else if d < 2 ^ 32 then call r fun _ => .ok [(r, 0x83 :: beBytes d.toNat 4)]
    else if d < 2 ^ 64 then call r fun _ => .ok [(r, 0x87 :: beBytes d.toNat 8)]
    else .error (.overflowError s!"UID({d})")
  | .list xs | .tuple xs => do
    let refs ← xs.mapM (getrefnumR r H st)
    .ok [(r - 1, ← writeSizeR r 0xA0 refs.length), (r, packRefs refSize refs)]
  | .dict items | .fdict items => do
    let rootItems ← dictItemsR r H cfg items
    let kept ← keptItems H cfg.skipkeys rootItems
    let keyRefs ← kept.mapM (fun (k, _) => getrefnumR r H st k)
    let valRefs ← kept.mapM (fun (_, v) => getrefnumR r H st v)
    .ok [(r - 1, ← writeSizeR r 0xD0 keyRefs.length), (r, packRefs refSize keyRefs),
      (r, packRefs refSize valRefs)]
  | .other s _ => .error (.typeError s)

/-- `_write_object(value)` with `r` frames left, on file state `s`, with `self._object_offsets`
`offs`: the new offsets and file state. -/
def writeObjectF {σ : Type} (F : WFile σ) (r : Nat) (H : WHeap) (cfg : WCfg) (refSize : Nat)
    (st : WState) (c : Nat) (offs : List Nat) (s : σ) : Py (List Nat × σ) :=
  match r with
  | 0 => .error recErr
  | r + 1 => do
    let ref ← getrefnumR r H st c
    let (p, s) ← F.tell s r
    let offs := offs.set ref p
    let cs ← objChunks r H cfg refSize st c
    let s ← runWrites F s cs
    .ok (offs, s)

/-! ## `_BinaryPlistParser.__init__`, :483-485, and `_BinaryPlistWriter.__init__`, :662-666 -/

/-- The parser's fields. `_dict_type` is the class called for each dict token (:633); scope
limit, as in `PlistModel.lean`: it is `dict`. The second field's name is `_aware_datime` (sic,
:485), and `_read_object` reads the same name (:591). -/
structure BinParser where
  dictType : Unit
  awareDatime : Bool
  deriving Repr, DecidableEq

/-- `_BinaryPlistParser(dict_type, aware_datetime)` with `r` frames left (`__init__` is a Python
call): `aware` is `none` when the argument is left out (default `False`), else its truth value
(scope limit: `aware_datetime` is a `bool`; :591 only tests its truth). -/
def binParserInitR (r : Nat) (aware : Option Bool) : Py BinParser :=
  call r fun _ => .ok ⟨(), aware.getD false⟩

/-- The writer's fields: `_fp`, `_sort_keys`, `_skipkeys`, `_aware_datetime`. -/
structure BinWriter (σ : Type) where
  fp : σ
  sortKeys : Bool
  skipkeys : Bool
  awareDatetime : Bool

/-- `_BinaryPlistWriter(fp, sort_keys, skipkeys, aware_datetime)` with `r` frames left. -/
def binWriterInitR {σ : Type} (r : Nat) (fp : σ) (sortKeys skipkeys : Bool) (aware : Option Bool) :
    Py (BinWriter σ) :=
  call r fun _ => .ok ⟨fp, sortKeys, skipkeys, aware.getD false⟩

/-- The configuration the writer's methods read from its fields (`_dict_items(value,
self._sort_keys, self._skipkeys)`, :736 and :854; `self._aware_datetime`, :809), with the local
time conversion of the machine. -/
def BinWriter.cfg {σ : Type} (w : BinWriter σ) (localToUtc : Int → Py Int) : WCfg :=
  ⟨w.sortKeys, w.skipkeys, w.awareDatetime, localToUtc⟩

/-! ## `_BinaryPlistWriter.write(value)`, :668-711, on a file -/

/-- `struct.error`'s message for a value out of range of format `'B'`, `'H'`, `'L'` or `'Q'`
(the item sizes 1, 2, 4, 8 of `_BINARY_FORMAT`, :471). -/
def packRangeMsg (size : Nat) : String :=
  match size with
  | 1 => "'B' format requires 0 <= number <= 255"
  | 2 => "'H' format requires 0 <= number <= 65535"
  | 4 => "'L' format requires 0 <= number <= 4294967295"
  | _ => "'Q' format requires 0 <= number <= 18446744073709551615"

/-- `struct.pack('>' + fmt * len(xs), *xs)` for non-negative ints `xs` and an item size of 1, 2,
4 or 8: `struct.error` at the first item out of range. -/
def packChecked (size : Nat) (xs : List Nat) : Py (List Nat) :=
  if xs.any (fun x => decide (256 ^ size ≤ x)) then .error (structErr (packRangeMsg size))
  else .ok (packRefs size xs)

/-- The `for obj in self._objlist: self._write_object(obj)` loop, :695-696. -/
def writeAllF {σ : Type} (F : WFile σ) (r : Nat) (H : WHeap) (cfg : WCfg) (refSize : Nat)
    (st : WState) : List Nat → List Nat → σ → Py (List Nat × σ)
  | [], offs, s => .ok (offs, s)
  | c :: cs, offs, s => do
    let (offs, s) ← writeObjectF F r H cfg refSize st c offs s
    writeAllF F r H cfg refSize st cs offs s

/-- `_BinaryPlistWriter.write(value)`, :668-711, with `r` frames left, on file state `s`. -/
def binaryWriteF {σ : Type} (F : WFile σ) (r : Nat) (H : WHeap) (cfg : WCfg) (root : Nat) (s : σ) :
    Py σ :=
  call r fun r => do
    let st ← flattenR H cfg r root WState.init
    let n := st.objlist.length
    let refSize ← countToSizeR r n
    -- self._fp.write(b'bplist00')
    let s ← F.write s r (.bytes bplistHeader)
    let (offs, s) ← writeAllF F r H cfg refSize st st.objlist (List.replicate n 0) s
    let top ← getrefnumR r H st root
    let (tbl, s) ← F.tell s r
    let offsetSize ← countToSizeR r tbl
    let table ← packChecked offsetSize offs
    let s ← F.write s r (.bytes table)
    -- struct.pack('>5xBBBQQQ', 0, offset_size, ref_size, num_objects, top_object, tbl)
    let q ← packChecked 8 [n, top, tbl]
    F.write s r (.bytes ([0, 0, 0, 0, 0, 0, offsetSize, refSize] ++ q))

end PyLean.TextLibs.Plist
