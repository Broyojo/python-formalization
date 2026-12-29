import PyLean.Pickle.CW.Writer
import PyLean.UnicodeObj.CodecsPyModel

/-!
Modules/_pickle.c, CPython 3.15.2: the functions that save an object by its type.

What such a function calls is a parameter (`Env`): `save` for the parts, `memo_put`, `memo_get`, the nesting check, `save_reduce`, the iterator. Each is any function that may raise, change the pickler or the objects; those of this file have laws of their own. The content of a list, dict or set is a function of the state, so a call can change it. An exception may get a note (`add_note`), which says in which object and where it happened.
-/

namespace PyLean.Pickle.CW
open PyLean

abbrev Step (ω : Type) := W → ω → R ω
/-- What runs outside of the pickler: it may raise, and change the pickler's attributes and the state. -/
abbrev Q (ω α : Type) := Pub → ω → Except Exc α × Pub × ω
/-- The call that `save_reduce` is given in place of an object without an opcode: the type or function by its name, and the arguments -/
inductive Red
  | empty (type : String)
  | encode (latin1 : Bytes)
  | ofBytes (type : String) (b : Bytes)
  | ofList (type : String) (items : List Nat)
  /-- `type(x)`, for None, Ellipsis and NotImplemented -/
  | typeOf (x : Nat)
  deriving DecidableEq, Repr
structure View where
  contiguous : Bool
  readonly : Bool
  deriving DecidableEq, Repr
structure Env (ω : Type) where
  save : Nat → Step ω
  savePers : Nat → Step ω
  memoPut : Nat → Step ω
  memoGet : Nat → Step ω
  /-- `PyMemoTable_Get(self->memo, obj)` is not NULL. -/
  seen : W → Nat → Bool
  fastIn : Nat → Step ω
  fastOut : Nat → Step ω
  /-- `_Py_EnterRecursiveCall` -/
  deeper : Step ω
  reduce : Nat → Red → Step ω
  writeB : Bytes → Bytes → Nat → Step ω
  /-- The exception with one more note, which is this text -/
  note : Exc → String → Exc
  /-- `%T`: the module and the qualified name of the type, not cut -/
  fullName : Nat → String
  /-- `%R`: it runs `__repr__`. -/
  repr : Nat → Q ω String
  list : Nat → ω → List Nat
  /-- The entries of a dict or a set in their table, with the holes of deleted ones -/
  dict : Nat → ω → List (Option (Nat × Nat))
  set : Nat → ω → List (Option Nat)
  tuple : Nat → List Nat
  bytes : Nat → ω → Bytes
  iter : Nat → Pub → ω → Except Exc Nat × Pub × ω
  next : Nat → Pub → ω → Except Exc (Option Nat) × Pub × ω
  /-- The next pair of `dict.items()`; `none` inside is an item that is no tuple of two. -/
  nextPair : Nat → Pub → ω → Except Exc (Option (Option (Nat × Nat))) × Pub × ω
  items : Nat → Pub → ω → Except Exc Nat × Pub × ω
  toList : Nat → Pub → ω → Except Exc (List Nat) × Pub × ω
  view : Nat → ω → Except Exc View
  callCb : Nat → Nat → Pub → ω → Except Exc Nat × Pub × ω
  truth : Nat → Pub → ω → Except Exc Bool × Pub × ω
  pid : Nat → Nat → Pub → ω → Except Exc (Option Nat) × Pub × ω
  str : Nat → Pub → ω → Except Exc (List Nat) × Pub × ω
  typeName : Nat → String
  addr : Nat → String

variable {ω : Type}
def put (d : Bytes) : Step ω := fun w s => (.ok (), wr d w, s)
def fail (e : Exc) : Step ω := fun w s => (.error e, w, s)
/-- One after the other, up to the first exception -/
def seq : List (Step ω) → Step ω
  | [], w, s => (.ok (), w, s)
  | f :: l, w, s => match f w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => seq l w s
/-- An exception of `f` gets a note. -/
def noted (E : Env ω) (n : String) (f : Step ω) : Step ω := fun w s => match f w s with
  | (.error e, w, s) => (.error (E.note e n), w, s)
  | (.ok _, w, s) => (.ok (), w, s)
/-- `_PyErr_FormatNote("when serializing %T item %R", obj, key)`, Python/errors.c:1271-1293: if the repr raises, its exception takes the place of `e`. -/
def noteKey (E : Env ω) (o k : Nat) (e : Exc) : Step ω := fun w s => match E.repr k w.pub s with
  | (.error e, p, s) => (.error e, { w with pub := p }, s)
  | (.ok r, p, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ r)), { w with pub := p }, s)

/-! ### Fast mode -/
/-- `fast_save_enter`, :2254-2288. 50 is FAST_NESTING_LIMIT. -/
def fastEnter (E : Env ω) (o : Nat) (w : W) : Except Exc Unit × W :=
  let n := w.nest + 1
  if 50 ≤ n then
    if o ∈ w.fastMemo then (.error (.py (.valueError ("fast mode: can't pickle cyclic objects including object type " ++ String.ofList (UnicodeObj.CodecsPy.cutUtf8 200 (E.typeName o).toList) ++ " at " ++ E.addr o))), { w with nest := -1 })
    else (.ok (), { w with nest := n, fastMemo := w.fastMemo ++ [o] })
  else (.ok (), { w with nest := n })
/-- `fast_save_leave`, :2291-2304 -/
def fastLeave (o : Nat) (w : W) : Except Exc Unit × W :=
  let n := w.nest
  let w := { w with nest := n - 1 }
  if 50 ≤ n then
    if o ∈ w.fastMemo then (.ok (), { w with fastMemo := w.fastMemo.erase o })
    else (.error (.py (.keyError (toString o))), w)
  else (.ok (), w)

/-! ### Atoms and buffers -/
/-- `save_float`, :2504-2543: `bits` are the 64 bits of the float, `repr` its text. -/
def saveFloat (repr : Nat → String) (bits : Nat) : Step ω := fun w s =>
  if w.pub.bin ≠ 0 then put (0x47 :: (leBytes bits 8).reverse) w s
  else seq [put [0x46], put (repr bits).toUTF8.toList, put [0x0a]] w s
/-- `_save_bytes_data`, :2618-2664 -/
def bytesHeader (proto size : Nat) : Except Exc Bytes :=
  if size ≤ 0xff then .ok [0x43, size.toUInt8]
  else if size ≤ 0xffffffff then .ok (0x42 :: leBytes size 4)
  else if 4 ≤ proto then .ok (0x8e :: leBytes size 8)
  else .error (.py (.overflowError "serializing a bytes object larger than 4 GiB requires pickle protocol 4 or higher"))
def saveBytesData (E : Env ω) (o : Nat) (data : Bytes) : Step ω := fun w s => match bytesHeader w.proto data.length with
  | .error e => (.error e, w, s)
  | .ok h => seq [E.writeB h data o, E.memoPut o] w s
/-- `save_bytes`, :2667-2713 -/
def saveBytes (E : Env ω) (o : Nat) : Step ω := fun w s =>
  let data := E.bytes o s
  if w.proto < 3 then E.reduce o (if data.length = 0 then .empty "bytes" else .encode data) w s
  else saveBytesData E o data w s
def saveByteArrayData (E : Env ω) (o : Nat) (data : Bytes) : Step ω := seq [E.writeB (0x96 :: leBytes data.length 8) data o, E.memoPut o]
/-- `save_bytearray`, :2743-2777 -/
def saveByteArray (E : Env ω) (o : Nat) : Step ω := fun w s =>
  let data := E.bytes o s
  if w.proto < 5 then E.reduce o (if data.length = 0 then .empty "bytearray" else .ofBytes "bytearray" data) w s
  else saveByteArrayData E o data w s
/-- `save_picklebuffer`, :2780-2842 -/
def saveBuffer (E : Env ω) (o : Nat) : Step ω := fun w s =>
  if w.proto < 5 then (.error (.py (.named "PicklingError" "PickleBuffer can only be pickled with protocol >= 5")), w, s)
  else match E.view o s with
    | .error e => (.error e, w, s)
    | .ok v =>
      if v.contiguous = false then (.error (.py (.named "PicklingError" "PickleBuffer can not be pickled when pointing to a non-contiguous buffer")), w, s)
      else
        let band : Except Exc Bool × W × ω := match w.cb with
          | none => (.ok true, w, s)
          | some c => match E.callCb c o w.pub s with
            | (.error e, p, s) => (.error e, { w with pub := p }, s)
            | (.ok r, p, s) => match E.truth r p s with
              | (.error e, p, s) => (.error e, { w with pub := p }, s)
              | (.ok b, p, s) => (.ok b, { w with pub := p }, s)
        match band with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok true, w, s) => if v.readonly then saveBytesData E o (E.bytes o s) w s else saveByteArrayData E o (E.bytes o s) w s
        | (.ok false, w, s) => if v.readonly then seq [put [0x97], put [0x98]] w s else put [0x97] w s

/-! ### Tuples -/
/-- `store_tuple_elements`, :3007-3027 -/
def storeTuple (E : Env ω) (o : Nat) : Nat → List Nat → Step ω
  | _, [], w, s => (.ok (), w, s)
  | i, x :: l, w, s => match E.save x w s with
    | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString i)), w, s)
    | (.ok _, w, s) => storeTuple E o (i + 1) l w s
/-- `save_tuple`, :3035-3131 -/
def saveTuple (E : Env ω) (o : Nat) : Step ω := fun w s =>
  let xs := E.tuple o
  let len := xs.length
  if len = 0 then (if w.proto ≠ 0 then put [0x29] w s else put [0x28, 0x74] w s)
  else if len ≤ 3 ∧ 2 ≤ w.proto then match storeTuple E o 0 xs w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) =>
      if E.seen w o then seq (List.replicate len (put [0x30]) ++ [E.memoGet o]) w s
      else seq [put [0x84 + len.toUInt8], E.memoPut o] w s
  else match storeTuple E o 0 xs (wr [0x28] w) s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) =>
      if E.seen w o then
        if w.pub.bin ≠ 0 then seq [put [0x31], E.memoGet o] w s
        else seq (List.replicate (len + 1) (put [0x30]) ++ [E.memoGet o]) w s
      else seq [put [0x74], E.memoPut o] w s

/-! ### Lists -/
/-- The inner loop of `batch_list_exact`, :3293-3311: up to `n` items from place `total` on, as the list is then -/
def listInner (E : Env ω) (o : Nat) : Nat → Nat → W → ω → Except Exc Nat × W × ω
  | 0, total, w, s => (.ok total, w, s)
  | n + 1, total, w, s => match (E.list o s)[total]? with
    | none => (.ok total, w, s)
    | some x => match E.save x w s with
      | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString total)), w, s)
      | (.ok _, w, s) => listInner E o n (total + 1) w s
/-- `batch_list_exact`, :3263-3328; `size` is the size at the start. -/
def listOuter (E : Env ω) (o size : Nat) : Nat → Nat → Step ω
  | 0, _, w, s => (.error stuck, w, s)
  | f + 1, total, w, s =>
    if size - total = 1 then match (E.list o s)[total]? with
      | none => (.error (E.note (.py (.indexError "list index out of range")) ("when serializing " ++ E.fullName o ++ " item " ++ toString total)), w, s)
      | some x => match E.save x w s with
        | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString total)), w, s)
        | (.ok _, w, s) => (.ok (), wr [0x61] w, s)
    else match listInner E o 1000 total (wr [0x28] w) s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok total, w, s) =>
        let w := wr [0x65] w
        if (E.list o s).length ≠ size then (.error (.py (.named "RuntimeError" "list changed size during iteration")), w, s)
        else if total < size then listOuter E o size f total w s
        else (.ok (), w, s)
def batchListExact (E : Env ω) (o : Nat) : Step ω := fun w s => listOuter E o (E.list o s).length ((E.list o s).length + 1) 0 w s
/-- One `PyIter_Next` -/
def pull {α : Type} (next : Pub → ω → Except Exc (Option α) × Pub × ω) (w : W) (s : ω) : Except Exc (Option α) × W × ω :=
  let r := next w.pub s; (r.1, { w with pub := r.2.1 }, r.2.2)
/-- `batch_list` in protocol 0, :3153-3172. The first number is the most items the model takes. -/
def listOne (E : Env ω) (it o : Nat) : Nat → Nat → Step ω
  | 0, _, w, s => (.error stuck, w, s)
  | f + 1, total, w, s => match pull (E.next it) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok none, w, s) => (.ok (), w, s)
    | (.ok (some x), w, s) => match E.save x w s with
      | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString total)), w, s)
      | (.ok _, w, s) => listOne E it o f (total + 1) (wr [0x61] w) s
/-- :3221-3240: `obj` is saved, then the next is fetched, until `n` is 1000; the answer says if it is. -/
def iterInner (E : Env ω) (it o : Nat) : Nat → Nat → Nat → W → ω → Except Exc (Bool × Nat) × W × ω
  | 0, total, _, w, s => (.ok (true, total), w, s)
  | m + 1, total, x, w, s => match E.save x w s with
    | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString total)), w, s)
    | (.ok _, w, s) =>
      if m = 0 then (.ok (true, total + 1), w, s)
      else match pull (E.next it) w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok none, w, s) => (.ok (false, total + 1), w, s)
        | (.ok (some y), w, s) => iterInner E it o m (total + 1) y w s
/-- `batch_list` from protocol 1 on, :3175-3251 -/
def iterOuter (E : Env ω) (it o : Nat) : Nat → Nat → Step ω
  | 0, _, w, s => (.error stuck, w, s)
  | f + 1, total, w, s => match pull (E.next it) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok none, w, s) => (.ok (), w, s)
    | (.ok (some x), w, s) => match pull (E.next it) w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok none, w, s) => match E.save x w s with
        | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString total)), w, s)
        | (.ok _, w, s) => (.ok (), wr [0x61] w, s)
      | (.ok (some y), w, s) => match E.save x (wr [0x28] w) s with
        | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString total)), w, s)
        | (.ok _, w, s) => match iterInner E it o 999 (total + 1) y w s with
          | (.error e, w, s) => (.error e, w, s)
          | (.ok (again, total), w, s) => if again then iterOuter E it o f total (wr [0x65] w) s else (.ok (), wr [0x65] w, s)
def batchList (E : Env ω) (most it o : Nat) : Step ω := fun w s => if w.proto = 0 then listOne E it o most 0 w s else iterOuter E it o most 0 w s
/-- The frame of `save_list` and `save_dict`: the nesting check around `body`. It is left also after an exception, one of the check itself too. -/
def around (E : Env ω) (o : Nat) (body : Step ω) : Step ω := fun w s =>
  let r : R ω := if w.pub.fast ≠ 0 then match E.fastIn o w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) => body w s
    else body w s
  if r.2.1.pub.fast ≠ 0 then match E.fastOut o r.2.1 r.2.2 with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => (r.1, w, s)
  else r
/-- `save_list`, :3331-3392, with `batch_list_exact` and `batch_list` for an iterator -/
def saveList (E : Env ω) (exact : Step ω) (batch : Nat → Step ω) (o : Nat) : Step ω := around E o fun w s =>
  let w := wr (if w.pub.bin ≠ 0 then [0x5d] else [0x28, 0x6c]) w
  let len := (E.list o s).length
  match E.memoPut o w s with
  | (.error e, w, s) => (.error e, w, s)
  | (.ok _, w, s) =>
    if len ≠ 0 then
      if 0 < w.proto then seq [E.deeper, exact] w s
      else match E.iter o w.pub s with
        | (.error e, p, s) => (.error e, { w with pub := p }, s)
        | (.ok it, p, s) => seq [E.deeper, batch it] { w with pub := p } s
    else (.ok (), w, s)

/-! ### Sets -/
/-- `PyDict_Next` and `_PySet_NextEntryRef`: the first entry at place `pos` or after it, and the place behind it -/
def nextEntry {α : Type} (t : List (Option α)) (pos : Nat) : Option (α × Nat) := match (t.drop pos).findIdx? Option.isSome with
  | none => none
  | some i => (t[pos + i]?.join).map fun x => (x, pos + i + 1)
def count {α : Type} (t : List (Option α)) : Nat := (t.filterMap id).length
/-- The inner loop of `save_set`, :3751-3763 -/
def setInner (E : Env ω) (o : Nat) : Nat → Nat → Nat → W → ω → Except Exc (Nat × Nat) × W × ω
  | 0, total, pos, w, s => (.ok (total, pos), w, s)
  | n + 1, total, pos, w, s => match nextEntry (E.set o s) pos with
    | none => (.ok (total, pos), w, s)
    | some (x, pos) => match E.save x w s with
      | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " element")), w, s)
      | (.ok _, w, s) => setInner E o n (total + 1) pos w s
def setOuter (E : Env ω) (o size : Nat) : Nat → Nat → Nat → Step ω
  | 0, _, _, w, s => (.error stuck, w, s)
  | f + 1, total, pos, w, s => match setInner E o 1000 total pos (wr [0x28] w) s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok (total, pos), w, s) =>
      let w := wr [0x90] w
      if count (E.set o s) ≠ size then (.error (.py (.named "RuntimeError" "set changed size during iteration")), w, s)
      else if total < size then setOuter E o size f total pos w s
      else (.ok (), w, s)
/-- `save_set`, :3705-3781 -/
def saveSet (E : Env ω) (o : Nat) : Step ω := fun w s =>
  if w.proto < 4 then match E.toList o w.pub s with
    | (.error e, p, s) => (.error e, { w with pub := p }, s)
    | (.ok l, p, s) => E.reduce o (.ofList "set" l) { w with pub := p } s
  else match E.memoPut o (wr [0x8f] w) s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) =>
      let size := count (E.set o s)
      if size = 0 then (.ok (), w, s) else setOuter E o size (size + 1) 0 0 w s
/-- The loop of `save_frozenset_impl`, :3823-3843 -/
def frozenLoop (E : Env ω) (it o : Nat) : Nat → Step ω
  | 0, w, s => (.error stuck, w, s)
  | f + 1, w, s => match pull (E.next it) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok none, w, s) => (.ok (), w, s)
    | (.ok (some x), w, s) => match E.save x w s with
      | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " element")), w, s)
      | (.ok _, w, s) => frozenLoop E it o f w s
/-- `save_frozenset_impl`, :3784-3860 -/
def frozenImpl (E : Env ω) (most o : Nat) : Step ω := fun w s =>
  if w.proto < 4 then match E.toList o w.pub s with
    | (.error e, p, s) => (.error e, { w with pub := p }, s)
    | (.ok l, p, s) => E.reduce o (.ofList "frozenset" l) { w with pub := p } s
  else
    let w := wr [0x28] w
    match E.iter o w.pub s with
    | (.error e, p, s) => (.error e, { w with pub := p }, s)
    | (.ok it, p, s) => match frozenLoop E it o most { w with pub := p } s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) => if E.seen w o then seq [put [0x31], E.memoGet o] w s else seq [put [0x91], E.memoPut o] w s
/-- `save_frozenset`, :3862-3872, around `save_frozenset_impl` -/
def saveFrozen (E : Env ω) (impl : Step ω) (o : Nat) : Step ω := fun w s =>
  let go := fun (w : W) (s : ω) =>
    let r := impl w s
    if r.2.1.pub.fast ≠ 0 then match E.fastOut o r.2.1 r.2.2 with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) => (r.1, w, s)
    else r
  if w.pub.fast ≠ 0 then match E.fastIn o w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => go w s
  else go w s

/-! ### Dicts -/
/-- The key, then the value; only an exception of the value gets a note. -/
def savePair (E : Env ω) (o : Nat) (x : Nat × Nat) : Step ω := fun w s => match E.save x.1 w s with
  | (.error e, w, s) => (.error e, w, s)
  | (.ok _, w, s) => match E.save x.2 w s with
    | (.error e, w, s) => noteKey E o x.1 e w s
    | (.ok _, w, s) => (.ok (), w, s)
/-- The inner loop of `batch_dict_exact_impl`, :3594-3612 -/
def dictInner (E : Env ω) (o : Nat) : Nat → Nat → Nat → W → ω → Except Exc (Nat × Nat) × W × ω
  | 0, total, pos, w, s => (.ok (total, pos), w, s)
  | n + 1, total, pos, w, s => match nextEntry (E.dict o s) pos with
    | none => (.ok (total, pos), w, s)
    | some (x, pos) => match savePair E o x w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) => dictInner E o n (total + 1) pos w s
def dictOuter (E : Env ω) (o size : Nat) : Nat → Nat → Nat → Step ω
  | 0, _, _, w, s => (.error stuck, w, s)
  | f + 1, total, pos, w, s =>
    if size - total = 1 then match nextEntry (E.dict o s) pos with
      | none => (.error stuck, w, s)
      | some (x, _) => match savePair E o x w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok _, w, s) => (.ok (), wr [0x73] w, s)
    else match dictInner E o 1000 total pos (wr [0x28] w) s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok (total, pos), w, s) =>
        let w := wr [0x75] w
        if count (E.dict o s) ≠ size then (.error (.py (.named "RuntimeError" "dictionary changed size during iteration")), w, s)
        else if total < size then dictOuter E o size f total pos w s
        else (.ok (), w, s)
/-- `batch_dict_exact_impl`, :3552-3624 -/
def batchDictExactImpl (E : Env ω) (o : Nat) : Step ω := fun w s => dictOuter E o (count (E.dict o s)) (count (E.dict o s) + 1) 0 0 w s
/-- `batch_dict_exact`, :3628-3635: the same in a critical section -/
def batchDictExact (E : Env ω) (o : Nat) : Step ω := batchDictExactImpl E o
def badPair : Exc := .py (.typeError "dict items iterator must return 2-tuples")
/-- `batch_dict` in protocol 0, :3417-3451 -/
def dictOne (E : Env ω) (it o : Nat) : Nat → Step ω
  | 0, w, s => (.error stuck, w, s)
  | f + 1, w, s => match pull (E.nextPair it) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok none, w, s) => (.ok (), w, s)
    | (.ok (some none), w, s) => (.error badPair, w, s)
    | (.ok (some (some x)), w, s) => match savePair E o x w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) => dictOne E it o f (wr [0x73] w) s
/-- :3506-3531 -/
def pairInner (E : Env ω) (it o : Nat) : Nat → Option (Nat × Nat) → W → ω → Except Exc Bool × W × ω
  | 0, _, w, s => (.ok true, w, s)
  | _ + 1, none, w, s => (.error badPair, w, s)
  | m + 1, some x, w, s => match savePair E o x w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) =>
      if m = 0 then (.ok true, w, s)
      else match pull (E.nextPair it) w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok none, w, s) => (.ok false, w, s)
        | (.ok (some y), w, s) => pairInner E it o m y w s
/-- `batch_dict` from protocol 1 on, :3454-3540 -/
def pairOuter (E : Env ω) (it o : Nat) : Nat → Step ω
  | 0, w, s => (.error stuck, w, s)
  | f + 1, w, s => match pull (E.nextPair it) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok none, w, s) => (.ok (), w, s)
    | (.ok (some none), w, s) => (.error badPair, w, s)
    | (.ok (some (some x)), w, s) => match pull (E.nextPair it) w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok none, w, s) => match savePair E o x w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok _, w, s) => (.ok (), wr [0x73] w, s)
      | (.ok (some y), w, s) => match savePair E o x (wr [0x28] w) s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok _, w, s) => match pairInner E it o 999 y w s with
          | (.error e, w, s) => (.error e, w, s)
          | (.ok again, w, s) => if again then pairOuter E it o f (wr [0x75] w) s else (.ok (), wr [0x75] w, s)
def batchDict (E : Env ω) (most it o : Nat) : Step ω := fun w s => if w.proto = 0 then dictOne E it o most w s else pairOuter E it o most w s
/-- `save_dict`, :3638-3702 -/
def saveDict (E : Env ω) (exact : Step ω) (batch : Nat → Step ω) (o : Nat) : Step ω := around E o fun w s =>
  let w := wr (if w.pub.bin ≠ 0 then [0x7d] else [0x28, 0x64]) w
  match E.memoPut o w s with
  | (.error e, w, s) => (.error e, w, s)
  | (.ok _, w, s) =>
    if count (E.dict o s) ≠ 0 then
      if 0 < w.proto then seq [E.deeper, exact] w s
      else match E.items o w.pub s with
        | (.error e, p, s) => (.error e, { w with pub := p }, s)
        | (.ok it, p, s) => seq [E.deeper, batch it] { w with pub := p } s
    else (.ok (), w, s)

/-! ### Persistent ids, classes, text -/
/-- `save_pers`, :4199-4253, for the hook `f`. The answer says if an id was written. -/
def savePersId (E : Env ω) (f o : Nat) : W → ω → Except Exc Bool × W × ω := fun w s => match E.pid f o w.pub s with
  | (.error e, p, s) => (.error e, { w with pub := p }, s)
  | (.ok none, p, s) => (.ok false, { w with pub := p }, s)
  | (.ok (some i), p, s) =>
    let w := { w with pub := p }
    if w.pub.bin ≠ 0 then
      let r := seq [E.savePers i, put [0x51]] w s; (r.1.map fun _ => true, r.2)
    else match E.str i w.pub s with
      | (.error e, p, s) => (.error e, { w with pub := p }, s)
      | (.ok t, p, s) =>
        let w := { w with pub := p }
        if t.any (fun c => decide (128 ≤ c)) then (.error (.py (.named "PicklingError" "persistent IDs in protocol 0 must be ASCII strings")), w, s)
        else let r := seq [put [0x50], put (t.map Nat.toUInt8), put [0x0a]] w s; (r.1.map fun _ => true, r.2)
/-- `get_class`, :4255-4264: `look` is `PyObject_GetOptionalAttr(obj, "__class__")`. -/
def getClass (look : Nat → ω → Except Exc (Option Nat) × ω) (type : Nat → Nat) (o : Nat) (s : ω) : Except Exc Nat × ω := match look o s with
  | (.error e, s) => (.error e, s)
  | (.ok (some c), s) => (.ok c, s)
  | (.ok none, s) => (.ok (type o), s)
def hexDigit (n : Nat) : UInt8 := (if n < 10 then 48 + n else 87 + n).toUInt8
/-- `raw_unicode_escape`, :2847-2908, over the code points -/
def rawEscape : List Nat → Bytes
  | [] => []
  | c :: l =>
    (if 0x10000 ≤ c then [0x5c, 0x55, hexDigit (c / 2 ^ 28 % 16), hexDigit (c / 2 ^ 24 % 16), hexDigit (c / 2 ^ 20 % 16), hexDigit (c / 2 ^ 16 % 16), hexDigit (c / 2 ^ 12 % 16), hexDigit (c / 2 ^ 8 % 16), hexDigit (c / 2 ^ 4 % 16), hexDigit (c % 16)]
    else if 256 ≤ c ∨ c = 0x5c ∨ c = 0 ∨ c = 0x0a ∨ c = 0x0d ∨ c = 0x1a then [0x5c, 0x75, hexDigit (c / 2 ^ 12 % 16), hexDigit (c / 2 ^ 8 % 16), hexDigit (c / 2 ^ 4 % 16), hexDigit (c % 16)]
    else [c.toUInt8]) ++ rawEscape l
end PyLean.Pickle.CW
