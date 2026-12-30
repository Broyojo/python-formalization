import PyLean.TextLibs.Sm.Block
import PyLean.TextLibs.StructRound
import PyLean.TextLibs.UrlQuoteProps
import PyLean.TextLibs.ReApi
import PyLean.MathInt.FltBase

/-! Lib/multiprocessing/shared_memory.py:257-542, CPython 3.15.2: class ShareableList on the bytes of its block. A function gives its outcome, and the list as it is then where it can change it. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Struct (twos signedOf)
open PyLean.Binary64 (F64)

abbrev Bytes := List Nat

/-! ### What the outside gives -/
/-- A member of a sequence, or a value that is stored: a value, and the repr of its class when this is a subclass of the class of the value -/
structure Val where
  v : V
  sub : Option T := none
deriving DecidableEq
/-- The argument sequence: None; what can be gone through, with its members, whether it can be gone through only once, and the exception that ends the first turn, if there is one; or a value that cannot be gone through, by whether it counts as true and the name of its type -/
inductive Seq | none | many (l : List Val) (once : Bool := false) (fin : Option X := .none) | single (t : Bool) (k : T)
deriving DecidableEq
/-- A SharedMemory object: its name, and its buf, which is None behind close() -/
structure Block where
  name : V
  buf : Option Bytes
deriving DecidableEq
/-- A ShareableList: _list_len, _allocated_offsets and shm -/
structure SL where
  len : Nat
  offs : List Int
  shm : Block
deriving DecidableEq
/-- `SharedMemory(name, create=True, size=n)`, and `SharedMemory(name)` for no n -/
abbrev Open := V → Option Nat → Except X Block

/-! ### Exceptions -/
def structX (t : T) : X := builtinX "error" [] t
def closedR : X := typeX (cs "a bytes-like object is required, not 'NoneType'")
def closedW : X := typeX (cs "pack_into() argument 2 must be read-write bytes-like object, not None")
def indexX (t : String) : X := builtinX "IndexError" ["LookupError"] (cs t)
def keyX (t : T) : X := builtinX "KeyError" ["LookupError"] t
def smallX (fn doing : String) (n off len : Int) : X := structX (cs fn ++ (cs " requires a buffer of at least " ++ (Bd.num (n + off) ++ (cs " bytes for " ++ (cs doing ++ (cs " " ++ (Bd.num n ++ (cs " bytes at offset " ++ (Bd.num off ++ (cs " (actual buffer size is " ++ (Bd.num len ++ cs ")")))))))))))

/-! ### struct, for the formats that the class writes -/
/-- `q`, `d`, `xxxxxxx?`, `xxxxxx?x` and `<n>s` -/
inductive Fmt | int | float | bool | none | s (n : Nat)
deriving DecidableEq
def Fmt.text : Fmt → T | .int => cs "q" | .float => cs "d" | .bool => cs "xxxxxxx?" | .none => cs "xxxxxx?x" | .s n => Bd.num n ++ cs "s"
def Fmt.size : Fmt → Nat | .s n => n | _ => 8
def digitsOf (t : T) : Nat := t.foldl (fun a c => 10 * a + (c - 48)) 0
/-- The format that a text stands for, when it is one of these -/
def Fmt.of (t : T) : Option Fmt :=
  if t = cs "q" then some .int else if t = cs "d" then some .float else if t = cs "xxxxxxx?" then some .bool else if t = cs "xxxxxx?x" then some .none
  else if t.getLast? = some 115 ∧ t.length ≠ 1 ∧ (t.dropLast.all fun c => decide (48 ≤ c ∧ c ≤ 57)) = true then some (.s (digitsOf t.dropLast)) else .none
/-- n bytes at the place off of a block -/
def readAt (b : Option Bytes) (off : Int) (n : Nat) : Except X Bytes := match b with
  | none => .error closedR
  | some b => if off < 0 then .error badShape else if (b.length : Int) - off < n then .error (smallX "unpack_from" "unpacking" n off b.length) else .ok ((b.drop off.toNat).take n)
/-- The block with d at the place off -/
def writeAt (b : Option Bytes) (off : Int) (d : Bytes) : Except X Bytes := match b with
  | none => .error closedW
  | some b => if off < 0 then .error badShape else if (b.length : Int) - off < d.length then .error (smallX "pack_into" "packing" d.length off b.length) else .ok (b.take off.toNat ++ (d ++ b.drop (off.toNat + d.length)))
def le8 (i : Int) : Bytes := twos 8 i
def de8 (b : Bytes) : Int := signedOf 8 (leVal b)
def fits (i : Int) : Prop := -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807
instance {i} : Decidable (fits i) := inferInstanceAs (Decidable (_ ∧ _))
def wideX : X := structX (cs "'q' format requires -9223372036854775808 <= number <= 9223372036854775807")
def padTo (n : Nat) (b : Bytes) : Bytes := b.take n ++ List.replicate (n - b.length) 0
/-- The bytes of a value in a format; `'%ds'` takes what has room. -/
def packed : Fmt → V → Except X Bytes
  | .int, .int i => if fits i then .ok (le8 i) else .error wideX
  | .float, v => match fltOf v with | some x => .ok (le8 x.bits) | none => .error badShape
  | .bool, .bool b => .ok (List.replicate 7 0 ++ [if b = true then 1 else 0])
  | .none, .none => .ok (List.replicate 8 0)
  | .s n, v => match bytesIn v with | some b => .ok (padTo n b) | none => .error badShape
  | _, _ => .error badShape
def unpacked : Fmt → Bytes → V
  | .int, b => .int (de8 b)
  | .float, b => fltV (F64.ofBits (leVal b))
  | .bool, b => .bool (decide (b.getD 7 0 ≠ 0))
  | .none, b => .bool (decide (b.getD 6 0 ≠ 0))
  | .s _, b => bytesV b
/-- struct.pack_into(fmt, buf, off, v): the outcome, and the block then. The place is filled with zeros before v is looked at. -/
def packInto (b : Option Bytes) (off : Int) (f : Fmt) (v : V) : Except X Unit × Option Bytes := match writeAt b off (List.replicate f.size 0) with
  | .error e => (.error e, b)
  | .ok z => match packed f v with
    | .error e => (.error e, some z)
    | .ok d => match writeAt b off d with | .error e => (.error e, b) | .ok c => (.ok (), some c)

/-! ### The types -/
inductive Ty | int | float | bool | str | bytes | none
deriving DecidableEq
/-- The key of _types_mapping that type(x) is -/
def tyOf (x : Val) : Option Ty := if x.sub.isSome = true then none else match x.v with
  | .none => some .none | .bool _ => some .bool | .int _ => some .int | .str _ => some .str
  | v => if (fltOf v).isSome = true then some .float else if (bytesIn v).isSome = true then some .bytes else none
def tyText (x : Val) : T := x.sub.getD (cs "<class '" ++ (kindName x.v ++ cs "'>"))
/-- len(x) for an x that is a str or bytes, also of a subclass -/
def lenOf (v : V) : Option Nat := match v with | .str t => some t.length | v => (bytesIn v).map List.length
/-- The format of a new item (:311-318) -/
def fmtOf (x : Val) : Except X Fmt := match tyOf x, lenOf x.v with
  | none, _ => .error (keyX (tyText x))
  | some .int, _ => .ok .int | some .float, _ => .ok .float | some .bool, _ => .ok .bool | some .none, _ => .ok .none
  | some _, n => .ok (.s (8 * (n.getD 0 / 8 + 1)))
/-- _extract_recreation_code (:295-306) -/
def codeOf (x : Val) : Nat := if (lenOf x.v).isNone = true ∧ x.v ≠ .none then 0 else match x.v with | .str _ => 1 | .none => 3 | _ => 2
/-- `v.encode('utf8') if isinstance(v, str) else v` -/
def encoded (v : V) : Except X V := match v with | .str t => (utf8 t).map bytesV | v => .ok v
def rstrip0 (b : Bytes) : Bytes := (b.reverse.dropWhile (· = 0)).reverse
def decoded (b : Bytes) : Except X V := match UnicodeObj.utf8Decode b .strict with | .ok t => .ok (.str t) | .error e => .error (builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs e.message))
/-- `v.rstrip(b'\x00')` for a v that is no bytes and no bytearray: a text has another rstrip(). -/
def noStrip : V → X | .str _ => typeX (cs "rstrip arg must be None or str") | v => builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'rstrip'"))
/-- The four functions of _back_transforms_mapping (:287-292), by their keys. A bytearray has the methods of bytes. -/
def backTo (c : Nat) (v : V) : Except X V := match c with
  | 0 => .ok v
  | 1 => match bytesIn v with | some b => decoded (rstrip0 b) | none => match rawIn v with | some b => decoded (rstrip0 b) | none => .error (noStrip v)
  | 2 => match bytesIn v with | some b => .ok (bytesV (rstrip0 b)) | none => match rawIn v with | some b => .ok (rawV "bytearray" (rstrip0 b)) | none => .error (noStrip v)
  | _ => .ok .none

/-! ### The offsets of the parts (:500-527) -/
def dataStart (l : SL) : Int := (l.len + 2) * 8
/-- `l[i]` of a list, also for an i below 0 -/
def pick {α : Type} (l : List α) (i : Int) : Option α := if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none
def fmtsAt (l : SL) : Int := dataStart l + (pick l.offs (-1)).getD 0
def codesAt (l : SL) : Int := fmtsAt l + l.len * 8
def sizeInfo (l : SL) : T := List.replicate (l.len + 1) 113
def fmtInfo (l : SL) : T := (List.replicate l.len (cs "8s")).flatten
def codeInfo (l : SL) : T := List.replicate l.len 98

/-! ### __init__ (:308-379) and __len__ (:487-488) -/
def lenL (b : Option Bytes) : Except X Nat := match readAt b 0 8 with
  | .error e => .error e
  | .ok d => if de8 d < 0 then .error (Dt.valueX (cs "__len__() should return >= 0")) else .ok (de8 d).toNat
/-- The offsets of _allocated_offsets behind o -/
def sums (o : Int) : List Fmt → List Int | [] => [] | f :: l => (o + f.size) :: sums (o + f.size) l
def sizeOf (fs : List Fmt) : Nat := 8 + 8 * (fs.length + 1) + (fs.map Fmt.size).sum + 8 * fs.length + fs.length
/-- One write behind the other, each at the place where the one before ends -/
def fill (b : Option Bytes) (off : Int) : List Fmt → List V → Except X (Option Bytes)
  | f :: fs, v :: vs => match packInto b off f v with | (.error e, _) => .error e | (.ok _, b) => fill b (off + f.size) fs vs
  | _, _ => .ok b
def countX (want got : Nat) : X := structX (cs "pack_into expected " ++ (Bd.num want ++ (cs " items for packing (got " ++ (Bd.num got ++ cs ")"))))
/-- The four calls of struct.pack_into() (:343-369) on the new block; vs are the members at the third turn. -/
def store (b : Option Bytes) (fs : List Fmt) (vs : List Val) (codes : List Nat) : Except X (Option Bytes) := do
  let offs := 0 :: sums 0 fs
  let b ← fill b 0 (List.replicate (fs.length + 2) .int) ((fs.length : Int) :: offs |>.map V.int)
  let es ← vs.mapM fun x => encoded x.v
  if es.length ≠ fs.length then .error (countX fs.length es.length)
  let b ← fill b ((fs.length + 2) * 8) fs es
  let b ← fill b ((fs.length + 2) * 8 + offs.getLastD 0) (List.replicate fs.length (.s 8)) (fs.map fun f => bytesV f.text)
  if codes.length ≠ fs.length then .error (countX fs.length codes.length)
  let c ← writeAt b ((fs.length + 2) * 8 + offs.getLastD 0 + fs.length * 8) codes
  return some c
/-- What the constructor asks of SharedMemory(): the name, and the size of a new block -/
abbrev Asked := Option (V × Option Nat)
/-- `sequence or ()`, gone through -/
def turned : Seq → Except X (List Val × Bool × Option X)
  | .none => .ok ([], false, none) | .many l once fin => .ok (l, once, fin) | .single t k => if t = true then .error (typeX (cs "'" ++ (cut200 k ++ cs "' object is not iterable"))) else .ok ([], false, none)
def slInit (mk : Open) (q : Seq) (name : Option V := none) : Except X SL × Asked :=
  let n := name.getD .none
  if n = .none ∨ q ≠ .none then
    match turned q with
    | .error e => (.error e, none)
    | .ok (l, once, fin) => match l.mapM fmtOf, fin with
      | .error e, _ => (.error e, none)
      | .ok _, some e => (.error e, none)
      | .ok fs, none =>
        if fs.any (fun f => decide (8 < f.text.length)) = true then (.error (builtinX "AssertionError" []), none) else
        let again := if once = true then [] else l
        (match mk n (some (sizeOf fs)) with
          | .error e => .error e
          | .ok k => match store k.buf fs again (again.map codeOf) with | .error e => .error e | .ok b => .ok ⟨fs.length, 0 :: sums 0 fs, { k with buf := b }⟩, some (n, some (sizeOf fs)))
  else (match mk n none with
    | .error e => .error e
    | .ok k => match lenL k.buf with
      | .error e => .error e
      | .ok m => match readAt k.buf 8 (8 * (m + 1)) with | .error e => .error e | .ok d => .ok ⟨m, (List.range (m + 1)).map fun i => de8 ((d.drop (8 * i)).take 8), k⟩, some (n, none))

/-! ### One item (:381-482) -/
/-- _get_packing_format (:381-395) -/
def getFmt (l : SL) (p : Int) : Except X T :=
  let p := if 0 ≤ p then p else p + l.len
  if (l.len : Int) ≤ p then .error (indexX "Requested position out of range.") else match readAt l.shm.buf (fmtsAt l + p * 8) 8 with
    | .error e => .error e
    | .ok b => match decoded (rstrip0 b) with | .ok (.str t) => .ok t | .ok _ => .error badShape | .error e => .error e
/-- _get_back_transform (:397-410): the key of the function that it gives -/
def getBack (l : SL) (p : Int) : Except X Nat :=
  if (l.len : Int) ≤ p then .error (indexX "Requested position out of range.") else match readAt l.shm.buf (codesAt l + p) 1 with
    | .error e => .error e
    | .ok b => let c := b.getD 0 0; if c < 4 then .ok c else .error (keyX (Bd.num (signedOf 1 c)))
/-- _set_packing_format_and_transform (:412-432) -/
def setFmt (l : SL) (p : Int) (t : T) (x : Val) : Except X Unit × SL :=
  if (l.len : Int) ≤ p then (.error (indexX "Requested position out of range."), l) else match packInto l.shm.buf (fmtsAt l + p * 8) (.s 8) (bytesV t) with
    | (.error e, b) => (.error e, { l with shm.buf := b })
    | (.ok _, b) => match writeAt b (codesAt l + p) [codeOf x] with
      | .error e => (.error e, { l with shm.buf := b })
      | .ok b => (.ok (), { l with shm.buf := some b })
/-- A position: an int or a bool; a float, by whether `>= 0` is false for it, and the name of its type; or a value without `>=` for an int, by the name of its type -/
inductive Pos | num (i : Int) | flt (low : Bool := false) (k : T := cs "float") | other (k : T)
deriving DecidableEq
def noOrderX (k : T) : X := typeX (cs "'>=' not supported between instances of '" ++ (cut100 k ++ cs "' and 'int'"))
/-- A float for which `>= 0` is false is a new float behind `position + self._list_len`. -/
def noFloatX (low : Bool) (k : T) : X := typeX (cs "list indices must be integers or slices, not " ++ (if low = true then cs "float" else cut200 k))
def within (l : SL) (i : Int) : Int := if 0 ≤ i then i else i + l.len
/-- `except IndexError: raise IndexError(t)` -/
def instead {α : Type} (t : String) : Except X α → Except X α | .error e => if e.is "IndexError" = true then .error (indexX t) else .error e | r => r
/-- __getitem__ (:434-449) -/
def getItem (l : SL) : Pos → Except X V
  | .other k => .error (noOrderX k)
  | .flt low k => .error (noFloatX low k)
  | .num i => do
    let p := within l i
    let v ← instead "index out of range" (match pick l.offs p with
      | none => .error (indexX "list index out of range")
      | some o => do
        let t ← getFmt l p
        if t = [] then (do let _ ← readAt l.shm.buf (dataStart l + o) 0; .error (Dt.valueX (cs "not enough values to unpack (expected 1, got 0)"))) else
        match Fmt.of t with | none => .error badShape | some f => return unpacked f (← readAt l.shm.buf (dataStart l + o) f.size))
    backTo (← getBack l p) v
/-- __setitem__ (:451-482) -/
def setItem (l : SL) (q : Pos) (x : Val) : Except X Unit × SL := match q with
  | .other k => (.error (noOrderX k), l)
  | .flt low k => (.error (noFloatX low k), l)
  | .num i =>
    let p := within l i
    match pick l.offs p with
    | none => (.error (indexX "assignment index out of range"), l)
    | some o => match instead "assignment index out of range" (getFmt l p) with
      | .error e => (.error e, l)
      | .ok now =>
        let put (t : T) (v : V) : Except X Unit × SL := match setFmt l p t x with
          | (.error e, l) => (.error e, l)
          | (.ok _, l) => match Fmt.of t with
            | none => (.error badShape, l)
            | some f => match packInto l.shm.buf (dataStart l + o) f v with | (r, b) => (r, { l with shm.buf := b })
        if (lenOf x.v).isNone = true then (match fmtOf x with | .error e => (.error e, l) | .ok f => put f.text x.v)
        else match pick l.offs (p + 1) with
          | none => (.error (indexX "list index out of range"), l)
          | some o' => match encoded x.v with
            | .error e => (.error e, l)
            | .ok v => if o' - o < ((bytesIn v).getD []).length then (.error (Dt.valueX (cs "bytes/str item exceeds available storage")), l) else match now.getLast? with
              | none => (.error (indexX "string index out of range"), l)
              | some c => put (if c = 115 then now else Bd.num (o' - o) ++ cs "s") v

/-! ### All items (:484-542) -/
/-- The items from place i on, until an IndexError or another exception, which is kept; n places are looked at. -/
def itemsFrom (l : SL) : Nat → Nat → List V × Option X
  | 0, _ => ([], none)
  | n + 1, i => match getItem l (.num i) with
    | .ok v => match itemsFrom l n (i + 1) with | (r, e) => (v :: r, e)
    | .error e => if e.is "IndexError" = true then ([], none) else ([], some e)
def items (l : SL) : List V × Option X := itemsFrom l (l.len + 1) 0
/-- `a == b` of a value and an item, which is None, a bool, an int, a float, a text or bytes -/
def same (a b : V) : Bool := match fltOf a, fltOf b with
  | some x, some y => F64.eq x y
  | _, _ => match numQ a, numQ b with
    | some p, some q => decide (p = q)
    | none, none => (match rawIn a, rawIn b with | some s, some t => decide (s = t) | none, none => decide (a = b) && !(isObj a) && (fltOf a).isNone | _, _ => false)
    | _, _ => false
/-- count (:529-532) -/
def countL (l : SL) (v : V) : Except X Nat := match items l with | (_, some e) => .error e | (r, none) => .ok (r.countP (same v))
/-- index (:534-542) -/
def indexL (l : SL) (v : V) : Except X Nat := match items l with
  | (r, e) => match r.findIdx? (same v) with | some i => .ok i | none => match e with | some e => .error e | none => .error (Dt.valueX (cs "ShareableList.index(x): x not in list"))
/-- `repr` of an item -/
def reprI (v : V) : T := match v with
  | .none => cs "None" | .bool true => cs "True" | .bool false => cs "False" | .int i => Bd.num i | .str t => UnicodeObj.unicodeRepr t
  | v => match fltOf v with | some x => cs (MathInt.reprF x) | none => PyLean.TextLibs.Re.bytesRepr ((bytesIn v).getD [])
def commaed : List T → T | [] => [] | [t] => t | t :: l => t ++ (cs ", " ++ commaed l)
/-- __repr__ (:490-491); c is the name of the class. list() asks for the length first, and goes on when that is a TypeError. -/
def reprL (c : T) (l : SL) : Except X T :=
  let go : Except X T := match items l with | (_, some e) => .error e | (r, none) => .ok (c ++ (cs "([" ++ (commaed (r.map reprI) ++ (cs "], name=" ++ (reprI l.shm.name ++ cs ")")))))
  match lenL l.shm.buf with | .error e => if e.is "TypeError" = true then go else .error e | .ok _ => go
/-- format (:494-498) -/
def formatFrom (l : SL) : Nat → Nat → Except X T
  | 0, _ => .ok []
  | n + 1, i => do let t ← getFmt l i; return t ++ (← formatFrom l n (i + 1))
def formatL (l : SL) : Except X T := formatFrom l l.len 0
/-- __reduce__ (:484-485): `partial(self.__class__, name=self.shm.name), ()`, by the class, the keyword argument of the partial object and the arguments of its call -/
structure Again where
  cls : T
  name : V
  args : List V := []
deriving DecidableEq
/-- k is the name of the class of the object, which can be a subclass. -/
def reduceL (k : T) (l : SL) : Again := { cls := k, name := l.shm.name }
/-- What the call of the partial object with these arguments gives, for the class itself -/
def Again.call (a : Again) (mk : Open) : Except X SL × Asked := slInit mk .none (some a.name)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
