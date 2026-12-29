import PyLean.Pickle.CW.Diff
import PyLean.Pickle.CU.Read

/-! The handler of `difftest/pickle_uread_diff.py`: `load()` over a scripted file, or `loads()` over an object. The loop here is for the test only; it has the opcodes that the test writes. -/

namespace PyLean.Pickle.CU.D
open Lean PyLean PyLean.Pickle.CW

/-- What the file does in a call: an entry of the script -/
structure Act where
  k : String
  n : Int
  deriving Inhabited
structure W where
  data : Bytes
  pos : Nat := 0
  /-- `peek` gives no more than this. -/
  cap : Nat
  acts : List (Nat × Act)
  calls : Nat := 0
  /-- After a `read(2**20)` that gave less, the file has no more tricks. -/
  tame : Bool := false
  objs : Array (String × Bytes) := #[]
  /-- An object without a buffer was the answer of the file. -/
  bad : Bool := false
  log : Array Json := #[]
  its : List (Nat × List String) := []
  deriving Inhabited

def logW (l : List Json) (w : W) : W := { w with log := w.log.push (Json.arr l.toArray) }
def alloc (k : String) (b : Bytes) (w : W) : Nat × W := (w.objs.size, { w with objs := w.objs.push (k, b) })
def ob (w : W) (o : Nat) : String × Bytes := w.objs.getD o ("none", [])
/-- The kinds are fixed when an object is made; `kindOf` gets them from the number: `isBytes` has no state. -/
def bytesId (o : Nat) : Bool := o % 2 = 0
/-- An object with an even number is bytes. -/
def allocK (k : String) (b : Bytes) (w : W) : Nat × W :=
  let w := if bytesId w.objs.size = (k = "bytes") then w else (alloc "none" [] w).2
  alloc k b w
def pyE (c m : String) : Exc := match c with
  | "TypeError" => .py (.typeError m)
  | "OverflowError" => .py (.overflowError m)
  | "ValueError" => .py (.valueError m)
  | _ => .py (.named c m)
def nieE : Exc := pyE "NotImplementedError" "no"
/-- The call `n` of the file -/
def step (name : String) (arg : Json) (p : UPub) (w : W) : Act × UPub × W :=
  let a := if w.tame then ⟨"", 0⟩ else (w.acts.lookup w.calls).getD ⟨"", 0⟩
  let w := logW [name, arg] { w with calls := w.calls + 1 }
  (a, if a.k = "pers" then { p with persAttr := some a.n.toNat } else p, w)
def raised (a : Act) : Option Exc := match a.k with
  | "raise" => some (.user a.n.toNat)
  | "nie" => some nieE
  | "raiseU" => some (unp "mine")
  | "eof" => some (pyE "EOFError" "mine")
  | _ => none
def noBuf (k : String) : Bool := k ∈ ["str", "none", "int", "bufraise", "strided"]
def answer (a : Act) (b : Bytes) (p : UPub) (w : W) : Except Exc Nat × UPub × W :=
  let k := if a.k ∈ ["bytes", "bytearray", "memview", "buf", "str", "none", "int", "bufraise", "strided"] then a.k else "bytes"
  let x := allocK k b { w with bad := w.bad || noBuf k }
  (.ok x.1, p, x.2)
def resize (a : Act) (n : Nat) : Nat := if a.k = "short" then n - a.n.toNat else if a.k = "long" then n + a.n.toNat else n
def readF (_ n : Nat) : QU W Nat := fun p w =>
  let (a, p, w) := step "read" (toJson n) p w
  match raised a with
  | some e => (.error e, p, w)
  | none =>
    let b := (w.data.drop w.pos).take (resize a n)
    answer a b p { w with pos := w.pos + b.length, tame := w.tame || (n = 1048576 && b.length < n) }
def lineF (_ : Nat) : QU W Nat := fun p w =>
  let (a, p, w) := step "readline" .null p w
  match raised a with
  | some e => (.error e, p, w)
  | none =>
    let r := w.data.drop w.pos
    let n := match r.findIdx? (· = 10) with | some i => i + 1 | none => r.length
    let b := r.take (resize a n)
    answer a b p { w with pos := w.pos + b.length }
def peekF (_ n : Nat) : QU W Nat := fun p w =>
  let (a, p, w) := step "peek" (toJson n) p w
  match raised a with
  | some e => (.error e, p, w)
  | none => answer a ((w.data.drop w.pos).take (resize a (min n w.cap))) p w
/-- The answers of `readinto` are numbers of objects that are ints of the script. -/
def ints : List (String × Except Exc Int) := [("none", .error (pyE "TypeError" "an integer is required")), ("float", .error (pyE "TypeError" "an integer is required")), ("big", .error (pyE "OverflowError" "Python int too large to convert to C ssize_t")), ("nbig", .error (pyE "OverflowError" "Python int too large to convert to C ssize_t")), ("true", .ok 1)]
def intoF (_ n : Nat) : QU W (Bytes × Nat) := fun p w =>
  let (a, p, w) := step "readinto" (toJson n) p w
  match raised a with
  | some e => (.error e, p, w)
  | none =>
    let b := (w.data.drop w.pos).take (min n (resize a n))
    let w := { w with pos := w.pos + b.length }
    let full := b ++ List.replicate (n - b.length) 0xee
    match ints.findIdx? (·.1 = a.k) with
    | some i => (.ok (full, i), p, w)
    | none => (.ok (full, 10 + (if a.k = "ans" then (if a.n < 0 then 2 * (-a.n).toNat - 1 else 2 * a.n.toNat) else 2 * b.length)), p, w)
def asS (o : Nat) : Except Exc Int := if o < 10 then (ints.getD o ("", .ok 0)).2 else let m := o - 10; .ok (if m % 2 = 1 then -(((m + 1) / 2 : Nat) : Int) else ((m / 2 : Nat) : Int))
def getB (o : Nat) : QU W Nat := fun p w =>
  let (k, b) := ob w o
  let w := if k = "buf" ∨ k = "bufraise" then logW ["buf", toJson (8 : Nat)] w else w
  match k with
  | "str" => (.error (pyE "TypeError" "a bytes-like object is required, not 'str'"), p, w)
  | "none" => (.error (pyE "TypeError" "a bytes-like object is required, not 'NoneType'"), p, w)
  | "int" => (.error (pyE "TypeError" "a bytes-like object is required, not 'int'"), p, w)
  | "bufraise" => (.error (.user 77), p, w)
  | "strided" => (.error (pyE "BufferError" "memoryview: underlying buffer is not C-contiguous"), p, w)
  | _ => (.ok b.length, p, w)
def E : IO W := {
  bytesOf := fun o w => (ob w o).2, isBytes := bytesId, getBuf := getB
  release := fun o p w => (p, if (ob w o).1 = "buf" then logW ["release"] w else w)
  read := readF, readline := lineF, peek := peekF, readinto := intoF, asSsize := asS
  typeRepr := fun o p w => (.ok (match (ob w o).1 with | "bytearray" => "<class 'bytearray'>" | "memview" | "strided" => "<class 'memoryview'>" | "str" => "<class 'str'>" | "none" => "<class 'NoneType'>" | "int" => "<class 'int'>" | "buf" => "<class '__main__.Buf'>" | _ => "<class '__main__.BufRaise'>"), p, w)
  newBytes := allocK "bytes", newByteArray := allocK "bytearray", notImplemented := fun e => e = nieE }

def skip : M W Unit := skipConsumed E
def into : Nat → M W Bytes := readIntoFromFile E
def fromFile : Option Nat → M W Nat := readFromFile E skip into (setStringInput E)
def rdN : Nat → M W Bytes := readN E (readImpl E fromFile)
def rdInto : Nat → M W Bytes := readInto E skip into
def pushNew (k : String) (b : Bytes) : M W Unit := fun u w => let x := allocK k b w; push x.1 u x.2
def bnd {α β : Type} (f : M W α) (g : α → M W β) : M W β := fun u w => match f u w with | (.error e, z) => (.error e, z) | (.ok a, u, w) => g a u w
def binUnicode (k : Nat) : M W Unit := bnd (rdN k) fun b => if maxS < le b then failU (.py (.overflowError "BINUNICODE exceeds system's maximum size of 9223372036854775807 bytes")) else bnd (rdN (le b)) fun d u w => match decodeUtf8SP d with
  | .ok l => pushNew "str" (l.map UInt8.ofNat) u w
  | .error e => (.error (.py e), u, w)
/-- `load_counted_binstring`, over the bytes that the test writes: ASCII and 0xe9 -/
def binString : M W Unit := bnd (rdN 1) fun b => bnd (rdN (le b)) fun d u w =>
  let hi := d.findIdx? (· ≥ 128)
  match u.encoding.getD "", hi with
  | "bytes", _ => pushNew "bytes" d u w
  | "latin-1", _ | _, none => pushNew "str" d u w
  | _, some i => match u.errors.getD "" with
    | "strict" => (.error (.py (.named "UnicodeDecodeError" ("'ascii' codec can't decode byte 0x" ++ hexTwo ((d.getD i 0).toNat) ++ " in position " ++ toString i ++ ": ordinal not in range(128)"))), u, w)
    | "ignore" => pushNew "str" (d.filter (· < 128)) u w
    | _ => pushNew "strq" d u w
where hexTwo (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def nextBuffer : M W Unit := fun u w => match u.buffers with
  | none => (.error (unp "pickle stream refers to out-of-band data but no *buffers* argument was given"), u, w)
  | some i => match w.its.lookup i with
    | some (_ :: r) => pushNew "none" [] u { w with its := (i, r) :: w.its }
    | _ => (.error (unp "not enough out-of-band buffers"), u, w)
def badKey (c : Nat) : String := if 0x20 ≤ c ∧ c ≤ 0x7e ∧ c ≠ 39 ∧ c ≠ 92 then "invalid load key, '" ++ String.singleton (Char.ofNat c) ++ "'."
  else "invalid load key, '\\x" ++ String.ofList ((if c < 16 then ['0'] else []) ++ Nat.toDigits 16 c) ++ "'."
def loop : Nat → M W Nat
  | 0 => failU stuck
  | f + 1 => fun u w => match rdN 1 u w with
    | (.error e, u, w) => (.error (match e with | .py (.named "UnpicklingError" _) => pyE "EOFError" "Ran out of input" | e => e), u, w)
    | (.ok b, u, w) =>
      let on (g : M W Unit) : RU W Nat := bnd g (fun _ => loop f) u w
      match (b.getD 0 0).toNat with
      | 0x4e => on (pushNew "none" [])
      | 0x80 => on (bnd (rdN 1) fun b u w => if le b ≤ 5 then (.ok (), { u with proto := le b }, w) else (.error (.py (.valueError ("unsupported pickle protocol: " ++ toString (le b)))), u, w))
      | 0x95 => on (loadFrame rdN)
      | 0x43 => on (loadBinBytes E rdN rdInto 1)
      | 0x42 => on (loadBinBytes E rdN rdInto 4)
      | 0x8e => on (loadBinBytes E rdN rdInto 8)
      | 0x96 => on (loadByteArray E rdN rdInto)
      | 0x58 => on (binUnicode 4)
      | 0x8c => on (binUnicode 1)
      | 0x8d => on (binUnicode 8)
      | 0x55 => on binString
      | 0x97 => on nextBuffer
      | 0x56 => on (bnd (readline E fromFile) fun n => if n < 1 then badReadline else fun u w => pushNew "str" (u.line.take (n - 1)) u w)
      | 0x30 => on fun u w => match u.stack with | [] => (.error (unp "unpickling stack underflow"), u, w) | _ :: r => (.ok (), { u with stack := r }, w)
      | 0x2e => bnd skip (fun _ u w => match u.stack with | [] => (.error (unp "unpickling stack underflow"), u, w) | o :: r => (.ok o, { u with stack := r }, w)) u w
      -- The opcodes that need a mark; the loop has no MARK.
      | 0x31 | 0x64 | 0x65 | 0x69 | 0x6c | 0x6f | 0x74 | 0x75 | 0x8f | 0x90 | 0x91 => (.error (unp "could not find MARK"), u, w)
      | c => (.error (unp (badKey c)), u, w)
def load : M W Nat := fun u w => loop 100000 { u with stack := [], marks := [], proto := 0 } w
/-- Runs of equal bytes -/
def rle (b : Bytes) : Json := Json.arr ((b.foldl (fun (l : Array (Nat × Nat)) c => match l.back? with | some (d, n) => if d = c.toNat then l.pop.push (d, n + 1) else l.push (c.toNat, 1) | none => #[(c.toNat, 1)]) #[]).map fun x => Json.arr #[toJson x.1, toJson x.2])
def showR (x : RU W Nat) : Json := resJ (x.1.map fun o => let v := ob x.2.2 o; Json.arr #[toJson v.1, rle v.2])
def runs (j : Json) : Except String Bytes := do
  let l ← j.getArr?
  let mut o : Bytes := []
  for e in l.reverse do
    match e with
    | .arr #[a, n] => o := List.replicate (← n.getNat?) (UInt8.ofNat (← a.getNat?)) ++ o
    | _ => o := UInt8.ofNat (← e.getNat?) :: o
  return o
def optS (j : Json) (k : String) : Option String := match j.getObjVal? k with | .ok (.str s) => some s | _ => none

def run (j : Json) : Except String Json := do
  let data ← runs (← j.getObjVal? "data")
  let acts ← (← (← j.getObjVal? "acts").getArr?).toList.mapM fun e => do
    match e with | .arr #[i, k, n] => return ((← i.getNat?), (⟨← k.getStr?, ← n.getInt?⟩ : Act)) | _ => throw "act"
  let w : W := { data, acts, cap := (← (← j.getObjVal? "cap").getNat?) }
  let enc := setInputEncoding (optS j "encoding") (optS j "errors")
  let bufs := optS j "buffers"
  /- 0 is None, 1 the object of `buffers`, 2 its iterator with two answers -/
  let iter (_ : Nat) : QU W Nat := fun p w => match bufs with
    | some "raise" => (.error (.user 88), p, logW ["iter"] w)
    | some "int" => (.error (pyE "TypeError" "'int' object is not iterable"), p, w)
    | _ => (.ok 2, p, { logW ["iter"] w with its := [(2, ["a", "b"])] })
  let setB := setBuffers 0 iter (match bufs with | none => none | some "None" => some 0 | some _ => some 1)
  match optS j "loads" with
  | some k =>
    let x := allocK k data { w with bad := false }
    let r := bnd (setStringInput E x.1) (fun _ => bnd enc fun _ => bnd setB fun _ => load) newU x.2
    return Json.arr #[showR r, Json.arr r.2.2.log]
  | none =>
    let missing ← (← (← j.getObjVal? "missing").getArr?).toList.mapM (·.getStr?)
    let raising := optS j "raising"
    let opt (n : String) : QU W (Option Nat) := fun p w => (if raising = some n then .error (.user 66) else .ok (if n ∈ missing then none else some 5), p, logW ["get", n] w)
    let r := bnd (setInputStream opt) (fun _ => bnd enc fun _ => setB) newU w
    let mut out : Array Json := #[resJ (r.1.map fun _ => .null)]
    let mut u := r.2.1
    let mut w := r.2.2
    if r.1.isOk then
      for _ in List.range (← (← j.getObjVal? "loads_n").getNat?) do
        if !w.bad then
          let z := load u w
          out := out.push (showR z)
          u := z.2.1
          w := z.2.2
    else
      let z : Exc := unp "Unpickler.__init__() was not called by U.__init__()"
      out := out.push (if u.read.isNone then excJ z else "file")
    return Json.arr #[Json.arr out, Json.arr w.log, toJson w.pos, toJson u.pub.persAttr]
end PyLean.Pickle.CU.D
