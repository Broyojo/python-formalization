import PyLean.Pickle.CU.Diff
import PyLean.Pickle.CU.Ops
import PyLean.Pickle.Long
import PyLean.Pickle.Tools
import PyLean.Binary64.PystrtodWhole
import PyLean.BytesObj.Bytes.Slots

/-! The handler of `difftest/pickle_uops_diff.py`: `load()` over opcodes for values, the stack and the memo, with a scripted `persistent_load` and scripted buffers. The input is in memory here; how a file is read has its own test. -/

namespace PyLean.Pickle.CU.O
open Lean PyLean PyLean.Pickle.CW

inductive Ob
  | none | int (i : Int) | float (bits : Nat) | bytes (b : Bytes) | str (c : List Nat) | barr (b : Bytes) | view (ro : Bool) (b : Bytes) | tuple (l : List Nat) | other
  -- For `CallsDiff.lean`
  | list (l : List Nat) | dict (l : List (Nat × Nat)) | set (l : List Nat) | inst (cls : String) (attrs : List (Nat × Nat)) | fn | cls (n : String) | frozen
  -- For `LoadDiff.lean`
  | bool (b : Bool) | fset (l : List Nat) | module (n : String)
  deriving Inhabited
structure W where
  data : Bytes := []
  pos : Nat := 0
  objs : Array Ob
  log : Array Json := #[]
  /-- What `persistent_load` does, by its calls -/
  pers : List String := []
  /-- The buffers that are left -/
  bufs : List String := []
  /-- Strings that were interned, the extension registry and its cache, and how often a dict grew -/
  interned : List Nat := []
  registry : List (Nat × Nat) := []
  cache : List (Nat × Nat) := []
  grown : Nat := 0
  deriving Inhabited
def new (o : Ob) (w : W) : Nat × W := (w.objs.size, { w with objs := w.objs.push o })
def get (w : W) (o : Nat) : Ob := w.objs.getD o .other
def rleN (b : List Nat) : Json := Json.arr ((b.foldl (fun (l : Array (Nat × Nat)) c => match l.back? with | some (d, n) => if d = c then l.pop.push (d, n + 1) else l.push (c, 1) | none => #[(c, 1)]) #[]).map fun x => Json.arr #[toJson x.1, toJson x.2])
partial def showP (w : W) (path : List Nat) (o : Nat) : Json := if o ∈ path then Json.arr #["rec"] else match get w o with
  | .none => Json.arr #["none"]
  | .int i => Json.arr #["int", toJson (toString i)]
  | .float b => Json.arr #["float", toJson b]
  | .bytes b => Json.arr #["bytes", D.rle b]
  | .str c => Json.arr #["str", rleN c]
  | .barr b => Json.arr #["bytearray", D.rle b]
  | .view ro b => Json.arr #["view", toJson ro, D.rle b]
  | .tuple l => Json.arr #["tuple", Json.arr (l.map (showP w (o :: path))).toArray]
  | .other => Json.arr #["other"]
  | .list l => Json.arr #["list", Json.arr (l.map (showP w (o :: path))).toArray]
  | .set l => Json.arr #["set", Json.arr (((l.map (showP w (o :: path))).map fun j => (j.compress, j)).toArray.qsort (fun a b => a.1 < b.1) |>.map (·.2))]
  | .dict l => Json.arr #["dict", Json.arr (l.map fun e => Json.arr #[showP w (o :: path) e.1, showP w (o :: path) e.2]).toArray]
  | .inst c l => Json.arr #[toJson c, Json.arr (l.map fun e => Json.arr #[showP w (o :: path) e.1, showP w (o :: path) e.2]).toArray]
  | .fn => Json.arr #["fn"]
  | .frozen => Json.arr #["frozenset"]
  | .bool b => Json.arr #["bool", b]
  | .fset l => Json.arr #["fset", Json.arr (((l.map (showP w (o :: path))).map fun j => (j.compress, j)).toArray.qsort (fun a b => a.1 < b.1) |>.map (·.2))]
  | .module n => Json.arr #["module", toJson n]
  | .cls n => Json.arr #["type", toJson n]
def showO (w : W) (o : Nat) : Json := showP w [] o
def tyName : Ob → String
  | .none => "NoneType" | .int _ => "int" | .float _ => "float" | .bytes _ => "bytes" | .str _ => "str" | .barr _ => "bytearray" | .view .. => "memoryview" | .tuple _ => "tuple" | .other => "object"
  | .list _ => "list" | .dict _ => "dict" | .set _ => "set" | .inst c _ => c | .fn => "function" | .frozen | .fset _ => "frozenset" | .bool _ => "bool" | .module _ => "module" | .cls "Hkk" => "Meta" | .cls _ => "type"
def hex2 (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
/-- The codecs of the test: ASCII, latin-1 and one that does not exist -/
def codec (b : Bytes) (enc err : String) : Except Exc (List Nat) :=
  if b.isEmpty then .ok []
  else if enc = "nope" then .error (D.pyE "LookupError" "unknown encoding: nope")
  else if enc = "latin-1" then .ok (b.map (·.toNat))
  else match b.findIdx? (· ≥ 128) with
    | Option.none => .ok (b.map (·.toNat))
    | some i => match err with
      | "strict" => .error (.py (.named "UnicodeDecodeError" ("'ascii' codec can't decode byte 0x" ++ hex2 (b.getD i 0).toNat ++ " in position " ++ toString i ++ ": ordinal not in range(128)")))
      | "ignore" => .ok ((b.filter (· < 128)).map (·.toNat))
      | "replace" => .ok (b.map fun c => if c < 128 then c.toNat else 0xfffd)
      | _ => .error (D.pyE "LookupError" "unknown error handler name 'nope'")
def liftP {α} : Py α → Except Exc α | .ok a => .ok a | .error e => .error (.py e)
def persF (own : Bool) (_ pid : Nat) : QU W Nat := fun p w =>
  if !own then (.error (unp "A load persistent id instruction was encountered, but no persistent_load function was specified."), p, w)
  else
    let w := { w with log := w.log.push (showO w pid) }
    let (k, w) := match w.pers with | [] => ("pid", w) | k :: r => (k, { w with pers := r })
    match k with
    | "raise" => (.error (.user 1), p, w)
    | "ude" => (.error (.py (.named "UnicodeDecodeError" "'x' codec can't decode bytes in position 0-1: mine")), p, w)
    | "tuple" => let x := new (.tuple [pid]) w; (.ok x.1, p, x.2)
    | "barr" => let x := new (.barr [1, 2]) w; (.ok x.1, p, x.2)
    | "none" => let x := new .none w; (.ok x.1, p, x.2)
    | _ => (.ok pid, p, w)
def nextF (_ : Nat) : QU W (Option Nat) := fun p w => match w.bufs with
  | [] => (.ok Option.none, p, w)
  | k :: r =>
    let w := { w with bufs := r }
    let give (o : Ob) := let x := new o w; (Except.ok (some x.1), p, x.2)
    match k with
    | "raise" => (.error (.user 2), p, w)
    | "bytes" => give (.bytes [1, 2, 3])
    | "barr" => give (.barr [1, 2])
    | "roview" => give (.view true [4])
    | "rwview" => give (.view false [5])
    | "str" => give (.str [97])
    | _ => give .none
def viewF (o : Nat) : QU W (Nat × Bool) := fun p w =>
  let give (ro : Bool) (b : Bytes) := let x := new (.view ro b) w; (Except.ok (x.1, ro), p, x.2)
  match get w o with
  | .bytes b => give true b
  | .barr b => give false b
  | .view ro b => give ro b
  | x => (.error (D.pyE "TypeError" ("memoryview: a bytes-like object is required, not '" ++ tyName x ++ "'")), p, w)
/-- `%.200R` of a text -/
def reprA (t : List Nat) : String := match Pickle.strRepr false t with | .ok r => String.ofList (r.toList.take 200) | .error _ => "?"
def E (own werr : Bool) : Out W := {
  strtod := fun l => match Binary64.PyOS_string_to_double_py ((l.takeWhile (· ≠ 0)).map (·.toNat)) 0 true (some PyExc.overflowError) with
    | some ⟨x, Option.none, e⟩ => .ok (x.bits, e.getD 0)
    | some ⟨_, some e, _⟩ => .error (.py e)
    | Option.none => .error stuck
  newFloat := fun b => new (.float b), newBytes := fun b => new (.bytes b)
  escape := fun b p w => ((liftP (BytesObj.Bytes.bytesDecodeEscapeW (b.map (·.toNat)) Option.none werr)).map (fun x => x.1.map UInt8.ofNat), p, w)
  fromEncoded := fun b enc err p w => match codec b enc err with | .error e => (.error e, p, w) | .ok c => let x := new (.str c) w; (.ok x.1, p, x.2)
  decode := fun b enc err p w => match codec b enc err with | .error e => (.error e, p, w) | .ok c => let x := new (.str c) w; (.ok x.1, p, x.2)
  ascii := fun b p w => match codec b "ascii" "strict" with | .error e => (.error e, p, w) | .ok c => let x := new (.str c) w; (.ok x.1, p, x.2)
  isDecodeError := fun e => match e with | .py (.named "UnicodeDecodeError" _) => true | _ => false
  call1 := persF own, iterNext := nextF, view := viewF
  setReadonly := fun v w => { w with objs := w.objs.setIfInBounds v (match get w v with | .view _ b => .view true b | o => o) }
  parseInt := fun l =>
    let c := (l.takeWhile (· ≠ 0)).take 200
    match cLongFromLine l with
    | .error (.valueError m) => if m.startsWith "~invalid literal" then (match decodeUtf8SP c with | .ok t => .error (.py (.valueError ("invalid literal for int() with base 10: " ++ reprA t))) | .error e => .error (.py e)) else .error (.py (.valueError m))
    | r => liftP r }

/-- A file with `read` and `readline` over the data -/
def fileGive (n : Nat) : QU W Nat := fun p w =>
  let b := (w.data.drop w.pos).take n
  let x := new (.bytes b) { w with pos := w.pos + b.length }
  (.ok x.1, p, x.2)
def EI : IO W := {
  bytesOf := fun o w => match get w o with | .bytes b => b | _ => [], isBytes := fun _ => true
  getBuf := fun o p w => (.ok (match get w o with | .bytes b => b.length | _ => 0), p, w), release := fun _ p w => (p, w)
  read := fun _ n => fileGive n, readline := fun _ p w => fileGive (match (w.data.drop w.pos).findIdx? (· = 10) with | some i => i + 1 | none => w.data.length) p w
  peek := fun _ _ p w => (.error stuck, p, w), readinto := fun _ _ p w => (.error stuck, p, w), asSsize := fun _ => .error stuck
  typeRepr := fun _ p w => (.error stuck, p, w), newBytes := fun b => new (.bytes b), newByteArray := fun b => new (.barr b), notImplemented := fun _ => false }
def fromFile : Option Nat → M W Nat := readFromFile EI (skipConsumed EI) (readIntoFromFile EI) (setStringInput EI)
def rdN : Nat → M W Bytes := readN EI (readImpl EI fromFile)
def rl : M W Nat := readline EI fromFile
/-- `marker`, for the test -/
def mark : M W Nat := fun u w => match u.marks with
  | [] => (.error (unp "could not find MARK"), u, w)
  | m :: r => (.ok m, { u with marks := r, markSet := !r.isEmpty, fence := r.headD 0 }, w)
def tupleFrom (i : Nat) : M W Unit := fun u w => if i < u.fence then underflow u w else
  let n := u.stack.length - i
  pushNew (new (.tuple (u.stack.take n).reverse)) { u with stack := u.stack.drop n } w
abbrev More := UInt8 → Option (M W Unit)
def step (own werr : Bool) (more : More) (c : UInt8) : Option (M W Unit) :=
  let rd := rdN
  let E := E own werr
  match c.toNat with
  | 0x4e => some (pushNew (new .none))
  | 0x4b => some (bindU (rd 1) fun b => pushNew (new (.int (le b))))
  | 0x46 => some (loadFloat E rl)
  | 0x47 => some (loadBinfloat E rd)
  | 0x53 => some (loadString E rl)
  | 0x55 => some (loadBinstring E rd 1)
  | 0x54 => some (loadBinstring E rd 4)
  | 0x97 => some (loadNextBuffer E)
  | 0x98 => some (loadReadonlyBuffer E)
  | 0x50 => some (loadPersid E rl)
  | 0x51 => some (loadBinpersid E)
  | 0x67 => some (loadGet E rl memoGet)
  | 0x71 => some (loadBinput rd memoPut)
  | 0x72 => some (loadLongBinput rd memoPut)
  | 0x94 => some (loadMemoize memoPut)
  -- These are not of the tested group.
  | 0x6a => some (bindU (rd 4) fun b => bindU (memoGet (le b)) push)
  | 0x68 => some (bindU (rd 1) fun b => bindU (memoGet (le b)) push)
  | 0x80 => some (bindU (rd 1) fun b u w => if le b ≤ 5 then (.ok (), { u with proto := le b }, w) else (.error (.py (.valueError ("unsupported pickle protocol: " ++ toString (le b)))), u, w))
  | 0x28 => some fun u w => (.ok (), { u with marks := u.stack.length :: u.marks, markSet := true, fence := u.stack.length }, w)
  | 0x74 => some (bindU mark tupleFrom)
  | 0x31 => some (bindU mark fun i u w => (.ok (), { u with stack := u.stack.drop (u.stack.length - i) }, w))
  | 0x32 => some (bindU top push)
  | 0x30 => some fun u w => if u.marks.head? = some u.stack.length then bindU mark (fun _ u w => (.ok (), u, w)) u w else bindU pop (fun _ u w => (.ok (), u, w)) u w
  | 0x85 => some fun u w => if u.stack.length < 1 then underflow u w else tupleFrom (u.stack.length - 1) u w
  | 0x86 => some fun u w => if u.stack.length < 2 then underflow u w else tupleFrom (u.stack.length - 2) u w
  | 0x29 => some fun u w => tupleFrom u.stack.length u w
  | _ => more c
def loop (st : UInt8 → Option (M W Unit)) : Nat → M W Nat
  | 0 => failU stuck
  | f + 1 => fun u w => match rdN 1 u w with
    | (.error e, u, w) => (.error (match e with | .py (.named "UnpicklingError" _) => D.pyE "EOFError" "Ran out of input" | e => e), u, w)
    | (.ok b, u, w) =>
      let c := b.getD 0 0
      if c = 0x2e then pop u w
      else match st c with
        | some g => bindU g (fun _ => loop st f) u w
        | Option.none =>
          let c := c.toNat
          let need (n : Nat) := if u.stack.length < n + u.fence then underflow u w else (.error (unp "?"), u, w)
          if c ∈ [0x64, 0x65, 0x69, 0x6c, 0x6f, 0x75, 0x8f, 0x90, 0x91] ∧ u.marks = [] then (.error (unp "could not find MARK"), u, w)
          else if c ∈ [0x61, 0x62, 0x52, 0x81, 0x93] then need 2
          else if c ∈ [0x73, 0x92, 0x87] then need 3
          else if c ∈ [0x42, 0x43, 0x49, 0x4a, 0x4c, 0x4d, 0x56, 0x58, 0x5d, 0x5b, 0x63, 0x64, 0x65, 0x69, 0x6c, 0x6f, 0x75, 0x7d] ∨ 0x80 ≤ c ∧ c ≤ 0x98 then (.error (unp "?"), u, w)
          else (.error (unp (D.badKey c)), u, w)
def resO (x : RU W Nat) : Json := resJ (x.1.map (showO x.2.2))
def memoJ (u : U) (w : W) : Json := Json.arr ((UM.copy u.pub.memo).map fun e => Json.arr #[toJson e.1, showO w e.2]).toArray
def strs (j : Json) (k : String) : Except String (List String) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)

def run (j : Json) : Except String Json := do
  let data ← D.runs (← j.getObjVal? "data")
  let own ← (← j.getObjVal? "own").getBool?
  let werr ← (← j.getObjVal? "werr").getBool?
  let bufs := (strs j "bufs").toOption
  let mut u : U := { newU with read := some 0, readline := some 0, encoding := some (← (← j.getObjVal? "encoding").getStr?), errors := some (← (← j.getObjVal? "errors").getStr?), persLoad := some 0, buffers := bufs.map fun _ => 0 }
  let mut w : W := { data, objs := #[], pers := (← strs j "pers"), bufs := bufs.getD [] }
  let mut out : Array Json := #[]
  for _ in List.range (← (← j.getObjVal? "loads_n").getNat?) do
    let z := loop (step own werr fun _ => Option.none) (data.length + 1) { u with stack := [], marks := [], markSet := false, fence := 0, proto := 0 } w
    out := out.push (resO z)
    u := z.2.1
    w := z.2.2
  return Json.arr #[Json.arr out, Json.arr w.log, memoJ u w]
end PyLean.Pickle.CU.O
