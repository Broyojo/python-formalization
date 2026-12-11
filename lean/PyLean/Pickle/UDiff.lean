import PyLean.DiffCore
import PyLean.Pickle.UColl

/-!
Difftest handler for `_Unframer` and the `_Unpickler` handlers over a scripted file and
scripted callbacks (`"fn": "unp"`, `difftest/pickle_unp_diff.py`).

The case gives `op`, the frame (`null` or `{"data", "pos"}`), the stack and metastack
(Python order), the memo, `buf` (for `readinto`), `n` (for `read`, `_chunked_file_read`,
`load_frame` of the unframer), the file's answers in call order (`{"b": bytes}`,
`{"z": d}` for `max(0, n + d)` zero bytes to `read(n)` (`b''` above 4 MiB) and `b''` to `readline()`,
`{"exc": cls, "msg": m, "ude": bool}`; past the script, `b''`), and one callback
(`cb`: `has`, the `pre` action `none`/`mark`/`popmark`/`pop`/`newstack`/`newappend`, then
`ret` or `exc`), and `app`: `null`, or the items of a separate list `self.append` starts
bound to.
The answer is the result or exception with the file log, frame, stacks, memo, `buf` and
the callback log.
-/

namespace PyLean.Pickle.U

open Lean PyLean PyLean.Diff PyLean.Pickle

/-- Bytes as the test prints them: up to 64 as a list, longer ones as length, byte sum and
the first 16. -/
def bj (b : Bytes) : Json :=
  if b.length ≤ 64 then toJson (b.map (·.toNat))
  else Json.arr #[toJson "big", toJson b.length, toJson ((b.map (·.toNat)).foldl (· + ·) 0 % 2147483648),
    toJson ((b.take 16).map (·.toNat))]

def uvJson : UV → Json
  | .obj n => Json.mkObj [("o", toJson n)]
  | .bytes b => Json.mkObj [("b", bj b)]
  | .bytearray _ b => Json.mkObj [("ba", bj b)]
  | .float bits => Json.mkObj [("f", toJson bits)]
  | .str s => Json.mkObj [("s", toJson s)]
  | .list n => Json.mkObj [("l", toJson n)]
  | .tup vs => Json.mkObj [("t", Json.arr (vs.map uvJson).toArray)]

def getBytesJ (j : Json) : Except String Bytes := do
  let arr ← j.getArr?
  arr.toList.mapM fun x => do return (← x.getNat?).toUInt8

def getUV (j : Json) : Except String UV := do
  match j.getObjVal? "o", j.getObjVal? "b", j.getObjVal? "f", j.getObjVal? "s" with
  | .ok n, _, _, _ => return .obj (← n.getNat?)
  | _, .ok b, _, _ => return .bytes (← getBytesJ b)
  | _, _, .ok f, _ => return .float (← f.getNat?)
  | _, _, _, .ok s => return .str ((← s.getArr?).toList.filterMap fun x => (x.getNat?).toOption)
  | _, _, _, _ => throw "bad value"

def getUVs (j : Json) : Except String (List UV) := do (← j.getArr?).toList.mapM getUV

/-- A scripted file answer. -/
inductive FAns where
  | b (b : Bytes)
  | z (d : Int)
  | exc (e : PyExc)

def getExc (j : Json) : Except String PyExc := do
  return .named (← getStr j "exc") (← getStr j "msg")

def getFAns (j : Json) : Except String FAns := do
  match j.getObjVal? "b", j.getObjVal? "z" with
  | .ok b, _ => return .b (← getBytesJ b)
  | _, .ok z => return .z (← z.getInt?)
  | _, _ => return .exc (← getExc j)

def mkFile (ans : List FAns) : File where
  read log n := match ans[log.length]? with
    | some (.b b) => .ok b
    | some (.z d) => .ok (if n ≤ 4 * 1048576 then List.replicate (n + d).toNat 0 else [])
    | some (.exc e) => .error e
    | none => .ok []
  readline log := match ans[log.length]? with
    | some (.b b) => .ok b
    | some (.z _) => .ok []
    | some (.exc e) => .error e
    | none => .ok []

/-- The scripted callback: log the call, run `pre`, answer. -/
def cbAct (pre : String) (ret : Py UV) (name : String) (args : List UV) : UM UV := do
  -- a list argument is logged as the items it holds at the call
  modify fun s => { s with cblog := s.cblog ++ [(name, args.map fun v => match v with
    | .list n => .tup (s.list n).reverse
    | v => v)] }
  match pre with
  | "mark" => uLoadMark
  | "popmark" => discard uPopMark
  | "pop" => discard (popFrom (← get).sid)
  | "newstack" => modify fun s => { s with lists := (s.fresh, []) :: s.lists, sid := s.fresh, fresh := s.fresh + 1 }
  | "newappend" => modify fun s => { s with lists := (s.fresh, []) :: s.lists, aid := s.fresh, fresh := s.fresh + 1 }
  | "proto4" => modify fun s => { s with proto := 4 }
  | "proto2" => modify fun s => { s with proto := 2 }
  | "nofix" => modify fun s => { s with fix := false }
  | "fix" => modify fun s => { s with fix := true }
  | _ => pure ()
  match ret with
  | .ok v => pure v
  | .error e => throw e

/-- The type name `bytes.decode` reports for a non-str codec answer. -/
def uvTypeName : UV → String
  | .obj _ => "Obj"
  | .bytes _ => "bytes"
  | .bytearray _ _ => "bytearray"
  | .float _ => "float"
  | .str _ => "str"
  | .list _ => "list"
  | .tup _ => "tuple"

/-- The codecs the test uses: `ascii` (strict or replace), `latin1`, and `pfcb`, a registered
codec whose decoder is the scripted callback (`bytes.decode` checks its answer is a str,
`Objects/unicodeobject.c:3640-3648`). -/
def testCodec (pre : String) (ret : Py UV) : Codec := fun enc errs data =>
  if enc = cps "ascii" ∨ enc = cps "ASCII" then
    if errs = cps "replace" then pure (.str (data.map fun b => if b < 0x80 then b.toNat else 0xfffd))
    else match decodeAscii data with
      | .ok cs => pure (.str cs)
      | .error e => throw e
  else if enc = cps "latin1" then pure (.str (data.map (·.toNat)))
  else do
    let v ← cbAct pre ret "dec" [.bytes data]
    match v with
    | .str _ => pure v
    | _ => throw (.typeError s!"'{String.ofList (enc.map Char.ofNat)}' decoder returned '{uvTypeName v}' instead of 'str'; use codecs.decode() to decode to arbitrary types")

/-- `sys.modules[name] = v`. -/
def modsSet (name : List Nat) (v : UV) (m : List (List Nat × UV)) : List (List Nat × UV) :=
  if m.any (·.1 == name) then m.map (fun p => if p.1 == name then (name, v) else p) else m ++ [(name, v)]

/-- Python's list order on code-point lists. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: t => if a < b then true else if b < a then false else lexLe r t

def cpsJson (s : List Nat) : Json := Json.arr (s.map toJson).toArray

def getCps (x : Json) : Except String (List Nat) := do (← x.getArr?).toList.mapM (·.getNat?)

def pairsOf {α β : Type} (j : Json) (key : String) (f : Json → Json → Except String (α × β)) :
    Except String (List (α × β)) := do
  match j.getObjVal? key with
  | .ok a => (← a.getArr?).toList.mapM fun e => do
      match (← e.getArr?).toList with
      | [k, v] => f k v
      | _ => throw s!"bad {key}"
  | .error _ => pure []

/-- How much of `data` the calls in `log` consumed (a `BytesIO`-like stream). -/
def consumed (data : Bytes) : List FCall → Nat
  | [] => 0
  | c :: r =>
    let p := consumed data r
    match c with
    | .read n => p + min n (data.length - p)
    | .readline => p + (lineOf (data.drop p)).length

/-- A file over a byte stream: `read(n)` and `readline()` answer from the position the
earlier calls reached. -/
def streamFile (data : Bytes) : File where
  read log n := .ok ((data.drop (consumed data log.reverse)).take n)
  readline log := .ok (lineOf (data.drop (consumed data log.reverse)))

def stateJson (s : US) : List (String × Json) :=
  [("log", Json.arr (s.log.map fun c => match c with
      | .read n => Json.arr #[toJson "read", toJson n]
      | .readline => Json.arr #[toJson "readline"]).toArray),
   ("frame", match s.frame with
      | some (f, fp) => Json.arr #[bj f, toJson fp]
      | none => Json.null),
   ("stack", Json.arr ((s.list s.sid).reverse.map uvJson).toArray),
   ("meta", Json.arr (s.metastack.reverse.map fun i => Json.arr ((s.list i).reverse.map uvJson).toArray).toArray),
   ("memo", Json.arr (s.memo.map fun p => Json.arr #[toJson p.1, uvJson p.2]).toArray),
   ("buf", bj s.buf),
   ("cblog", Json.arr (s.cblog.map fun p => Json.arr #[toJson p.1, Json.arr (p.2.map uvJson).toArray]).toArray),
   ("app", Json.arr ((s.list s.aid).reverse.map uvJson).toArray),
   ("appst", toJson (s.aid == s.sid)),
   ("mods", Json.arr ((s.mods.mergeSort (fun a b => lexLe a.1 b.1)).map fun p =>
      Json.arr #[cpsJson p.1, uvJson p.2]).toArray),
   ("ext", Json.arr (s.extCache.map fun p => Json.arr #[toJson p.1, uvJson p.2]).toArray),
   ("proto", toJson s.proto)]

def resJson {α : Type} (enc : α → Json) : EStateM.Result PyExc US α → Json
  | .ok a s => Json.mkObj (("r", Json.mkObj [("ok", enc a)]) :: stateJson s)
  | .error e s => Json.mkObj (("r", Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]) :: stateJson s)

/-- `load_bytearray8` uses `US.buf` for its own bytearray; the test reports the `readinto`
buffer of the case, which that handler does not touch. -/
def withBuf {α : Type} (b : Bytes) : EStateM.Result PyExc US α → EStateM.Result PyExc US α
  | .ok a s => .ok a { s with buf := b }
  | .error e s => .error e { s with buf := b }

/-- `load_bytearray8` inside `load()`: its own buffer is not the case's `readinto` buffer. -/
def withBufM {α : Type} (m : UM α) : UM α := fun s =>
  match m s with
  | .ok a t => .ok a { t with buf := s.buf }
  | .error e t => .error e { t with buf := s.buf }

def runU (j : Json) : Except String Json := do
  let op ← getStr j "op"
  let stack ← getUVs (← field j "stack")
  let metas ← (← (← field j "meta").getArr?).toList.mapM getUVs
  let memo ← (← (← field j "memo").getArr?).toList.mapM fun p => do
    match (← p.getArr?).toList with
    | [k, v] => return ((← k.getInt?), (← getUV v))
    | _ => throw "bad memo"
  let frame ← match j.getObjVal? "frame" with
    | .ok Json.null => pure none
    | .ok fj => pure (some ((← getBytesJ (← field fj "data")), (← getNat fj "pos")))
    | .error _ => pure none
  let ans ← (← (← field j "file").getArr?).toList.mapM getFAns
  let streamD := (do getBytesJ (← field j "stream")).toOption
  let F := match streamD with
    | some d => streamFile d
    | none => mkFile ans
  let udeNames := ans.filterMap fun a => match a with
    | .exc e => some e.className
    | _ => none
  let cbj ← field j "cb"
  let has ← getBool cbj "has"
  let pre ← getStr cbj "pre"
  let ret : Py UV ← match cbj.getObjVal? "ret" with
    | .ok Json.null => pure (.error (← getExc (← field cbj "exc")))
    | .ok v => pure (.ok (← getUV v))
    | .error _ => pure (.error (← getExc (← field cbj "exc")))
  let isUDE : PyExc → Bool := fun e => e.className == "MyUDE"
  let cbsJ := (j.getObjVal? "cbs").toOption
  let specOf : String → Except String (String × Py UV × Bool) := fun k => do
    match cbsJ.bind (fun c => (c.getObjVal? k).toOption) with
    | none => return (pre, ret, false)
    | some sp =>
      let p ← getStr sp "pre"
      let r : Py UV ← match sp.getObjVal? "ret" with
        | .ok Json.null => pure (.error (← getExc (← field sp "exc")))
        | .ok v => pure (.ok (← getUV v))
        | .error _ => pure (.error (← getExc (← field sp "exc")))
      return (p, r, (getBool sp "inst").toOption.getD false)
  let (aP, aR, _) ← specOf "audit"
  let (iP, iR, iInst) ← specOf "imp"
  let (gP, gR, _) ← specOf "ga"
  let (cP, cR, _) ← specOf "call"
  let (nP, nR, _) ← specOf "new"
  let (clP, clR, _) ← specOf "cls"
  let np ← match j.getObjVal? "np" with
    | .ok a => (← a.getArr?).toList.mapM (·.getNat?)
    | .error _ => pure []
  let isTypeObj : UV → Bool := fun v => match v with | .obj k => decide (k ≥ 100) | _ => false
  let gaT : UV → List Nat → UM UV := fun o nm =>
    if isTypeObj o ∧ nm = nameName then
      pure (.str ("T".toList.map Char.toNat ++ (toString (match o with | .obj k => k | _ => 0)).toList.map Char.toNat))
    else cbAct gP gR "ga" [o, .str nm]
  let nmap ← pairsOf j "nm" fun k v => do
    match (← k.getArr?).toList, (← v.getArr?).toList with
    | [a, b], [x, y] => return (((← getCps a), (← getCps b)), ((← getCps x), (← getCps y)))
    | _, _ => throw "bad nm"
  let imap ← pairsOf j "im" fun k v => do return ((← getCps k), (← getCps v))
  let E : FEnv := {
    audit := fun m n => discard (cbAct aP aR "audit" [.str m, .str n])
    imp := fun m => do
      let v ← cbAct iP iR "imp" [.str m]
      if iInst then modify fun s => { s with mods := modsSet m v s.mods }
    ga := gaT
    isAttr := fun e => e.className == "AttributeError" || e.className == "MyAttr"
    nameMap := nmap
    importMap := imap
    pr := fun c => !np.contains c }
  let fc := uFindClass E
  let strU : UV → UM String := fun v => match v with
    | .str cs => pure (String.ofList (cs.map Char.ofNat))
    | .obj k => pure (if k ≥ 100 then s!"<class '__main__.T{k}'>" else s!"O{k}")
    | .bytes b => pure (bytesRepr b)
    | _ => pure "?"
  let (apP, apR, _) ← specOf "append"
  let C : CEnv := {
    ga := fun o nm => match o with
      | .obj k =>
        if k ≥ 300 then
          (if nm = nameClass then cbAct clP clR "cls" [o]
           else if nm = nameAppend then pure (.tup [o, .str nm]) else gaT o nm)
        else if nm = nameClass then
          -- `type(o)` itself, found without user code: `Obj` (998), `Meta` (997)
          pure (.obj (if k < 100 then 998 else 997))
        else if k ≥ 200 then
          if nm = nameUpdate then pure (.tup [o, .str nm])
          else throw (attributeError s!"'SetO' object has no attribute '{String.ofList (nm.map Char.ofNat)}'")
        else if k < 12 ∧ nm = nameAppend then pure (.tup [o, .str nm])
        else gaT o nm
      | _ => gaT o nm
    isAttr := E.isAttr
    call := fun f args => match f with
      | .tup [o, .str nm] =>
        if nm = nameAppend then cbAct apP apR "append" (o :: args) else cbAct cP cR "call" (o :: args)
      | _ => cbAct cP cR "call" (f :: args)
    tySet := fun v => match v with | .obj k => decide (200 ≤ k ∧ k < 300) | _ => false
    clsSub := fun _ c => match c with | .obj 210 => true | _ => false }
  let I : IEnv := {
    call := fun k args => cbAct cP cR "call" (k :: args)
    new0 := fun k => cbAct nP nR "new" [k]
    isType := isTypeObj
    ga := gaT
    isAttr := E.isAttr
    isTypeErr := fun e => e.className == "TypeError" || e.className == "MyTE"
    str := strU
    pr := E.pr }
  let modsJ ← pairsOf j "mods" fun k v => do return ((← getCps k), (← getUV v))
  let extJ ← pairsOf j "ext" fun k v => do return ((← k.getInt?), (← getUV v))
  let invJ ← pairsOf j "inv" fun k v => do
    match (← v.getArr?).toList with
    | [m, n] => return ((← k.getInt?), ((← getCps m), (← getCps n)))
    | _ => throw "bad inv"
  let _ := udeNames
  let m := metas.length
  let app ← match j.getObjVal? "app" with
    | .ok Json.null => pure none
    | .ok a => pure (some (← getUVs a))
    | .error _ => pure none
  let s0 : US := {
    frame := frame
    buf := ← getBytesJ (← field j "buf")
    lists := (0, stack.reverse) :: (List.range m).map (fun i => (i + 1, (metas[i]?.getD []).reverse)) ++
      (match app with | some a => [(m + 1, a.reverse)] | none => [])
    sid := 0
    aid := if app.isSome then m + 1 else 0
    metastack := (List.range m).reverse.map (· + 1)
    memo := memo.foldl (fun acc p => memoSet p.1 p.2 acc) []
    proto := (getNat j "proto").toOption.getD 0
    mods := modsJ.foldl (fun acc p => modsSet p.1 p.2 acc) []
    extCache := extJ.foldl (fun acc p => extSet p.1 p.2 acc) []
    invReg := invJ
    fix := (getBool j "fix").toOption.getD true
    fresh := if app.isSome then m + 2 else m + 1 }
  let n ← getNat j "n"
  let enc : List Nat := match j.getObjVal? "encc" with
    | .ok a => (getCps a).toOption.getD []
    | .error _ => cps ((getStr j "enc").toOption.getD "ASCII")
  let errs : List Nat := match j.getObjVal? "errsc" with
    | .ok a => (getCps a).toOption.getD []
    | .error _ => cps ((getStr j "errs").toOption.getD "strict")
  let hasbufs := (getBool j "hasbufs").toOption.getD false
  let isStop : PyExc → Bool := fun e => e.className == "StopIteration" || e.className == "MyStop"
  let codec := testCodec pre ret
  let unit : Unit → Json := fun _ => Json.null
  match op with
  | "read" => return resJson bj (uRead F n s0)
  | "readline" => return resJson bj (uReadline F s0)
  | "chunked" => return resJson bj (chunkedFileRead F n s0)
  | "readinto" => return resJson toJson (uReadinto F s0)
  | "startframe" => return resJson unit (uStartFrame F n s0)
  | "load_frame" => return resJson unit (uLoadFrame F s0)
  | "load_binbytes" => return resJson unit (uLoadBinbytes F s0)
  | "load_short_binbytes" => return resJson unit (uLoadShortBinbytes F s0)
  | "load_binbytes8" => return resJson unit (uLoadBinbytes8 F s0)
  | "load_binfloat" => return resJson unit (uLoadBinfloat F s0)
  | "load_get" => return resJson unit (uLoadGet F s0)
  | "load_put" => return resJson unit (uLoadPut F s0)
  | "load_binput" => return resJson unit (uLoadBinput F s0)
  | "load_long_binput" => return resJson unit (uLoadLongBinput F s0)
  | "load_persid" =>
    return resJson unit (uLoadPersid F isUDE (if has then some fun p => cbAct pre ret "pl" [p] else none) s0)
  | "load_binpersid" =>
    return resJson unit (uLoadBinpersid (if has then some fun p => cbAct pre ret "pl" [p] else none) s0)
  | "load_stop" => return resJson uvJson (uLoadStop s0)
  | "load_reduce" => return resJson unit (uLoadReduce (fun f a => cbAct pre ret "call" [f, a]) s0)
  | "load_newobj" =>
    return resJson unit (uLoadNewobj (fun c a k => cbAct pre ret "new" ([c, a] ++ k.toList)) s0)
  | "load_newobj_ex" =>
    return resJson unit (uLoadNewobjEx (fun c a k => cbAct pre ret "new" ([c, a] ++ k.toList)) s0)
  | "load_append" => return resJson unit (uLoadAppend (fun l v => cbAct pre ret "append" [l, v]) s0)
  | "load_float" => return resJson unit (uLoadFloat F s0)
  | "load_string" => return resJson unit (uLoadString F codec enc errs s0)
  | "load_binstring" => return resJson unit (uLoadBinstring F codec enc errs s0)
  | "load_short_binstring" => return resJson unit (uLoadShortBinstring F codec enc errs s0)
  | "load_bytearray8" => return resJson unit (withBuf s0.buf (uLoadBytearray8 F s0))
  | "load_next_buffer" =>
    return resJson unit (uLoadNextBuffer (if hasbufs then some (cbAct pre ret "next" []) else none) isStop s0)
  | "find_class" =>
    return resJson uvJson (fc (← getCps (← field j "module")) (← getCps (← field j "name")) s0)
  | "load_global" => return resJson unit (uLoadGlobal F fc s0)
  | "load_stack_global" => return resJson unit (uLoadStackGlobal fc s0)
  | "load_ext1" => return resJson unit (uLoadExt1 F fc s0)
  | "load_ext2" => return resJson unit (uLoadExt2 F fc s0)
  | "load_ext4" => return resJson unit (uLoadExt4 F fc s0)
  | "load_inst" => return resJson unit (uLoadInst F fc I s0)
  | "load_obj" => return resJson unit (uLoadObj I s0)
  | "load_appends" => return resJson unit (uLoadAppends C 100000 s0)
  | "load_additems" => return resJson unit (uLoadAdditems C 100000 s0)
  | "load" =>
    let unitH : UM Unit → Option (UM (Option UV)) := fun h => some (do h; pure none)
    let pl := if has then some fun p => cbAct pre ret "pl" [p] else none
    let disp : Dispatch := fun b =>
      if b = 0x28 then unitH uLoadMark
      else if b = 0x2e then some (do let v ← uLoadStop; pure (some v))
      else if b = 0x42 then unitH (uLoadBinbytes F)
      else if b = 0x43 then unitH (uLoadShortBinbytes F)
      else if b = 0x8e then unitH (uLoadBinbytes8 F)
      else if b = 0x47 then unitH (uLoadBinfloat F)
      else if b = 0x46 then unitH (uLoadFloat F)
      else if b = 0x67 then unitH (uLoadGet F)
      else if b = 0x70 then unitH (uLoadPut F)
      else if b = 0x71 then unitH (uLoadBinput F)
      else if b = 0x72 then unitH (uLoadLongBinput F)
      else if b = 0x50 then unitH (uLoadPersid F isUDE pl)
      else if b = 0x51 then unitH (uLoadBinpersid pl)
      else if b = 0x63 then unitH (uLoadGlobal F fc)
      else if b = 0x93 then unitH (uLoadStackGlobal fc)
      else if b = 0x53 then unitH (uLoadString F codec enc errs)
      else if b = 0x54 then unitH (uLoadBinstring F codec enc errs)
      else if b = 0x55 then unitH (uLoadShortBinstring F codec enc errs)
      else if b = 0x96 then unitH (withBufM (uLoadBytearray8 F))
      else if b = 0x97 then unitH (uLoadNextBuffer (if hasbufs then some (cbAct pre ret "next" []) else none) isStop)
      else if b = 0x82 then unitH (uLoadExt1 F fc)
      else if b = 0x83 then unitH (uLoadExt2 F fc)
      else if b = 0x84 then unitH (uLoadExt4 F fc)
      else if b = 0x95 then unitH (uLoadFrame F)
      else none
    let init := !((getBool j "noinit").toOption.getD false)
    return resJson uvJson (uLoad F init "NoInit" disp 100000 s0)
  | _ => throw s!"unknown op {op}"

end PyLean.Pickle.U
