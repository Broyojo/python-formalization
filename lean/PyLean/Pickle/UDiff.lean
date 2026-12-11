import PyLean.DiffCore
import PyLean.Pickle.UMore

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
  modify fun s => { s with cblog := s.cblog ++ [(name, args)] }
  match pre with
  | "mark" => uLoadMark
  | "popmark" => discard uPopMark
  | "pop" => discard (popFrom (← get).sid)
  | "newstack" => modify fun s => { s with lists := (s.fresh, []) :: s.lists, sid := s.fresh, fresh := s.fresh + 1 }
  | "newappend" => modify fun s => { s with lists := (s.fresh, []) :: s.lists, aid := s.fresh, fresh := s.fresh + 1 }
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

/-- The codecs the test uses: `ascii` (strict or replace), `latin1`, and `pfcb`, a registered
codec whose decoder is the scripted callback (`bytes.decode` checks its answer is a str,
`Objects/unicodeobject.c:3640-3648`). -/
def testCodec (pre : String) (ret : Py UV) : Codec := fun enc errs data =>
  if enc = "ascii" ∨ enc = "ASCII" then
    if errs = "replace" then pure (.str (data.map fun b => if b < 0x80 then b.toNat else 0xfffd))
    else match decodeAscii data with
      | .ok cs => pure (.str cs)
      | .error e => throw e
  else if enc = "latin1" then pure (.str (data.map (·.toNat)))
  else do
    let v ← cbAct pre ret "dec" [.bytes data]
    match v with
    | .str _ => pure v
    | _ => throw (.typeError s!"'{enc}' decoder returned '{uvTypeName v}' instead of 'str'; use codecs.decode() to decode to arbitrary types")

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
   ("appst", toJson (s.aid == s.sid))]

def resJson {α : Type} (enc : α → Json) : EStateM.Result PyExc US α → Json
  | .ok a s => Json.mkObj (("r", Json.mkObj [("ok", enc a)]) :: stateJson s)
  | .error e s => Json.mkObj (("r", Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]) :: stateJson s)

/-- `load_bytearray8` uses `US.buf` for its own bytearray; the test reports the `readinto`
buffer of the case, which that handler does not touch. -/
def withBuf {α : Type} (b : Bytes) : EStateM.Result PyExc US α → EStateM.Result PyExc US α
  | .ok a s => .ok a { s with buf := b }
  | .error e s => .error e { s with buf := b }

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
  let F := mkFile ans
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
    fresh := if app.isSome then m + 2 else m + 1 }
  let n ← getNat j "n"
  let enc := (getStr j "enc").toOption.getD "ASCII"
  let errs := (getStr j "errs").toOption.getD "strict"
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
  | _ => throw s!"unknown op {op}"

end PyLean.Pickle.U
