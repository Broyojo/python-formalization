import PyLean.DiffCore
import PyLean.PyIO.BytesIO
import PyLean.PyIO.StringC
import PyLean.PyIO.StringPy
import PyLean.PyIO.DiffText
import PyLean.PyIO.DiffBuffered
import PyLean.PyIO.DiffFile
import PyLean.PyIO.BytesShare
import PyLean.PyIO.BytesCallbacks
import PyLean.PyIO.BytesState
import PyLean.PyIO.Cookie
import PyLean.PyIO.RWPair

/-! Differential-testing handler for `pyio` cases (`"mod": "pyio"`).

A case is `{"fn": "bytesio_c" | "bytesio_py" | "stringio_c" | "stringio_py",
"init": ..., "newline": ..., "ops": [...]}`. Bytes and str travel as lists of
ints (`{"b": [...]}` / `{"s": [...]}` in results); each operation is an
object `{"op": name, ...}`. The result is `{"ok": [r1, r2, ...]}` with one
`{"ok": v}` or `{"exc": cls, "msg": m}` per operation, or the constructor's
exception. `fn = "ratio"` checks the binary64 emulation used by `tell()`. -/

namespace PyLean.PyIO

open Lean PyLean PyLean.Diff

def encAtom : Atom → Json
  | .none => Json.null
  | .int i => toJson i
  | .bool b => toJson b
  | .bytes b => Json.mkObj [("b", toJson b)]
  | .str s => Json.mkObj [("s", toJson s)]

def encVal : Val → Json
  | .atom a => encAtom a
  | .list l => Json.arr (l.map encAtom).toArray

def getBOp (j : Json) : Except String BOp := do
  match ← getStr j "op" with
  | "read" => return .read (← getOptInt j "n")
  | "read1" => return .read1 (← getOptInt j "n")
  | "readline" => return .readline (← getOptInt j "n")
  | "readlines" => return .readlines (← getOptInt j "n")
  | "readinto" => return .readinto (← getNat j "n")
  | "write" => return .write (← getNats j "b")
  | "seek" => return .seek (← getInt j "pos") (← getInt j "whence")
  | "tell" => return .tell
  | "truncate" => return .truncate (← getOptInt j "n")
  | "getvalue" => return .getvalue
  | "getbuffer" => return .getbuffer
  | "release" => return .release
  | "close" => return .close
  | "next" => return .next
  | "closed" => return .closed
  | o => throw s!"unknown op {o}"

def encResults (rs : List (Py Val)) : Json :=
  Json.mkObj [("ok", Json.arr (rs.map (encPy encVal)).toArray)]

def getShareOp (j : Json) : Except String Share.SOp := do
  match ← getStr j "op" with
  | "write" => return .write (← getNats j "b")
  | "getvalue" => return .getvalue
  | "read" => return .read (← getOptInt j "n")
  | "readline" => return .readline (← getOptInt j "n")
  | "seek" => return .seek (← getInt j "pos") (← getInt j "whence")
  | "tell" => return .tell
  | "truncate" => return .truncate (← getOptInt j "n")
  | "getbuffer" => return .getbuffer
  | "viewset" => return .viewSet (← getNat j "v") (← getNat j "i") (← getNat j "x")
  | "viewbytes" => return .viewBytes (← getNat j "v")
  | "release" => return .release (← getNat j "v")
  | "close" => return .close
  | "closed" => return .closed
  | "drop" => return .drop (← getNat j "h")
  | "hash" => return .hash (← getNat j "h")
  | "same" => return .same (← getNat j "h") (← getNat j "k")
  | "sizeof" => return .sizeof
  | o => throw s!"unknown op {o}"

def runShare (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "share_c" => some do
    let init ← getNats j "init"
    let ops ← (← (← field j "ops").getArr?).toList.mapM getShareOp
    return encResults (Share.runS init (← getBool j "keep") ops).2
  | _ => none

/-- `{"kind": "data", "b": [...]}`, `{"kind": "hooked", "hook": [...], "r": [...] or null}`,
`{"kind": "str", "s": [...]}` or `{"kind": "obj", "t": name}`. -/
def getWItem (j : Json) : Except String WItem := do
  match ← getStr j "kind" with
  | "data" => return .data (← bNats (← field j "b"))
  | "hooked" =>
    let hook ← (← (← field j "hook").getArr?).toList.mapM getHook
    match j.getObjVal? "r" with
    | .ok .null | .error _ => return .hooked hook none
    | .ok v => return .hooked hook (some (← bNats v))
  | "str" => return .bad (.str (← bNats (← field j "s")))
  | "obj" => return .bad (.obj (← getStr j "t"))
  | k => throw s!"unknown item kind {k}"

def getIStep (j : Json) : Except String IStep := do
  let hook ← (← (← field j "hook").getArr?).toList.mapM getHook
  match j.getObjVal? "item" with
  | .ok x => return .item hook (← getWItem x)
  | .error _ => return .raise hook

def getCbOp (j : Json) : Except String (BOp ⊕ CBOp) := do
  match ← getStr j "op" with
  | "writeitem" => return .inr (.writeItem (← getWItem (← field j "x")))
  | "reinititem" => return .inr (.reinitItem (← getWItem (← field j "x")))
  | "writelinesit" =>
    match j.getObjVal? "notiter" with
    | .ok t => return .inr (.writelinesIt (.notIter (← t.getStr?)))
    | .error _ => return .inr (.writelinesIt (.iter (← (← (← field j "steps").getArr?).toList.mapM getIStep)))
  | _ => return .inl (← getBOp j)

def runCallbacks (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "bytescb_c" | "bytescb_py" => some do
    let init ← getNats j "init"
    let ops ← (← (← field j "ops").getArr?).toList.mapM getCbOp
    return encResults (runOps (if fn = "bytescb_c" then stepCbC else stepCbP) (bInit init) ops).2
  | _ => none

/-- `{"k": "bytes" | "bytearray", "b": [...]}`, `{"k": "int", "v": n}`, `{"k": "bool", "v": b}`,
`{"k": "none"}`, `{"k": "dict", "kv": [[key, n], ...]}` or `{"k": "other", "t": name}`. -/
def getSItem (j : Json) : Except String SItem := do
  match ← getStr j "k" with
  | "bytes" => return .bytes (← bNats (← field j "b"))
  | "bytearray" => return .bytearray (← bNats (← field j "b"))
  | "int" => return .int (← getInt j "v")
  | "bool" => return .bool (← getBool j "v")
  | "none" => return .none
  | "dict" =>
    let kv ← (← (← field j "kv").getArr?).toList.mapM fun p => do
      let a ← p.getArr?
      match a.toList with
      | [k, v] => return ((← k.getStr?), (← v.getInt?))
      | _ => throw "bad dict item"
    return .dict kv
  | "other" => return .other (← getStr j "t")
  | k => throw s!"unknown state item {k}"

def getDOp (j : Json) : Except String DOp := do
  match ← getStr j "op" with
  | "setattr" => return .setattr (← getStr j "key") (← getInt j "v")
  | "getdict" => return .getdict
  | "getstate" => return .getstate
  | "setstate" =>
    let a ← field j "a"
    match a.getObjVal? "tuple" with
    | .ok items => return .setstate (.tuple (← (← items.getArr?).toList.mapM getSItem))
    | .error _ => return .setstate (.other (← getStr a "other"))
  | _ => return .base (← getBOp j)

def runState (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "bytesstate_c" => some do
    let init ← getNats j "init"
    let ops ← (← (← field j "ops").getArr?).toList.mapM getDOp
    return encResults (runOps C.dstep ⟨bInit init, none⟩ ops).2
  | _ => none

def encRun : Py (List (Py Val)) → Json
  | .ok rs => encResults rs
  | .error e => encPy (fun (_ : Unit) => Json.null) (.error e)

def getPAnsItem (j : Json) : Except String PAns :=
  match j.getObjVal? "raise" with
  | .ok c => do return .raise (← c.getStr?) (← getStr j "msg")
  | .error _ =>
    match j with
    | .null => .ok (.val .none)
    | .bool b => .ok (.val (.bool b))
    | .num _ => do return .val (.int (← j.getInt?))
    | _ =>
      match j.getObjVal? "b" with
      | .ok v => do return .val (.bytes ((← v.getArr?).toList.filterMap (fun x => x.getNat?.toOption)))
      | .error _ => do
        let v ← field j "s"
        return .val (.str ((← v.getArr?).toList.filterMap (fun x => x.getNat?.toOption)))

def getPAns (j : Json) (k : String) : Except String (List PAns) := do
  (← (← field j k).getArr?).toList.mapM getPAnsItem

def getPOp (j : Json) : Except String POp := do
  match ← getStr j "op" with
  | "read" => return .read (← getOptInt j "n")
  | "readinto" => return .readinto (← getNat j "n")
  | "readinto1" => return .readinto1 (← getNat j "n")
  | "write" => return .write ((← (← field j "b").getArr?).toList.filterMap (fun x => x.getNat?.toOption))
  | "peek" => return .peek (← getInt j "n")
  | "read1" => return .read1 (← getInt j "n")
  | "readable" => return .readable | "writable" => return .writable | "flush" => return .flush
  | "close" => return .close | "isatty" => return .isatty | "closed" => return .closed
  | o => throw s!"unknown op {o}"

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "bytesio_c" | "bytesio_py" =>
    let init ← getNats j "init"
    let ops ← ((← (← field j "ops").getArr?).mapM getBOp)
    return encResults (if fn = "bytesio_c" then runBC init ops.toList else runBPy init ops.toList)
  | "stringio_c" | "stringio_py" =>
    let init ← getOptNats j "init"
    let nl ← getOptNats j "newline"
    let ops ← ((← (← field j "ops").getArr?).mapM getSOp)
    return encRun (if fn = "stringio_c" then runSC init nl ops.toList else runSPy init nl ops.toList)
  | "ratio" =>
    return encPy toJson (.ok (dTrunc (dMulNat (dDiv (← getNat j "a") (← getNat j "b")) (← getNat j "c"))) : Py Nat)
  | "cookie_pack" =>
    let v := packCookie (← getInt j "p") (← getInt j "d") (← getInt j "b") (← getBool j "e") (← getInt j "c")
    return Json.mkObj [("ok", toJson v)]
  | "cookie_unpack" =>
    let (p, d, b, e, c) := unpackCookie (← getInt j "x")
    return Json.mkObj [("ok", Json.arr #[toJson p, toJson d, toJson b, toJson e, toJson c])]
  | "newbuf" => return Json.mkObj [("ok", toJson (newBuffersize (← getInt j "n")))]
  | "textenc" =>
    let enc : Option Atom ← match j.getObjVal? "enc" with
      | .ok .null | .error _ => pure none
      | .ok (.num _) => do let i ← getInt j "enc"; pure (some (Atom.int i))
      | .ok v => do let l ← (← field v "s").getArr?; let l ← l.toList.mapM Json.getNat?; pure (some (Atom.str l))
    let r := textEncoding enc (← getInt j "stacklevel") (← getBool j "utf8") (← getBool j "warn")
      (← getBool j "fails")
    return encPy (fun (p : Atom × List (String × Int)) =>
      Json.mkObj [("enc", bAtom p.1), ("warns", Json.arr (p.2.map (fun w => toJson w.1)).toArray)]) r
  | "rwpair_py" | "rwpair_init" =>
    let p : Pair := ⟨← getPAns j "ansR", ← getPAns j "ansW", []⟩
    let (p, rs) ← if fn = "rwpair_init" then pure (Prod.map id (fun r => [r]) (pyPairInit p (← getInt j "size")))
      else do
        let ops ← (← (← field j "ops").getArr?).toList.mapM getPOp
        pure (ops.foldl (fun (acc : Pair × List (Py Val)) o =>
          let (p, r) := pyPair acc.1 o; (p, acc.2 ++ [r])) (p, []))
    return Json.mkObj [("ok", Json.arr (rs.map (encPy bVal)).toArray),
      ("log", Json.arr (p.log.map fun (s, m, a) =>
        Json.arr #[toJson (if s = .r then "r" else "w"), toJson m, Json.arr (a.map bVal).toArray]).toArray)]
  | other => throw s!"unknown fn {other}"

def handler : Handler := fun fn j =>
  match runText fn j with
  | some r => some r
  | none =>
    match runBuffered fn j with
    | some r => some r
    | none =>
      match runFile fn j with
      | some r => some r
      | none =>
        match runShare fn j with
        | some r => some r
        | none =>
          match runCallbacks fn j with
          | some r => some r
          | none =>
            match runState fn j with
            | some r => some r
            | none => some (run fn j)

end PyLean.PyIO
