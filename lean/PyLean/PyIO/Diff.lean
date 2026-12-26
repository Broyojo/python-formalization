import PyLean.PyIO.OpenDiff
import PyLean.DiffCore
import PyLean.PyIO.TxtDiff
import PyLean.PyIO.BytesIO
import PyLean.PyIO.StringC
import PyLean.PyIO.StringPy
import PyLean.PyIO.DiffText
import PyLean.PyIO.DiffBuffered
import PyLean.PyIO.DiffDealloc
import PyLean.PyIO.RWPairC
import PyLean.PyIO.DiffFile
import PyLean.PyIO.BytesShare
import PyLean.PyIO.BytesTeardown
import PyLean.PyIO.BytesCallbacks
import PyLean.PyIO.BytesState
import PyLean.PyIO.Cookie
import PyLean.PyIO.RWPair
import PyLean.PyIO.FileIODiff
import PyLean.PyIO.DelegDiff
import PyLean.PyIO.StringState
import PyLean.PyIO.StringObjProps
import PyLean.PyIO.IOBaseDiff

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

def getShareOp (basic : Nat) (j : Json) : Except String Share.SOp := do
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
  | "sizeof" => return .sizeof basic
  | o => throw s!"unknown op {o}"

def runShare (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "share_c" => some do
    let init ← getNats j "init"
    -- `"slots": k`: the stream is an instance of a subclass of io.BytesIO with `__slots__` of
    -- k names, whose `tp_basicsize` is 8 bytes per slot more (Objects/typeobject.c, type_new)
    let slots ← match j.getObjVal? "slots" with
      | .ok v => v.getNat?
      | .error _ => pure 0
    let ops ← (← (← field j "ops").getArr?).toList.mapM (getShareOp (Share.bytesioBasicsize + 8 * slots))
    return encResults (Share.runS init (← getBool j "keep") ops).2
  | "bytesio_dealloc" => some do
    -- `del f` for an exact io.BytesIO with no export: `"dict"` sets `f.x` to an object whose
    -- `__del__` logs "del" (the dict hook); `"refs"` are the weak references in creation order:
    -- `basic`, `cb` (logs its index and whether the reference is dead) or `cbr` (logs, then
    -- raises ValueError(index)). The list: the basic reference at the head, then the
    -- references with a callback, newest first (Objects/weakrefobject.c, `insert_head` /
    -- `insert_after`).
    let refs ← (← field j "refs").getArr?
    let cbs := refs.toList.zipIdx.filterMap (fun (r, k) =>
      match r.getStr? with
      | .ok "cb" => some (Share.BWRef.cb (fun alive (w : List Json) =>
          (w ++ [Json.arr #[toJson k, toJson (!alive)]], none)))
      | .ok "cbr" => some (Share.BWRef.cb (fun alive (w : List Json) =>
          (w ++ [Json.arr #[toJson k, toJson (!alive)]], some (.valueError (toString k)))))
      | _ => none)
    let hasBasic := refs.toList.any (fun r => match r.getStr? with | .ok "basic" => true | _ => false)
    let wl : List (Share.BWRef (List Json)) := (if hasBasic then [.basic] else []) ++ cbs.reverse
    let dict ← getBool j "dict"
    let hooks : Share.BDeallocHooks (List Json) :=
      ⟨fun e w => w ++ [Json.str ("print " ++ e.className)],
       fun w => if dict then w ++ [Json.str "del"] else w, id⟩
    let (log, errs) := Share.bytesioDealloc hooks 0 wl []
    return Json.mkObj [("ok", Json.arr #[Json.arr log.toArray,
      Json.arr (errs.map (fun e => Json.arr #[toJson e.className, toJson e.message])).toArray])]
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

def getRef (j : Json) : Except String Ref :=
  match j with
  | .str "rawR" => .ok .rawR
  | .str "rawW" => .ok .rawW
  | _ => do return .obj (← j.getNat?)

def encRef : Ref → Json
  | .rawR => toJson "rawR"
  | .rawW => toJson "rawW"
  | .obj k => toJson k

def getOptRef (j : Json) (k : String) : Except String (Option Ref) :=
  match j.getObjVal? k with
  | .ok .null | .error _ => .ok none
  | .ok v => some <$> getRef v

/-- `[[ref, [answer, ...]], ...]`. -/
def getScripts (j : Json) : Except String (List (Ref × List PAns)) := do
  (← (← field j "ans").getArr?).toList.mapM fun e => do
    let a ← e.getArr?
    return (← getRef (a.getD 0 .null), ← (← (a.getD 1 .null).getArr?).toList.mapM getPAnsItem)

def encArg : Arg → Json
  | .v x => Json.mkObj [("v", bVal x)]
  | .buf k => Json.mkObj [("buf", toJson k)]

def getPOp (j : Json) : Except String POp := do
  match ← getStr j "op" with
  | "read" => return .read (← getOptInt j "n")
  | "readinto" => return .readinto (← getNat j "buf")
  | "readinto1" => return .readinto1 (← getNat j "buf")
  | "write" => return .write ((← (← field j "b").getArr?).toList.filterMap (fun x => x.getNat?.toOption))
  | "peek" => return .peek (← getInt j "n")
  | "read1" => return .read1 (← getInt j "n")
  | "readable" => return .readable | "writable" => return .writable | "flush" => return .flush
  | "close" => return .close | "isatty" => return .isatty | "closed" => return .closed
  | o => throw s!"unknown op {o}"

/-- An action of `Idx.__index__` (`difftest/pyio_sstate_diff.py`). -/
def getSXHOp (j : Json) : Except String SX.HOp := do
  match ← getStr j "op" with
  | "init" => return .init (← getOptNats j "v") (← getOptNats j "nl")
  | "read" => return .read (← getOptInt j "n")
  | "write" => return .write (← getNats j "b")
  | "seek" => return .seek (← getInt j "pos")
  | "close" => return .close
  | o => throw s!"unknown hook op {o}"

/-- The `readline` argument: `"n"` is `null`, an int, `{"noindex": type}` or
`{"index": {"hook": [...], "ret": int | "raise" | {"nonint": type}}}`. -/
def getSXSize (j : Json) : Except String SX.SArg := do
  let n ← field j "n"
  match n with
  | .null => return .none
  | .num _ => return .int (← n.getInt?)
  | _ =>
    match n.getObjVal? "noindex" with
    | .ok t => return .noIndex (← t.getStr?)
    | .error _ =>
      let ix ← field n "index"
      let hook ← (← (← field ix "hook").getArr?).toList.mapM getSXHOp
      let r ← field ix "ret"
      let ret : SX.IRet ← match r with
        | .num _ => pure (.val (← r.getInt?))
        | .str "raise" => pure .raise
        | _ => pure (.nonInt (← (← field r "nonint").getStr?))
      return .index hook ret

/-- An operation of `SX.XOp` (`difftest/pyio_sstate_diff.py`). -/
def getSXOp (j : Json) : Except String SX.XOp := do
  match ← getStr j "op" with
  | "init" => return .init (← getOptNats j "v") (← getOptNats j "nl")
  | "read" => return .read (← getOptInt j "n")
  | "readline" => return .readline (← getSXSize j)
  | "write" => return .write (← getNats j "b")
  | "seek" => return .seek (← getInt j "pos") (← getInt j "whence")
  | "tell" => return .tell
  | "truncate" => return .truncate (← getOptInt j "n")
  | "getvalue" => return .getvalue
  | "close" => return .close
  | "next" => return .next
  | "closed" => return .closed
  | "line_buffering" => return .lineBuffering
  | "newlines" => return .newlines
  | o => throw s!"unknown op {o}"

/-! `sobj_c`: `SXY.YOp` (`difftest/pyio_sobj_diff.py`). -/

def getYErr (j : Json) : Except String PyExc := do
  let a ← j.getArr?
  return .named (← (a.getD 0 .null).getStr?) (← (a.getD 1 .null).getStr?)

def getYInt (j : Json) : Except String (String × Int) := do
  let a ← j.getArr?
  return (← (a.getD 0 .null).getStr?, ← (a.getD 1 .null).getInt?)

/-- `null`, `{"int": [type, v]}`, `{"noindex": type}` or `{"index": {"tp", "t", "hook", "ret"}}`. -/
def getYArg (j : Json) : Except String SXY.IArg := do
  if j.isNull then return .none
  if let .ok v := j.getObjVal? "int" then
    let (t, v) ← getYInt v
    return .int t v
  if let .ok t := j.getObjVal? "noindex" then return .noIndex (← t.getStr?)
  let ix ← field j "index"
  let hook ← (← (← field ix "hook").getArr?).toList.mapM getSXHOp
  let r ← field ix "ret"
  let ret : SXY.IRetY ← match r with
    | .num _ => pure (.val (← r.getInt?))
    | _ => match r.getObjVal? "raise" with
      | .ok e => pure (.raise (← getYErr e))
      | .error _ => pure (.nonInt (← getStr r "nonint"))
  return .index (← getStr ix "tp") (← getStr ix "t") hook ret

def getYPairs (j : Json) : Except String (List (Nat × Nat)) := do
  (← j.getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    return (← (a.getD 0 .null).getNat?, ← (a.getD 1 .null).getNat?)

/-- `null`, `{"s": [...]}`, `{"int": [type, v]}`, `{"dict": {"tp", "id", "items", "fail"}}` or `{"other": type}`. -/
def getYItm (j : Json) : Except String SXY.Itm := do
  if j.isNull then return .none
  if let .ok _ := j.getObjVal? "s" then return .str (← getNats j "s")
  if let .ok v := j.getObjVal? "int" then
    let (t, v) ← getYInt v
    return .int t v
  if let .ok d := j.getObjVal? "dict" then
    let fail ← match d.getObjVal? "fail" with
      | .ok .null | .error _ => pure none
      | .ok n => pure (some (← n.getNat?, PyExc.valueError "bad key"))
    return .dict (← getStr d "tp") ⟨← getNat d "id", ← getYPairs (← field d "items")⟩ fail
  return .other (← getStr j "other")

def getYOpt {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String (Option α) :=
  match j.getObjVal? k with
  | .ok v => some <$> f v
  | .error _ => .ok none

def getYOp (j : Json) : Except String SXY.YOp := do
  match ← getStr j "op" with
  | "yinit" => return .init (← getYOpt getYItm j "v") (← getYOpt getYItm j "nl")
  | "yread" => return .read (← getYArg (← field j "n"))
  | "yseek" => return .seek (← getYArg (← field j "pos")) (← getYOpt getYArg j "whence")
  | "ytruncate" => return .truncate (← getYArg (← field j "n"))
  | "writeobj" => return .writeObj (← getStr j "tp")
  | "ynext" =>
    let hook ← (← (← field j "hook").getArr?).toList.mapM getSXHOp
    let r ← field j "ret"
    let ret : SXY.LRet ← match r with
      | .str _ => pure .super
      | _ =>
        if let .ok _ := r.getObjVal? "s" then pure (.str (← getNats r "s"))
        else if let .ok e := r.getObjVal? "raise" then pure (.raise (← getYErr e))
        else pure (.other (← getStr r "other"))
    return .next hook ret
  | "readable" => return .readable
  | "writable" => return .writable
  | "seekable" => return .seekable
  | "setattr" => return .setattr (← getNat j "k") (← getNat j "v")
  | "vars" => return .vars
  | "getstate" => return .getstate
  | "setstate" =>
    match j.getObjVal? "items" with
    | .ok l => return .setstate (.tuple (← getStr j "tp") (← (← l.getArr?).toList.mapM getYItm))
    | .error _ => return .setstate (.obj (← getStr j "tp"))
  | _ => return .base (← getSXOp j)

def encYPairs (l : List (Nat × Nat)) : Json := Json.arr (l.map fun p => Json.arr #[toJson p.1, toJson p.2]).toArray

def encYVal : SXY.YVal → Json
  | .val v => encVal v
  | .state t n p d => Json.mkObj [("state", Json.arr #[toJson t, toJson n, toJson p, match d with
      | none => Json.null
      | some l => encYPairs l])]
  | .dict d => Json.mkObj [("dict", Json.arr #[toJson d.id, encYPairs d.items])]

/-- `del f` for an exact `io.StringIO`: `"dict"` and `"refs"` as for `bytesio_dealloc`. -/
def runSDealloc (j : Json) : Except String Json := do
  let refs ← (← field j "refs").getArr?
  let cb (k : Nat) (e : Option PyExc) : Share.BWRef (List Json) :=
    .cb fun alive w => (w ++ [Json.arr #[toJson k, toJson (!alive)]], e)
  let cbs := refs.toList.zipIdx.filterMap fun (r, k) =>
    match r.getStr? with
    | .ok "cb" => some (cb k none)
    | .ok "cbr" => some (cb k (some (.valueError (toString k))))
    | _ => none
  let basic := if refs.toList.any (fun r => r.getStr?.toOption == some "basic") then [Share.BWRef.basic] else []
  let dict := if ← getBool j "dict" then some (⟨0, [(1, 1)]⟩ : SXY.Dict) else none
  let (log, errs) := SXY.stringioDealloc ⟨fun _ w => w ++ [Json.str "del"], id⟩ dict (basic ++ cbs.reverse) []
  return Json.mkObj [("ok", Json.arr #[Json.arr log.toArray,
    Json.arr (errs.map (fun e => Json.arr #[toJson e.className, toJson e.message])).toArray])]

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "stringio_dealloc" => runSDealloc j
  | "sobj_c" =>
    let ops ← (← (← field j "ops").getArr?).toList.mapM getYOp
    match SXY.run (SXY.step SX.noFail) SX.noFail (← getStr j "tp") (← getBool j "exact") ops with
    | .ok rs => return Json.mkObj [("ok", Json.arr (rs.map (encPy encYVal)).toArray)]
    | .error e => return encPy (fun (_ : Unit) => Json.null) (.error e)
  | "bytesio_c" | "bytesio_py" =>
    let init ← getNats j "init"
    let ops ← ((← (← field j "ops").getArr?).mapM getBOp)
    return encResults (if fn = "bytesio_c" then runBC init ops.toList else runBPy init ops.toList)
  | "stringio_c" | "stringio_py" =>
    let init ← getOptNats j "init"
    let nl ← getOptNats j "newline"
    let ops ← ((← (← field j "ops").getArr?).mapM getSOp)
    return encRun (if fn = "stringio_c" then runSC init nl ops.toList else runSPy init nl ops.toList)
  | "sstate_c" =>
    let ops ← (← (← field j "ops").getArr?).toList.mapM getSXOp
    return encRun (SX.run SX.noFail (← getBool j "exact") ops)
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
    let enc : Atom ← match j.getObjVal? "enc" with
      | .ok .null | .error _ => pure .none
      | .ok (.bool b) => pure (.bool b)
      | .ok (.num _) => do let i ← getInt j "enc"; pure (Atom.int i)
      | .ok v => do let l ← (← field v "s").getArr?; let l ← l.toList.mapM Json.getNat?; pure (Atom.str l)
    let wexc : Option (String × String) ← match j.getObjVal? "fails" with
      | .ok .null | .error _ => pure none
      | .ok v => pure (some ((← getStr v "raise"), (← getStr v "msg")))
    let warn : WarnFn := fun _ _ _ => match wexc with
      | none => .ok ()
      | some (c, m) => .error (.named c m)
    let (r, calls) := textEncoding enc (← getInt j "stacklevel") (← getBool j "utf8") (← getBool j "warn") warn
    return Json.mkObj [("ok", Json.mkObj [("r", encPy bAtom r),
      ("calls", Json.arr (calls.map (fun (m, c, l) => Json.arr #[toJson m, toJson c, toJson l])).toArray)])]
  | "rwpair_py" | "rwpair_init" | "rwpair_c" | "rwpair_cinit" | "rwpair_pyinit" =>
    let p : Pair := ⟨← getScripts j, [], ← getOptRef j "reader", ← getOptRef j "writer", ← getNat j "made"⟩
    -- C's `close` reports the `__context__` of what it raises (`cPairCloseK`)
    let encK : Except KExc Val → Json := fun r => match r with
      | .ok v => Json.mkObj [("ok", bVal v)]
      | .error k => Json.mkObj [("exc", toJson k.e.className), ("msg", toJson k.e.message),
          ("ctx", match k.ctx with
            | none => Json.null
            | some c => Json.mkObj [("exc", toJson c.className), ("msg", toJson c.message)])]
    let (p, rs) ← if fn = "rwpair_init" then pure (Prod.map id (fun r => [encPy bVal r]) (pyPairInit p (← getInt j "size")))
      else if fn = "rwpair_pyinit" then
        pure (Prod.map id (fun r => [encPy bVal r]) (pyPairInitReal p (← getInt j "size")))
      else if fn = "rwpair_cinit" then
        pure (Prod.map id (fun r => [encPy bVal r]) (cPairInit testAllocLimit p (← getInt j "size")))
      else do
        let ops ← (← (← field j "ops").getArr?).toList.mapM getPOp
        let step : Pair → POp → Pair × Json := fun p o =>
          if fn = "rwpair_c" then
            if o = .close then Prod.map id encK (cPairCloseK p) else Prod.map id (encPy bVal) (cPair p o)
          else Prod.map id (encPy bVal) (pyPair p o)
        pure (ops.foldl (fun (acc : Pair × List Json) o =>
          let (p, r) := step acc.1 o; (p, acc.2 ++ [r])) (p, []))
    let optRef : Option Ref → Json := fun o => match o with | none => Json.null | some r => encRef r
    return Json.mkObj [("ok", Json.arr rs.toArray),
      ("log", Json.arr (p.log.map fun (t, m, a) =>
        Json.arr #[encRef t, toJson m, Json.arr (a.map encArg).toArray]).toArray),
      ("reader", optRef p.reader), ("writer", optRef p.writer), ("made", toJson p.made)]
  | other => throw s!"unknown fn {other}"

def handler : Handler := fun fn j =>
  match runDealloc fn j with
  | some r => some r
  | none =>
  match runIOBase fn j with
  | some r => some r
  | none =>
  match Txt.runTxt fn j with
  | some r => some r
  | none =>
  match Dlg.runDeleg fn j with
  | some r => some r
  | none =>
  match FIO.runFileIO fn j with
  | some r => some r
  | none =>
  match runOpen fn j with
  | some r => some r
  | none =>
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
