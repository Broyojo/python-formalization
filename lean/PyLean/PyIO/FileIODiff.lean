import PyLean.DiffCore
import PyLean.PyIO.FileIO

/-! Difftest handler for `_pyio.FileIO` (`fn` `fileio`, difftest/pyio_fileio_diff.py). -/

namespace PyLean.PyIO.FIO

open Lean PyLean PyLean.Diff

def getOErr (j : Json) : Except String OErr := do
  let k ← (← field j "kind").getArr?
  let tag ← (k.getD 0 .null).getStr?
  let errno : Option Int := match k.getD 1 .null with
    | .null => none
    | v => v.getInt?.toOption
  let kind := match tag with
    | "blocking" => EKind.blocking errno
    | "os" => EKind.os errno
    | _ => EKind.other
  return ⟨← getStr j "cls", ← getStr j "msg", kind⟩

/-- An env answer: the value, or `{"raise": ..., "json": exc}`. -/
def getAns {α : Type} (j : Json) (key : String) (conv : Json → Except String α) :
    Except String (R α) := do
  let v ← field j key
  match v.getObjVal? "json" with
  | .ok e => return .error (← getOErr e)
  | .error _ => return .ok (← conv v)

def getStat (j : Json) : Except String Stat := do
  return ⟨← getBool j "isDir", ← getBool j "isChr", ← getInt j "size", ← getInt j "blksize"⟩

def closefdObj (t : String) : Obj :=
  ⟨t, match t with
    | "True" | "1" | "'x'" => true
    | _ => false⟩

def getNameArg (v : Json) : Except String (Option Arg) := do
  match v with
  | .null => return none
  | _ =>
    let a ← v.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "int" => return some (.int (← (a.getD 1 .null).getInt?))
    | _ => return some (.obj (← (a.getD 1 .null).getStr?))

def getState (j : Json) : Except String FS := do
  let stat : Option (Option Stat) ← match ← field j "stat" with
    | .str "missing" => pure none
    | .null => pure (some none)
    | v => pure (some (some (← getStat v)))
  let seekable : Option Bool ← match ← field j "seekable" with
    | .null => pure none
    | v => some <$> v.getBool?
  return { fd := ← getInt j "fd", created := ← getBool j "created", readable := ← getBool j "readable",
           writable := ← getBool j "writable", appending := ← getBool j "appending", seekable,
           truncate := ← getBool j "truncate", closefd := closefdObj (← getStr j "closefd"), stat,
           name := ← getNameArg (← field j "name"), closed := ← getBool j "closed" }

/-- The attributes the callback sets. -/
def applyPatch (p : Json) (s : FS) : FS :=
  let gb (k : String) : Option Bool := (p.getObjValAs? Bool k).toOption
  let s := match gb "readable" with | some b => { s with readable := b } | none => s
  let s := match gb "appending" with | some b => { s with appending := b } | none => s
  let s := match gb "closed" with | some b => { s with closed := b } | none => s
  match (p.getObjValAs? Int "fd").toOption with
  | some n => { s with fd := n }
  | none => s

def getCb (j : Json) : Except String (Json × Option OErr) := do
  let p ← field j "patch"
  match j.getObjVal? "json" with
  | .ok e => return (p, some (← getOErr e))
  | .error _ => return (p, none)

def encArg : Arg → Json
  | .int v => Json.arr #[toJson "int", toJson v]
  | .obj r => Json.arr #[toJson "obj", toJson r]

def encEv : Ev → Json
  | .close fd => Json.arr #[toJson "close", toJson fd]
  | .osopen f p => Json.arr #[toJson "osopen", toJson f, toJson p]
  | .opener f => Json.arr #[toJson "opener", toJson f]
  | .fstat fd => Json.arr #[toJson "fstat", toJson fd]
  | .lseek fd p w => Json.arr #[toJson "lseek", toJson fd, encArg p, encArg w]
  | .read fd n => Json.arr #[toJson "read", toJson fd, encArg n]
  | .readinto fd n => Json.arr #[toJson "readinto", toJson fd, toJson n]
  | .readintoB fd => Json.arr #[toJson "readintoB", toJson fd]
  | .write fd b => Json.arr #[toJson "write", toJson fd, toJson b]
  | .ftruncate fd n => Json.arr #[toJson "ftruncate", toJson fd, encArg n]
  | .isatty fd => Json.arr #[toJson "isatty", toJson fd]
  | .warn m c l => Json.arr #[toJson "warn", toJson m, toJson c, toJson l]
  | .warnSelf m c l => Json.arr #[toJson "warnSelf", toJson m, toJson c, toJson l]

def encState (s : FS) : Json :=
  Json.mkObj [("fd", toJson s.fd), ("created", toJson s.created), ("readable", toJson s.readable),
    ("writable", toJson s.writable), ("appending", toJson s.appending),
    ("seekable", match s.seekable with | none => Json.null | some b => toJson b),
    ("truncate", toJson s.truncate), ("closefd", toJson s.closefd.repr),
    ("stat", match s.stat with
      | none => toJson "missing"
      | some none => Json.null
      | some (some st) => Json.mkObj [("isDir", toJson st.isDir), ("isChr", toJson st.isChr),
          ("size", toJson st.size), ("blksize", toJson st.blksize)]),
    ("name", match s.name with | none => Json.null | some a => toJson a.repr),
    ("closed", toJson s.closed)]

def encR {α : Type} (enc : α → Json) : R α → Json
  | .ok v => Json.arr #[toJson "ok", enc v]
  | .error e => Json.arr #[toJson "exc", toJson e.cls, toJson e.msg]

def vNone : Json := Json.arr #[toJson "none"]
def vInt (n : Int) : Json := Json.arr #[toJson "int", toJson n]
def vBool (b : Bool) : Json := Json.arr #[toJson "bool", toJson b]
def vStr (s : String) : Json := Json.arr #[toJson "str", toJson s]
def vBytes (b : List Nat) : Json := Json.arr #[toJson "bytes", toJson b]
def vOut {α : Type} (f : α → Json) : Out α → Json
  | .val v => f v
  | .none => vNone

def getArgTok (v : Json) : Arg :=
  match v.getInt? with
  | .ok n => .int n
  | .error _ => .obj (match v.getStr? with | .ok s => s | .error _ => "?")

def runFileIO (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "fileio" => some do
    let s ← getState (← field j "state")
    let ej ← field j "env"
    let op ← field j "op"
    let nats (v : Json) : Except String (List Nat) := do (← v.getArr?).toList.mapM Json.getNat?
    let (wp, we) ← getCb (← field ej "warn")
    let oj ← field ej "opener"
    let (opP, opE) ← getCb oj
    let opAns : OpAns := match oj.getObjValAs? Int "ans" with
      | .ok n => .int n
      | .error _ => match oj.getObjValAs? Bool "ans" with
        | .ok b => .int (if b then 1 else 0)
        | .error _ => .other
    let lseekA ← getAns ej "lseek" Json.getInt?
    let closeA ← getAns ej "close" (fun _ => pure ())
    let osopenA ← getAns ej "osopen" Json.getInt?
    let fstatA ← getAns ej "fstat" getStat
    let readA ← getAns ej "read" nats
    let intoA ← getAns ej "readintoB" Json.getInt?
    let writeA ← getAns ej "write" Json.getInt?
    let ftA ← getAns ej "ftruncate" (fun _ => pure ())
    let ttyA ← getAns ej "isatty" Json.getBool?
    let intos ← (← (← field ej "intos").getArr?).toList.mapM fun v =>
      match v.getObjVal? "json" with
      | .ok e => do return (.error (← getOErr e) : R (List Nat))
      | .error _ => do return .ok (← nats v)
    let env : Env := {
      close := fun _ => closeA, osopen := fun _ => osopenA,
      opener := fun _ s => (applyPatch opP s, match opE with | some e => .error e | none => .ok opAns),
      fstat := fun _ => fstatA, lseek := fun _ _ _ => lseekA, read := fun _ _ => readA,
      readinto := fun _ => intoA, write := fun _ _ => writeA, ftruncate := fun _ _ => ftA,
      isatty := fun _ => ttyA,
      warn := fun _ _ _ s => (applyPatch wp s, match we with | some e => .error e | none => .ok ()) }
    let k ← getStr op "op"
    let (s', log, r) : FS × List Ev × Json ← match k with
      | "init" => do
        let fa ← (← field op "file").getArr?
        let file : FArg ← match ← (fa.getD 0 .null).getStr? with
          | "float" => pure .float
          | "int" => pure (.int (← (fa.getD 1 .null).getInt?) (← (fa.getD 2 .null).getBool?))
          | _ => pure (.obj (← (fa.getD 1 .null).getStr?))
        let ma ← (← field op "mode").getArr?
        let mode : ModeArg ← match ← (ma.getD 0 .null).getStr? with
          | "str" => pure (.str (← (ma.getD 1 .null).getStr?))
          | _ => pure (.other (← (ma.getD 1 .null).getStr?))
        let (s', l, r) := init env s file mode (closefdObj (← getStr op "closefd")) (← getBool op "opener")
        pure (s', l, encR (fun _ => vNone) r)
      | "read" => do
        let sz : SizeArg ← match ← field op "size" with
          | .null => pure .none
          | v => match v.getInt? with
            | .ok n => pure (.int n)
            | .error _ => do
              let so ← field op "sizeObj"
              let lt : R Bool ← match so.getObjVal? "exc" with
                | .ok e => pure (.error (← getOErr e))
                | .error _ => pure (.ok (← getBool so "lt"))
              pure (.obj (← v.getStr?) lt)
        let (l, r) := read env s sz intos
        pure (s, l, encR (vOut vBytes) r)
      | "readall" => let (l, r) := readall env s intos; pure (s, l, encR (vOut vBytes) r)
      | "readinto" => let (l, r) := readinto env s; pure (s, l, encR (vOut vInt) r)
      | "write" => let (l, r) := write env s "b'ab'"; pure (s, l, encR (vOut vInt) r)
      | "seek" => do
        let p ← field op "pos"
        let pos : PosArg := if p == toJson "float" then .float else .arg (getArgTok p)
        let (l, r) := seek env s pos (getArgTok (← field op "whence"))
        pure (s, l, encR vInt r)
      | "tell" => let (l, r) := tell env s; pure (s, l, encR vInt r)
      | "truncate" => do
        let sz : Option Arg := match op.getObjValD "size" with
          | .null => none
          | v => some (getArgTok v)
        let (s', l, r) := truncate env s sz
        pure (s', l, encR (fun a => Json.arr #[toJson "arg", encArg a]) r)
      | "close" => let (s', l, r) := close env s; pure (s', l, encR (fun _ => vNone) r)
      | "seekable" => let (s', l, r) := seekable env s; pure (s', l, encR vBool r)
      | "readable" => pure (s, [], encR vBool (readable s))
      | "writable" => pure (s, [], encR vBool (writable s))
      | "fileno" => pure (s, [], encR vInt (fileno s))
      | "isatty" => let (l, r) := isatty env s; pure (s, l, encR vBool r)
      | "isattyOpenOnly" => let (l, r) := isattyOpenOnly env s; pure (s, l, encR vBool r)
      | "mode" => pure (s, [], encR vStr (.ok (modeOf s)))
      | "blksize" => pure (s, [], encR vInt (blksize s))
      | "getstate" => pure (s, [], encR (fun _ => vNone) (getstate "FileIO"))
      | "repr" => pure (s, [], encR vStr (.ok (repr s "_pyio.FileIO")))
      | "deallocWarn" =>
        let (s', l, r) := deallocWarn env s "'SRC'"; pure (s', l, encR (fun _ => vNone) r)
      | "checkReadable" => pure (s, [], encR (fun _ => vNone) (checkReadable s))
      | "checkWritable" => pure (s, [], encR (fun _ => vNone) (checkWritable s))
      | other => throw s!"unknown op {other}"
    return Json.mkObj [("ok", Json.mkObj [("r", r), ("log", Json.arr (log.map encEv).toArray),
      ("state", encState s')])]
  | _ => none

end PyLean.PyIO.FIO
