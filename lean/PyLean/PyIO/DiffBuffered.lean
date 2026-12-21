import PyLean.DiffCore
import PyLean.PyIO.BufOps
import PyLean.PyIO.DiffFile

/-! Difftest handler for the buffered classes: `none` for a `fn` this area does
not own. -/

namespace PyLean.PyIO

open Lean PyLean PyLean.Diff

def getRaise (j : Json) : Except String (Option (String × String)) :=
  match j.getObjVal? "raise" with
  | .ok c => do return some ((← c.getStr?), (← (← j.getObjVal? "msg").getStr?))
  | .error _ => return none

def getErrno (j : Json) : Except String (Option Nat) :=
  match j.getObjVal? "errno" with
  | .ok .null | .error _ => .ok none
  | .ok v => some <$> v.getNat?

def getRStep (j : Json) : Except String RStep := do
  if j matches .null then return .block
  if let some (c, m) ← getRaise j then
    let mro ← match j.getObjVal? "mro" with
      | .ok v => do (← v.getArr?).toList.mapM Json.getStr?
      | .error _ => pure []
    return .raise c m (← getErrno j) mro
  if let .ok v := j.getObjVal? "bad" then return .bad (← v.getInt?)
  if let .ok _ := j.getObjVal? "wrong" then return .wrong
  return .short (← (← j.getObjVal? "short").getNat?)

def getMro (j : Json) : Except String (List String) :=
  match j.getObjVal? "mro" with
  | .ok v => do (← v.getArr?).toList.mapM Json.getStr?
  | .error _ => pure []

def getSStep (j : Json) : Except String SStep := do
  if j matches .null then return .ok
  if let some (c, m) ← getRaise j then return .raise c m (← getMro j)
  if let .ok _ := j.getObjVal? "wrong" then return .wrong
  return .bad (← (← j.getObjVal? "bad").getInt?)

def getQStep (j : Json) : Except String QStep := do
  if j matches .null then return .ok
  if let some (c, m) ← getRaise j then return .raise c m
  return .int (← (← j.getObjVal? "int").getInt?)

def getCStep (j : Json) : Except String CStep := do
  if j matches .null then return .ok
  -- a `BlockingIOError` comes with the model's rendering `errno|strerror|written`
  if let .ok l := j.getObjVal? "lmsg" then
    if let some (c, _) ← getRaise j then return .raise c (← l.getStr?) (← getMro j)
  if let .ok b := j.getObjVal? "badbool" then
    return .badBool (← b.getStr?) (← (← j.getObjVal? "msg").getStr?) (← getMro j)
  if let some (c, m) ← getRaise j then return .raise c m (← getMro j)
  if let .ok v := j.getObjVal? "obj" then
    -- `None`, an int, or bytes/str as `{"b": ...}`/`{"s": ...}`
    match v with
    | .null => return .obj .none
    | .num _ => return .obj (.int (← v.getInt?))
    | _ =>
      match v.getObjVal? "b" with
      | .ok b => return .obj (.bytes ((← b.getArr?).toList.filterMap (fun x => x.getNat?.toOption)))
      | .error _ => do
        let t ← (← v.getObjVal? "s").getArr?
        return .obj (.str (t.toList.filterMap (fun x => x.getNat?.toOption)))
  return .lie (← (← j.getObjVal? "lie").getBool?)

/-- A harness object: `None`, a bool, an int, or bytes/str as `{"b": ...}`/`{"s": ...}`. -/
def getAtom (v : Json) : Except String Atom :=
  match v with
  | .null => return .none
  | .bool b => return .bool b
  | .num _ => return .int (← v.getInt?)
  | _ =>
    match v.getObjVal? "b" with
    | .ok b => return .bytes ((← b.getArr?).toList.filterMap (fun x => x.getNat?.toOption))
    | .error _ => do
      let t ← (← v.getObjVal? "s").getArr?
      return .str (t.toList.filterMap (fun x => x.getNat?.toOption))

def getAStep (j : Json) : Except String AStep := do
  if let .ok _ := j.getObjVal? "selfrepr" then return .reprSelf
  if let some (c, m) ← getRaise j then return .raise c m (← getMro j)
  return .obj (← getAtom (← j.getObjVal? "obj"))

def getASteps (j : Json) (k : String) : Except String (List AStep) :=
  match j.getObjVal? k with
  | .ok .null | .error _ => pure []
  | .ok v => do (← v.getArr?).toList.mapM getAStep

/-- Bytes the harness cannot predict (uninitialized memory) compare by length. -/
def maskAtom : Atom → Atom
  | .bytes b => .bytes (b.map fun _ => 0)
  | a => a

def maskVal : Val → Val
  | .atom a => .atom (maskAtom a)
  | .list l => .list (l.map maskAtom)

def maskPy (m : Bool) (r : Py Val) : Py Val :=
  if m then (match r with | .ok v => .ok (maskVal v) | e => e) else r

def encRCall (m : Bool) : RCall → Json
  | .readinto n => Json.arr #[toJson "readinto", toJson n]
  | .write b => Json.arr #[toJson "write", toJson b]
  | .seek p w => Json.arr #[toJson "seek", toJson p, toJson w]
  | .tell => Json.arr #[toJson "tell"]
  | .truncate none => Json.arr #[toJson "truncate", Json.null]
  | .truncate (some p) => Json.arr #[toJson "truncate", toJson p]
  | .flush => Json.arr #[toJson "flush"]
  | .close => Json.arr #[toJson "close"]
  | .closed => Json.arr #[toJson "closed"]
  | .isatty => Json.arr #[toJson "isatty"]
  | .readable => Json.arr #[toJson "readable"]
  | .writable => Json.arr #[toJson "writable"]
  | .seekable => Json.arr #[toJson "seekable"]
  | .re r => Json.arr #[toJson "re", encPy bVal (maskPy m r)]
  | .name => Json.arr #[toJson "name"]
  | .mode => Json.arr #[toJson "mode"]
  | .fileno => Json.arr #[toJson "fileno"]
  | .deallocWarn none => Json.arr #[toJson "dealloc_warn", toJson "self"]
  | .deallocWarn (some a) => Json.arr #[toJson "dealloc_warn", bVal (.atom a)]
  | .readlineSelf => Json.arr #[toJson "readline_self"]
  | .readall => Json.arr #[toJson "readall"]
  | .read => Json.arr #[toJson "read"]
  | .readallGet => Json.arr #[toJson "readall_get"]
  | .ctx c msg => Json.arr #[toJson "ctx", toJson c, toJson msg]

def getBfOp (j : Json) : Except String BfOp := do
  match ← getStr j "op" with
  | "read" => return .read (← getOptInt j "n")
  | "read1" => return .read1 (← getInt j "n")
  | "peek" => return .peek (← getInt j "n")
  | "readinto" => return .readinto (← getNat j "n")
  | "readinto1" => return .readinto1 (← getNat j "n")
  | "readline" => return .readline (← getOptInt j "n")
  | "next" => return .next
  | "write" => return .write (← bNats (← field j "b"))
  | "seek" => return .seek (← getInt j "pos") (← getInt j "whence")
  | "tell" => return .tell
  | "truncate" => return .truncate (← getOptInt j "n")
  | "flush" => return .flush
  | "close" => return .close
  | "detach" => return .detach
  | "closed" => return .closed
  | "readable" => return .readable
  | "writable" => return .writable
  | "seekable" => return .seekable
  | "isatty" => return .isatty
  | "fileno" => return .fileno
  | "name" => return .name
  | "mode" => return .mode
  | "getstate" => return .getstate
  | "reinit" => return .reinit (← getInt j "size")
  | "repr" => return .repr
  | "sizeof" => return .sizeof (← getNat j "basic")
  | "dealloc_warn" =>
    match j.getObjVal? "src" with
    | .ok v => return .deallocWarn (some (← getAtom v))
    | .error _ => return .deallocWarn none
  | "set_finalizing" => return .setFinalizing (← (← field j "b").getBool?)
  | "readinto_obj" => return .readintoObj (← getAtom (← field j "obj")) (← (← field j "one").getBool?)
  | o => throw s!"unknown op {o}"

def getReHook (j : Json) : Except String (Nat × BfOp) := do
  let a ← j.getArr?
  return ((← (a.getD 0 .null).getNat?), (← getBfOp (a.getD 1 .null)))

def getRaw (j : Json) : Except String Raw := do
  let data ← bNats (← field j "data")
  let rs ← (← (← field j "rs").getArr?).toList.mapM getRStep
  let ws ← (← (← field j "ws").getArr?).toList.mapM getRStep
  let ss ← (← (← field j "ss").getArr?).toList.mapM getSStep
  let cs ← (← (← field j "cs").getArr?).toList.mapM getCStep
  let qs ← (← (← field j "qs").getArr?).toList.mapM getQStep
  let fr ← getOptInt j "flushRet"
  let tr ← match j.getObjVal? "truncRet" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> v.getInt?
  let hooks ← (← (← field j "hooks").getArr?).toList.mapM getReHook
  let fl ← bNats (← field j "flags")
  let cf : Option (String × String) ← match j.getObjVal? "closeFail" with
    | .ok .null | .error _ => pure none
    | .ok v =>
      let a ← v.getArr?
      pure (some ((← (a.getD 0 .null).getStr?), (← (a.getD 1 .null).getStr?)))
  let closeRet ← match j.getObjVal? "closeRet" with
    | .ok v => getAtom v
    | .error _ => pure .none
  let dwarn ← match j.getObjVal? "dwarn" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> (← v.getArr?).toList.mapM getAStep
  -- `{"custom": [steps]}` / `{"absent": [steps]}`; absent or null: the inherited readall
  let ra ← match j.getObjVal? "ra" with
    | .ok .null | .error _ => pure RAll.inherit
    | .ok v => match v.getObjVal? "custom" with
      | .ok l => pure (RAll.custom (← (← l.getArr?).toList.mapM getAStep))
      | .error _ => match v.getObjVal? "raises" with
        | .ok r => do
          match ← getAStep r with
          | .raise c m mro => pure (RAll.raises c m mro)
          | _ => throw "ra.raises: not an exception"
        | .error _ => pure (RAll.absent (← (← (← v.getObjVal? "absent").getArr?).toList.mapM getAStep))
  return { data, pos := 0, rs, ws, ss, cs, qs, flushRet := fr, truncRet := tr, canRead := fl.getD 0 0 != 0, canWrite := fl.getD 1 0 != 0,
           canSeek := fl.getD 2 0 != 0, closed := false, excMro := [], closeFail := cf, hooks, tick := 0, log := [],
           closeRet, nameS := ← getASteps j "nameS", modeS := ← getASteps j "modeS",
           filenoS := ← getASteps j "filenoS", isattyS := ← getASteps j "isattyS", dwarn,
           rlS := ← getASteps j "rlS", ra }

def encOutcome {σ : Type} (m : Bool) (raw : σ → Raw) : Outcome σ → Json
  | .crashed => Json.mkObj [("ok", Json.null), ("crash", Json.bool true)]
  | .hung => Json.mkObj [("ok", Json.null), ("hang", Json.bool true)]
  -- the results before the undefined behaviour, which the harness compares
  | .ub init rs => Json.mkObj [("ok", Json.null), ("ub", Json.bool true),
      ("prefix", if init then Json.null else Json.arr (rs.map (fun x => encPy bVal (maskPy m x))).toArray)]
  | .initErr s e =>
    (encPy (fun (_ : Unit) => Json.null) (.error e)).mergeObj
      (Json.mkObj [("log", Json.arr ((raw s).log.map (encRCall m)).toArray)])
  | .done s rs =>
    let r := raw s
    Json.mkObj [("ok", Json.arr (rs.map (fun x => encPy bVal (maskPy m x))).toArray),
      ("log", Json.arr (r.log.map (encRCall m)).toArray),
      ("data", toJson r.data), ("pos", toJson r.pos)]

def runBuffered (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "buf_c" | "buf_py" => some do
    let raw ← getRaw j
    let kind ← getNat j "kind"
    let size ← getInt j "size"
    let mask ← getBool j "mask"
    let ops ← (← (← field j "ops").getArr?).toList.mapM getBfOp
    if fn = "buf_c" then return encOutcome mask (·.raw) (runC kind raw size ops)
    let wsub ← match j.getObjVal? "wsub" with
      | .ok .null | .error _ => pure none
      | .ok v => do
        -- `[step]`: the class's `writable()` answers `step` (`null` is True)
        let a ← v.getArr?
        some <$> getQStep (a.getD 0 .null)
    return encOutcome mask (·.raw) (runP kind raw size ops wsub)
  | _ => none

end PyLean.PyIO
