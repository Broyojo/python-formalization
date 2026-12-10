import PyLean.DiffCore
import PyLean.ImportSys.ExtFs
import PyLean.ImportSys.ExtLoad
import PyLean.ImportSys.CacheDiff

/-!
Differential-testing handlers for `ImportSys/Ext*.lean` (`difftest/importsys_ext.py`). A
scripted outcome is a JSON value, or `{"raise": CLS}` for `CLS('boom')`.
-/

namespace PyLean.ImportSys.Ext

open Lean PyLean.Diff PyLean.ImportSys PyLean.ImportSys.CachePath

def boomE (cls : String) : Exc := { cls, msg := "boom" }

/-- A scripted outcome decoded by `dec`. -/
def getOutcome {α : Type} (dec : Json → Except String α) (j : Json) : Except String (PyE α) :=
  match j.getObjVal? "raise" with
  | .ok c => do pure (.error (boomE (← c.getStr?)))
  | .error _ => do pure (.ok (← dec j))

def getU (j : Json) : Except String UStr := do pure (u (← j.getStr?))

def getFS (j : Json) : Except String FS := do
  let table ← (← (← j.getObjVal? "stat").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← getU (a.getD 0 .null)), ← getOutcome (·.getNat?) (a.getD 1 .null))
  let cwd ← getOutcome getU (← j.getObjVal? "cwd")
  pure { stat := fun p => match table.find? (·.1 == p) with
          | some (_, o) => o.map fun m => { mode := m, mtime := 0 }
          | none => .error (boomE "FileNotFoundError")
         getcwd := cwd }

def encR {β : Type} (enc : β → Json) : PyE β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

def runWatomic (j : Json) : Except String Json := do
  let path ← getU (← j.getObjVal? "path")
  let mj ← j.getObjVal? "mode"
  let mode ← if mj.isNull then pure 438 else mj.getNat?
  let unit : Json → Except String Unit := fun _ => pure ()
  let o k := do getOutcome unit (← j.getObjVal? k)
  let oo ← o "open"
  let ow ← o "write"
  let orr ← o "replace"
  let ou ← o "unlink"
  let w : WFS := { open_ := fun _ _ => oo, write := ow, replace := fun _ _ => orr,
                   unlink := fun _ => ou }
  -- `id(path)` is not known here: the handler uses 0 and writes the temporary name as `<T>`.
  let tmp := path ++ [DOT] ++ natStr 0
  let nm : UStr → Json := fun p => if p == tmp then toJson "<T>" else toJson (ofU p)
  let (log, r) := writeAtomic w path 0 mode
  let encOp : WOp → Json
    | .open_ p m => Json.arr #[toJson "open", nm p, toJson (7 : Nat), toJson m]
    | .write => Json.arr #[toJson "write"]
    | .replace a b => Json.arr #[toJson "replace", nm a, nm b]
    | .unlink a => Json.arr #[toJson "unlink", nm a]
  return Json.mkObj [("ok", Json.arr #[Json.arr (log.map encOp).toArray,
    encR (fun _ => Json.null) r])]

def runFs (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "relax" =>
    let plat ← (← j.getObjVal? "plat").getStr?
    let ig ← (← j.getObjVal? "ig").getBool?
    let env ← (← (← j.getObjVal? "env").getArr?).toList.mapM fun kv => do
      let a ← kv.getArr?
      let t ← (a.getD 0 .null).getStr?
      let k ← (a.getD 1 .null).getStr?
      pure (if t == "b" then EnvKey.bytes k else EnvKey.str k)
    return Json.mkObj [("ok", toJson (relaxCase (makeRelaxCase plat) ig (env.contains ·)))]
  | "watomic" => runWatomic j
  | _ =>
    let fs ← getFS j
    let p ← getU (← j.getObjVal? "path")
    match fn with
    | "isfile" => return encR toJson (pathIsfile fs p)
    | "isdir" => return encR toJson (pathIsdir fs p)
    | "ismode" => return encR toJson (pathIsModeType fs p (← (← j.getObjVal? "mode").getNat?))
    | "calcmode" => return encR toJson (calcMode fs p)
    | "abspath" => return encR (toJson ∘ ofU) (pathAbspathFs fs p)
    | o => throw s!"unknown fn {o}"

/-- `res_n`: an `ImportError` is a value carrying its `name`. -/
def encN {β : Type} (enc : β → Json) : PyE β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e =>
    if e.cls = "ImportError" || e.cls = "ModuleNotFoundError" then
      Json.mkObj [("ok", Json.mkObj [("raised", toJson e.cls), ("msg", toJson e.msg),
        ("name", match e.name with | some n => toJson n | none => .null)])]
    else Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

/-- A value as `pyval` builds it: str, int, None, `{"ns0": 1}`, `{"ns": v}`. -/
partial def getV (j : Json) : Except String Val :=
  match j with
  | .null => pure .none
  | .str s => pure (.str s)
  | .num _ => .int <$> j.getInt?
  | _ => match j.getObjVal? "ns" with
    | .ok p => .ns <$> getV p
    | .error _ => pure .ns0

def getStrOut (j : Json) : Except String (PyE String) := getOutcome (·.getStr?) j
def getBytesOut (j : Json) : Except String (PyE Bytes) :=
  getOutcome (fun a => do (← a.getArr?).toList.mapM (·.getNat?)) j

def encWOp (nm : UStr → Json) : WOp → Json
  | .open_ p m => Json.arr #[toJson "open", nm p, toJson (7 : Nat), toJson m]
  | .write => Json.arr #[toJson "write"]
  | .replace a b => Json.arr #[toJson "replace", nm a, nm b]
  | .unlink a => Json.arr #[toJson "unlink", nm a]

def runSetData (j : Json) : Except String Json := do
  let path ← getU (← j.getObjVal? "path")
  let mode ← (← j.getObjVal? "mode").getNat?
  let fs ← getFS j
  let mk ← (← (← j.getObjVal? "mkdir").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← getU (a.getD 0 .null)), ← getOutcome (fun _ => pure ()) (a.getD 1 .null))
  let mkdir : UStr → PyE Unit := fun p => match mk.find? (·.1 == p) with
    | some (_, o) => o
    | none => .ok ()
  let unit : Json → Except String Unit := fun _ => pure ()
  let o k := do getOutcome unit (← j.getObjVal? k)
  let oo ← o "open"
  let ow ← o "write"
  let orr ← o "replace"
  let ou ← o "unlink"
  let w : WFS := { open_ := fun _ _ => oo, write := ow, replace := fun _ _ => orr,
                   unlink := fun _ => ou }
  let tmp := path ++ [DOT] ++ natStr 0
  let nm : UStr → Json := fun p => if p == tmp then toJson "<T>" else toJson (ofU p)
  let (log, r) := sflSetData fs mkdir w path 0 mode
  let encOp : SOp → Json
    | .mkdir p => Json.arr #[toJson "mkdir", toJson (ofU p)]
    | .w op => encWOp nm op
  return Json.mkObj [("ok", Json.arr #[Json.arr (log.map encOp).toArray,
    encR (fun _ => Json.null) r])]

/-- `hash(v)` for the values the `flhash` cases use: small ints hash to themselves except
`hash(-1) == -2`; a `SimpleNamespace` is unhashable. -/
def hashV : Val → PyE Int
  | .int n => pure (if n = -1 then -2 else n)
  | .ns _ | .ns0 => throw (.typeError "unhashable type: 'types.SimpleNamespace'")
  | _ => throw { cls := "<not generated>", msg := "" }

def runLoad (fn : String) (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  match fn with
  | "checkname" =>
    let sn ← getOutcome getV (← f "name")
    let sp ← getStrOut (← f "path")
    let arg ← f "arg"
    let name ← if arg.isNull then pure none else some <$> arg.getStr?
    return encN toJson (getFilename sn sp name)
  | "lbispkg" =>
    let g ← getOutcome getU (← f "fn_ret")
    return encR toJson (lbIsPackage g (← getU (← f "fullname")))
  | "extispkg" =>
    let p ← getOutcome getU (← f "path")
    let sfx ← (← (← f "sfx").getArr?).toList.mapM getU
    return encR toJson (extIsPackage p sfx)
  | "lbexec" =>
    let mn ← getOutcome getV (← f "mname")
    let code ← getOutcome (fun c => if c.isNull then pure none else some <$> c.getStr?) (← f "code")
    let md ← getOutcome (fun _ => pure ()) (← f "mdict")
    let exec : String → Unit → PyE Unit := fun c _ =>
      if c == "ok" then pure () else throw (.valueError "boom")
    return encR (fun _ => Json.null) (lbExecModule mn mn (fun _ => code) md exec)
  | "pathstats" =>
    let pmJ ← f "pm"
    let pm : PyE Int ← if pmJ == toJson "default" then pure slPathMtime
      else getOutcome (·.getInt?) pmJ
    return encR (fun d => Json.mkObj (d.map fun (k, v) => (k, toJson v))) (slPathStats pm)
  | "sflpathstats" =>
    let table ← (← (← f "stat").getArr?).toList.mapM fun kv => do
      let a ← kv.getArr?
      pure ((← getU (a.getD 0 .null)), ← getOutcome (·.getInt?) (a.getD 1 .null))
    let fs : FS := { stat := fun p => match table.find? (·.1 == p) with
                       | some (_, o) => o.map fun m => { mode := 0, mtime := m, size := 7 }
                       | none => .error (boomE "FileNotFoundError")
                     getcwd := .ok [] }
    return encR (fun (m, sz) => Json.mkObj [("mtime", toJson m), ("size", toJson sz)])
      (sflPathStats fs (← getU (← f "path")))
  | "cachebc" =>
    let sd ← getOutcome pure (← f "sd")
    let sp ← getU (← f "sp")
    let bp ← getU (← f "bp")
    let data : Bytes := [100]
    let call (p : UStr) (d : Bytes) (m : Json) : Json :=
      Json.arr #[toJson (ofU p), toJson d, m]
    if (← (← f "sfl").getBool?) then
      let fs ← getFS j
      -- the recorded call is part of the result: run the model with a `set_data` that returns
      -- the call and the scripted outcome
      let r := sflCacheBytecode fs (fun p d m => pure (call p d (toJson m))) sp bp data
      return match r with
        | .error e => Json.mkObj [("ok", Json.arr #[Json.arr #[], encR (fun (_ : Unit) => Json.null) (.error e)])]
        | .ok c => Json.mkObj [("ok", Json.arr #[Json.arr #[c], encR id sd])]
    else
      let r := slCacheBytecode (fun p d => pure (call p d .null)) sp bp data
      return match r with
        | .error e => Json.mkObj [("ok", Json.arr #[Json.arr #[], encR (fun (_ : Unit) => Json.null) (.error e)])]
        | .ok c => Json.mkObj [("ok", Json.arr #[Json.arr #[c], encR id sd])]
  | "setdata" => runSetData j
  | "getsource" =>
    let g ← getOutcome getU (← f "fn_ret")
    let d ← getBytesOut (← f "data")
    let hex (b : Nat) : String :=
      let h := Nat.toDigits 16 b
      String.ofList (if h.length < 2 then '0' :: h else h)
    let decode : Bytes → PyE String := fun b =>
      if b == [98, 97, 100] then throw (.valueError "boom-decode")
      else pure ("decoded:" ++ String.join (b.map hex))
    return encN toJson (slGetSource g (fun _ => d) decode (← (← f "fullname").getStr?))
  | "slessgc" =>
    let g ← getStrOut (← f "fn_ret")
    let d ← getBytesOut (← f "dret")
    let lo ← getOutcome (·.getStr?) (← f "loads")
    let loads : Bytes → PyE Pyc.Loaded := fun _ => lo.map fun k =>
      if k == "code" then .code "orig" else .other "int"
    return encN (fun | .code fnm => toJson fnm | .other tp => toJson tp)
      (slessGetCode g (fun _ => d) loads (← (← f "fullname").getStr?))
  | "fleq" =>
    let a := flInit (← (← f "c1").getNat?) (← getV (← f "n1")) (← getV (← f "p1"))
    let b := flInit (← (← f "c2").getNat?) (← getV (← f "n2")) (← getV (← f "p2"))
    return encR toJson (.ok (flEq a b) : PyE Bool)
  | "getdata" =>
    -- the fake readers prefix the data with the branch and the argument they got
    let cls ← (← f "cls").getNat?
    let kind ← (← f "path").getStr?
    let rd ← getBytesOut (← f "read")
    let bs (s : String) : Bytes := s.toList.map Char.toNat
    let strOf : String → PyE String := fun k =>
      if k == "s" then pure "a/b" else if k == "b" then pure "b'a/b'"
      else if k == "i" then pure "3" else throw (.valueError "boom-str")
    let reprOf : String → String := fun k =>
      if k == "s" then "'a/b'" else if k == "b" then "b'a/b'" else if k == "i" then "3"
      else "<Bad>"
    let openCode : String → PyE Bytes := fun s => rd.map (bs ("O" ++ s ++ "|") ++ ·)
    let fileIO : String → PyE Bytes := fun k => rd.map (bs ("F" ++ reprOf k ++ "r|") ++ ·)
    return encR toJson (flGetData (cls ∈ [1, 2, 3]) strOf openCode fileIO kind)
  | "flhash" =>
    let sn ← getOutcome getV (← f "name")
    let sp ← getOutcome getV (← f "path")
    return encR toJson (flHash hashV sn sp)
  | o => throw s!"unknown fn {o}"

def fsFns : List String := ["relax", "isfile", "isdir", "ismode", "calcmode", "abspath", "watomic"]
def loadFns : List String := ["checkname", "lbispkg", "extispkg", "lbexec", "pathstats",
  "sflpathstats", "cachebc", "setdata", "getsource", "slessgc", "fleq", "flhash", "getdata"]
def extFns : List String := fsFns ++ loadFns

def runExt (fn : String) (j : Json) : Except String Json :=
  if fsFns.contains fn then runFs fn j else runLoad fn j

end PyLean.ImportSys.Ext
