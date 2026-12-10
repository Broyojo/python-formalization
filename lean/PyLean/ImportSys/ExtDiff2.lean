import PyLean.ImportSys.ExtDiff
import PyLean.ImportSys.ExtGetCode
import PyLean.ImportSys.ExtSffl
import PyLean.ImportSys.ExtMisc

/-!
Differential-testing handlers for `ImportSys/ExtGetCode.lean` and `ImportSys/ExtMisc.lean`
(`difftest/importsys_ext2.py`).
-/

namespace PyLean.ImportSys.Ext

open Lean PyLean.Diff PyLean.ImportSys PyLean.ImportSys.CachePath

def runSlgc (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let unit : Json → Except String Unit := fun _ => pure ()
  let fnRet ← getStrOut (← f "fn_ret")
  let fullname ← (← f "fullname").getStr?
  let cfs ← getStrOut (← f "cfs")
  let ps ← getOutcome unit (← f "ps")
  let stM ← getOutcome (·.getInt?) (← f "st_mtime")
  let stS ← getOutcome (fun a => match a with
    | .str _ => pure (Pyc.Arg.other "str")
    | _ => Pyc.Arg.int <$> a.getInt?) (← f "st_size")
  let dpyc ← getBytesOut (← f "dpyc")
  let dsrc ← getBytesOut (← f "dsrc")
  let mode ← (← f "mode").getStr?
  let hash ← getBytesOut (← f "hash")
  let lo ← getOutcome (·.getStr?) (← f "loads")
  let s2c ← getOutcome (·.getNat?) (← f "s2c")
  let dumps ← getBytesOut (← f "dumps")
  let dw ← (← f "dw").getBool?
  let cb ← getOutcome unit (← f "cb")
  let E : SLEnv :=
    { getFilename := fun n => if n == fullname then fnRet
        else .error { cls := "AssertionError", msg := "arg" }
      cacheFromSource := fun _ => cfs
      pathStats := fun _ => ps.map fun () => { mtime := stM, size := stS }
      getData := fun p => if p == "/x/__pycache__/m.pyc" then dpyc else dsrc
      checkHash := mode, sourceHash := fun _ => hash
      loads := fun _ => lo.map fun k => if k == "code" then .code "orig" else .other "int"
      sourceToCode := fun _ _ _ => s2c, dumps := fun _ => dumps, dontWrite := dw
      cacheBytecode := fun _ _ _ => cb }
  let (w, r) := slGetCode E fullname
  let wj := match w with
    | none => Json.null
    | some (a, b, d) => Json.arr #[toJson a, toJson b, toJson d]
  let enc : GCRes → Json
    | .pyc (.code fnm) => Json.mkObj [("pyc", toJson fnm)]
    | .pyc (.other tp) => Json.mkObj [("pyc-other", toJson tp)]
    | .src c => Json.mkObj [("src", toJson c)]
  return Json.mkObj [("ok", Json.arr #[wj, encN enc r])]

def runS2c (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let data ← f "data"
  let path ← f "path"
  let fnJ ← f "fullname"
  let fullname : Json := if fnJ == toJson "<omit>" then .null else fnJ
  let optJ ← f "opt"
  let opt : Int ← if optJ.isNull then pure (-1) else optJ.getInt?
  let ret ← getOutcome pure (← f "ret")
  let rec_ := slSourceToCode (fun c => (.ok c : PyE (CompileCall Json Json Json))) data path
    fullname opt
  let recJ := match rec_ with
    | .ok c => Json.arr #[c.source, c.filename, toJson c.mode, toJson c.dontInherit,
        toJson c.optimize, c.module, Json.arr #[]]
    | .error _ => Json.null
  let r := slSourceToCode (fun (_ : CompileCall Json Json Json) => ret) data path fullname opt
  return Json.mkObj [("ok", Json.arr #[recJ, encR id r])]

def getFsVal (j : Json) : Except String FsRet := do
  match j.getObjVal? "str" with
  | .ok s => pure (.str (u (← s.getStr?)))
  | .error _ => match j.getObjVal? "bytes" with
    | .ok _ => pure .bytes
    | .error _ => pure (.other "int")

def runSffl (fn : String) (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let locJ ← f "loc"
  let loc : Option CachePath.PathArg ← if locJ.isNull then pure none else
    match locJ.getObjVal? "pl" with
    | .ok o => do pure (some (CachePath.PathArg.pathlike "P" (← getOutcome getFsVal o)))
    | .error _ => do
      match ← getFsVal locJ with
      | .str s => pure (some (CachePath.PathArg.str s))
      | .bytes => pure (some CachePath.PathArg.bytes)
      | .other t => pure (some (CachePath.PathArg.other t))
  let loader : Option Nat := if (← (← f "loader").getBool?) then some 1 else none
  let has (k : String) : Except String (PyE Bool) := do
    match ← (← f k).getStr? with
    | "absent" => pure (.ok false)
    | "present" => pure (.ok true)
    | _ => pure (.error (boomE "ValueError"))
  let hg ← has "hg"
  let hi ← has "hi"
  let gf ← getStrOut (← f "gf")
  let ip ← getOutcome (fun a => match a with
    | .str _ => pure (.error (boomE "ValueError"))
    | _ => do pure (.ok ((← a.getNat?) != 0))) (← f "ip")
  let mk ← (← (← f "mk").getArr?).toList.mapM (getOutcome (fun _ => pure ()))
  let cwd ← getOutcome getU (← f "cwd")
  let sflJ ← (← (← f "sfl").getArr?).toList.mapM fun a => do
    (← a.getArr?).toList.mapM getU
  let smslJ ← f "smsl"
  let smsl : SmslArg ← if smslJ == toJson "<populate>" then pure .populate
    else if smslJ.isNull then pure (.given none)
    else do pure (.given (some (← (← smslJ.getArr?).toList.mapM getU)))
  let name ← (← f "name").getStr?
  let argE : Exc := { cls := "AssertionError", msg := "arg" }
  let E : SfflEnv :=
    { fs := { stat := fun _ => .error (boomE "OSError"), getcwd := cwd }
      hasGetFilename := fun _ => hg
      getFilename := fun _ n => if n == name then gf.map u else .error argE
      loaders := sflJ.zipIdx.map fun (sfx, i) => (i, sfx)
      mkLoader := fun cls n loc => if n == name then
          (mk.getD cls (.ok ())).map fun () => cls + 10 + 100 * loc.length
        else .error argE
      hasIsPackage := fun _ => hi
      isPackage := fun _ n => if n == name then ip else .error argE }
  let enc : Option SfflSpec → Json
    | none => .null
    | some sp => Json.mkObj [("name", toJson sp.name),
        ("loader", match sp.loader with | some l => toJson l | none => toJson "?"),
        ("origin", toJson (ofU sp.origin)),
        ("smsl", match sp.smsl with | some xs => toJson (xs.map ofU) | none => .null),
        ("fa", toJson true)]
  if fn == "ffgs" then
    let cls ← (← f "cls").getNat?
    let path ← getU (← f "path")
    let sm := match smsl with | .given v => v | .populate => none
    return encR enc (ffGetSpecImpl E cls name path sm)
  return encR enc (sffl E name loc loader smsl)

def runExtMod (fn : String) (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let dyn ← getOutcome (·.getInt?) (← f "dyn")
  let sname ← getStrOut (← f "sname")
  let name ← getStrOut (← f "name")
  let path ← getStrOut (← f "path")
  if fn == "extcm" then
    return encR toJson (extCreateModule (fun (_ : Unit) => dyn) sname path ())
  return encR (fun (_ : Unit) => Json.null) (extExecModule (fun (_ : Unit) => dyn) name path ())

def runNsgc (j : Json) : Except String Json := do
  let fullname ← j.getObjVal? "fullname"
  let ret ← getOutcome pure (← j.getObjVal? "ret")
  let recJ := match nsGetCode (fun c => (.ok c : PyE (CompileCall String String Json))) fullname with
    | .ok c => Json.arr #[toJson c.source, toJson c.filename, toJson c.mode,
        toJson c.dontInherit, toJson c.optimize, c.module, Json.arr #[]]
    | .error _ => Json.null
  let realJ := match nsGetCode (fun c => (.ok c : PyE (CompileCall String String Json))) fullname with
    | .ok c => Json.mkObj [("ok", toJson c.filename)]
    | .error _ => Json.null
  let r := nsGetCode (fun (_ : CompileCall String String Json) => ret) fullname
  return Json.mkObj [("ok", Json.arr #[recJ, encR id r, realJ])]

def ext2Fns : List String := ["slgc", "s2c", "sffl", "ffgs", "extcm", "extem", "nsgc"]

def runExt2 (fn : String) (j : Json) : Except String Json :=
  if fn == "slgc" then runSlgc j else if fn == "s2c" then runS2c j
  else if fn == "extcm" || fn == "extem" then runExtMod fn j
  else if fn == "nsgc" then runNsgc j else runSffl fn j

end PyLean.ImportSys.Ext
