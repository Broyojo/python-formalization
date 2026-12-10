import PyLean.ImportSys.ExtDiff
import PyLean.ImportSys.ExtGetCode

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
    { getFilename := fnRet, cacheFromSource := fun _ => cfs
      pathStats := fun _ => ps.map fun () => { mtime := stM, size := stS }
      getData := fun p => if p == "/x/__pycache__/m.pyc" then dpyc else dsrc
      checkHash := mode, sourceHash := fun _ => hash
      loads := fun _ => lo.map fun k => if k == "code" then .code "orig" else .other "int"
      sourceToCode := fun _ _ _ => s2c, dumps := fun _ => dumps, dontWrite := dw
      cacheBytecode := fun _ _ _ => cb }
  let (w, r) := slGetCode E "m"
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

def ext2Fns : List String := ["slgc", "s2c"]

def runExt2 (fn : String) (j : Json) : Except String Json :=
  if fn == "slgc" then runSlgc j else runS2c j

end PyLean.ImportSys.Ext
