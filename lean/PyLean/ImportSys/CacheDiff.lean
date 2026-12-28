import PyLean.ImportSys.Bootstrap
import PyLean.DiffCore
import PyLean.ImportSys.CachePath

/-!
Differential-testing handlers for `ImportSys/CachePath.lean`: `cfs` (`cache_from_source`),
`sfc` (`source_from_cache`), `getsrc` (`_get_sourcefile` with a `_path_isfile` oracle),
`getcached` (`_get_cached`) and `speccached` (the `ModuleSpec.cached` property). The case
carries `sys.implementation.cache_tag` (`tag`), `sys.flags.optimize` (`optimize`),
`sys.pycache_prefix` (`pfx`) and the outcome of `os.getcwd()` (`cwd`: a str, or `{"err": 1}`
for `FileNotFoundError`).
-/

namespace PyLean.ImportSys.CachePath

open Lean PyLean.Diff PyLean.ImportSys

def ofU (s : UStr) : String := String.ofList (s.map Char.ofNat)

def optU (j : Json) : Except String (Option UStr) :=
  if j.isNull then pure none else (some ∘ u) <$> j.getStr?

def getEnv (j : Json) : Except String Env := do
  let cwdJ ← j.getObjVal? "cwd"
  let cwd : PyE UStr := match cwdJ.getStr? with
    | .ok s => .ok (u s)
    | .error _ => .error { cls := "FileNotFoundError", msg := "[Errno 2] No such file or directory" }
  pure { tag := ← optU (← j.getObjVal? "tag"), optimize := ← (← j.getObjVal? "optimize").getNat?,
         pfx := ← optU (← j.getObjVal? "pfx"), cwd }

/-- `{"fsret": ...}`: a `PathLike` of class `P` whose `__fspath__` returns a str, `{"bytes": 1}`,
`{"tp": T}` (an int) or raises `ValueError('boom-fspath')` (`{"raise": 1}`). -/
def getFsRet (j : Json) : Except String (PyE FsRet) :=
  match j.getStr? with
  | .ok s => pure (.ok (.str (u s)))
  | .error _ =>
    if (j.getObjVal? "bytes").isOk then pure (.ok .bytes)
    else if (j.getObjVal? "raise").isOk then pure (.error (.valueError "boom-fspath"))
    else do pure (.ok (.other (← (← j.getObjVal? "tp").getStr?)))

def getPath (j : Json) : Except String PathArg :=
  match j.getStr? with
  | .ok s => pure (.str (u s))
  | .error _ =>
    if (j.getObjVal? "bytes").isOk then pure .bytes
    else match j.getObjVal? "fsret" with
      | .ok r => do
        let cls := match j.getObjVal? "cn" with | .ok (.str s) => s | _ => "P"
        pure (.pathlike cls (← getFsRet r))
      | .error _ => do pure (.other (← (← j.getObjVal? "tp").getStr?))

/-- `optimization`: `null` is `None`; `{"str": s}` an object whose `str()` is `s`;
`{"boom": 1}` one whose `__str__` raises `ValueError('boom-str')`. -/
def getOpt (j : Json) : Except String OptArg :=
  if j.isNull then pure .none
  else match j.getObjVal? "str" with
    | .ok s => do pure (.obj (.ok (u (← s.getStr?))))
    | .error _ => pure (.obj (.error (.valueError "boom-str")))

def encS {β : Type} (enc : β → Json) : PyE β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

def encOptU : Option UStr → Json
  | none => .null
  | some s => toJson (ofU s)

/-- A `name` or `package` of `_sanity_check`: a string, an int, `null`, or `{}` for a SimpleNamespace(). -/
def getAny (j : Json) : Val :=
  match j with
  | .null => .none
  | .str s => .str s
  | .num n => .int n.mantissa
  | _ => .ns0

/-- `_path_join`, `_path_split` and `_sanity_check`, called by themselves (difftest/mend_boot_diff.py). -/
def runSmall (fn : String) (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  match fn with
  | "mb_join" =>
    let ps ← (← (← f "parts").getArr?).toList.mapM fun x => do pure (u (← x.getStr?))
    return Json.mkObj [("ok", toJson (ofU (pathJoin ps)))]
  | "mb_split" =>
    let r := pathSplit (u (← (← f "path").getStr?))
    return Json.mkObj [("ok", toJson [ofU r.1, ofU r.2])]
  | _ =>
    let r := sanityCheck (getAny (← f "name")) (getAny (← f "package")) (← (← f "level").getInt?) default
    return encS (fun _ => Json.null) r.val

def runCache (fn : String) (j : Json) : Except String Json := do
  let E ← getEnv j
  let f k := j.getObjVal? k
  match fn with
  | "cfs" =>
    let opt ← match j.getObjVal? "opt" with
      | .ok o => getOpt o
      | .error _ => pure .none
    return encS (toJson ∘ ofU) (cacheFromSource E (← getPath (← f "path")) opt)
  | "sfc" => return encS (toJson ∘ ofU) (sourceFromCache E (← getPath (← f "path")))
  | "getsrc" =>
    let files ← (← (← f "files").getArr?).toList.mapM fun x => do pure (u (← x.getStr?))
    return encS encOptU (getSourcefile E (fun p => pure (files.contains p))
      (u (← (← f "path").getStr?)))
  | "getcached" => return encS encOptU (getCached E (u (← (← f "path").getStr?)))
  | "speccached" =>
    let oj ← f "origin"
    let origin : Origin ← if oj.isNull then pure .none else
      match oj.getStr? with
      | .ok s => pure (.str (u s))
      | .error _ =>
        match oj.getObjVal? "ends" with
        | .ok m => do
          let mode ← m.getStr?
          let fs ← oj.getObjVal? "fs"
          let p : PathArg ← if fs.isNull then pure (.other "EO") else
            do pure (.pathlike "EP" (← getFsRet fs))
          -- `EO.endswith`: `raise` raises, `obj` returns `Boom()` whose `bool()` raises.
          let ends : List String → PyE Bool := fun sfx =>
            if mode == "raise" then throw (.valueError "boom-ends")
            else if mode == "obj" then throw (.valueError "boom-bool")
            else pure (sfx.contains mode)
          pure (.other p ends)
        | .error _ => do
          let p ← getPath oj
          match p with
          | .bytes => pure (.other p fun _ => throw (.typeError "a bytes-like object is required, not 'str'"))
          | .other tp => pure (.other p fun _ => throw (.attrError s!"'{tp}' object has no attribute 'endswith'"))
          | _ => throw "unexpected origin"
    let cj ← f "cached"
    let cached : CV ← if cj.isNull then pure .none else
      match cj.getStr? with
      | .ok s => pure (.str (u s))
      | .error _ => do pure (.other (← (← cj.getObjVal? "obj").getNat?))
    let fa ← (← f "fa").getBool?
    let enc : CV → Json := fun
      | .none => .null
      | .str s => toJson (ofU s)
      | .origin => Json.mkObj [("self", toJson (1 : Nat))]
      | .other n => Json.mkObj [("obj", toJson n)]
    return encS (fun (v, c) => Json.arr #[enc v, enc c])
      (specCachedGet E (specCachedSet cached) origin fa)
  | o => throw s!"unknown fn {o}"

end PyLean.ImportSys.CachePath
