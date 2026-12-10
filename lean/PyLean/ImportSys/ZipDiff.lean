import PyLean.DiffCore
import PyLean.ImportSys.ZipImp

/-!
Differential-testing handler for the zipimport model (`ImportSys/Zip*.lean`), cases from
`difftest/importsys_zip.py`. A case holds the archive's bytes and path, the `os.stat` modes of
the paths `zipimporter(path)` may stat, and oracle tables for the callbacks outside zipimport,
computed by the harness with the real functions: `marshal.loads` of each pyc body, `compile` of
each source (`null`: it raises `SyntaxError`), `_imp.source_hash`, `time.mktime`, `zlib`'s
raw-deflate `decompress` and `_zstd`'s frame functions. A query the table does not answer is
the class `<oracle missing>`, which never matches. `spec_from_loader` is
`spec_from_file_location`'s use of `get_filename` (`ImportError` gives `'<unknown>'`).
-/

namespace PyLean.ImportSys.Zip

open Lean PyLean.ImportSys PyLean.ImportSys.CachePath

def jU (j : Json) : Except String UStr := do
  let s ← j.getStr?
  pure (s.toList.map Char.toNat)

def jBytes (j : Json) : Except String Bytes := do
  (← j.getArr?).toList.mapM (·.getNat?)

def missing : Exc := { cls := "<oracle missing>", msg := "" }

def jExc (j : Json) : Except String Exc := do
  pure { cls := ← (← j.getObjVal? "exc").getStr?, msg := ← (← j.getObjVal? "msg").getStr? }

/-- A table `[[key, result], ...]`; `result` is `{"exc": .., "msg": ..}` or a value. -/
def jTable (j : Json) (k : String) (val : Json → Except String α) :
    Except String (List (Bytes × PyE α)) := do
  match j.getObjVal? k with
  | .error _ => pure []
  | .ok t => (← t.getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    let key ← jBytes (a.getD 0 .null)
    let r := a.getD 1 .null
    match r.getObjVal? "exc" with
    | .ok _ => pure (key, .error (← jExc r))
    | .error _ => pure (key, .ok (← val r))

def look (t : List (Bytes × PyE α)) (k : Bytes) : PyE α :=
  match t.lookup k with
  | some r => r
  | none => .error missing

def jLoaded (j : Json) : Except String Pyc.Loaded := do
  match j.getObjVal? "code" with
  | .ok fn => pure (.code (← fn.getStr?))
  | .error _ => pure (.other (← (← j.getObjVal? "other").getStr?))

/-- The spec `find_spec` returns, as the harness encodes it: name, origin and
`submodule_search_locations` (`none`: `None`). -/
structure DSpec where
  name : UStr
  origin : UStr
  smsl : Option (List UStr)

def encU (s : UStr) : Json := toJson (toS s)

def encExc (e : Exc) : Json :=
  Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg),
    ("name", match e.name with | some n => toJson n | none => .null),
    ("path", match e.path with | some n => toJson n | none => .null)]

def encToc : Option Toc → Json
  | none => .null
  | some t => toJson [encU t.path, toJson t.compress, toJson t.dataSize, toJson t.fileSize,
      toJson t.fileOffset, toJson t.time, toJson t.date, toJson t.crc]

def encFiles (f : Files) : Json := toJson (f.map fun (k, v) => toJson [encU k, encToc v])

def encCode (paths : List UStr) : Option ZCode → Json
  | none => .null
  | some (.pyc (.code fn)) => Json.mkObj [("pyc", toJson fn)]
  | some (.pyc (.other tp)) => Json.mkObj [("other", toJson tp)]
  | some (.src k) => Json.mkObj [("src", encU (paths.getD k []))]

def encRes (r : ZState × PyE Json) : Json :=
  match r.2 with
  | .ok v => Json.mkObj [("ok", Json.mkObj [("val", v)])]
  | .error e => Json.mkObj [("ok", encExc e)]

def zipFns : List String :=
  ["zread", "zinit", "zcode", "zfname", "zsrc", "zispkg", "zdata", "zfind"]

def runZip (fn : String) (j : Json) : Except String Json := do
  let archive ← jU (← j.getObjVal? "archive")
  let data ← jBytes (← j.getObjVal? "data")
  let fuel := data.length + 2
  let modes ← (← (← j.getObjVal? "modes").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure (← jU (a.getD 0 .null), (a.getD 1 .null).getNat?.toOption)
  let loadsT ← jTable j "loads" jLoaded
  let compileT ← jTable j "compile" (fun r => r.getNat?)
  let hashT ← jTable j "hash" jBytes
  let mktimeT ← jTable j "mktime" (fun r => r.getInt?)
  let inflateT ← jTable j "inflate" jBytes
  let fsT ← jTable j "fsize" (fun r => r.getNat?)
  let frameT ← jTable j "frame" (fun r => do
    let a ← r.getArr?
    pure (← jBytes (a.getD 0 .null), ← (a.getD 1 .null).getBool?))
  let paths ← (← (← j.getObjVal? "paths").getArr?).toList.mapM jU
  let checkHash ← (← j.getObjVal? "check").getStr?
  let base : ZEnv := {
    openCode := fun p => if p = archive then .ok (ZFile.ofBytes data)
      else .error { cls := "FileNotFoundError", msg := "~" }
    stat := fun p => match modes.lookup p with
      | some (some m) => .ok { mode := m, mtime := 0 }
      | _ => .error { cls := "FileNotFoundError", msg := "~" }
    fuel }
  let E0 : ZImpEnv DSpec Unit := {
    base with
    importZlib := fun s => (s, .error missing)
    inflate := look inflateT
    importZstd := fun s => (s, .error missing)
    frameSize := look fsT
    zstdFrame := look frameT
    checkHash
    sourceHash := look hashT
    loads := look loadsT
    compile := fun src p _ => do
      let _ ← look compileT src
      pure (paths.idxOf p)
    mktime := fun (a, b, c, d, e, f) =>
      look mktimeT ([a, b, c, d, e, f].map Int.toNat)
    specFromLoader := fun _ _ _ => zthrow missing
    importReaders := .ok ()
    zipReader := fun _ _ => .ok () }
  -- `spec_from_loader` as `spec_from_file_location` runs it: `get_filename` (an `ImportError`
  -- gives `'<unknown>'`), then `[dirname]` for a package.
  let E : ZImpEnv DSpec Unit := { E0 with
    specFromLoader := fun z n ispkg => do
      let loc ← zcatch (getFilename E0 z n) (fun e =>
        if isImportErr e then pure (u "<unknown>") else zthrow e)
      pure { name := n, origin := loc, smsl := if ispkg then some [(pathSplit loc).1] else none } }
  let s0 : ZState := { zlibFn := true, zstdCls := true, zstdFs := true }
  let arg ← jU ((j.getObjVal? "arg").toOption.getD (.str ""))
  if fn == "zinit" then
    let r := zinit E (.str arg) s0
    return encRes (r.1, r.2.map fun z => toJson [encU z.archive, encU z.pfx, encU (zrepr z)])
  -- every other case first makes `zipimporter(archive + sub)`
  let sub ← jU ((j.getObjVal? "sub").toOption.getD (.str ""))
  let r0 := zinit E (.str (archive ++ sub)) s0
  match r0.2 with
  | .error e => return encRes (r0.1, .error e)
  | .ok z =>
  let s1 := r0.1
  -- optionally drop the cache entry first (`invalidate_caches`)
  let s1 := if (j.getObjVal? "inval").toOption == some (.bool true) then (invalidateCaches z s1).1
    else s1
  let r : ZState × PyE Json := match fn with
    | "zread" => (s1, .ok (encFiles ((s1.cache.lookup z.archive).getD [])))
    | "zcode" => let r := getCode E z arg s1; (r.1, r.2.map (encCode paths))
    | "zfname" => let r := getFilename E z arg s1; (r.1, r.2.map encU)
    | "zsrc" => let r := getSource E z arg s1
      (r.1, r.2.map fun o => match o with | some s => encU s | none => .null)
    | "zispkg" => let r := isPackage E z arg s1; (r.1, r.2.map toJson)
    | "zdata" => let r := getDataM E z arg s1; (r.1, r.2.map toJson)
    | "zfind" => let r := findSpec E z arg s1
      (r.1, r.2.map fun sp => match sp with
        | .loader d => toJson [encU d.name, encU d.origin,
            match d.smsl with | some l => toJson (l.map encU) | none => .null]
        | .ns n p => toJson [encU n, Json.null, toJson [encU p]]
        | .none => .null)
    | _ => (s1, .error missing)
  return encRes r

end PyLean.ImportSys.Zip
