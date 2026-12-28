import PyLean.ImportSys.ZipDiff

/-!
Handler of the `zm_*` cases of `difftest/mend_zipimport_diff.py`: each function of
`Lib/zipimport.py` is called by itself, with files, imports, decompressors and `os.stat` that fail
where the case says so.
-/

namespace PyLean.ImportSys.Zip.Mend

open Lean PyLean.ImportSys PyLean.ImportSys.CachePath PyLean.ImportSys.Zip

def fld? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

/-- `null` or an exception: the fault injected at this place. -/
def fault (j : Json) (k : String) : Except String (Option Exc) := do
  match fld? j k with
  | none => pure none
  | some e => pure (some (← jExc e))

/-- `[[position, exception or length], ...]`. -/
def faults (j : Json) (k : String) : Except String (List (Nat × (Exc ⊕ Nat))) := do
  match fld? j k with
  | none => pure []
  | some t => (← t.getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    let p ← (a.getD 0 .null).getNat?
    match (a.getD 1 .null).getNat? with
    | .ok n => pure (p, .inr n)
    | .error _ => pure (p, .inl (← jExc (a.getD 1 .null)))

def orFail (e : Option Exc) (a : α) : PyE α := match e with | some e => .error e | none => .ok a

def jFile (j : Json) : Except String (PyE ZFile) := do
  let d ← jBytes (← j.getObjVal? "data")
  let seeks ← faults j "seek"
  let reads ← faults j "read"
  let fp : ZFile := {
    tell0 := orFail (← fault j "tell0") 0
    seekEnd := orFail (← fault j "seekend") d.length
    seek := fun p => match seeks.lookup p with | some (.inl e) => .error e | _ => .ok ()
    read := fun p n => match reads.lookup p with
      | some (.inl e) => .error e
      | some (.inr k) => .ok (((d.drop p).take n).take k)
      | none => .ok ((d.drop p).take n) }
  pure (orFail (← fault j "open") fp)

def jToc (j : Json) : Except String (Option Toc) := do
  if j.isNull then return none
  let a ← j.getArr?
  let n := fun i => (a.getD i .null).getNat?
  pure (some ⟨← jU (a.getD 0 .null), ← n 1, ← n 2, ← n 3, ← n 4, ← n 5, ← n 6, ← n 7⟩)

def jFiles (j : Json) : Except String Files := do
  (← j.getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure (← jU (a.getD 0 .null), ← jToc (a.getD 1 .null))

def jCache (j : Json) : Except String (List (UStr × Files)) := do
  (← j.getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure (← jU (a.getD 0 .null), ← jFiles (a.getD 1 .null))

def lastIs (b : Bytes) (x : Nat) : Bool := b.getLast? == some x

/-- The fake `get_frame_size` and decompressor of the test. -/
def fakeFrame (d : Bytes) : PyE Nat :=
  match d with
  | 255 :: _ => .error (.valueError "bad frame")
  | 254 :: _ => .error { cls := "KeyboardInterrupt", msg := "stop" }
  | n :: _ => .ok (max 1 n)
  | [] => .ok 1
def fakeDec (d : Bytes) : PyE (Bytes × Bool) :=
  if lastIs d 250 then .error (.valueError "bad data") else .ok (d.reverse, !lastIs d 251)
def fakeInflate (d : Bytes) : PyE Bytes :=
  if lastIs d 250 then .error { cls := "error", msg := "bad deflate" } else .ok (d ++ [1])

def bytesKey (t : Int × Int × Int × Int × Int × Int) : Int :=
  let (a, b, c, d, e, f) := t
  ((((a * 1000 + b) * 1000 + c) * 1000 + d) * 1000 + e) * 1000 + f

def zmFns : List String :=
  ["zm_norm", "zm_compile", "zm_dostime", "zm_mtime", "zm_pycsrc", "zm_ispkg", "zm_inval", "zm_reader",
    "zm_init", "zm_getdata", "zm_zlib", "zm_zstdcls", "zm_zstd", "zm_readdir"]

def flags (s : ZState) : Json :=
  toJson [s.zlibFn, s.importingZlib, s.zstdCls, s.zstdFs, s.importingZstd]

def runMend (fn : String) (j : Json) : Except String Json := do
  let str := fun k => do jU (← j.getObjVal? k)
  let file ← match fld? j "file" with
    | some f => jFile f
    | none => pure (.error missing)
  let stats ← match fld? j "stats" with
    | none => pure []
    | some t => (← t.getArr?).toList.mapM fun kv => do
      let a ← kv.getArr?
      let v := a.getD 1 .null
      let r : PyE Ext.Stat ← match v.getNat? with
        | .ok m => pure (.ok { mode := m, mtime := 0 })
        | .error _ => pure (.error (← jExc v))
      pure (← jU (a.getD 0 .null), r)
  let mkErr ← fault j "mktime"
  let hook := (fld? j "hook").getD .null
  let hookE ← fault hook "exc"
  let first := (fld? hook "first") == some (.bool true)
  let reenter := (fld? hook "reenter") == some (.bool true)
  let base : ZEnv := {
    openCode := fun _ => file
    stat := fun p => (stats.lookup p).getD (.error { cls := "FileNotFoundError", msg := "gone" })
    fuel := 10000 }
  let E0 : ZImpEnv Unit UStr := { base with
    importZlib := fun s => match hookE with
      | some e => (s, .error e)
      | none => ({ s with zlibFn := true }, .ok ())
    inflate := fakeInflate
    importZstd := fun s => match hookE with
      | some e => (if first then { s with zstdCls := true } else s, .error e)
      | none => ({ s with zstdCls := true, zstdFs := true }, .ok ())
    frameSize := fakeFrame
    zstdFrame := fakeDec
    checkHash := "default"
    sourceHash := fun _ => .error missing
    loads := fun _ => .error missing
    compile := fun b p m => .ok (b.foldl (fun a x => (a * 257 + x) % 1000003) (p.length * 7 + m.length))
    mktime := fun t => orFail mkErr (bytesKey t)
    specFromLoader := fun _ _ _ => zthrow missing
    importReaders := orFail hookE ()
    zipReader := fun z n => .ok (z.archive ++ [124] ++ n) }
  -- the imported module asks for the decompressor again: the running import is noticed
  let E : ZImpEnv Unit UStr := if !reenter then E0 else { E0 with
    importZlib := fun s => getZlibDecompressFunc E0 s
    importZstd := fun s => getZstdDecompressorClass E0 s }
  let cache ← match fld? j "cache" with | some c => jCache c | none => pure []
  let fl ← match fld? j "flags" with
    | some f => (← f.getArr?).toList.mapM (·.getBool?)
    | none => pure [false, false, false, false, false]
  let g := fun i => fl.getD i false
  let s0 : ZState := ⟨cache, g 0, g 1, g 2, g 3, g 4⟩
  let pfx ← match fld? j "prefix" with | some p => jU p | none => pure []
  let z : Zimp := ⟨u "arc", pfx⟩
  let keys := fun (s : ZState) => toJson (s.cache.map fun kv => encU kv.1)
  match fn with
  | "zm_norm" => return encRes (s0, .ok (toJson (normalizeLineEndings (← jBytes (← j.getObjVal? "data")))))
  | "zm_compile" =>
    return encRes (s0, (compileSource E (← str "path") (← jBytes (← j.getObjVal? "data")) (← str "name")).map toJson)
  | "zm_dostime" =>
    return encRes (s0, (parseDostime E (← (← j.getObjVal? "d").getNat?) (← (← j.getObjVal? "t").getNat?)).map toJson)
  | "zm_mtime" =>
    let r := getMtimeAndSize E z (← str "path") s0
    return encRes (r.1, r.2.map fun (m, n) => toJson [toJson m, toJson n])
  | "zm_pycsrc" =>
    let r := getPycSource E z (← str "path") s0
    return encRes (r.1, r.2.map fun o => match o with | some b => toJson b | none => Json.null)
  | "zm_ispkg" =>
    let r := isPackage E z (← str "name") s0
    return encRes (r.1, r.2.map toJson)
  | "zm_inval" =>
    let r := invalidateCaches z s0
    return encRes (r.1, r.2.map fun _ => keys r.1)
  | "zm_reader" => return encRes (s0, (getResourceReader E z (← str "name")).map encU)
  | "zm_init" =>
    let arg ← match fld? j "type" with
      | some t => pure (PathArg.other (← t.getStr?))
      | none => pure (PathArg.str (← str "path"))
    let r := zinit E arg s0
    return encRes (r.1, r.2.map fun z => toJson [encU z.archive, encU z.pfx, keys r.1])
  | "zm_getdata" =>
    let r := getDataZ E z.archive (← jToc (← j.getObjVal? "toc")) s0
    return encRes (r.1, r.2.map toJson)
  | "zm_zlib" | "zm_zstdcls" =>
    let r := if fn == "zm_zlib" then getZlibDecompressFunc E s0 else getZstdDecompressorClass E s0
    return Json.mkObj [("ok", toJson [flags r.1, match r.2 with
      | .ok _ => Json.null
      | .error e => encExc e])]
  | "zm_zstd" =>
    let r := zstdDecompress E (← jBytes (← j.getObjVal? "data")) s0
    return encRes (r.1, r.2.map toJson)
  | "zm_readdir" => return encRes (s0, (readDirectory E.toZEnv z.archive).map encFiles)
  | _ => throw s!"unknown fn {fn}"

end PyLean.ImportSys.Zip.Mend
