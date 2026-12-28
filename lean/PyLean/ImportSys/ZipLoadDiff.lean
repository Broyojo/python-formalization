import PyLean.DiffCore
import PyLean.ImportSys.ZipLoad

/-! Handler of `zl_load`, for difftest/mend3_zipload_diff.py: a loader of Lib/zipimport.py with an import that is scripted. Objects
are strings; `None`, `0` and the empty string are false. -/

namespace PyLean.ImportSys.ZipLoad

open Lean PyLean.ImportSys PyLean.ImportSys.Zip

abbrev GS := G String Unit

def poke (g : GS) (k v : String) : GS :=
  match k with
  | "_zlib_decompress" => { g with zlib := v }
  | "_importing_zlib" => { g with importingZlib := v == "True" }
  | "_zstd_decompressor_class" => { g with zstdCls := v }
  | "_zstd_get_frame_size" => { g with zstdFs := v }
  | _ => { g with importingZstd := v == "True" }

def jStrs (j : Json) : Except String (List String) := do (← j.getArr?).toList.mapM (·.getStr?)

/-- `{"set": [[global, value], ...], "re": bool, "exc": name or null, "val": object}`. -/
def step (j : Json) (inner : GS → GS × PyE String) (g : GS) : GS × PyE String :=
  let sets := match j.getObjVal? "set" with
    | .ok (.arr a) => a.toList.filterMap fun x => match jStrs x with | .ok [k, v] => some (k, v) | _ => none
    | _ => []
  let g := sets.foldl (fun g kv => poke g kv.1 kv.2) g
  let g := if (j.getObjVal? "re").toOption == some (.bool true) then (inner g).1 else g
  match j.getObjVal? "exc" with
  | .ok (.str c) => (g, .error { cls := c, msg := "x" })
  | _ => (g, .ok (match j.getObjVal? "val" with | .ok (.str v) => v | _ => ""))

def runLoad (j : Json) : Except String Json := do
  let zstd ← (← j.getObjVal? "zstd").getBool?
  let g ← (← (← j.getObjVal? "globals").getArr?).toList.foldlM (fun g x => do
    match ← jStrs x with | [k, v] => pure (poke g k v) | _ => throw "globals") (⟨"", false, "", "", false, [], ()⟩ : GS)
  let imp ← j.getObjVal? "import"
  let attr (n : String) : Json := (j.getObjVal? (if n == "get_frame_size" then "second" else "first")).toOption.getD .null
  let mk (inner : GS → GS × PyE String) : Env String Unit :=
    { truth := fun s => !(["None", "0", ""].contains s)
      importName := fun _ => step imp inner
      importFrom := fun _ n => step (attr n) inner }
  let load (E : Env String Unit) : GS → GS × PyE String := if zstd then zstdLoader E else zlibLoader E
  -- a call from inside sees an import that raises ValueError at once
  let E0 : Env String Unit := { mk (fun g => (g, .ok "")) with importName := fun _ g => (g, .error (.valueError "inner")) }
  let r := load (mk (load E0)) g
  let b (x : Bool) := if x then "True" else "False"
  let res := match r.2 with
    | .ok v => ["ok", v]
    | .error e => [e.cls, e.msg]
  pure (Json.mkObj [("ok", toJson ([r.1.zlib, b r.1.importingZlib, r.1.zstdCls, r.1.zstdFs, b r.1.importingZstd] ++ res ++ r.1.said))])

end PyLean.ImportSys.ZipLoad
