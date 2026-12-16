import PyLean.CoreLibs.Warn.DiffFmt
import PyLean.CoreLibs.Warn.ShowC

/-! `warn.cshow` cases (`corelibs_diff.py`): C `show_warning` in a fresh interpreter whose
`warnings._showwarnmsg` is deleted. The text objects are 20 (`str` raises) and 21 (`str` is
`'T21'`), the categories 30 (`UserWarning`), 31 (`__name__` raises), 32 (`__name__` is 42) and 33
(`__name__` is object 20, whose `str` raises);
`sys.stderr` is object 40, a recorder whose `write` raises `OSError` for the text `fail`, or
`None`, deleted, or a str. The source line is what `get_source_line` takes from the lines `src`
(`module_globals`, :1213-1296), and `readLine` reads the lines `file` of `wcs_m.py`. The file name
is an exact str or a str subclass instance (`fnsub`). -/

namespace PyLean.CoreLibs.Warn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Misc PyLean.CoreLibs.Warn.Fmt

def csE (fail : Option String) : Fmt.OEnv where
  fmt _ := .ok "?"
  str k := match k with
    | 20 => .error (.valueError "t20") | 21 => .ok "T21" | _ => .ok "?"
  repr _ := .ok "?"
  truth _ := .ok true
  name k := match k with
    | 30 => .ok (.str "UserWarning") | 31 => .error (.named "RuntimeError" "cn") | 32 => .ok (.int 42)
    | 33 => .ok (.obj 20) | _ => .ok (.str "?")
  strip _ := .ok .none
  write _ t := if some t = fail then .error (.named "OSError" "w") else .ok ()

def strList (j : Json) : Except String (List String) := do
  match j with
  | .arr a => a.toList.mapM fun x => x.getStr?
  | _ => throw "expected a list of strings"

/-- The `index`-th (1-based) of `ls`, when `1 ≤ index ≤ length`. -/
def nthLine (ls : List String) (i : Int) : Option String :=
  if 1 ≤ i then ls[(i - 1).toNat]? else none

def runCShow (j : Json) : Except String Json := do
  let text ← fld j "text"
  let cat ← fld j "category"
  let filename ← (← j.getObjVal? "filename").getStr?
  let lineno ← (← j.getObjVal? "lineno").getInt?
  let fail : Option String := match j.getObjVal? "fail" with
    | .ok (.str s) => some s
    | _ => none
  let stderr : Option O := match optStr j "stderr" "rec" with
    | "rec" => some (.obj 40) | "none" => some .none | "del" => none | _ => some (.str "s")
  let src ← strList (← j.getObjVal? "src")
  -- `get_source_line`: the loader's source split by `splitlines()`, line `lineno`
  let sourceline := if optBool j "mg" then nthLine src lineno else none
  let file ← match j.getObjVal? "file" with
    | .ok .null => pure none
    | .ok v => some <$> strList v
    | .error _ => pure none
  let readLine : String → Int → Option String := fun fn ln =>
    if fn = "wcs_m.py" then (file.bind fun ls => nthLine ls ln) else none
  -- `fnsub`: the file name passed as an exact str or as an instance of a str subclass whose
  -- `__str__` is inherited, returns `'OTHER'`, `'<string>'`, a str subclass `'SUB'`, raises
  -- `ValueError`, or returns `5` (`TypeError`)
  let fn : ShowC.StrArg := match optStr j "fnsub" "exact" with
    | "other" => ⟨filename, .ok "OTHER"⟩
    | "ang" => ⟨filename, .ok "<string>"⟩
    | "sub" => ⟨filename, .ok "SUB"⟩
    | "raise" => ⟨filename, .error (.valueError "fs")⟩
    | "nonstr" => ⟨filename, .error (.typeError "nonstr")⟩
    | _ => ShowC.StrArg.exact filename
  let r := ShowC.showWarning (csE fail) stderr readLine fn lineno text cat sourceline
  return Json.mkObj [("ok", Json.arr #[Json.arr (r.written.map jStr).toArray, toJson r.lost, jStr "ok"])]

def showCHandler : Handler := fun fn j =>
  match fn with
  | "cshow" => some ((runCShow j).map cpify)
  | _ => none

end PyLean.CoreLibs.Warn
