import PyLean.JsonMod.AnyDiff
import PyLean.TextLibs.Gp.Tape

/-! The cases `genericpath.` of difftest/textlibs_genericpath.py. -/

namespace PyLean.TextLibs.Gp

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.Diff
open PyLean.JsonMod.DecObj (JM)

def run (fn : String) (j : Json) : Except String Json := do
  let st ← getSt j
  let args ← (← (← field j "args").getArr?).toList.mapM decV
  let W := if (j.getObjValAs? Bool "real").toOption.getD false then real else scripted
  let one := args.headD .none
  let two := (one, args.getD 1 .none)
  let out (r : JM St V V) : Json := outJson encV (r st)
  let name := (fn.drop 12).toString
  match name with
  | "exists" => return out (existsP "os.stat" W one)
  | "lexists" => return out (existsP "os.lstat" W one)
  | "isfile" => return out (modeP "os.stat" "stat.S_ISREG" osOrValue W one)
  | "isdir" => return out (modeP "os.stat" "stat.S_ISDIR" osOrValue W one)
  | "islink" => return out (modeP "os.lstat" "stat.S_ISLNK" osValueAttr W one)
  | "isjunction" | "isdevdrive" => return out (neverP W one)
  | "getsize" => return out (statP "st_size" W one)
  | "getmtime" => return out (statP "st_mtime" W one)
  | "getatime" => return out (statP "st_atime" W one)
  | "getctime" => return out (statP "st_ctime" W one)
  | "samestat" => return out (samestatP W two)
  | "samefile" => return out (samefileP "os.stat" W two)
  | "sameopenfile" => return out (samefileP "os.fstat" W two)
  | "commonprefix" => return out (commonprefixP 100 W one)
  | "_commonprefix" => return out (cprefixP 100 W one)
  | "_splitext" => return out (splitextP 100 W (one, args.getD 1 .none, args.getD 2 .none, args.getD 3 .none))
  | "_check_arg_types" => return out (checkP W (one, args.drop 1))
  | "__reduce__" => return out (reduceP W one)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Gp
