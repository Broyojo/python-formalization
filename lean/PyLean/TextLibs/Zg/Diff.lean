import PyLean.JsonMod.AnyDiff
import PyLean.TextLibs.Zg.Law

/-! The cases `zipglob.` of difftest/textlibs_zipglob.py. -/

namespace PyLean.TextLibs.Zg

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.Diff PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM)

/-- `a <= b` for texts. -/
def leT : PStr → PStr → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => a < b || a == b && leT s t

/-- The scripted world, with `str.replace`, `''.join` of a text, and `<=` of texts. -/
def zk : XWorld St V := { ck with
  getattr := fun o k => match o with
    | .str _ => if k = "replace" then pure (.bound o k) else ck.getattr o k
    | _ => ck.getattr o k
  call := fun f l => match f, l with
    | .bound (.str t) "replace", [.str a, .str b] => pure (.str (replT a b t.length t))
    | _, _ => ck.call f l
  prim := fun k l => match k, l with
    | "<=", [.str a, .str b] => pure (.bool (leT a b))
    | _, _ => ck.prim k l
  op := fun o l => match o, l with
    | .meth "join", [.str [], .str t] => pure (.str t)
    | .meth "replace", [.str t, .str a, .str b] => pure (.str (replT a b t.length t))
    | _, _ => ckOp o l }

def run (fn : String) (j : Json) : Except String Json := do
  let args ← (← (← field j "args").getArr?).toList.mapM decV
  let name := (fn.drop 8).toString
  let st ← getSt j
  let a := args.headD .none
  let b := args.getD 1 .none
  let out (r : JM St V V) : Json := outJson encV (r st)
  match name with
  | "text" => match a with
    | .str t => return outJson encV (translateP (w2 (t.length + 3)) (tr, a) st) |>.setObjVal! "seg" (
        if t.contains 91 then Json.null else if (segs t).any badSeg then toJson false
        else encV (.str (cs "(?s:" ++ joinSl ((segs t).map segText) ++ cs "[/]?)\\z")))
    | _ => throw "bad text"
  | "separate_text" => match a with
    | .str t => return Json.mkObj [("ok", encV (.list (.chain ((findT t.length t).map fun m => .tup (.chain [match m.1 with | some t => .str t | none => .none, .str m.2])))))]
    | _ => throw "bad text"
  | "__init__" => return out (initP zk (a, b))
  | "translate" => return out (translateP zk (a, b))
  | "extend" => return out (extendP zk (a, b))
  | "match_dirs" => return out (dirsP zk (a, b))
  | "translate_core" => return out (coreP zk (a, b))
  | "replace" => return out (replaceP zk (a, b))
  | "restrict_rglob" => return out (restrictP 100 zk (a, b))
  | "star_not_empty" => return out (starP zk (a, b))
  | "handle_segment" => return out (handleP zk a)
  | "separate" => return out (separateP zk a)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Zg
