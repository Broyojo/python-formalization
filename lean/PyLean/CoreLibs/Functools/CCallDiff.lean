import PyLean.DiffCore
import PyLean.CoreLibs.Functools.CCallEff

/-! Handler for `"mod": "corelibs", "fn": "functools.callC"`: the call of a C partial object with keys whose `__hash__` runs code. See `difftest/partial_call_diff.py`.
A key with code has a tag that begins with `!`; the rest is its text. -/

namespace PyLean.CoreLibs.Functools.CCallEff.Diff

open Lean PyLean.Diff PyLean.CoreLibs.Functools.CCallEff

structure Wo where
  log : List String
  kw : List (String × String)
  copy : List (String × String)
  acts : List Json

def text (k : String) : String := if k.startsWith "!" then (k.drop 1).toString else k
def put (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | p :: l => if text p.1 = text k then (p.1, v) :: l else p :: put k v l
/-- `hash(k)` -/
def hash (k : String) (w : Wo) : Except String Unit × Wo :=
  if !k.startsWith "!" then (.ok (), w) else
    let w := { w with log := w.log ++ [text k] }
    match w.acts with
    | [] => (.ok (), w)
    | a :: l =>
      let w := { w with acts := l }
      match a with
      | .arr #[.str "raise"] => (.error (text k), w)
      | .arr #[.str "del", .str k] => (.ok (), { w with kw := w.kw.filter (text ·.1 ≠ k) })
      | .arr #[.str "set", .str k, .str v] => (.ok (), { w with kw := put k v w.kw })
      | _ => (.ok (), w)
def env (args : List String) : Env Wo String String Bool (List String × List (String × String)) where
  fn _ := "f"
  args _ := args
  kw _ := false
  phcount _ := args.countP (· = "Placeholder")
  isPh := (· = "Placeholder")
  size d w := (if d then w.copy else w.kw).length
  contains d k w := match hash k w with | (.error e, w) => (.error e, w) | (.ok (), w) => (.ok ((if d then w.copy else w.kw).any (text ·.1 = text k)), w)
  copy _ w := (true, { w with copy := w.kw })
  setItem _ k v w := match hash k w with | (.error e, w) => (.error e, w) | (.ok (), w) => (.ok (), { w with copy := put k v w.copy })
  items d w := if d then w.copy else w.kw
  /- The function `def f(*a, **k)`: its dictionary asks each key for its hash. -/
  call _ p l w := l.foldl (fun r q => match r with
    | (.error e, w) => (.error e, w)
    | (.ok (p, k), w) => match hash q.1 w with | (.error e, w) => (.error e, w) | (.ok (), w) => (.ok (p, put q.1 q.2 k), w)) (.ok (p, []), w)
def callCase (j : Json) : Except String Json := do
  let strs := fun k => do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)
  let pairs := fun k => do (← (← j.getObjVal? k).getArr?).toList.mapM fun p => do return (← (← p.getArrVal? 0).getStr?, ← (← p.getArrVal? 1).getStr?)
  let args ← strs "args"
  let a : CCallEff.Args String := ⟨← strs "pos", ← pairs "kwds", (j.getObjValD "offset").getBool?.toOption.getD false⟩
  let (r, w) := vectorcall (env args) a ⟨[], ← pairs "kw", [], ← (← j.getObjVal? "acts").getArr? >>= (pure ·.toList)⟩
  let show' := fun (l : List (String × String)) => toJson (l.map fun p => [text p.1, p.2])
  match r with
  | .undefined => return Json.mkObj [("ok", "undefined")]
  | .typeError m => return Json.mkObj [("ok", Json.arr #[toJson w.log, Json.arr #["TypeError", toJson m], show' w.kw])]
  | .res (.error e) => return Json.mkObj [("ok", Json.arr #[toJson w.log, Json.arr #["Stop", toJson e], show' w.kw])]
  | .res (.ok (p, k)) => return Json.mkObj [("ok", Json.arr #[toJson w.log, Json.arr #[toJson p, show' k], show' w.kw])]

end PyLean.CoreLibs.Functools.CCallEff.Diff
