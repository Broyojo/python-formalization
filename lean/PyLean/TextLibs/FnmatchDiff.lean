import PyLean.DiffCore
import PyLean.TextLibs.FnmatchModel
import PyLean.TextLibs.PathDiff

/-! `fnmatch.*` difftest cases; see `FnmatchArea` in `difftest/textlibs_diff.py`. The `re` there is
a fake: `compile(res)` raises `ValueError('cboom')` when the code points of `res` sum to a multiple
of 7, and its `match(name)` raises for a non-`str`/`bytes` name, for a kind mismatch, and for a name
holding `!`, and otherwise matches when the two sums add up to a multiple of 3. -/

namespace PyLean.TextLibs.Fnmatch

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Path (PV PathArg decArg decPV decExc nats)

/-- The fake `re.compile`. -/
def fakeCp (v : PV) : Py PV :=
  if v.s.sum % 7 = 0 then .error (.valueError "cboom") else .ok v

/-- The fake `Pattern.match`. -/
def fakeMt (m : PV) : PathArg → Py Bool
  | .val w =>
    if w.isb ≠ m.isb then
      .error (.typeError (if m.isb then "cannot use a bytes pattern on a string-like object"
        else "cannot use a string pattern on a bytes-like object"))
    else if w.s.contains 33 then .error (.valueError "mboom")
    else .ok ((m.s.sum + w.s.sum) % 3 = 0)
  | .fsp c _ _ => .error (.typeError s!"expected string or bytes-like object, got '{c}'")
  | .other c => .error (.typeError s!"expected string or bytes-like object, got '{c}'")

def encPV (v : PV) : Json :=
  if v.isb then Json.mkObj [("b", toJson v.s)] else Json.mkObj [("s", toJson v.s)]

def encArg : PathArg → Json
  | .val v => encPV v
  | .fsp _ (.error e) _ => Json.mkObj [("pl", Json.mkObj [("raise", toJson [e.className, e.message])])]
  | .fsp _ (.ok none) bad => Json.mkObj [("pl", Json.mkObj [("bad", toJson bad)])]
  | .fsp _ (.ok (some v)) _ => Json.mkObj [("pl", encPV v)]
  | .other c => Json.mkObj [("o", toJson c)]

def decPat (j : Json) : Except String PatObj := do
  if let .ok b := j.getObjVal? "b" then return .bytes (← nats b)
  if let .ok s := j.getObjVal? "s" then return .str (← nats s)
  if let .ok _ := j.getObjVal? "pl" then return .other "PL" true
  let c ← (← field j "o").getStr?
  return .other c (c != "list")

def decNames (j : Json) : Except String Names := do
  if let .ok c := j.getObjVal? "o" then return .notIter (← c.getStr?)
  let xs ← (← (← field j "xs").getArr?).toList.mapM decArg
  let stop ← match j.getObjVal? "stop" with
    | .ok e => some <$> decExc e
    | .error _ => pure none
  return .iter xs stop

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "fnmatch.translate" =>
    return encPy (fun (r : S) => toJson r) (translate (← decPat (← field j "pat")))
  | "fnmatch.tparts" =>
    let r := translateParts (← nats (← field j "pat")) (← nats (← field j "star")) (← nats (← field j "qm"))
    return encPy (fun (r : List S × List Nat) => Json.arr #[toJson r.1, toJson r.2]) r
  | "fnmatch.join" =>
    let parts ← (← (← field j "parts").getArr?).toList.mapM nats
    let si ← (← (← field j "si").getArr?).toList.mapM Json.getNat?
    return encPy (fun (r : S) => toJson r) (.ok (joinParts parts si) : Py S)
  | "fnmatch.fnmatchcase" =>
    return encPy toJson (fnmatchcase fakeCp fakeMt (← decArg (← field j "name")) (← decPat (← field j "pat")))
  | "fnmatch.fnmatch" =>
    return encPy toJson (fnmatch fakeCp fakeMt (← decArg (← field j "name")) (← decArg (← field j "pat")))
  | "fnmatch.filter" =>
    return encPy (fun (r : List PathArg) => toJson (r.map encArg))
      (filter fakeCp fakeMt (← decNames (← field j "names")) (← decArg (← field j "pat")))
  | "fnmatch.filterfalse" =>
    return encPy (fun (r : List PathArg) => toJson (r.map encArg))
      (filterfalse fakeCp fakeMt (← decNames (← field j "names")) (← decArg (← field j "pat")))
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Fnmatch
