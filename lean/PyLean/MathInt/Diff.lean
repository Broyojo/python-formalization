import PyLean.DiffCore
import PyLean.MathInt.Model
import PyLean.MathInt.IntOps
import PyLean.MathInt.FltDiff
import PyLean.MathInt.IntArg
import PyLean.MathInt.IntExecDiff
import PyLean.MathInt.CmathDiff

/-! Differential-testing handler for `mathint` cases (`"mod": "mathint"`). -/

namespace PyLean.MathInt

open Lean PyLean PyLean.Diff

def getIntList (j : Json) (key : String) : Except String (List Int) := do
  let arr ← (← field j key).getArr?
  arr.toList.mapM (·.getInt?)

def getNatList (j : Json) (key : String) : Except String (List Nat) := do
  let arr ← (← field j key).getArr?
  arr.toList.mapM (·.getNat?)

def encNat (n : Nat) : Json := toJson n
def encInt (n : Int) : Json := toJson n
def encPair (p : Int × Int) : Json := Json.arr #[toJson p.1, toJson p.2]
def encBytes (bs : List Nat) : Json := Json.arr (bs.map toJson).toArray

/-- An exception described by a case, `{"exc": cls, "msg": m}`. -/
def getExc (j : Json) : Except String PyExc :=
  return .named (← getStr j "exc") (← getStr j "msg")

/-- The `int.from_bytes` argument of a `from_bytes_obj` case: which route of
`int_from_bytes_impl` the Python object takes, and what that step yields. -/
def getBytesObj (j : Json) : Except String BytesObj := do
  let yielded : Py (List Nat) ←
    match j.getObjVal? "fail" with
    | .ok e => do let x ← getExc e; pure (Except.error x)
    | .error _ => do let bs ← getNatList j "bytes"; pure (Except.ok bs)
  match ← getStr j "route" with
  | "exact" => match yielded with
    | .ok bs => return .exact bs
    | .error _ => throw "exact bytes cannot fail"
  | "buffer" => return .buffer yielded
  | "other" => return .other yielded
  | r => throw s!"unknown route {r}"

/-- The state of the `obj.*` cases: the log of the `__index__` calls and warnings. -/
abbrev OLog := List String

/-- An argument of an `obj.*` case. -/
def getIntArg (j : Json) : Except String (IntArg OLog) := do
  match ← getStr j "k" with
  | "none" => return .none
  | "int" => return .int (← getInt j "n")
  | "sub" => return .sub (← getStr j "fq") (← getInt j "n")
  | "noindex" => return .noIndex (← getStr j "ty")
  | _ =>
    let ev := s!"i{← getInt j "id"}"
    let ret : Py IdxRet ← match ← getStr j "ret" with
      | "int" => pure (.ok (.int (← getInt j "n")))
      | "sub" => pure (.ok (.sub (← getStr j "t") (← getInt j "n")))
      | "other" => pure (.ok (.other (← getStr j "t")))
      | _ => pure (.error (← getExc j))
    return .index (← getStr j "fq") fun s => (ret, s ++ [ev])

/-- `warnings.showwarning` logs, and may raise; the `error` filter raises the warning. -/
def getWarn (mode : String) : Warn OLog := fun m s =>
  if mode == "error" then (.error (.named "DeprecationWarning" m), s)
  else
    let s := s ++ ["wDeprecationWarning:" ++ m]
    if mode == "show_raises" then (.error (.valueError "from showwarning"), s) else (.ok (), s)

def runObj (fn : String) (j : Json) : Except String Json := do
  let args ← (← (← field j "args").getArr?).toList.mapM getIntArg
  let w := getWarn (← getStr j "warn")
  let (r, log) ← match fn, args with
    | "gcd", _ => pure (gcdObj w args [])
    | "lcm", _ => pure (lcmObj w args [])
    | "isqrt", [n] => pure (isqrtObj w n [])
    | "factorial", [n] => pure (factorialObj w n [])
    | "perm", [n, k] => pure (permObj w n k [])
    | "comb", [n, k] => pure (combObj w n k [])
    | _, _ => throw s!"unknown obj {fn}"
  let out := match r with
    | .ok (.exact v) => Json.mkObj [("v", toJson v), ("exact", true)]
    | .ok (.sub _ v) => Json.mkObj [("v", toJson v), ("exact", false)]
    | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]
  return Json.mkObj [("ok", Json.arr #[out, toJson log])]

def run (fn : String) (j : Json) : Except String Json := do
  if fn = "exec" then return ← IntExec.runExec j
  if fn.startsWith "cm." then return ← Cm.runCm (fn.drop 3).toString j
  if fn.startsWith "obj." then return ← runObj (fn.drop 4).toString j
  match fn with
  | "isqrt" => return encPy encNat (isqrt (← getInt j "n"))
  | "comb" => return encPy encNat (comb (← getInt j "n") (← getInt j "k"))
  | "perm" => return encPy encNat (perm (← getInt j "n") (← getOptInt j "k"))
  | "factorial" => return encPy encNat (factorial (← getInt j "n"))
  | "gcd" => return encPy encInt (gcd (← getIntList j "args"))
  | "lcm" => return encPy encInt (lcm (← getIntList j "args"))
  | "pow" => return encPy encInt (powMod (← getInt j "a") (← getInt j "b") (← getInt j "m"))
  | "to_bytes" =>
    return encPy encBytes (toBytes (← getInt j "v") (← getInt j "length")
      (← getStr j "byteorder") (← getBool j "signed"))
  | "from_bytes" =>
    return encPy encInt (fromBytes (← getNatList j "bytes") (← getStr j "byteorder")
      (← getBool j "signed"))
  | "from_bytes_obj" =>
    let ctor : Int → Py Int ←
      match j.getObjVal? "ctor_fail" with
      | .ok e => do let e ← getExc e; pure (fun _ => .error e)
      | .error _ => pure .ok
    return encPy encInt (fromBytesImpl ctor (← getBytesObj j) (← getStr j "byteorder")
      (← getBool j "signed"))
  | "divmod" => return encPy encPair (divmod (← getInt j "a") (← getInt j "b"))
  | "round" => return encPy encInt (.ok (roundInt (← getInt j "x") (← getOptInt j "nd")) : Py Int)
  | other =>
    if other.startsWith "m." then runFlt (other.drop 2).toString j else throw s!"unknown fn {other}"

def handler : Handler := fun fn j => some (run fn j)

end PyLean.MathInt
