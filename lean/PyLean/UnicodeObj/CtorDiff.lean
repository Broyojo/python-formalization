import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.FastErr
import PyLean.UnicodeObj.CtorMisc
import PyLean.UnicodeObj.EncApiDiff

/-! Difftest handler for slice `ctor` of `difftest/unicodeobj_ctor_diff.py` (`fn` names start with
`ctor_`): the error-handler fast paths of `FastErr`, and `str()` construction, the decimal
transform, `str` iteration and `str.__format__` of `CtorNew`/`CtorMisc`. -/

namespace PyLean.UnicodeObj.CtorDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.FastErr
  PyLean.UnicodeObj.CtorNew PyLean.UnicodeObj.CtorMisc

def tagOf : ErrH → String
  | .strict => "strict" | .surrogateescape => "surrogateescape" | .replace => "replace"
  | .ignore => "ignore" | .backslashreplace => "backslashreplace"
  | .surrogatepass => "surrogatepass" | .xmlcharrefreplace => "xmlcharrefreplace"
  | .other => "other"

/-- The encoder loop around the helpers, as test glue: characters below `limit` (or, for UTF-8,
every non-surrogate) are encoded, each maximal run of the others goes to the helper. -/
def encodeWith (h : String) (enc : String) (s : Str) : Py (List Nat) :=
  let bad (c : Nat) : Bool := if enc == "utf-8" then isSurrogate c else
    decide (c ≥ (if enc == "ascii" then 128 else 256))
  let good (c : Nat) : List Nat := if enc == "utf-8" then utf8EncodeChar c else [c]
  let rec go (fuel : Nat) (i : Nat) (w : BW) : Py BW :=
    match fuel with
    | 0 => .error .modelFuel
    | fuel + 1 =>
      match s.drop i with
      | [] => .ok w
      | c :: rest =>
        if bad c then
          let n := 1 + (rest.takeWhile bad).length
          let r := if h == "bs" then backslashreplaceC (fun _ => false) s i (i + n) w
            else xmlcharrefreplaceC (fun _ => false) s i (i + n) w
          match r with
          | .error e => .error e
          | .ok w => go fuel (i + n) w
        else go fuel (i + 1) { size := w.size + (good c).length, out := w.out ++ good c }
  (go (s.length + 1) 0 ⟨0, []⟩).map (·.out)

def decTy (j : Json) : Except String (Option Ty) := do
  if j.isNull then return none
  return some { tpName := ← getStr j "n", fq := ← getStr j "fq" }

def decSrc : String → Except String Src
  | "arg" => .ok .arg | "ret" => .ok .ret | "empty" => .ok .empty | "new" => .ok .new
  | s => .error s!"bad src {s}"

def srcName : Src → String
  | .arg => "arg" | .ret => "ret" | .empty => "empty" | .new => "new"

/-- A result; an empty exact `str` is always the empty singleton in CPython, so its identity is
printed as `empty` whatever path produced it (the argument `''` is that singleton too). -/
def encR (r : RObj) : Json :=
  Json.mkObj [("v", toJson r.val), ("tp", match r.tp with | none => Json.null | some t => toJson t.tpName),
    ("src", toJson (if r.val = [] ∧ r.tp = none then "empty" else srcName r.src))]

/-- A `tp_str` outcome: `self` is the object's own text and class. -/
def decSlot (j : Json) (selfS : Str) (selfTy : Option Ty) : Except String (Py StrRet) := do
  match ← getStr j "k" with
  | "default" => return .ok (.str selfS none (if selfS = [] then .empty else .new))
  | "ret" =>
    let s ← getSeq j "s"
    return .ok (.str s none (if s = [] then .empty else .ret))
  | "retsub" => return .ok (.str (← getSeq j "s") (← decTy (← field j "tp")) .ret)
  | "self" => return .ok (.str selfS selfTy .arg)
  | "rep" => return .ok (.str (← getSeq j "s") none .new)
  | "nonstr" => return .ok (.nonStr ((← decTy (← field j "tp")).getD ⟨"int", "int"⟩))
  | "raise" => return .error (.valueError "boom")
  | k => throw s!"bad slot {k}"

def decObj (j : Json) : Except String CObj := do
  match ← getStr j "k" with
  | "str" => return .str (← getSeq j "s")
  | "sub" =>
    let s ← getSeq j "s"
    let ty ← decTy (← field j "tp")
    return .sub s (ty.getD ⟨"S", "S"⟩) (← decSlot (← field j "slot") s ty)
  | "none" => return .none
  | _ =>
    let ty := (← decTy (← field j "tp")).getD ⟨"int", "int"⟩
    let buf ← getOptSeq j "buf"
    return .other ty (← decSlot (← field j "slot") [] (some ty)) buf

/-- `PyUnicode_FromEncodedObject` for the test, through `EncApi.pyUnicodeFromEncodedObject` with the
built-in codecs and the registry world of `unicodeobj_enc_diff.py` (the script only sends shortcut
codec names); the result's identity: the empty singleton for no text, otherwise new. -/
def fromEncTest (x : CObj) (enc : Option Bytes) (err : Option Bytes) : Py RObj :=
  let errS : Option Str := err.map fun b => ((utf8Decode b .replace).toOption.getD [])
  let src : Codecs.EncSrc := match x with
    | .str s => .str s
    | .sub s _ _ => .str s
    | .none => .obj "NoneType" none
    | .other ty _ buf => if ty.tpName == "bytes" then .bytes (buf.getD []) else .obj ty.tpName buf
  let n := match src with | .bytes b => b.length | .obj _ (some b) => b.length | _ => 0
  let E : Codecs.CheckEnv := { debug := false, devMode := false, fsReady := true, finalizing := false }
  let F := Codecs.realDec (EncApiDiff.dhOf errS) errS.isNone (4 * n + 400)
  match (Codecs.pyUnicodeFromEncodedObject E F EncApiDiff.ueWorld EncApiDiff.ueReg (.obj 9999 "memoryview")
      src enc errS).2 with
  | .ok (.str s) => .ok ⟨s, none, if s = [] then .empty else .new⟩
  | .ok _ => .error (.typeError "~non-str")
  | .error ⟨e, _⟩ => .error e

def noAlloc : Alloc := ⟨false, false, false, fun _ => false⟩

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "ctor_name" =>
    let n ← getOptSeq j "name"
    let a := getErrorHandlerC n
    let b := getErrorHandlerWide n
    if a ≠ b then throw "char and wide disagree"
    return Json.mkObj [("ok", toJson (tagOf a))]
  | "ctor_enc" =>
    return encPy toJson (encodeWith (← getStr j "h") (← getStr j "enc") (← getSeq j "s"))
  | "ctor_twin" =>
    let s ← getSeq j "s"
    let a ← getNat j "a"
    let b ← getNat j "b"
    let r := if (← getStr j "h") == "bs" then backslashreplaceC (fun _ => false) s a b ⟨0, []⟩
      else xmlcharrefreplaceC (fun _ => false) s a b ⟨0, []⟩
    return encPy (fun (w : BW) => Json.arr #[toJson w.out, toJson b]) r
  | "ctor_tr" =>
    let a ← field j "arg"
    let arg : TArg ← match ← getStr a "k" with
      | "str" => pure (.str (← getSeq a "s"))
      | _ => pure .nonStr
    return encPy (fun (r : TRes) => Json.mkObj [("v", toJson r.val), ("same", Json.bool r.same)])
      (transformC false arg)
  | "ctor_iter" =>
    let s ← getSeq j "s"
    let rec go (fuel i : Nat) : List Json :=
      match fuel with
      | 0 => []
      | fuel + 1 =>
        match iterItem false s i with
        | .item c l k => Json.arr #[toJson (c.headD 0), Json.bool l] :: go fuel k
        | _ => []
    return Json.mkObj [("ok", Json.arr (go (s.length + 1) 0).toArray)]
  | "ctor_fmt" =>
    let so ← field j "self"
    let value ← getSeq so "s"
    let selfTy ← decTy (← field so "tp")
    let slot ← decSlot (← field so "slot") value selfTy
    let strObj : Py RObj := match slot with
      | .error e => .error e
      | .ok (.str s tp src) => .ok ⟨s, tp, src⟩
      | .ok (.nonStr t) => .error (.typeError s!"{(selfTy.getD ⟨"str", "str"⟩).fq}.__str__() must return a str, not {t.fq}")
    return encPy encR (unicodeFormatImpl selfTy strObj value (← getSeq j "spec"))
  | "ctor_call" =>
    let args ← (← (← field j "args").getArr?).toList.mapM decObj
    match ← getStr j "path" with
    | "vec" => return encPy encR (unicodeVectorcall noAlloc fromEncTest (fun _ _ => .error .modelFuel) args [])
    | "new" => return encPy encR (unicodeNewPos noAlloc fromEncTest none args)
    | _ => return encPy encR (unicodeNewPos noAlloc fromEncTest (← decTy (← field j "sub")) args)
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "ctor_" then some (run fn j) else none

end PyLean.UnicodeObj.CtorDiff
