import PyLean.DiffCore
import PyLean.TextLibs.ReModule

/-! `re.mod` and `re.tpl` difftest cases (see `ReMod` in `difftest/textlibs_diff.py`): the argument
objects travel as JSON and stay JSON in the model (`α := Json`); `_compiler.compile` and the `Pattern`
methods are the recording fakes of the Python side. -/

namespace PyLean.TextLibs.Re.Mod

open Lean PyLean PyLean.Diff PyLean.TextLibs.Re PyLean.CoreLibs.Functools

def has (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

def natsJ (j : Json) (k : String) : List Nat :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.filterMap (fun x => x.getNat?.toOption)
  | _ => []

def strJ (j : Json) (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
def intJ (j : Json) (k : String) : Int := ((j.getObjVal? k).toOption.bind (·.getInt?.toOption)).getD 0

def hashErrFO (d : Json) : Option PyExc :=
  match strJ d "h" with
  | "TypeError" => some (.typeError "fo hash")
  | "ValueError" => some (.valueError "fo hash")
  | _ => none

def boolFO (d : Json) (k msg : String) : Py Bool :=
  match strJ d k with
  | "T" => .ok true
  | "F" => .ok false
  | _ => .error (.named "RuntimeError" msg)

def fobjOf (d : Json) : FObj :=
  let e := (d.getObjVal? "e").toOption.getD Json.null
  ⟨"FO", if has e "i" then .inl (intJ e "i") else .inr (intJ e "c").toNat, hashErrFO d,
    boolFO d "t" "bool", boolFO d "a" "and"⟩

/-- The class name and the hash failure of an argument object that is not a `str`, `bytes` or
pattern. -/
def otherOf (j : Json) : String × Option PyExc :=
  if has j "i" then ("int", none)
  else if has j "rf" then ("RegexFlag", none)
  else if has j "zs" then ("_ZeroSentinel", none)
  else if has j "u" then ("list", some (.typeError "unhashable type: 'list'"))
  else if has j "h" then ("H", some (.valueError "boom"))
  else if has j "ba" then ("bytearray", some (.typeError "unhashable type: 'bytearray'"))
  else if has j "mv" then ("memoryview", none)
  else if has j "fo" then ("FO", hashErrFO ((j.getObjVal? "fo").toOption.getD Json.null))
  else if has j "p" then ("FakePat", none)
  else ("O", none)

def patView (j : Json) : MArg :=
  if has j "s" then .str (strJ j "c") (natsJ j "s")
  else if has j "b" then .bytes (strJ j "c") (natsJ j "b")
  else if has j "p" then .pat ⟨1000 + (intJ j "p").toNat, default⟩
  else let (c, e) := otherOf j; .obj c e

/-- A number standing for a sequence of code points, to tell values apart. -/
def codeOf (l : List Nat) : Nat := l.foldl (fun acc c => acc * 1114113 + c + 1) 1

def flagsView (j : Json) : FArg :=
  if has j "i" then .int (intJ j "i")
  else if has j "rf" then .rflag (intJ j "rf")
  else if has j "zs" then .int 0
  else if has j "fo" then .obj (fobjOf ((j.getObjVal? "fo").toOption.getD Json.null))
  else
    let (c, e, ec, t) : String × Option PyExc × Nat × Bool :=
      if has j "s" then (strJ j "c", none, 2 * codeOf (natsJ j "s"), !(natsJ j "s").isEmpty)
      else if has j "b" then (strJ j "c", none, 2 * codeOf (natsJ j "b") + 1, !(natsJ j "b").isEmpty)
      else if has j "mv" then ("memoryview", none, 3, !(natsJ j "mv").isEmpty)
      else let (c, e) := otherOf j; (c, e, 5, true)
    .obj ⟨c, .inr ec, e, .ok t, .error (.typeError s!"unsupported operand type(s) for &: '{c}' and 'RegexFlag'")⟩

def view : View Json := ⟨patView, flagsView, fun j => has j "zs"⟩

def eview (j : Json) : EArg :=
  if has j "s" then .str (natsJ j "s")
  else if has j "b" then .buf (natsJ j "b")
  else if has j "ba" then .buf (natsJ j "ba")
  else if has j "mv" then .buf (natsJ j "mv")
  else .obj (otherOf j).1

/-- The fake `_compiler.compile`: a pattern holding `!` fails. -/
def fakeCC (s : Src) (_ : FV) : Py Pat :=
  if s.s.contains 33 then .error (.named "PatternError" "bad") else .ok default

/-- How the fake `Pattern` echoes an argument. -/
def encArg : Arg Json → Json
  | .zs => "zs"
  | .val j =>
    if has j "zs" then "zs"
    else if has j "p" then Json.mkObj [("p", toJson (1000 + (intJ j "p").toNat))]
    else j

/-- The fake `Pattern` method: a first argument equal to `"a!"` raises. -/
def fakeCall (o : PObj) (name : String) (args : List (Arg Json)) : Py Json :=
  match args with
  | .val j :: _ =>
    if has j "s" ∧ natsJ j "s" = [97, 33] then .error (.named "RuntimeError" "meth")
    else .ok (Json.arr #[toJson o.id, toJson name, Json.arr (args.map encArg).toArray])
  | _ => .ok (Json.arr #[toJson o.id, toJson name, Json.arr (args.map encArg).toArray])

def fakeWarn (mode : String) (msg : String) : Py Unit :=
  if mode == "error" then .error (.named "DeprecationWarning" msg) else .ok ()

/-- An exception inside the result list: the `~` of an unrendered suggestion is dropped (the Python
side drops the suggestion). -/
def encR {β : Type} (enc : β → Json) : Py β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e =>
    let m := e.message
    Json.mkObj [("exc", toJson e.className), ("msg", toJson (if m.startsWith "~" then m.drop 1 |>.toString else m))]

def runOp (mode : String) (st : St) (op : Json) : Except String (Json × St) := do
  let f ← getStr op "f"
  let args := (← (← field op "args").getArr?).toList
  let kws ← (← (← field op "kws").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    return ((← (a.getD 0 Json.null).getStr?), a.getD 1 Json.null)
  if !(kws.map (·.1)).Nodup then return (Json.mkObj [("skip", toJson 1)], st)
  let w := fakeWarn mode
  match f with
  | "compile" =>
    let (r, st) := compileF fakeCC view st args kws
    return (encR (fun (o : PObj) => Json.mkObj [("pat", toJson o.id)]) r, st)
  | "purge" =>
    let (r, st) := purge st args kws
    return (encR (fun (_ : Unit) => Json.null) r, st)
  | "escape" =>
    let r := escapeF eview args kws
    return (encR (fun (o : EOut) => match o with
      | .str s => Json.mkObj [("s", toJson s), ("c", "str")]
      | .bytes b => Json.mkObj [("b", toJson b), ("c", "bytes")]) r, st)
  | "sub" => let (r, st) := sub fakeCC fakeCall view w st args kws; return (encR id r, st)
  | "subn" => let (r, st) := subn fakeCC fakeCall view w st args kws; return (encR id r, st)
  | "split" => let (r, st) := split fakeCC fakeCall view w st args kws; return (encR id r, st)
  | "prefixmatch" | "match" =>
    let (r, st) := prefixmatch fakeCC fakeCall view st args kws; return (encR id r, st)
  | "fullmatch" => let (r, st) := fullmatch fakeCC fakeCall view st args kws; return (encR id r, st)
  | "search" => let (r, st) := search fakeCC fakeCall view st args kws; return (encR id r, st)
  | "findall" => let (r, st) := findall fakeCC fakeCall view st args kws; return (encR id r, st)
  | "finditer" => let (r, st) := finditer fakeCC fakeCall view st args kws; return (encR id r, st)
  | _ => throw s!"unknown op {f}"

def encCache (c : List (Key × PObj)) : Json :=
  Json.arr (c.map fun (k, p) => Json.arr #[toJson k.cls, toJson k.isbytes, toJson k.s,
    (match k.f with
     | .inl v => Json.mkObj [("i", toJson v)]
     | .inr c => Json.mkObj [("c", toJson c)]), toJson p.id]).toArray

def runMod (j : Json) : Except String Json := do
  let mode ← getStr j "warn"
  let ops := (← (← field j "ops").getArr?).toList
  let st0 : St := ⟨[], [], emptyC, ← getNat j "max1", ← getNat j "max2", 0, 0⟩
  let (outs, st) ← ops.foldlM (init := (([] : List Json), st0)) fun (acc, st) op => do
    let (o, st) ← runOp mode st op
    return (acc ++ [o], st)
  return Json.mkObj [("ok", Json.arr #[Json.arr outs.toArray, encCache st.c1, encCache st.c2, toJson st.next])]

def encAttr : PAttr → Json
  | .src (some s) => toJson s
  | .src none => Json.null
  | .flags f => toJson f

def runTpl (j : Json) : Except String Json := do
  let pool ← (← (← field j "pool").getArr?).toList.mapM fun d => do
    match compilePat (← getBool d "t") (natsJ d "s") (← getNat d "f") with
    | .ok p => pure p
    | .error e => throw s!"pool pattern failed: {e.message}"
  let ops := (← (← field j "ops").getArr?).toList
  let st0 := St.init 0 0
  let (outs, st) ← ops.foldlM (init := (([] : List Json), st0)) fun (acc, st) op => do
    let a ← op.getArr?
    let tag ← (a.getD 0 Json.null).getStr?
    if tag == "purge" then
      let (r, st) := purge (α := Json) st [] []
      return (acc ++ [encR (fun (_ : Unit) => Json.null) r], st)
    else if tag == "pk" then
      let i ← (a.getD 1 Json.null).getNat?
      let r := pickle true (patAttr pool[i]? "int")
      return (acc ++ [encR (fun (x : Bool × PAttr × PAttr) =>
        Json.arr #[toJson x.1, encAttr x.2.1, encAttr x.2.2]) r], st)
    else
      let i ← (a.getD 1 Json.null).getNat?
      let v := a.getD 2 Json.null
      let r : RArg :=
        if has v "s" then .str (natsJ v "s") else if has v "b" then .bytes (natsJ v "b")
        else if has v "u" then .unhashable "list" else .obj "O"
      let (res, st) := compileTemplate st (pool.getD i default) r
      return (acc ++ [encR (fun (t : TObj) => toJson t.id) res], st)
  return Json.mkObj [("ok", Json.arr #[Json.arr outs.toArray,
    Json.arr #[toJson st.tpl.hits, toJson st.tpl.misses, toJson st.tpl.cache.length]])]

end PyLean.TextLibs.Re.Mod
