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

/-- The fake `_compiler.compile`: a pattern holding `!` fails. -/
def fakeCC (s : Src) (_ : FV) : Py Pat :=
  if s.s.contains 33 then .error (.named "PatternError" "bad") else .ok default

/-- `hash()` of an `int`, `Objects/longobject.c` (`long_hash`): the value modulo `2**61 - 1` with its
sign, `-1` becoming `-2`. -/
def pyIntHash (v : Int) : Int :=
  let h : Int := (v.natAbs % (2 ^ 61 - 1) : Nat)
  let r := if v < 0 then -h else h
  if r = -1 then -2 else r

/-- A number standing for a sequence of code points, to tell values apart. -/
def codeOf (l : List Nat) : Nat := l.foldl (fun acc c => acc * 1114113 + c + 1) 1

/-- The hash of a key tuple: distinct for distinct (class, kind, characters, hash of flags), as the
real `tuple_hash` is on these small values. -/
def thashD (s : Src) (fh : Int) : Int :=
  (codeOf (s.cls.toList.map Char.toNat ++ [if s.isbytes then 1200001 else 1200000] ++ s.s) : Int) * 2 ^ 64 +
    (fh + 2 ^ 62)

def hashErrFO (d : Json) : Option PyExc :=
  match strJ d "h" with
  | "TypeError" => some (.typeError "fo hash")
  | "ValueError" => some (.valueError "fo hash")
  | "KeyError" => some (.keyError "'fo hash'")
  | _ => none

def boolFO (d : Json) (k msg : String) : Py Bool :=
  match strJ d k with
  | "T" => .ok true
  | "F" => .ok false
  | _ => .error (.named "RuntimeError" msg)

/-- The flags object number `i` of the case's pool. -/
def fobjOf (pool : List Json) (i : Nat) : FObj :=
  let d := pool.getD i Json.null
  ⟨i, "FO", (match hashErrFO d with
    | some e => .error e
    | none => .ok (intJ d "hv")), boolFO d "t" "bool", boolFO d "a" "and"⟩

/-- What a pool object's `_ek()` is: an `int` or a class number. -/
def ekOf (pool : List Json) (i : Nat) : Int ⊕ Nat :=
  let e := ((pool.getD i Json.null).getObjVal? "e").toOption.getD Json.null
  if has e "i" then .inl (intJ e "i") else .inr (intJ e "c").toNat

/-- `FO.__eq__(self, other)` of the Python side: it may raise, and otherwise compares `_ek()`. -/
def foEq (pool : List Json) (i : Nat) (other : FV) : Py Bool :=
  match strJ (pool.getD i Json.null) "q" with
  | "E" => .error (.named "RuntimeError" "eq")
  | "K" => .error (.keyError "'eqk'")
  | "V" => .error (.valueError "eqv")
  | _ =>
    match other with
    | .obj b => .ok (b.id < 10000 && decide (ekOf pool i = ekOf pool b.id))
    | .int y => .ok (decide (ekOf pool i = .inl y))

/-- `stored == new` (not the same object, not two `int`s): the stored object's `__eq__` first, and for
a stored `int` the new object's, reflected. Objects outside the pool are never stored. -/
def feqD (pool : List Json) : FV → FV → Py Bool
  | .obj a, b => if a.id < 10000 then foEq pool a.id b else .ok false
  | .int x, .obj b => if b.id < 10000 then foEq pool b.id (.int x) else .ok false
  | .int x, .int y => .ok (decide (x = y))

/-- The real `hash((type(pattern), pattern, flags))` of the keys a case can store, as the Python side
computed it in the same process (`"kh"`: class, kind, characters, `hash(flags)`, the tuple's hash); any
other key keeps `thashD`, which is never a 64-bit value and so never equals a stored hash. -/
def khOf (j : Json) : List (Src × Int × Int) :=
  match j.getObjVal? "kh" with
  | .ok (.arr a) => a.toList.filterMap fun r =>
    match r with
    | .arr x =>
      match (x.getD 0 Json.null).getStr?, (x.getD 1 Json.null).getBool?, (x.getD 3 Json.null).getInt?,
          (x.getD 4 Json.null).getInt? with
      | .ok c, .ok b, .ok fh, .ok th =>
        let s := match x.getD 2 Json.null with
          | .arr cs => cs.toList.filterMap (fun y => y.getNat?.toOption)
          | _ => []
        some (⟨c, b, s⟩, fh, th)
      | _, _, _, _ => none
    | _ => none
  | _ => []

def thashK (khs : List (Src × Int × Int)) (s : Src) (fh : Int) : Int :=
  match khs.find? (fun r => r.1 == s && r.2.1 == fh) with
  | some r => r.2.2
  | none => thashD s fh

def envOf (pool : List Json) (khs : List (Src × Int × Int)) : Env :=
  ⟨fakeCC, feqD pool, thashK khs, pyIntHash, fun e => e.className == "KeyError",
   fun e => e.className == "StopIteration" || e.className == "RuntimeError" || e.className == "KeyError"⟩

/-- The class name and the hash failure of an argument object that is not a `str`, `bytes` or
pattern. -/
def otherOf (j : Json) : String × Option PyExc :=
  if has j "i" then ("int", none)
  else if has j "rf" then ("RegexFlag", none)
  else if has j "zs" then ("_ZeroSentinel", none)
  else if has j "u" then ("list", some (.typeError "unhashable type: 'list'"))
  else if has j "h" then ("H", some (.valueError "boom"))
  else if has j "hk" then ("HK", some (.keyError "'boomk'"))
  else if has j "ba" then ("bytearray", some (.typeError "unhashable type: 'bytearray'"))
  else if has j "mv" then ("memoryview", none)
  else if has j "fo" then ("FO", none)
  else if has j "p" then ("FakePat", none)
  else ("O", none)

def patView (pool : List Json) (j : Json) : MArg :=
  if has j "s" then .str (strJ j "c") (natsJ j "s")
  else if has j "b" then .bytes (strJ j "c") (natsJ j "b")
  else if has j "p" then .pat ⟨1000 + (intJ j "p").toNat, default⟩
  else if has j "fo" then .obj "FO" (hashErrFO (pool.getD (intJ j "fo").toNat Json.null))
  else let (c, e) := otherOf j; .obj c e

def flagsView (pool : List Json) (j : Json) : FArg :=
  if has j "i" then .int (intJ j "i")
  else if has j "rf" then .rflag (intJ j "rf")
  else if has j "zs" then .int 0
  else if has j "fo" then .obj (fobjOf pool (intJ j "fo").toNat)
  else
    let (c, e, ec, t) : String × Option PyExc × Nat × Bool :=
      if has j "s" then (strJ j "c", none, 2 * codeOf (natsJ j "s"), !(natsJ j "s").isEmpty)
      else if has j "b" then (strJ j "c", none, 2 * codeOf (natsJ j "b") + 1, !(natsJ j "b").isEmpty)
      else if has j "mv" then ("memoryview", none, 3, !(natsJ j "mv").isEmpty)
      else let (c, e) := otherOf j; (c, e, 5, true)
    .obj ⟨10000 + ec, c, (match e with
      | some e => .error e
      | none => .ok (2 ^ 62 + ec)), .ok t,
      .error (.typeError s!"unsupported operand type(s) for &: '{c}' and 'RegexFlag'")⟩

def view (pool : List Json) : View Json := ⟨patView pool, flagsView pool, fun j => has j "zs"⟩

def eview (j : Json) : EArg :=
  if has j "s" then .str (natsJ j "s")
  else if has j "b" then .buf (natsJ j "b")
  else if has j "ba" then .buf (natsJ j "ba")
  else if has j "mv" then .buf (natsJ j "mv")
  else .obj (otherOf j).1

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

/-- The state after `re.purge()`. -/
def purged (st : St) : St := { st with c1 := .emptyKeys, c2 := .emptyKeys, tpl := emptyC }

/-- The fake `Pattern.sub`/`subn`: a replacement `"P"` calls `re.purge()` first. -/
def fakeCallS (o : PObj) (name : String) (args : List (Arg Json)) (st : St) : Py Json × St :=
  match args with
  | .val j :: _ =>
    if has j "s" ∧ natsJ j "s" = [80] then (fakeCall o name args, purged st)
    else (fakeCall o name args, st)
  | _ => (fakeCall o name args, st)

/-- Where a warning with this `stacklevel` points: the module of `warn`'s caller (`re`) or the
difftest's code that called the `re` function. -/
def whereOf : Nat → String
  | 1 => "re"
  | 2 => "caller"
  | _ => "other"

/-- The fake `warnings.warn`: ignored; an `error` filter (the category raised); a `showwarning` that
raises with the category, where the warning points and the message; or a `showwarning` that calls
`re.purge()`. -/
def fakeWarn (mode : String) (w : WCall) (st : St) : Py Unit × St :=
  if mode == "error" then (.error (.named w.category w.msg), st)
  else if mode == "show" then
    (.error (.named "RuntimeError" s!"W {w.category} {whereOf w.stacklevel} {w.msg}"), st)
  else if mode == "purge" then (.ok (), purged st)
  else (.ok (), st)

/-- An exception inside the result list: the `~` of an unrendered suggestion is dropped (the Python
side drops the suggestion). -/
def encR {β : Type} (enc : β → Json) : Py β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e =>
    let m := e.message
    Json.mkObj [("exc", toJson e.className), ("msg", toJson (if m.startsWith "~" then m.drop 1 |>.toString else m))]

def runOp (pool : List Json) (khs : List (Src × Int × Int)) (mode : String) (st : St) (op : Json) :
    Except String (Json × St) := do
  let f ← getStr op "f"
  let args := (← (← field op "args").getArr?).toList
  let kws ← (← (← field op "kws").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    return ((← (a.getD 0 Json.null).getStr?), a.getD 1 Json.null)
  if !(kws.map (·.1)).Nodup then return (Json.mkObj [("skip", toJson 1)], st)
  let w := fakeWarn mode
  let E := envOf pool khs
  let V := view pool
  match f with
  | "compile" =>
    let (r, st) := compileF E V st args kws
    return (encR (fun (o : PObj) => Json.mkObj [("pat", toJson o.id)]) r, st)
  | "purge" =>
    let (r, st) := purge st args kws
    return (encR (fun (_ : Unit) => Json.null) r, st)
  | "escape" =>
    let r := escapeF eview args kws
    return (encR (fun (o : EOut) => match o with
      | .str s => Json.mkObj [("s", toJson s), ("c", "str")]
      | .bytes b => Json.mkObj [("b", toJson b), ("c", "bytes")]) r, st)
  | "sub" => let (r, st) := sub E fakeCallS V w st args kws; return (encR id r, st)
  | "subn" => let (r, st) := subn E fakeCallS V w st args kws; return (encR id r, st)
  | "split" => let (r, st) := split E fakeCall V w st args kws; return (encR id r, st)
  | "prefixmatch" | "match" =>
    let (r, st) := prefixmatch E fakeCall V st args kws; return (encR id r, st)
  | "fullmatch" => let (r, st) := fullmatch E fakeCall V st args kws; return (encR id r, st)
  | "search" => let (r, st) := search E fakeCall V st args kws; return (encR id r, st)
  | "findall" => let (r, st) := findall E fakeCall V st args kws; return (encR id r, st)
  | "finditer" => let (r, st) := finditer E fakeCall V st args kws; return (encR id r, st)
  | _ => throw s!"unknown op {f}"

def encCache (c : Tab) : Json :=
  Json.arr (c.live.map fun (k, _, p) => Json.arr #[toJson k.cls, toJson k.isbytes, toJson k.s,
    (match k.f with
     | .int v => Json.mkObj [("i", toJson v)]
     | .obj o => Json.mkObj [("o", toJson o.id)]), toJson p.id]).toArray

def runMod (j : Json) : Except String Json := do
  let mode ← getStr j "warn"
  let pool := ((j.getObjVal? "fos").toOption.bind (·.getArr?.toOption)).map (·.toList) |>.getD []
  let ops := (← (← field j "ops").getArr?).toList
  let khs := khOf j
  let st0 : St := ⟨.emptyKeys, .emptyKeys, emptyC, ← getNat j "max1", ← getNat j "max2", 0, 0⟩
  let (outs, st) ← ops.foldlM (init := (([] : List Json), st0)) fun (acc, st) op => do
    let (o, st) ← runOp pool khs mode st op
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
