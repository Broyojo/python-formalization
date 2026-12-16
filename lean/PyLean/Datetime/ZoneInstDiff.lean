import PyLean.DiffCore
import PyLean.Datetime.ZoneTzpathDiff
import PyLean.Datetime.ZoneInst
import PyLean.Datetime.ZoneInstTd
import PyLean.Datetime.ZoneInstMod
import PyLean.Datetime.ZoneInstStr

/-!
Differential-testing runner for the `zi_inst_*` cases: `ZoneInfo` repr/str, `__reduce__`,
`_unpickle`, the order of `from_file`, `_load_timedelta` identity, the module `__getattr__` and
`__dir__`, `_ttinfo.__repr__` and the weak reference callbacks of `zoneinfo_dealloc`.
-/

namespace PyLean.Datetime.Zone.Inst

open Lean PyLean PyLean.Diff PyLean.Datetime PyLean.Datetime.Zone.Tzpath

/-- Keys the harness passes: exact `str`, `int`, `None`, and a `str` subclass whose `__format__`
returns `"FMT"`. -/
inductive DK where
  | s (t : Str)
  | i (n : Int)
  | n
  | f (t : Str)

def decStr (n : Int) : Str := strOf (toString n)

def dkOps : KeyOps DK where
  isNone := fun | .n => true | _ => false
  repr := fun
    | .s t => .ok (SV.exact (UnicodeObj.unicodeRepr t))
    | .i n => .ok (SV.exact (decStr n))
    | .n => .ok (SV.exact (strOf "None"))
    | .f t => .ok (SV.exact (UnicodeObj.unicodeRepr t))
  fmt := fun
    | .s t => .ok (.key (.s t))
    | .i n => .ok (.other (decStr n))
    | .n => .ok (.other (strOf "None"))
    | .f _ => .ok (.other (strOf "FMT"))
  isStr := fun | .s _ => true | .f _ => true | _ => false
  tyName := fun | .s _ => strOf "str" | .i _ => strOf "int" | .n => strOf "NoneType" | .f _ => strOf "SF"

def dkText : DK → Str
  | .s t => t
  | .i n => decStr n
  | .n => strOf "None"
  | .f t => t

def soText : SO DK → Str
  | .key k => dkText k
  | .other t => t

/-- `["ok", v]` or `["exc", class, message]`. -/
def encR {α : Type} (enc : α → Json) : ZPy α → Json
  | .ok v => Json.arr #[toJson "ok", enc v]
  | .error (.exc e) => Json.arr #[toJson "exc", toJson (e.mro.headD ""), encStr e.msg]
  | .error .fuel => Json.arr #[toJson "fuel"]

def getDK (j : Json) : Except String DK := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "s" => pure (.s (← cps (a.getD 1 .null)))
  | "i" => pure (.i (← (a.getD 1 .null).getInt?))
  | "n" => pure .n
  | "f" => pure (.f (← cps (a.getD 1 .null)))
  | t => throw s!"bad key {t}"

def getCls (j : Json) : Except String Cls := do
  let name ← getCps j "name"
  let qual ← getCps j "qual"
  let m ← field j "mod"
  let module ← match m with
    | .null => pure none
    | _ => do
      let a ← m.getArr?
      match ← (a.getD 0 .null).getStr? with
      | "s" => pure (some (ModV.str (← cps (a.getD 1 .null))))
      | _ => pure (some ModV.other)
  pure ⟨SV.exact name, qual, module⟩

def encOptR (r : Option (ZPy Str)) : Json :=
  match r with
  | some r => encR encStr r
  | none => Json.arr #[toJson "UB"]

def runRS (j : Json) : Except String Json := do
  let cls ← getCls (← field j "cls")
  let key ← getDK (← field j "key")
  let fr : Option SV := some (SV.exact (← getCps j "frepr"))
  let rp := reprPy dkOps cls key fr
  pure (Json.mkObj [("ok", Json.mkObj [
    ("rc", encOptR (reprC dkOps cls key fr)),
    ("rp", encR encStr rp),
    ("sc", match strCallC dkOps cls key fr with
      | some r => encR (fun so => encStr (soText so)) r
      | none => Json.arr #[toJson "UB"]),
    ("sp", encR (fun so => encStr (soText so)) (strPy dkOps key rp))])])

def runRed (j : Json) : Except String Json := do
  let src ← (← field j "src").getStr?
  let key : DK := .s (strOf s!"k{← (← field j "key").getNat?}")
  let s : Src := match src with | "cache" => .cache | "nocache" => .nocache | _ => .file
  let c := reduceC (.ok ()) (.ok (strOf "_unpickle")) key s
  let fc : Option Bool := match src with | "cache" => some true | "nocache" => some false | _ => none
  let p := reducePy (.ok ()) (.ok (strOf "_unpickle")) ⟨SV.exact (strOf "ZoneInfo"), [], none⟩ key fc
    (src == "file")
  pure (Json.mkObj [("ok", Json.mkObj [
    ("c", encR (fun (t : Str × DK × Nat) => Json.arr #[encStr t.1, encStr (dkText t.2.1),
      Json.arr #[toJson "int", toJson t.2.2]]) c),
    ("p", encR (fun (t : Str × DK × Bool) => Json.arr #[encStr t.1, encStr (dkText t.2.1),
      Json.arr #[toJson "bool", toJson t.2.2]]) p)])])

def valErr (m : String) : ZErr := valueErr (strOf m)

/-- `from_cache` objects: `["b", bool]`, `["i", n]`, `["s", text]`, `["n"]` (None), `["l", len]`
(a list), `["x", truth, index]` (an object of class `X` whose `__bool__` returns `truth` or, for
`null`, raises `ValueError("bool")`, and whose `__index__` is missing (`"no"`), returns `n`, or
raises `ValueError("index")` (`null`)). -/
def getFc (j : Json) : Except String FcObj := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "b" => pure (FcObj.ofBool (← (a.getD 1 .null).getBool?))
  | "i" => pure (FcObj.ofInt (← (a.getD 1 .null).getInt?))
  | "s" => do
    let t ← cps (a.getD 1 .null)
    pure ⟨.ok (!t.isEmpty), none, strOf "str"⟩
  | "n" => pure ⟨.ok false, none, strOf "NoneType"⟩
  | "l" => do
    let n ← (a.getD 1 .null).getNat?
    pure ⟨.ok (n != 0), none, strOf "list"⟩
  | "x" => do
    let t := a.getD 1 .null
    let truth : ZPy Bool := match t with
      | .bool b => .ok b
      | _ => .error (valErr "bool")
    let ix := a.getD 2 .null
    let index : Option (ZPy Int) ← match ix with
      | .str "no" => pure none
      | .null => pure (some (.error (valErr "index")))
      | v => do pure (some (.ok (← v.getInt?)))
    pure ⟨truth, index, strOf "X"⟩
  | t => throw s!"bad fc {t}"

def runUnp (j : Json) : Except String Json := do
  let v ← getFc (← field j "v")
  let werr ← (← field j "werr").getBool?
  let warn : ZPy Unit := if werr then
      .error (mkExc ["DeprecationWarning", "Warning", "Exception", "BaseException"]
        (strOf "integer value out of range"))
    else .ok ()
  let c := unpickleC v warn (.ok "cache") (.ok "nocache")
  let p := unpicklePy v (.ok "cache") (.ok "nocache")
  pure (Json.mkObj [("ok", Json.mkObj [("c", encR toJson c), ("p", encR toJson p)])])

/-- `from_file` on a file object whose `repr` shows its position (`F@n`) or raises
`KeyError("r")`, over TZif bytes of length `len` or bytes without the magic. -/
def ffOps (rerr lerr : Bool) (len : Nat) : FileOps Nat Unit Unit Unit where
  loadData := fun f =>
    if lerr then (.error (valErr "Invalid TZif file: magic not found"), f + 4) else (.ok (), len)
  postC := fun _ => .ok ()
  postPy := fun _ => .ok ()
  repr := fun f => if rerr then .error (mkExc ["KeyError", "LookupError", "Exception",
      "BaseException"] (strOf "r")) else .ok (SV.exact (strOf s!"F@{f}"))
  close := fun _ => .ok ()
  enter := fun f => .ok f
  exitN := fun _ => .ok ()
  exitE := fun _ _ => .ok false

def runFF (j : Json) : Except String Json := do
  let rerr ← (← field j "rerr").getBool?
  let lerr ← (← field j "lerr").getBool?
  let len ← (← field j "len").getNat?
  let fo := ffOps rerr lerr len
  let cls : Cls := ⟨SV.exact (strOf "ZoneInfo"), strOf "ZoneInfo", some (.str (strOf "zoneinfo"))⟩
  let c := (fromFileC fo cls 0 DK.n).1
  let p := (fromFilePy (P := Unit) fo none cls 0 DK.n).1
  let rc : ZPy Str := c.bind fun z =>
    (reprC dkOps z.cls z.key z.fileRepr).getD (.error (attrErr (strOf "UB")))
  let rp : ZPy Str := p.bind fun z => reprPy dkOps z.cls z.key z.fileRepr
  pure (Json.mkObj [("ok", Json.mkObj [("c", encR encStr rc), ("p", encR encStr rp)])])

def tdInit : Lru Delta := ⟨[], fun _ => (.zero, ⟨0, 0, 0⟩), 0⟩

def firstIdx (rs : List (ZPy (TdId × Delta))) (o : TdId) : Nat :=
  (rs.findIdx? (fun r => match r with | .ok (o', _) => decide (o' = o) | .error _ => false)).getD 0

def runTd (j : Json) : Except String Json := do
  let seq ← (← (← field j "seq").getArr?).toList.mapM (·.getInt?)
  let rs := (runTdPy tdOfSeconds deltaInterned tdInit seq).2
  let out := rs.map fun r => encR (fun (p : TdId × Delta) =>
    Json.arr #[toJson (firstIdx rs p.1), encStr (fmtDelta p.2)]) r
  pure (Json.mkObj [("ok", Json.arr out.toArray)])

def runGetattr (j : Json) : Except String Json := do
  let names ← (← field j "names").getArr?
  let tz ← strList j "tz"
  let out ← names.toList.mapM fun n => do
    let s ← cps n
    pure (encR (fun l => Json.arr (l.map encStr).toArray)
      (modGetattr (strOf "zoneinfo") tz (NameObj.ofStr s)))
  pure (Json.mkObj [("ok", Json.arr out.toArray)])

def runDir (j : Json) : Except String Json := do
  let gs ← strList j "globals"
  pure (Json.mkObj [("ok", Json.arr ((modDir gs).map encStr).toArray)])

def runTt (j : Json) : Except String Json := do
  let u ← (← field j "u").getInt?
  let d ← (← field j "d").getInt?
  let n ← getCps j "n"
  let r : ZPy Str := match tdOfSeconds u, tdOfSeconds d with
    | .error e, _ => .error e
    | .ok _, .error e => .error e
    | .ok du, .ok dd => ttReprPy (strOf "_ttinfo") (.ok (fmtDelta du)) (.ok (fmtDelta dd)) (.ok n)
  pure (Json.mkObj [("ok", encR encStr r)])

/-- Weak references created in order: `"b"` without a callback, `"c"`/`"e"` with a callback that
logs its index and, for `"e"`, raises `ValueError("cb")`. `weakref.ref` puts a callback-less
reference at the head of the list and each reference with a callback after it
(`insert_head`/`insert_after`, Objects/weakrefobject.c), so callback references sit in reverse
order of creation. The key's finaliser logs 1000 when `zoneinfo_clear` drops it. -/
def runDl (j : Json) : Except String Json := do
  let ks ← (← field j "cbs").getArr?
  let ks ← ks.toList.mapM (·.getStr?)
  let refs : List (ZWRef (List Nat)) := (ks.zipIdx.filterMap fun (k, i) =>
    match k with
    | "c" => some (ZWRef.cb (fun w => (w ++ [i], none)))
    | "e" => some (ZWRef.cb (fun w => (w ++ [i], some (valErr "cb"))))
    | _ => none).reverse
  let basics : List (ZWRef (List Nat)) := if ks.contains "b" then [.basic] else []
  let (log, es) := zoneinfoDealloc ⟨fun w => w ++ [1000]⟩ (basics ++ refs) []
  pure (Json.mkObj [("ok", Json.arr #[toJson log,
    Json.arr (es.map fun e => match e with | .exc x => toJson (x.mro.headD "") | .fuel => toJson "fuel").toArray])])

/-- `str()` of an exact `int` under the default `sys.set_int_max_str_digits` limit of 4300
(checked on 3.15.2 against 10**4300 - 1, 10**4300, -(10**4300) and 10**5000). -/
def intStrLim (n : Int) : ZPy Str :=
  let d := toString n.natAbs
  if d.length > 4300 then
    .error (valErr "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit")
  else .ok (strOf (toString n))

/-- Python's `hex(n)`, back to an `Int`. -/
def parseHex (s : String) : Except String Int := do
  let (neg, body) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  unless body.startsWith "0x" do throw s!"bad hex {s}"
  let digs := (body.drop 2).toString.toList
  let v ← digs.foldlM (fun (acc : Nat) c => do
    let d ← if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else throw s!"bad hex digit {c}"
    pure (acc * 16 + d)) 0
  pure (if neg then -(v : Int) else v)

/-- A method outcome of the generated class (`gen_ret`). `self` is a `str` (its value) for a
`str` subclass instance, else a non-`str` of the class's own type. -/
def getRet (j : Json) (selfStr : Option Str) : Except String (ZPy Ret) := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "s" => pure (.ok (.str (← cps (a.getD 1 .null))))
  | "sub" => pure (.ok (.str (← cps (a.getD 1 .null))))
  | "x" =>
    let k ← (a.getD 1 .null).getStr?
    let ty ← cps (a.getD 2 .null)
    match k, selfStr with
    | "self", some v => pure (.ok (.str v))
    | _, _ => pure (.ok (.non ty))
  | "nc" => pure (.error (typeErr (strOf "'NoneType' object is not callable")))
  | "e" => pure (.error (mkExc (pyMro (← (a.getD 1 .null).getStr?)) (← cps (a.getD 2 .null))))
  | t => throw s!"bad ret {t}"

def getKObj (j : Json) : Except String KObj := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "n" => pure .none
  | "s" => pure (.str (← cps (a.getD 1 .null)))
  | "i" => pure (.int (← parseHex (← (a.getD 1 .null).getStr?)))
  | "o" =>
    let d := a.getD 1 .null
    let base ← (← field d "base").getStr?
    let ty ← getCps d "ty"
    let selfStr : Option Str ← if base == "s" then pure (some (← getCps d "val")) else pure none
    let fa ← (← field d "fmt").getArr?
    let fmt : FmtM ← match ← (fa.getD 0 .null).getStr? with
      | "object" => pure .object
      | "vs" => pure .viaStr
      | _ => pure (.call (← getRet (fa.getD 1 .null) selfStr))
    let sj ← field d "str"
    let str : ZPy Ret ← match sj with
      | .null => match base with
        | "s" => pure (.ok (.str (selfStr.getD [])))
        | "i" => pure ((intStrLim (← (← field d "val").getInt?)).map .str)
        | _ => throw "object base without __str__"
      | _ => getRet sj selfStr
    pure (.obj ⟨ty, base == "s", fmt, str, .ok (SV.exact (strOf "r"))⟩)
  | t => throw s!"bad key {t}"

/-- `str(z)` of a pure-Python zone (`from_file(f, key=k)`, or `no_cache(k)` for a `str`
subclass key), `repr(self)` being `reprPy` of the base class with the file's repr. -/
def runStr (j : Json) : Except String Json := do
  let key ← getKObj (← field j "key")
  let fr : Option SV := some (SV.exact (← getCps j "frepr"))
  let cls : Cls := ⟨SV.exact (strOf "ZoneInfo"), strOf "ZoneInfo", some (.str (strOf "zoneinfo"))⟩
  let rp := reprPy (objOps intStrLim) cls key fr
  let r := strPyObj intStrLim key rp
  pure (Json.mkObj [("ok", encR (fun so => encStr (match so with
    | .key (.str t) => t
    | .key _ => []
    | .other t => t)) r)])

def runInst (fn : String) (j : Json) : Except String Json :=
  match fn with
  | "zi_inst_str" => runStr j
  | "zi_inst_rs" => runRS j
  | "zi_inst_red" => runRed j
  | "zi_inst_unp" => runUnp j
  | "zi_inst_ff" => runFF j
  | "zi_inst_td" => runTd j
  | "zi_inst_getattr" => runGetattr j
  | "zi_inst_dir" => runDir j
  | "zi_inst_tt" => runTt j
  | "zi_inst_dl" => runDl j
  | _ => throw s!"unknown zoneinfo instance case {fn}"

end PyLean.Datetime.Zone.Inst
