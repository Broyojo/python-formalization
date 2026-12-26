import PyLean.UnicodeObj.FormatFloatImpl
import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.FormatSpec
import PyLean.UnicodeObj.FormatNumber
import PyLean.UnicodeObj.FormatLocale
import PyLean.UnicodeObj.FormatPercent
import PyLean.UnicodeObj.FormatStr
import PyLean.UnicodeObj.FormatStrIter
import PyLean.UnicodeObj.ObjectWriter
import PyLean.UnicodeObj.ObjectFromFormat
import PyLean.UnicodeObj.ObjectIter
import PyLean.UnicodeObj.ObjectIntern
import PyLean.UnicodeObj.ObjectJoin

/-! Difftest handler for the formatting slice (`fn` names start with `fmt_`). -/

namespace PyLean.UnicodeObj.FormatDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch

/-- An int sent as a hex string, because `json` refuses ints over 4300 digits. -/
def getHexInt (j : Json) (key : String) : Except String Int := do
  let s ← getStr j key
  let (neg, body) := if s.startsWith "-" then (true, s.drop 1) else (false, s.toSlice)
  let v := body.toString.foldl (fun acc c =>
    acc * 16 + (if c ≤ '9' then c.toNat - 48 else c.toNat - 87)) 0
  return if neg then -(v : Int) else v

/-- An exception raised by a callback: `{"exc": cls, "msg": str(e)}`. -/
def getPctExc (j : Json) : Except String PyExc := do
  let m ← getStr j "msg"
  match ← getStr j "exc" with
  | "TypeError" => return .typeError m
  | "ValueError" => return .valueError m
  | "KeyError" => return .keyError m
  | "OverflowError" => return .overflowError m
  | "IndexError" => return .indexError m
  | c => return .named c m

/-- What a method returns: `{"raise": exc}` or `{"ret": {...}}`. -/
def getRet (j : Json) : Except String (Py FRet) := do
  match j.getObjVal? "raise" with
  | .ok e => return .error (← getPctExc e)
  | .error _ =>
    let r ← field j "ret"
    match ← getStr r "t" with
    | "str" => return .ok (.str (← getSeq r "s"))
    | "int" => return .ok (.int (← getHexInt r "v"))
    | "intsub" => return .ok (.intSub (← getHexInt r "v") (← getStr r "n"))
    | "float" => return .ok (.float (Binary64.F64.ofBits (← getHexInt r "v").toNat))
    | _ => return .ok (.other (← getStr r "n"))

def getOptRet (j : Json) (key : String) : Except String (Option (Py FRet)) :=
  match j.getObjVal? key with
  | .ok .null | .error _ => .ok none
  | .ok v => some <$> getRet v

mutual
/-- The items of a `dict`: `[[key, obj], ...]`. -/
partial def getDictItems (j : Json) : Except String (List (Str × FObj)) := do
  let arr ← (← field j "items").getArr?
  arr.toList.mapM fun e => do
    let pair ← e.getArr?
    let k ← (pair[0]!).getArr?
    return (← k.toList.mapM (·.getNat?), ← getObj pair[1]!)

/-- An object of `%`: a `dict` (`{"t": "dict", "items": [[key, obj], ...]}`) as an item or a value is
`FObj.mapping` by its `repr`, as `FArgs.self` makes it. -/
partial def getObj (j : Json) : Except String FObj := do
  match ← getStr j "t" with
  | "dict" =>
    let items ← getDictItems j
    return match dictRepr items with
      | .ok s => .mapping s none
      | .error e => .mapping [] (some e)
  | "int" => return .int (← getHexInt j "v")
  | "bool" => return .bool (← getBool j "v")
  | "float" => return .float (Binary64.F64.ofBits (← getHexInt j "v").toNat)
  | "str" => return .str (← getSeq j "s")
  | "none" => return .none
  | "obj" =>
    let b ← field j "base"
    let base : FBase ← match ← getStr b "k" with
      | "int" => pure (.int (← getHexInt b "v"))
      | "float" => pure (.float (Binary64.F64.ofBits (← getHexInt b "v").toNat))
      | "str" => pure (.str (← getSeq b "s"))
      | _ => pure .object
    let name ← getStr j "name"
    let module := (j.getObjValAs? String "mod").toOption.getD "__main__"
    let qualname := (j.getObjValAs? String "q").toOption.getD name
    return .obj { name := name, module := module, qualname := qualname, base := base, str := ← getOptRet j "str",
                  repr := ← getOptRet j "repr", index := ← getOptRet j "index",
                  int := ← getOptRet j "int", float := ← getOptRet j "float" }
  | t => throw s!"bad obj {t}"
end

def getArgs (j : Json) : Except String FArgs := do
  match ← getStr j "k" with
  | "tuple" =>
    let arr ← (← field j "items").getArr?
    return .tuple (← arr.toList.mapM getObj)
  | "tuplesub" =>
    let arr ← (← field j "items").getArr?
    return .tupleSub (← getStr j "name") (← arr.toList.mapM getObj)
  | "dict" =>
    let arr ← (← field j "items").getArr?
    return .dict (← arr.toList.mapM fun e => do
      let pair ← e.getArr?
      let k ← (pair[0]!).getArr?
      return (← k.toList.mapM (·.getNat?), ← getObj pair[1]!))
  | "mapping" =>
    let arr ← (← field j "items").getArr?
    let items ← arr.toList.mapM fun e => do
      let pair ← e.getArr?
      let k ← (pair[0]!).getArr?
      let r := pair[1]!
      let v : Py FObj ← match r.getObjVal? "raise" with
        | .ok ex => pure (.error (← getPctExc ex))
        | .error _ => pure (.ok (← getObj (← field r "ok")))
      return ((← k.toList.mapM (·.getNat?)), v)
    let missing ← match j.getObjVal? "missing" with
      | .ok .null | .error _ => pure none
      | .ok ex => some <$> getPctExc ex
    return .mapping (← getObj (← field j "self")) { items := items, missing := missing }
  | _ =>
    -- A `dict` given as the whole args is `.dict` (the encoding invariant `FArgs.noLoneDict`).
    let it ← field j "item"
    if (← getStr it "t") == "dict" then return .dict (← getDictItems it)
    return .single (← getObj it)

mutual
  /-- An object of `str.format`. -/
  partial def getG (j : Json) : Except String GObj := do
    match ← getStr j "t" with
    | "int" => return .int (← getHexInt j "v")
    | "bool" => return .bool (← getBool j "v")
    | "float" => return .float (Binary64.F64.ofBits (← getHexInt j "v").toNat)
    | "complex" =>
      return .complex (Binary64.F64.ofBits (← getHexInt j "re").toNat)
        (Binary64.F64.ofBits (← getHexInt j "im").toNat)
    | "str" => return .str (← getSeq j "s")
    | "none" => return .none
    | "tuple" => return .tuple (← (← (← field j "items").getArr?).toList.mapM getG)
    | "dict" =>
      return .dict (← (← (← field j "items").getArr?).toList.mapM fun e => do
        let pair ← e.getArr?
        let k ← (pair[0]!).getArr?
        return (← k.toList.mapM (·.getNat?), ← getG pair[1]!))
    | "user" =>
      let fmt ← getR (← field j "fmt")
      let toStr ← getR (← field j "str")
      let toRepr ← getR (← field j "repr")
      let attrs ← (← (← field j "attrs").getArr?).toList.mapM fun e => do
        let pair ← e.getArr?
        let k ← (pair[0]!).getArr?
        return ((← k.toList.mapM (·.getNat?) : List Nat), ← getR pair[1]!)
      let item : Option (GKey → Except PyExc GObj) ←
        match (← field j "item") with
        | .null => pure Option.none
        | v => do
          if (v.getObjValAs? String "k").toOption == some "echo" then
            -- `__getitem__` returns the key's type and value: `int:5`, `str:a`
            pure (some fun k => .ok (.str (match k with
              | .idx n => lit s!"int:{n}"
              | .name s => lit "str:" ++ s)))
          else
            let r ← getR v
            pure (some fun _ => r)
      let self : Str → PyExc := fun name =>
        .named "AttributeError" s!"'U' object has no attribute '{toLeanString name}'"
      -- `"echo": true`: `__getattr__` returns `attr:<name>` for every name
      let echo := (j.getObjValAs? Bool "echo").toOption.getD false
      let name := (j.getObjValAs? String "name").toOption.getD "U"
      let tp : TpN := { name := name, module := (j.getObjValAs? String "mod").toOption.getD "__main__",
                        qualname := (j.getObjValAs? String "q").toOption.getD name }
      return .user tp (fun _ => fmt) toStr toRepr
        (fun name => if echo then .ok (.str (lit "attr:" ++ name))
          else (attrs.lookup name).getD (.error (self name))) item
    | t => throw s!"bad object {t}"

  /-- What a method of a user object does. -/
  partial def getR (j : Json) : Except String (Except PyExc GObj) := do
    match ← getStr j "k" with
    | "raise" => return .error (.valueError "boom")
    | _ => return .ok (← getG (← field j "v"))
end

def getWHandler : String → Except String ErrHandler
  | "strict" => .ok .strict
  | "ignore" => .ok .ignore
  | "replace" => .ok .replace
  | "surrogateescape" => .ok .surrogateescape
  | "backslashreplace" => .ok .backslashreplace
  | "surrogatepass" => .ok .surrogatepass
  | "xmlcharrefreplace" => .ok .xmlcharrefreplace
  | "namereplace" => .ok .namereplace
  | o => .error s!"bad handler {o}"

/-- One operation of a writer script. -/
def getWOp (j : Json) : Except String WOp := do
  match ← getStr j "op" with
  | "char" => return .char (← getNat j "c")
  | "str" => return .str (← getG (← field j "o"))
  | "repr" => return .repr (some (← getG (← field j "o")))
  | "reprnull" => return .repr none
  | "ascii" => return .ascii (← getSeq j "s") (← getInt j "n")
  | "ucs4" => return .ucs4 (← getSeq j "s") (← getInt j "n")
  | "wide" => return .wide (← getSeq j "s") (← getInt j "n")
  | "sub" => return .sub (← getG (← field j "o")) (← getInt j "a") (← getInt j "b")
  | "utf8" => return .utf8 (← getSeq j "s") (← getInt j "n")
  | "decode" =>
    return .decode (← getSeq j "s") (← getInt j "n") (← getWHandler (← getStr j "h"))
      (← (← field j "consumed").getBool?)
  | o => throw s!"bad op {o}"

def getTName (j : Json) : Except String TName := do
  match ← getStr j "k" with
  | "static" => return .static (← getSeq j "s")
  | "heap" =>
    let m ← field j "m"
    let q ← getSeq j "q"
    if m == Json.null then return .heap none q
    else return .heap (some (← getSeq j "m")) q
  | "nomod" => return .heapNoModule (← getSeq j "q")
  | o => throw s!"bad type {o}"

def getCTy : String → Except String CTy
  | "int" => .ok .int
  | "uint" => .ok .uint
  | "long" => .ok .long
  | "ulong" => .ok .ulong
  | "longlong" => .ok .llong
  | "ulonglong" => .ok .ullong
  | "ssize" => .ok .ssize
  | "size" => .ok .size
  | "ptrdiff" => .ok .ptrdiff
  | "intmax" => .ok .intmax
  | "uintmax" => .ok .uintmax
  | o => .error s!"bad C type {o}"

def getVArg (j : Json) : Except String VArg := do
  match ← getStr j "t" with
  | "int" => return .int (← getCTy (← getStr j "c")) (← getInt j "v")
  | "obj" => return .obj (← getG (← field j "o"))
  | "null" => return .nullObj
  | "cstr" => return .cstr (← getSeq j "s")
  | "wstr" => return .wstr (← getSeq j "s")
  | "ptr" => return .ptr (← getNat j "v")
  | "type" => return .type (← getTName (← field j "n"))
  | "inst" => return .inst (← getTName (← field j "n"))
  | o => throw s!"bad arg {o}"

def getISimple (j : Json) : Except String ISimple := do
  match ← getStr j "op" with
  | "next" => return .next
  | "setstate" => return .setstate (← getG (← field j "o"))
  | o => throw s!"bad simple op {o}"

def getIOp (j : Json) : Except String IOp := do
  match ← getStr j "op" with
  | "next" => return .next
  | "len" => return .len
  | "setstate" => return .setstate (← getG (← field j "o"))
  | "reduce" =>
    let pre ← (← (← field j "pre").getArr?).toList.mapM getISimple
    match ← getStr j "r" with
    | "orig" => return .reduce pre (.found 0)
    | "alt" => return .reduce pre (.found 1)
    | "missing" => return .reduce pre .missing
    | "raise" => return .reduce pre (.raises (.valueError "hook"))
    | o => throw s!"bad lookup {o}"
  | o => throw s!"bad op {o}"

def getKOp (j : Json) : Except String KOp := do
  match ← getStr j "op" with
  | "new" => return .newStr (← getSeq j "s")
  | "sub" => return .newSub (← getSeq j "s")
  | "other" => return .newOther
  | "mortal" => return .mortal (← getNat j "h")
  | "immortal" => return .immortal (← getNat j "h")
  | "fromstring" => return .fromString (← getSeq j "s")
  | o => throw s!"bad op {o}"

def getJItem (j : Json) : Except String JItem := do
  match ← getStr j "t" with
  | "exact" => return .exact (← getSeq j "s")
  | "sub" => return .sub (← getSeq j "s")
  | "other" => return .other (← getStr j "n")
  | o => throw s!"bad item {o}"

def getJExc (s : String) : PyExc :=
  if s == "TypeError" then .typeError "boom"
  else if s == "StopIteration" then .stopIteration
  else if s == "TSub" || s == "SSub" then .named s "boom"
  else .valueError "boom"

def getJStep (j : Json) : Except String (Py JItem) := do
  match j.getObjVal? "exc" with
  | .ok e => return .error (getJExc (← e.getStr?))
  | .error _ => return .ok (← getJItem j)

def getJSep (j : Json) : Except String JSep := do
  match ← getStr j "t" with
  | "null" => return .null
  | "str" => return .str (← getSeq j "s")
  | "other" => return .other (← getStr j "n")
  | o => throw s!"bad separator {o}"

def getJSeq (j : Json) : Except String JSeq := do
  match ← getStr j "t" with
  | "array" => return .array (← (← (← field j "items").getArr?).toList.mapM getJItem)
  | "iter" => return .iter (← (← (← field j "steps").getArr?).toList.mapM getJStep)
  | "getiter" => return .getIterFails (getJExc (← getStr j "exc"))
  | "extend" => return .extendFails (getJExc (← getStr j "exc"))
  | o => throw s!"bad sequence {o}"

def kindJson : Kind → Json
  | .ascii => Json.arr #[toJson (1 : Nat), toJson true]
  | .ucs1 => Json.arr #[toJson (1 : Nat), toJson false]
  | .ucs2 => Json.arr #[toJson (2 : Nat), toJson false]
  | .ucs4 => Json.arr #[toJson (4 : Nat), toJson false]

def encIOut : IOut → Json
  | .item none => Json.null
  | .item (some (s, k)) => Json.arr #[toJson s, kindJson k]
  | .len n => toJson n
  | .unit r => encPy (fun (_ : Unit) => Json.null) r
  | .reduced r =>
    encPy (fun (x : IterReduced) => Json.arr #[toJson x.1, toJson x.2.1,
      match x.2.2 with
      | some i => toJson i
      | none => Json.null]) r

def encJOut : JOut → Json
  | .itself => toJson "itself"
  | .fresh t k _ => Json.arr #[toJson t, kindJson k]

def encOptStr : Option Str → Json
  | some s => toJson s
  | none => Json.null

def encIdxStr : Nat ⊕ Str → Json
  | .inl n => Json.mkObj [("i", toJson n)]
  | .inr s => Json.mkObj [("s", toJson s)]

/-- What a subclass's `__str__` (or `__float__`) does, from the case: `null` for the base type's. -/
def getOutcome {α : Type} (j : Json) (key : String) (dflt : Py α) (ok : Json → Except String α)
    (tn : String) : Except String (Py α) := do
  match j.getObjVal? key with
  | .ok .null | .error _ => return dflt
  | .ok o =>
    match ← getStr o "k" with
    | "ok" => return .ok (← ok o)
    | "raise" => return .error (.valueError "boom")
    | "int" => return .error (.typeError s!"{tn}.__float__() must return a float, not int")
    | k => throw s!"bad outcome {k}"

/-- A decoding outcome from the case: `{"ok": [code points]}` or `{"exc": cls, "msg": m}`. -/
def getDecoded (o : Json) : Except String (Py Str) := do
  match o.getObjVal? "ok" with
  | .ok v =>
    let l : List Nat ← (← v.getArr?).toList.mapM (·.getNat?)
    return (.ok l : Py Str)
  | .error _ => return .error (.named (← getStr o "exc") (← getStr o "msg"))

/-- The decoder of one locale, as a lookup of the outcomes the case recorded for the decimal point
and the separator (the only strings `_Py_GetLocaleconvNumeric` decodes). -/
def getDecoder (j : Json) (key : String) (dp ts : List Nat) : Except String (List Nat → Py Str) := do
  let o ← field j key
  let a ← getDecoded (← field o "dp")
  let b ← getDecoded (← field o "ts")
  return fun s => if s == dp then a else if s == ts then b else .error .modelFuel

/-- `localeconv()` and the decoders, from the case (`null` is the C locale). -/
def getEnv (j : Json) : Except String LocaleEnv := do
  match j.getObjVal? "env" with
  | .ok .null | .error _ => return cLocaleEnv
  | .ok e =>
    let dp ← getSeq e "dp"
    let ts ← getSeq e "ts"
    return { decimalPoint := dp, thousandsSep := ts, grouping := ← getSeq e "gr"
             ctypeKnown := true, numericDiffers := ← getBool e "differs"
             decCtype := ← getDecoder e "ctype" dp ts, decNumeric := ← getDecoder e "numeric" dp ts }

/-- `{"ok": {"v": v}}`, or `{"ok": {"exc": cls, "cps": [code points of the message]}}`: JSON strings
have no lone surrogates. -/
def encPyC {α : Type} (enc : α → Json) : PyC α → Json
  | .ok v => Json.mkObj [("ok", Json.mkObj [("v", enc v)])]
  | .error e => Json.mkObj [("ok", Json.mkObj [("exc", toJson e.cls), ("cps", toJson e.msg)])]

/-- `self` of `fmt_float_method`: exact, or a subclass instance (`tn`) with its `__str__` outcome. -/
def getFloatSelf (j : Json) (x : Binary64.F64) : Except String FloatSelf := do
  match (j.getObjVal? "tn" >>= (·.getStr?)).toOption with
  | none => return .exact x
  | some tn => return .sub tn (liftCp (← getOutcome j "str" (floatStr x) (fun o => getSeq o "s") tn)) x

/-- The argument of `fmt_float_method`. -/
def getSpecArg (j : Json) : Except String SpecArg := do
  match ← getStr j "arg" with
  | "str" => return .str (← getSeq j "spec")
  | "none" => return .none
  | "other" => return .other (← getStr j "argtn")
  | k => throw s!"bad argument {k}"

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "fmt_str" =>
    let s ← getSeq j "s"
    let tn := (j.getObjVal? "tn" >>= (·.getStr?)).toOption.getD "str"
    let exact := tn == "str"
    let strObj ← getOutcome j "str" (.ok s) (fun o => getSeq o "s") tn
    return encPy toJson (formatStrAdvancedObj tn exact strObj s (← getSeq j "spec"))
  | "fmt_int" =>
    let v ← getHexInt j "v"
    let name ← getStr j "name"
    let tn := (j.getObjVal? "tn" >>= (·.getStr?)).toOption.getD name
    let exact := tn == "int"
    let base : Py Str := if name == "bool" then .ok (lit (if v == 1 then "True" else "False"))
      else longFormat v 10 false
    let strObj ← getOutcome j "str" base (fun o => getSeq o "s") tn
    let toFloat ← getOutcome j "flt" (pyNumberFloatLong v)
      (fun o => do return Binary64.F64.ofBits (← getHexInt o "x").toNat) tn
    return encPy toJson (formatLongAdvancedObjL (← getEnv j) tn exact strObj toFloat v (← getSeq j "spec"))
  | "fmt_strformat" =>
    let s ← getSeq j "s"
    let args ← (← (← field j "args").getArr?).toList.mapM getG
    let kwItems ← (← (← field j "kw").getArr?).toList.mapM fun e => do
      let pair ← e.getArr?
      let k ← (pair[0]!).getArr?
      return ((← k.toList.mapM (·.getNat?) : List Nat), ← getG pair[1]!)
    let kw : Option KwMap := if kwItems.isEmpty then none else some (dictKw kwItems)
    return encPy toJson (doStringFormat s args kw)
  | "fmt_format_map" =>
    let s ← getSeq j "s"
    let script ← (← (← field j "map").getArr?).toList.mapM getR
    -- the n-th lookup gets the n-th answer, and past the end the key is missing
    let m : KwMap := fun hist =>
      (script[hist.length - 1]?).getD (.error (.keyError (toLeanString (unicodeRepr (hist.getLastD [])))))
    return encPy toJson (doStringFormatMap s m)
  | "fmt_parser" =>
    let s ← getSeq j "s"
    return encPy (fun (items : List ParserItem) => Json.arr (items.map fun (l, n, sp, c) =>
      Json.arr #[toJson l, encOptStr n, encOptStr sp, encOptStr c]).toArray)
      (formatterParserObj (if (← getBool j "bad") then .int 1 else .str s))
  | "fmt_fieldsplit" =>
    let s ← getSeq j "s"
    return encPy (fun (r : (Nat ⊕ Str) × List (Bool × (Nat ⊕ Str))) =>
      Json.arr #[encIdxStr r.1, Json.arr (r.2.map fun (b, v) => Json.arr #[toJson b, encIdxStr v]).toArray])
      (formatterFieldNameSplitObj (if (← getBool j "bad") then .int 1 else .str s))
  | "fmt_format_map2" =>
    let s ← getSeq j "s"
    let m : KwMap ← match ← getStr j "kind" with
      | "dictsub" =>
        let items ← (← (← field j "items").getArr?).toList.mapM fun e => do
          let pair ← e.getArr?
          let k ← (pair[0]!).getArr?
          return ((← k.toList.mapM (·.getNat?) : List Nat), ← getG pair[1]!)
        let missing : Option (Except PyExc GObj) ← match ← field j "missing" with
          | .null => pure Option.none
          | v => some <$> getR v
        pure fun hist =>
          let key := hist.getLastD []
          match items.lookup key with
          | some x => .ok x
          | Option.none =>
            match missing with
            | some r => r
            | Option.none => .error (.keyError (toLeanString (unicodeRepr key)))
      | "int" => pure fun _ => .error (.typeError "'int' object is not subscriptable")
      | _ => pure fun _ => .error (.typeError "'NoneType' object is not subscriptable")
    return encPy toJson (doStringFormatMap s m)
  | "fmt_parser_next" =>
    let sv ← getSeq j "s"
    let o : GObj := if (← getBool j "bad") then .int 1 else .str sv
    let encItem : Option ParserItem → Json
      | Option.none => Json.null
      | some (l, n, sp, c) => Json.arr #[toJson l, encOptStr n, encOptStr sp, encOptStr c]
    let n ← getNat j "n"
    return encPy (fun (it : List Nat) =>
      Json.arr ((iterSteps formatteriterNext n it).map (encPy encItem)).toArray)
      (formatterParserC o)
  | "fmt_fieldsplit_next" =>
    let sv ← getSeq j "s"
    let o : GObj := if (← getBool j "bad") then .int 1 else .str sv
    let encStep : Option (Bool × (Nat ⊕ Str)) → Json
      | Option.none => Json.null
      | some (b, v) => Json.arr #[toJson b, encIdxStr v]
    let n ← getNat j "n"
    return encPy (fun (r : (Nat ⊕ Str) × Str) =>
      Json.arr #[encIdxStr r.1,
        Json.arr ((iterSteps fieldnameiterNext n r.2).map (encPy encStep)).toArray])
      (formatterFieldNameSplitC o)
  | "fmt_writer" =>
    let ops ← (← (← field j "ops").getArr?).toList.mapM getWOp
    return encPy (fun (w0 : UWriter) =>
      let (w, trace) := runOps w0 ops
      let (text, kind) := w.finish
      let step (r : Py Nat) : Json := Json.arr #[encPy (fun (_ : Nat) => Json.null) r,
        toJson (consumedOut r)]
      Json.arr #[Json.arr (trace.map step).toArray, toJson text, kindJson kind])
      (writerCreate (← getInt j "n"))
  | "fmt_join" =>
    return encPy encJOut (pyUnicodeJoin (← getJSep (← field j "sep")) (← getJSeq (← field j "seq")))
  | "fmt_intern" =>
    let ops ← (← (← field j "ops").getArr?).toList.mapM getKOp
    let statics ← (← (← field j "statics").getArr?).toList.mapM fun x => do
      return (← (← x.getArr?).toList.mapM (·.getNat?))
    let (W, hs, rs) := runKOps (startWorld statics) [] ops
    -- For each handle: the first handle that is the same object, and the two flags.
    let show1 (h : ObjId) : Json :=
      let o := W.objs h
      Json.arr #[toJson (hs.findIdx (· == h)), toJson (o.state != .none), toJson o.immortal]
    return encPy (fun (x : Json) => x)
      (.ok (Json.arr #[Json.arr (rs.map (encPy (fun (_ : Unit) => Json.null))).toArray,
        Json.arr (hs.map show1).toArray]))
  | "fmt_unicode_char" =>
    return encPy (fun (r : Str × Kind) => Json.arr #[toJson r.1, toJson r.2.width, toJson (r.2 == .ascii)])
      (unicodeCharChecked (← getNat j "ch"))
  | "fmt_iter" =>
    let ops ← (← (← field j "ops").getArr?).toList.mapM getIOp
    let it0 := unicodeIter (← getSeq j "s") (← (← field j "exact").getBool?)
    let (_, out) := runIOps it0 ops
    let name := if it0.asciiType then "str_ascii_iterator" else "str_iterator"
    return encPy (fun (x : Json) => x)
      (.ok (Json.arr #[toJson name, Json.arr (out.map encIOut).toArray]))
  | "fmt_fromformat" =>
    let args ← (← (← field j "args").getArr?).toList.mapM getVArg
    return encPy (fun (r : Str × Kind) => Json.arr #[toJson r.1, kindJson r.2])
      (pyUnicodeFromFormat (← getSeq j "fmt") args)
  | "fmt_writerformat" =>
    let args ← (← (← field j "args").getArr?).toList.mapM getVArg
    let pre ← (← (← field j "pre").getArr?).toList.mapM getWOp
    let post ← (← (← field j "post").getArr?).toList.mapM getWOp
    let (w1, _) := runOps {} pre
    let (w2, r) := writerFormat w1 (← getSeq j "fmt") args
    let (w3, _) := runOps w2 post
    let (text, kind) := w3.finish
    return encPy (fun (x : Json) => x)
      (.ok (Json.arr #[encPy (fun (_ : Unit) => Json.null) r, toJson text, kindJson kind]))
  | "fmt_percent" | "fmt_percent_obj" =>
    let args ← getArgs (← field j "args")
    if h : args.noLoneDict = true then
      return encPy toJson (pyUnicodeFormat (← getSeq j "fmt") args h)
    else throw "a dict as args must be encoded as dict"
  | "fmt_float" =>
    let x := Binary64.F64.ofBits (← getHexInt j "x").toNat
    let tn := (j.getObjVal? "tn" >>= (·.getStr?)).toOption.getD "float"
    let strObj ← getOutcome j "str" (floatStr x) (fun o => getSeq o "s") tn
    return encPy toJson (formatFloatAdvancedObjL (← getEnv j) tn strObj x (← getSeq j "spec"))
  | "fmt_float_method" =>
    let x := Binary64.F64.ofBits (← getHexInt j "x").toNat
    let self ← getFloatSelf j x
    let arg ← getSpecArg j
    return encPyC toJson (float___format__ (← getEnv j) self arg)
  | "fmt_complex" =>
    let re := Binary64.F64.ofBits (← getHexInt j "re").toNat
    let im := Binary64.F64.ofBits (← getHexInt j "im").toNat
    let tn := (j.getObjVal? "tn" >>= (·.getStr?)).toOption.getD "complex"
    let strObj ← getOutcome j "str" (complexStr re im) (fun o => getSeq o "s") tn
    return encPy toJson (formatComplexAdvancedObjL (← getEnv j) tn strObj re im (← getSeq j "spec"))
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "fmt_" then some (run fn j) else none

end PyLean.UnicodeObj.FormatDiff
