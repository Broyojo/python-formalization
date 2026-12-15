import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.FormatDiff
import PyLean.TextLibs.StringModCap
import PyLean.TextLibs.StringModFmt

/-! Difftest handler for `string.*` cases: `Lib/string/__init__.py` (capwords, Template, Formatter).
See the `StringArea` docstring in difftest/textlibs_diff.py for the encodings. -/

namespace PyLean.TextLibs.StringMod

open Lean PyLean PyLean.Diff PyLean.StrSearch

def getExc (j : Json) : Except String PyExc := do
  let c ← getStr j "c"
  let m ← getStr j "m"
  match c with
  | "ValueError" => return .valueError m
  | "KeyError" => return .keyError m
  | "TypeError" => return .typeError m
  | "IndexError" => return .indexError m
  | o => return .named o m

def getOptSeqJ (j : Json) : Except String (Option Str) :=
  match j with
  | .null => .ok none
  | v => do return some (← (← v.getArr?).toList.mapM (·.getNat?))

def seqOf (j : Json) : Except String Str := do (← j.getArr?).toList.mapM (·.getNat?)

/-! ## capwords -/

def getCItem (j : Json) : Except String CItem := do
  match j.getObjVal? "o" with
  | .ok v => return .other (← v.getStr?)
  | .error _ => return .str (← getSeq j "s")

def runCap (j : Json) : Except String Json := do
  let sep ← getOptSeqJ (← field j "sep")
  let s : CapS ← match j.getObjVal? "obj" with
    | .ok o => do
      let r : Py (List CItem) ← match o.getObjVal? "raise" with
        | .ok e => pure (.error (← getExc e))
        | .error _ => do
          let items ← (← (← field o "items").getArr?).toList.mapM getCItem
          pure (.ok items)
      pure (.obj fun _ => r)
    | .error _ => pure (.str (← getSeq j "s"))
  return encPy toJson (capwords s sep)

/-! ## Template -/

/-- A mapping value: a `str`, an int, or an object whose `str()` raises. -/
inductive TV where
  | str (s : Str)
  | int (v : Int)
  | raise (e : PyExc)

def strTV : TV → Py Str
  | .str s => .ok s
  | .int v => .ok ((toString v).toList.map Char.toNat)
  | .raise e => .error e

def getTV (j : Json) : Except String TV := do
  match ← getStr j "t" with
  | "str" => return .str (← getSeq j "s")
  | "int" => return .int (← getInt j "v")
  | _ => return .raise (← getExc (← field j "e"))

def getResp (j : Json) : Except String (Py TV) := do
  match j.getObjVal? "raise" with
  | .ok e => return .error (← getExc e)
  | .error _ => return .ok (← getTV (← field j "v"))

def getMapping (j : Json) : Except String (MapArg TV) := do
  match j with
  | .null => return .sentinel
  | _ =>
    let table ← (← (← field j "items").getArr?).toList.mapM fun e => do
      let pair ← e.getArr?
      return (← seqOf pair[0]!, ← getResp pair[1]!)
    return .given fun k => (table.lookup k).getD (.error (keyErr k))

def getGroup (j : Json) : Except String (Py (Option Str)) := do
  match j with
  | .null => return .ok none
  | .str _ => return .error (.indexError "no such group")
  | v => return .ok (some (← seqOf v))

def getMatch (j : Json) : Except String TMatch := do
  return { escaped := ← getGroup (← field j "esc"), named := ← getGroup (← field j "named"),
           braced := ← getGroup (← field j "braced"), invalid := ← getGroup (← field j "invalid"),
           invStart := ← getNat j "inv", whole := ← getSeq j "whole",
           start := ← getNat j "start", stop := ← getNat j "stop" }

def getTObj (j : Json) : Except String TObj := do
  match j.getObjVal? "to" with
  | .ok v => return .other (← v.getStr?)
  | .error _ =>
    match j.getObjVal? "tb" with
    | .ok _ => return .bytes
    | .error _ => return .str (← getSeq j "t")

/-- The pattern and the delimiter: the default class, or a subclass whose matches the case
carries (found by the real `re`). -/
def getPat (j : Json) : Except String (Pat × Str) := do
  match ← field j "pat" with
  | .str _ => return (patD, [36])
  | p =>
    let delim ← getSeq p "delim"
    let ms ← (← (← field p "matches").getArr?).toList.mapM getMatch
    let err : Option PyExc ← match p.getObjVal? "scanerr" with
      | .ok .null | .error _ => pure none
      | .ok e => pure (some (← getExc e))
    return ({ scan := fun t =>
      match err, t with
      | some e, _ => .error e
      | none, .str s => .ok (s, ms)
      | none, _ => .error (.typeError "bad template") }, delim)

def runTpl (fn : String) (j : Json) : Except String Json := do
  let (pat, delim) ← getPat j
  let self := tInit (← getTObj (← field j "tmpl"))
  let mapping ← getMapping (← field j "map")
  let kws ← (← (← field j "kws").getArr?).toList.mapM fun e => do
    let pair ← e.getArr?
    return (← seqOf pair[0]!, ← getTV pair[1]!)
  match fn with
  | "string.tsub" =>
    -- `noinv`: a subclass whose `_invalid` returns None.
    match j.getObjVal? "noinv" with
    | .ok (.bool true) =>
      return encPy toJson (substituteH pat strTV delim (fun _ _ => .ok ()) self mapping kws)
    | _ => return encPy toJson (substitute pat strTV delim self mapping kws)
  | "string.tsafe" => return encPy toJson (safeSubstitute pat strTV delim self mapping kws)
  | "string.tvalid" => return encPy toJson (isValid pat self)
  | _ => return encPy toJson (getIdentifiers pat self)

/-! ## The class -/

/-- What `re.compile` returns here: the arguments it got, or (`none`) the original
`re.Pattern` of the class. -/
abbrev CP := Option (PSrc × Nat)

def encPSrc : PSrc → Json
  | .str s => Json.mkObj [("str", toJson s)]
  | .other tp => Json.mkObj [("other", toJson tp)]

def encCP : CP → Json
  | none => toJson "orig"
  | some (src, fl) => Json.arr #[encPSrc src, toJson fl]

def encState (c : TCls CP) : Json :=
  let pat : Json := match c.pattern with
    | .sentinel => toJson "sentinel"
    | .compiled p => Json.mkObj [("compiled", encCP p)]
    | .src o => Json.mkObj [("src", encPSrc o)]
  Json.arr #[pat, match c.flags with | some f => toJson f | none => Json.null]

def getCls (j : Json) : Except String (TCls CP) := do
  let pat : PatAttr CP ← match ← field j "pattern" with
    | .str "sentinel" => pure .sentinel
    | .str "compiled" => pure (.compiled none)
    | p => match p.getObjVal? "other" with
      | .ok v => do pure (.src (.other (← v.getStr?)))
      | .error _ => do pure (.src (.str (← getSeq p "src")))
  let flags ← match ← field j "flags" with
    | .null => pure none
    | v => some <$> v.getNat?
  return { pattern := pat, delimiter := ← getSeq j "delim", idpattern := ← getSeq j "id",
           braceidpattern := ← getOptSeqJ (← field j "bid"), flags := flags }

def getRc (j : Json) : Except String (PSrc → Nat → Py CP) := do
  match ← field j "rcerr" with
  | .null => return fun src fl => .ok (some (src, fl))
  | e => let ex ← getExc e; return fun _ _ => .error ex

def encGet : GetRes CP → Json
  | .descr => toJson "descr"
  | .pat p => encCP p

/-- Every class case answers `{"ok": [result, class state after the call]}`. -/
def runCls (fn : String) (j : Json) : Except String Json := do
  let rc ← getRc j
  let out : Json ← match fn with
    | "string.tcompile" =>
      let (r, c) := compilePattern rc (← getCls (← field j "cls"))
      pure (Json.arr #[encPy encCP r, encState c])
    | "string.tget" =>
      let cls ← match ← field j "cls" with
        | .null => pure none
        | cj => some <$> getCls cj
      let (r, c) := tpGet (compilePattern rc) cls
      pure (Json.arr #[encPy encGet r, match c with | some c => encState c | none => Json.null])
    | _ =>
      let sup : Py Unit ← match ← field j "super" with
        | .null => pure (.ok ())
        | e => do pure (.error (← getExc e))
      let (r, c) := initSubclass sup (compilePattern rc) (← getCls (← field j "cls"))
      pure (Json.arr #[encPy (fun (_ : Unit) => Json.null) r, encState c])
  return Json.mkObj [("ok", out)]

/-! ## Formatter -/

open PyLean.UnicodeObj (GObj GKey reprG strG asciiG pyObjectFormat getattrG getitemG reprFuel)

/-- `obj[key]` for the objects of the difftest (keys an int at least 0, or a str). -/
def getitemF (o : GObj) : FKey → Py GObj
  | .int i => if i ≥ 0 then getitemG o (.idx i.toNat) else .error (.indexError "negative")
  | .str s => getitemG o (.name s)

def fbG : FB GObj where
  str := strG reprFuel
  repr := reprG reprFuel
  ascii := asciiG reprFuel
  format := pyObjectFormat
  getattr := getattrG
  getitem := getitemF
  ofStr := .str
  tuple := .tuple
  dict := .dict

def keyText : FKey → String
  | .int i => toString i
  | .str s => UnicodeObj.toLeanString s

def getItemJ (j : Json) : Except String Item := do
  let a ← j.getArr?
  return (← seqOf a[0]!, ← getOptSeqJ a[1]!, ← getOptSeqJ a[2]!, ← getOptSeqJ a[3]!)

def getFS (j : Json) : Except String FS := do
  match j.getObjVal? "bad" with
  | .ok v => return .other (← v.getStr?)
  | .error _ =>
    match j.getObjVal? "none" with
    | .ok _ => return .none
    | .error _ => return .str (← getSeq j "s")

/-- The overrides of a `Formatter` subclass the case asks for. -/
def mkSelf (j : Json) (args : List GObj) : Except String (FSelf GObj) := do
  let ov ← (← (← field j "ov").getArr?).toList.mapM (·.getStr?)
  let parse : FS → Py PRun ← match j.getObjVal? "parse" with
    | .ok .null | .error _ => pure fParse
    | .ok p => do
      let items ← (← p.getArr?).toList.mapM getItemJ
      let stop ← match ← field j "pstop" with
        | .null => pure none
        | e => some <$> getExc e
      pure fun _ => .ok ⟨items, stop⟩
  let base : FSelf GObj :=
    { baseDefault fbG with
      parse := parse
      getValue := if ov.contains "gv" then (fun k a kw => match k with
          | .int i => if i ≥ args.length then .ok (.str [68]) else fGetValue fbG k a kw
          | _ => fGetValue fbG k a kw)
        else fGetValue fbG
      convertField := if ov.contains "cf" then
          (fun v c => fConvertField fbG v (if c = some [120] then none else c))
        else fConvertField fbG
      formatField := if ov.contains "ff" then
          (fun v s => do return [60] ++ (← fbG.format v s) ++ [62])
        else fFormatField fbG
      checkUnused := if ov.contains "cu" then
          (fun used _ _ => .error (.valueError (",".intercalate
            ((used.map keyText).mergeSort (fun a b => decide (a ≤ b))))))
        else fCheckUnused }
  return buildSelf fbG base

def encObj (o : GObj) : Json :=
  Json.arr #[toJson o.tpName, match o with
    | .user .. => Json.null
    | _ => match reprG reprFuel o with
      | .ok s => toJson s
      | .error _ => Json.null]

def encKey : FKey → Json
  | .int i => Json.mkObj [("i", toJson i)]
  | .str s => Json.mkObj [("s", toJson s)]

def runFmt (fn : String) (j : Json) : Except String Json := do
  let args ← (← (← field j "args").getArr?).toList.mapM UnicodeObj.FormatDiff.getG
  let kwargs ← (← (← field j "kw").getArr?).toList.mapM fun e => do
    let pair ← e.getArr?
    return (← seqOf pair[0]!, ← UnicodeObj.FormatDiff.getG pair[1]!)
  let self ← mkSelf j args
  match fn with
  | "string.fvformat" =>
    return encPy toJson (self.vformat (← getFS (← field j "fs")) (.tuple args) (.dict kwargs))
  | "string.fformat" =>
    -- `f.format(*pos, **kw)`: pos is the format string then args, or (`nofs`) args alone.
    let fsObj : GObj := match ← getFS (← field j "fs") with
      | .str s => .str s
      | .none => .none
      | .other _ => .int 5
    let pos := match j.getObjVal? "nofs" with
      | .ok (.bool true) => args
      | _ => fsObj :: args
    let fsOf : GObj → FS := fun o => match o with
      | .str s => .str s
      | .none => .none
      | o => .other o.tpName
    return encPy toJson (fFormatCall fbG self fsOf pos kwargs)
  | "string.fparselazy" =>
    -- Iterate `self.parse(fs)` by hand: the items yielded, then the exception that stopped it.
    let r : Py PRun := fParse (← getFS (← field j "fs"))
    return encPy (fun (run : PRun) => Json.arr #[Json.arr (run.items.map fun (l, n, sp, c) =>
      Json.arr #[toJson l, UnicodeObj.FormatDiff.encOptStr n, UnicodeObj.FormatDiff.encOptStr sp,
        UnicodeObj.FormatDiff.encOptStr c]).toArray,
      match run.stop with
      | none => Json.null
      | some e => Json.arr #[toJson e.className, toJson e.message]]) r
  | "string.fparse" =>
    let fs ← getFS (← field j "fs")
    let r : Py (List Item) := do
      let run ← fParse fs
      match run.stop with
      | some e => .error e
      | none => .ok run.items
    return encPy (fun (items : List Item) => Json.arr (items.map fun (l, n, sp, c) =>
      Json.arr #[toJson l, UnicodeObj.FormatDiff.encOptStr n, UnicodeObj.FormatDiff.encOptStr sp,
        UnicodeObj.FormatDiff.encOptStr c]).toArray) r
  | "string.fgetfield" =>
    return encPy (fun (r : GObj × FKey) => Json.arr #[encObj r.1, encKey r.2])
      (self.getField (← getSeq j "name") (.tuple args) (.dict kwargs))
  | _ =>
    let o ← UnicodeObj.FormatDiff.getG (← field j "obj")
    return encPy encObj (self.convertField o (← getOptSeqJ (← field j "conv")))

def run (fn : String) (j : Json) : Except String Json :=
  if fn == "string.capwords" then runCap j
  else if fn == "string.tsub" || fn == "string.tsafe" || fn == "string.tvalid" || fn == "string.tids" then
    runTpl fn j
  else if fn == "string.tcompile" || fn == "string.tget" || fn == "string.tinitsub" then runCls fn j
  else runFmt fn j

end PyLean.TextLibs.StringMod
