import PyLean.DiffCore
import PyLean.CoreLibs.GettextMod.PluralRows
import PyLean.CoreLibs.GettextMod.MoRows
import PyLean.CoreLibs.GettextMod.LocaleRows

/-! Difftest of Lib/gettext.py, difftest/corelibs_gettext_diff.py. A value is null, an int, a str or `{"o": k}`; an exception on a tape is `{"e": k}`. -/

namespace PyLean.CoreLibs.GettextMod

open Lean PyLean PyLean.Diff
open Tape (Val)
open PyLean.CoreLibs.Functools.Eff (EM)

def decVal (j : Json) : Except String Val := match j with
  | .null => .ok .none
  | .str s => .ok (.str s)
  | .obj _ => do return .obj (← fromJson? (← field j "o"))
  | j => do return .int (← fromJson? j)
def decEv (j : Json) : Except String (Except Nat Val) := match j.getObjVal? "e" with
  | .ok k => do return .error (← fromJson? k)
  | .error _ => do return .ok (← decVal j)
def showV : Val → Json
  | .none => .null | .int n => toJson n | .str s => .str s | .obj k => Json.mkObj [("o", toJson k)]
def outcome {α : Type} (sh : α → Json) : Py α → Json
  | .ok a => sh a
  | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]
def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM fromJson?
def strJ (s : Str) : Json := .str (ofStr s)

/-- `\w` for the characters of the test. -/
def testWord (c : Nat) : Bool := asciiWord c || c = 233 || c = 1637

partial def decEx (j : Json) : Except String Ex := match j with
  | .str _ => .ok .n
  | .num _ => do return .num (← fromJson? j)
  | _ => do match (← j.getArr?).toList with
    | [.str "p", a] => return .paren (← decEx a)
    | [.str "!", a] => return .not (← decEx a)
    | [.str "?", c, a, b] => return .cond (← decEx c) (← decEx a) (← decEx b)
    | [.str o, a, b] => match [Op.or, .and, .eq, .ne, .lt, .gt, .le, .ge, .add, .sub, .mul, .div, .mod].find? (fun p => ofStr p.text = o) with
      | some p => return .bin p (← decEx a) (← decEx b)
      | none => .error "op"
    | _ => .error "ex"

/-- `s.strip()` and `s.lower()` for ASCII. -/
def isSpace (c : Nat) : Bool := (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 32)
def testStrip (s : Str) : Str := ((s.dropWhile isSpace).reverse.dropWhile isSpace).reverse
def testLower (s : Str) : Str := s.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- The codecs of the test: ASCII, latin-1 and any other name; `utf-8` for ASCII bytes only. -/
def testDecode (c : Str) (b : List Nat) : Py Str :=
  if b = [] then .ok []
  else if c = cs "latin-1" then .ok b
  else if c = cs "ascii" ∨ c = cs "utf-8" then (if b.any (· ≥ 128) then .error (.named "UnicodeDecodeError" "~") else .ok b)
  else .error (.named "LookupError" ("unknown encoding: " ++ ofStr c))
abbrev Rule := Val → EM Tape.St Val
/-- `int(v)`; the texts of the test are no numbers. -/
def moInt : Val → EM Tape.St Val
  | .str s => Functools.Eff.raise (.valueError s!"invalid literal for int() with base 10: '{s}'")
  | v => toInt v
def moEnv : Mo.Env Rule where
  utf8 := testDecode (cs "utf-8")
  decode := testDecode
  strip := testStrip
  lower := testLower
  c2py s := (c2py testWord 300 (fun _ => none) s).map fun t _ => pure (.str (ofStr t))
/-- With what the rule does for each of the objects `ns`, each time with the tape. -/
def showSelf (ns : List Val) (tape : List (Except Nat Val)) (s : Mo.Self Rule) : Json := .arr #[
  .arr (s.catalog.map fun (k, v) => match k with | .one m => Json.arr #[strJ m, strJ v] | .form m i => .arr #[strJ m, toJson i, strJ v]).toArray,
  .arr (s.info.map fun (k, v) => Json.arr #[strJ k, strJ v]).toArray, match s.charset with | some c => strJ c | none => .null,
  match s.plural with
    | some p => .arr (ns.map fun n => let r := p n { tape }; Json.arr #[outcome showV r.1, toJson r.2.log.reverse]).toArray
    | none => .null]

def fns : List (String × Fn) := [
  ("asint2", fun W a _ _ _ _ => asInt2 W 0 a), ("asint", fun W a _ _ _ _ => asInt W 0 a),
  ("nullinit", fun W a b c _ _ => nullInit W b a c), ("nulladd", fun W a b _ _ _ => nullAdd W a b), ("nullgettext", fun W a b _ _ _ => nullGettext W a b),
  ("nullngettext", fun W a b c d _ => nullNgettext W a b c d), ("nullpgettext", fun W a b c _ _ => nullPgettext W a b c),
  ("nullnpgettext", fun W a b c d e => nullNpgettext W a b c d e), ("nullinstall", fun W a b _ _ _ => nullInstall W a b),
  ("gnugettext", fun W a b _ _ _ => gnuGettext W a b), ("gnungettext", fun W a b c d _ => gnuNgettext W a b c d), ("gnupgettext", fun W a b c _ _ => gnuPgettext W a b c),
  ("gnunpgettext", fun W a b c d e => gnuNpgettext W a b c d e), ("install", fun W a b c _ _ => modInstall W a b c), ("textdomain", fun W a _ _ _ _ => textdomain W a),
  ("bindtextdomain", fun W a b _ _ _ => bindtextdomain W a b), ("dgettext", fun W a b _ _ _ => dgettext W a b), ("dngettext", fun W a b c d _ => dngettext W 1 a b c d),
  ("dpgettext", fun W a b c _ _ => dpgettext W a b c), ("dnpgettext", fun W a b c d e => dnpgettext W 1 a b c d e), ("gettext", fun W a _ _ _ _ => gettext W a),
  ("ngettext", fun W a b c _ _ => ngettext W a b c), ("pgettext", fun W a b _ _ _ => pgettext W a b), ("npgettext", fun W a b c d _ => npgettext W a b c d)]

def showLS {A : Type} (sh : A → Json) (r : Py A × Locale.LS) : Json :=
  .arr #[outcome sh r.1, toJson r.2.log.reverse, .arr (r.2.cache.map fun ((c, k), t) => Json.arr #[showV c, strJ k, showV t]).toArray]

def idx (j : Json) (i : Nat) : Except String Json := j.getArrVal? i
def ok (j : Json) : Json := Json.mkObj [("ok", j)]
def runCase (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "tokenize" =>
    let s := cs (← fromJson? (← field j "s"))
    let toks := tokenize testWord s
    return ok (.arr #[.arr ((toks.takeWhile fun | .bad _ => false | _ => true).map fun t => strJ t.text).toArray,
      match toks.getLast? with | some (.bad v) => outcome strJ (.error (invalidErr v)) | _ => .null])
  | "error" => return ok (outcome strJ (.error (tokenError (cs (← fromJson? (← field j "s"))))))
  | "parse" =>
    let s := cs (← fromJson? (← field j "s"))
    let p : Int ← fromJson? (← field j "p")
    return ok (outcome (fun (r, t, l) => Json.arr #[strJ r, strJ t.text, toJson (l.length)]) (parse 400 p (tokenize testWord s)))
  | "c2py" =>
    let s := cs (← fromJson? (← field j "s"))
    return ok (outcome strJ (c2py testWord 400 (fun _ => none) s))
  | "value" =>
    let e ← decEx (← field j "ex")
    let n : Int ← fromJson? (← field j "n")
    return ok (.arr #[strJ e.text, outcome toJson (e.val n)])
  | "func" =>
    let e ← decEx (← field j "ex")
    let tape ← (← (← field j "tape").getArr?).toList.mapM decEv
    let r := func Tape.world tapeNum tapeInt toInt e (← decVal (← field j "n")) { tape, frames := [false, false] }
    return ok (.arr #[outcome showV r.1, toJson r.2.log.reverse])
  | "expand" =>
    return ok (toJson ((Locale.expand (cs (← fromJson? (← field j "s")))).map ofStr))
  | "versions" =>
    let (a, b) := Mo.getVersions (← fromJson? (← field j "v"))
    return ok (toJson [a, b])
  | "mo" =>
    let b ← nats (← field j "b")
    let read : Py (List Nat) := match j.getObjVal? "read" with | .ok (.str s) => .error (.named "OSError" s) | _ => .ok b
    let given : Bool ← fromJson? (← field j "cs")
    let tape ← (← (← field j "tape").getArr?).toList.mapM decEv
    let ns ← (← (← field j "ns").getArr?).toList.mapM decVal
    let (r, s) := Mo.gnuParse Mo.testNum moInt moEnv read { catalog := [(.one (cs "old"), cs "OLD")], charset := if given then some (cs "latin-1") else none }
    return ok (.arr #[outcome (fun _ => .null) r, showSelf ns tape s])
  | "file" =>
    let le ← fromJson? (← field j "le")
    let ents ← (← (← field j "ents").getArr?).toList.mapM fun p => do return (← nats (← idx p 0), ← nats (← idx p 1))
    return ok (toJson (Mo.build le ents))
  | "find" =>
    let tape ← (← (← field j "tape").getArr?).toList.mapM decEv
    let ls : Locale.Given Val ← (match ← field j "langs" with | .null => .ok .none | .str s => .ok (.str (cs s)) | l => do pure (.list (← (← l.getArr?).toList.mapM decVal)))
    let r := Locale.find Locale.world (← decVal (← field j "domain")) (← decVal (← field j "dir")) ls (← decVal (← field j "all")) { tape }
    return ok (showLS (fun | .none => .null | .file p => strJ p | .files l => toJson (l.map ofStr)) r)
  | "translation" =>
    let tape ← (← (← field j "tape").getArr?).toList.mapM decEv
    let fs : List String ← fromJson? (← field j "files")
    let cache ← (← (← field j "cache").getArr?).toList.mapM fun p => do return ((← decVal (← idx p 0), cs (← fromJson? (← idx p 1))), ← decVal (← idx p 2))
    let find : Locale.FindOp Locale.LS Val := fun d l ls all => do
      let _ ← Locale.op s!"find {d.show} {l.show} {ls.show} {all}"
      pure (fs.map cs)
    let a (n : String) := do decVal (← field j n)
    let r := Locale.translationOf Locale.world find (← a "domain") (← a "dir") (← a "langs") (← decVal (← field j "cls")) (← decVal (← field j "fallback")) { tape, cache }
    return ok (showLS showV r)
  | fn => match fns.lookup fn with
    | none => .error s!"unknown function {fn}"
    | some f => do
      let args ← (← (← field j "args").getArr?).toList.mapM decVal
      let tape ← (← (← field j "tape").getArr?).toList.mapM decEv
      let a (i : Nat) := args.getD i .none
      let r := f Tape.world (a 0) (a 1) (a 2) (a 3) (a 4) { tape, domain := ← decVal (← field j "domain"), frames := ← fromJson? (← field j "frames") }
      return ok (.arr #[outcome showV r.1, toJson r.2.log.reverse, showV r.2.domain])

def handler : Diff.Handler := fun fn j => some (runCase fn j)

end PyLean.CoreLibs.GettextMod
