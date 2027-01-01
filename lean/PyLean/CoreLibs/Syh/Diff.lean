import PyLean.DiffCore
import PyLean.CoreLibs.Sya.Model
import PyLean.CoreLibs.Syh.Model

/-! Difftest of Sya and Syh, difftest/corelibs_sya.py: what is outside is told by the case. -/

namespace PyLean.CoreLibs.Syh.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
abbrev J := Except String
/-- The entries of a dict: the text of the key, whether it is interned, the value; and what is noted -/
structure X where
  items : List (String × Bool × String) := []
  log : Array String := #[]
  writes : Nat := 0
  sets : Nat := 0
def X.say (x : X) (s : String) : X := { x with log := x.log.push s }
def errText (e : Err) : String := s!"{e.1}: {String.ofList e.2}"
def getErr (j : Json) : J Err := do let a ← j.getArr?; return (← a[0]!.getStr?, cs (← a[1]!.getStr?))
def optErr (j : Json) : J (Option Err) := match j with | .null => pure none | j => some <$> getErr j
def bytes (j : Json) : J (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def strs (j : Json) : J (List String) := do (← j.getArr?).toList.mapM (·.getStr?)
def okJ (l : List String) : Json := Json.mkObj [("ok", .arr (l.toArray.map .str))]

/-- The attributes of sys -/
def attrs (fn : String) (j : Json) : J Json := do
  let o (k : String) : J Json := j.getObjVal? k
  let isStr ← (← o "str").getBool?
  let typ ← (← o "type").getStr?
  let name ← bytes (← o "name")
  let text ← (← o "text").getStr?
  let nameErr ← optErr (← o "nameerr")
  let bad ← (← (← o "bad").getArr?).toList.mapM fun x => do let a ← x.getArr?; return (← a[0]!.getStr?, ← getErr a[1]!)
  let value := (← o "value").getStr?.toOption
  let hasKey ← (← o "key").getBool?
  let keyIn ← (← o "keyin").getBool?
  let items ← match ← o "dict" with
    | .null => pure none
    | d => some <$> (← d.getArr?).toList.mapM fun x => do let a ← x.getArr?; return (← a[0]!.getStr?, ← a[1]!.getBool?, ← a[2]!.getStr?)
  -- A str is its text, with ! in front when it is interned.
  let key (k : String) : String × Bool := if k.startsWith "!" then (String.ofList (k.toList.drop 1), true) else (k, false)
  let W : Sya.World String X := {
    isStr := fun _ => isStr
    text := fun _ => cs text
    typeName := fun _ => cs typ
    decode := fun _ => cs text
    fromString := fun _ x => (match nameErr with | some e => .error e | none => .ok text, x)
    intern := fun _ x => (match nameErr with | some e => .error e | none => .ok ("!" ++ text), x)
    get := fun _ k x => (match bad.lookup (key k).1 with | some e => .error e | none => .ok ((x.items.lookup (key k).1).map (·.2)), x)
    pop := fun _ k x => match bad.lookup (key k).1 with | some e => (.error e, x) | none => (.ok (), { x with items := x.items.filter (·.1 ≠ (key k).1) })
    set := fun _ k v x => match bad.lookup (key k).1 with
      | some e => (.error e, x)
      | none => let (t, i) := key k
        (.ok (), { x with items := if x.items.any (·.1 = t) then x.items.map fun (a, b, c) => if a = t then (a, b, v) else (a, b, c) else x.items ++ [(t, i, v)] })
    unraisable := fun t e x => x.say s!"unraisable {String.ofList t} {errText e}"
    cleared := fun _ x => if nameErr.isSome then x else x.say s!"stderr # clear sys.{text}"  -- a name that is no UTF-8 goes to the stderr of the process, which is not read here
    nothing := "None" }
  let s : Sya.St String X := ⟨items.map fun _ => "dict", ← optErr (← o "pending"), { items := items.getD [] }⟩
  let fin (l : List String) (s : Sya.St String X) : Json := okJ (l ++ [match s.exc with | none => "-" | some e => errText e] ++ s.out.log.toList ++ s.out.items.map fun (a, b, c) => (if b then "!" else "") ++ a ++ "=" ++ c)
  let v (o : Option String) : String := o.getD "NULL"
  let k : Option String := if hasKey then some (if keyIn then "!" ++ text else text) else none
  let get2 (r : Option String × Sya.St String X) : Json := fin [v r.1] r.2
  let get3 (r : Int × Option String × Sya.St String X) : Json := fin [toString r.1, v r.2.1] r.2.2
  let set2 (r : Int × Sya.St String X) : Json := fin [toString r.1] r.2
  match fn with
  | "getAttr" => return get2 (Sya.getAttr_ W text s)
  | "getAttrString" => return get2 (Sya.getAttrString_ W name s)
  | "getOptional" => return get3 (Sya.getOptional_ W text s)
  | "getOptionalString" => return get3 (Sya.getOptionalString_ W name s)
  | "getObject" => return get2 (Sya.getObject_ W name s)
  | "setObject" => return set2 (Sya.setObject_ W k value s)
  | "setAttr" => return set2 (Sya.setAttr_ W k value s)
  | "setObjectStr" => return set2 (Sya.setObjectStr_ W name value s)
  | "setString" => return set2 (Sya.setString_ W name value s)
  | "clear" => return ((Sya.clear_ W name (← (← o "verbose").getBool?) s).map set2).getD (okJ ["no answer"])
  | _ => throw "?"

/-- A call of the outside that is told: null, or the exception -/
def told (e : Option Err) (v : String) : Except Err String := match e with | none => .ok v | some e => .error e
def nth (l : List (Option Err)) (i : Nat) : Option Err := (l[i]?).getD none
def base : World String X where
  isImportError e := e.1 = "ImportError" ∨ e.1 = "ModuleNotFoundError"
  isAttributeError e := e.1 = "AttributeError"
  isEncodeError e := e.1 = "UnicodeEncodeError" ∨ e.1 = "SubEncode"
  nothing := "None"
  newline := "\n"
  builtins := "builtins"
  ignoreEnv _ := false
  environ _ _ := none
  str _ x := (.ok "", x)
  import_ _ x := (.ok "", x)
  getattr _ _ x := (.ok "", x)
  call _ _ _ x := (.ok "", x)
  warn _ _ _ x := (.ok (), x)
  module x := (.ok none, x)
  setUnderscore _ _ x := (.ok (), x)
  stdout x := (.ok "", x)
  write _ _ _ x := (.ok (), x)
  encoding _ x := (.ok "", x)
  utf8 _ x := (.ok [], x)
  repr _ x := (.ok "", x)
  encode _ _ _ x := (.ok "", x)
  buffer _ x := (.ok none, x)
  callWrite _ _ x := (.ok "", x)
  decode _ _ _ x := (.ok "", x)
  display _ _ x := x
  infoTuple _ x := (.ok "", x)
  unraisable _ x := (.ok "", x)
  setExit _ x := (("", []), x)
def fin (r : R String X) : Json := okJ ((match r.1 with | .ok v => v | .error e => errText e) :: r.2.log.toList)
def hooks (fn : String) (j : Json) : J Json := do
  let o (k : String) : J Json := j.getObjVal? k
  let errs (k : String) : J (List (Option Err)) := do (← (← o k).getArr?).toList.mapM optErr
  let pair (k : String) : J (Except Err String) := do let e ← getErr (← o k); return if e.1 = "ok" then .ok (String.ofList e.2) else .error e
  match fn with
  | "displayhook" | "unencodable" =>
    let repr ← pair "repr"; let encoding ← pair "encoding"; let utf8 ← pair "utf8"; let encoded ← pair "encoded"
    let writes ← errs "writes"; let sets ← errs "sets"; let bwrite ← optErr (← o "bwrite")
    let stdout ← pair "stdout"; let buffer ← pair "buffer"; let module ← (← o "module").getBool?; let decoded ← pair "decoded"
    let W : World String X := { base with
      module := fun x => (.ok (if module then some "module" else none), x)
      setUnderscore := fun _ v x => let x1 := { x.say s!"set {v}" with sets := x.sets + 1 }; ((told (nth sets x.sets) "").map fun _ => (), x1)
      stdout := fun x => (stdout, x)
      write := fun v _ raw x =>
        let text := if raw then .ok v else repr
        let x := if raw then x else x.say "repr"
        match text with
        | .error e => (.error e, x)
        | .ok t => ((told (nth writes x.writes) "").map fun _ => (), { x.say s!"write {t}" with writes := x.writes + 1 })
      encoding := fun _ x => (encoding, x)
      utf8 := fun _ x => (utf8.map fun s => s.toUTF8.toList.map (·.toNat), x)
      repr := fun v x => (repr, if v = "None" then x else x.say "repr")
      encode := fun _ _ t x => (if t = cs "backslashreplace" then encoded else .ok "?", x)
      buffer := fun _ x => (buffer.map fun b => if b = "" then none else some b, x)
      callWrite := fun _ b x => (told bwrite "", x.say s!"buffer {b}")
      decode := fun _ _ t x => (if t = cs "strict" then decoded else .ok "?", x) }
    let v ← (← o "object").getStr?
    if fn = "displayhook" then return ((displayhook_ W v {}).map fin).getD (okJ ["no answer"])
    else return ((unencodable_ W "stdout" v {}).map fun r => fin (r.1.map fun _ => "0", r.2)).getD (okJ ["no answer"])
  | "excepthook" =>
    let shown ← (← o "shown").getStr?
    return fin (excepthook_ { base with display := fun v t x => x.say s!"{v} {t} {shown}" } "type" "value" "tb" {})
  | "exception" | "excInfo" =>
    let stack ← (← (← o "stack").getArr?).toList.mapM fun | .null => pure none | x => some <$> x.getStr?
    let W := { base with infoTuple := fun e x => (.ok (match e with | none => "(None, None, None)" | some e => s!"(type of {e}, {e}, traceback of {e})"), x) }
    return fin (if fn = "exception" then exception_ W stack {} else excInfo_ W stack {})
  | "unraisablehook" =>
    let e ← optErr (← o "error")
    let shown ← (← o "shown").getStr?
    return fin (unraisablehook_ { base with unraisable := fun _ x => match e with | some e => (.error e, x) | none => (.ok "None", x.say shown) } "u" {})
  | "exit" =>
    let status ← match ← o "status" with | .null => pure none | x => some <$> x.getStr?
    -- PyErr_SetObject(): None gives no arguments, a tuple its items, a SystemExit is itself.
    let setExit (v : String) (x : X) : Err × X := (("SystemExit", cs (if v = "None" then "new ()" else if v.startsWith "(" then "new " ++ v else if v.startsWith "self" then "same" else s!"new ({v})")), x)
    return fin (exit_ { base with setExit := setExit } status {})
  | "breakpoint" =>
    let env ← match ← o "env" with | .null => pure none | x => some <$> bytes x
    let mods ← (← (← o "modules").getArr?).toList.mapM fun x => do let a ← x.getArr?; return (← a[0]!.getStr?, ← optErr a[1]!)
    let hooks ← (← (← o "hooks").getArr?).toList.mapM fun x => do let a ← x.getArr?; return ((← a[0]!.getStr?, ← a[1]!.getStr?), ← optErr a[2]!)
    let warn ← optErr (← o "warn")
    let ignore ← (← o "ignore").getBool?
    let shown ← (← o "shown").getStr?
    let strErr ← optErr (← o "strerr")
    let called ← pair "called"
    let text (b : List Nat) : String := (String.fromUTF8? ⟨(b.map UInt8.ofNat).toArray⟩).getD (String.ofList (b.map Char.ofNat))
    let W : World String X := { base with
      ignoreEnv := fun _ => ignore
      environ := fun n _ => if n = ascii "PYTHONBREAKPOINT" then env else none
      str := fun b x => (match strErr with | some e => .error e | none => .ok (text b), x)
      import_ := fun m x => (told ((mods.lookup m).getD (some ("ModuleNotFoundError", []))) m, x.say s!"import {m}")
      getattr := fun m a x => (told ((hooks.lookup (m, text a)).getD (some ("AttributeError", []))) s!"{m}.{text a}", x)
      call := fun h a k x => (called, x.say s!"call {h} {a} {k}")
      warn := fun a _ b x => ((told warn "").map fun _ => (), x.say s!"{String.ofList a}{shown}{String.ofList b}") }
    return fin (breakpoint_ W (← strs (← o "args")) ((← strs (← o "kwargs")).map fun k => (k, "v" ++ k)) {})
  | _ => throw "?"
def handlerA : Handler := fun fn j => some (attrs fn j)
def handlerH : Handler := fun fn j => some (hooks fn j)
end PyLean.CoreLibs.Syh.Diff
