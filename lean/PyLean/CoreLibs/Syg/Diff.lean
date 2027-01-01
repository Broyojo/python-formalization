import PyLean.DiffCore
import PyLean.CoreLibs.Syg.Parse

/-! Difftest of Syg, difftest/corelibs_syg.py: what is outside is told by the case. -/

namespace PyLean.CoreLibs.Syg.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.Binary64 (F64)
abbrev J := Except String
def errText (e : Err) : String := s!"{e.1}: {String.ofList e.2}"
def getErr (j : Json) : J Err := do let a ← j.getArr?; return (← a[0]!.getStr?, cs (← a[1]!.getStr?))
def pair (j : Json) : J (Except Err String) := do let e ← getErr j; return if e.1 = "ok" then .ok (String.ofList e.2) else .error e
def okJ (l : List String) : Json := Json.mkObj [("ok", .arr (l.toArray.map .str))]
def two (j : Json) : J (Int × Int) := do let a ← j.getArr?; return (← a[0]!.getInt?, ← a[1]!.getInt?)
def base : World String Unit where
  utf8 := "utf-8"
  nothing := "None"
  fsEncoding := []
  fsErrors := []
  str t x := (.ok (String.ofList t), x)
  internImmortal o x := ("interned " ++ o, x)
  intern o x := (o, x)
  exactStr _ := true
  interned _ _ := 0
  immortal _ _ := 0
  refcnt _ _ := 0
  typeName _ := []
  int n x := (.ok (toString n), x)
  flags x := (.ok "old", x)
  newFlags x := (.ok "new", x)
  setFlags _ x := (.ok (), x)
  nflags := 22
  ready _ x := (.ok (), x)
  sizeof _ x := (.ok (some "m"), x)
  call _ x := (.ok "r", x)
  ssize _ x := (.ok 0, x)
  staticType _ := false
  preHeader _ := 0
  isTypeError e := e.1 = "TypeError" ∨ e.1 = "SubTypeError"
  parse _ _ _ _ x := (.error ("?", []), x)
def s0 : St String Unit := ⟨1000, (1000, 1000), [], 0, 2, 4300, 4300, 5000, fun _ => [], ()⟩
def out {A : Type} (f : A → String) (r : Except Err A) : String := match r with | .ok v => f v | .error e => errText e
def go (fn : String) (j : Json) : J Json := do
  let o (k : String) : J Json := j.getObjVal? k
  let text (k : String) : J T := do return cs (← (← o k).getStr?)
  let int (k : String) : J Int := do (← o k).getInt?
  let nat (k : String) : J Nat := do (← o k).getNat?
  match fn with
  | "default" => return okJ [out id (defaultEncoding_ base s0).1]
  | "encoding" => return okJ [out id (fsEncoding_ { base with fsEncoding := ← text "text" } s0).1]
  | "errors" => return okJ [out id (fsErrors_ { base with fsErrors := ← text "text" } s0).1]
  | "intern" =>
    let exact ← (← o "exact").getBool?
    let t ← text "type"
    let same ← (← o "first").getBool?
    return okJ [out id (intern_ { base with exactStr := fun _ => exact, typeName := fun _ => t, intern := fun _ x => (if same then "same" else "first", x) } "s" s0).1]
  | "interned" => let n ← nat "n"; return okJ [if isInterned_ { base with interned := fun _ _ => n } "s" s0 = 0 then "False" else "True"]
  | "immortal" => let n ← nat "n"; return okJ [if isImmortal_ { base with immortal := fun _ _ => (n : Int) } "s" s0 = 0 then "False" else "True"]
  | "refcount" => let n ← nat "n"; return okJ [toString (refcount_ { base with refcnt := fun _ _ => n } "s" s0)]
  | "switch" =>
    let s := { s0 with interval := ← nat "old" }
    match setSwitch_ base (F64.ofBits (← nat "bits")) s with
    | none => return okJ ["no answer"]
    | some r => return okJ [out id r.1, toString (getSwitch_ r.2).bits]
  | "limit" =>
    let t ← two (← o "thread")
    let others ← (← (← o "others").getArr?).toList.mapM two
    let r := setLimit_ base (← int "n") { s0 with limit := ← int "limit", thread := t, others := others }
    return okJ ([out id r.1, toString (getLimit_ r.2)] ++ (r.2.thread :: r.2.others).map fun p => s!"{p.1} {p.2}")
  | "origin" => let r := setOrigin_ base (← int "n") { s0 with origin := ← int "old" }; return okJ [out id r.1, toString (getOrigin_ r.2)]
  | "dlopen" => let r := setDlopen_ base (← int "n") s0; return okJ [out id r.1, toString (getDlopen_ r.2)]
  | "digits" | "flagobj" | "flagint" | "flag" =>
    let old ← (← (← o "flags").getArr?).toList.mapM (·.getStr?)
    let lost ← (← o "lost").getBool?
    let W := { base with flags := fun x => (if lost then .error ("RuntimeError", cs "lost sys.flags") else .ok "old", x) }
    let s := { s0 with items := fun o => if o = "old" then old.map some else [], maxDigits := ← int "old", configDigits := ← int "old" }
    let fin (res : String) (s : St String Unit) (t : String) : Json := okJ ([res, toString (getDigits_ s), toString s.configDigits] ++ (s.items t).map fun v => v.getD "NULL")
    let n ← int "n"
    let pos ← nat "pos"
    let unit (r : Option (R Unit String Unit)) : Json := match r with
      | none => okJ ["no answer"]
      | some (.ok _, s) => fin "0" s "new"
      | some (.error e, s) => fin (errText e) s "old"
    match fn with
    | "digits" => return match setDigitsPy_ W n s with
      | none => okJ ["no answer"]
      | some (.ok v, s) => fin v s "new"
      | some (.error e, s) => fin (errText e) s "old"
    | "flagobj" => return unit (setFlagObj_ W pos (toString n) s)
    | "flagint" => return unit (setFlagInt_ W pos n s)
    | _ => return fin "0" (setFlag_ "old" pos (some (toString n)) s) "old"
  | "sizeof" =>
    let call ← pair (← o "call")
    let ssize ← match ← pair (← o "ssize") with | .ok t => pure (.ok (t.toInt?.getD 0)) | .error e => pure (.error e)
    let static ← (← o "static").getBool?
    let pre ← nat "pre"
    let lookup ← pair (← o "lookup")
    let W := { base with sizeof := fun _ x => (lookup.map some, x), call := fun _ x => (call, x), ssize := fun _ x => (ssize, x), staticType := fun _ => static, preHeader := fun _ => pre }
    -- The objects are numbers in the table of Syg/Parse.lean: the arguments by position, then those by name, each a label; then the names, the tuple and the dict.
    let pos ← (← (← o "args").getArr?).toList.mapM (·.getStr?)
    let kw ← (← (← o "kwds").getArr?).toList.mapM fun p => do let a ← p.getArr?; return (← a[0]!.getStr?, ← a[1]!.getStr?)
    let labels := pos ++ kw.map (·.2)
    let n := labels.length
    let tab := .none :: labels.map Parse.str ++ kw.map (fun p => Parse.str p.1) ++ [.tup none ((List.range pos.length).map (· + 1)), .dict none ((List.range kw.length).map fun i => (1 + n + i, 1 + pos.length + i))]
    let label (i : Nat) : String := labels.getD (i - 1) "?"
    let W := { W with parse := fun _ k f l x => let r := Parse.real tab (1 + n + kw.length) (k.map fun _ => 2 + n + kw.length) f l x; (r.1.map fun p => (label p.1, p.2.map label), r.2) }
    return okJ [match (getSizeOf_ W "args" (if kw = [] then none else some "kwds") ()).1 with | .ok (.inl n) => toString n | .ok (.inr v) => v | .error e => errText e]
  | _ => throw "?"
def handler : Handler := fun fn j => some (go fn j)
end PyLean.CoreLibs.Syg.Diff
