import PyLean.Datetime.StrptimeTape
import PyLean.Datetime.DiffObj

/-!
Differential-testing handler for the programs of `StrptimeWhole.lean` in the world of `StrptimeTape.lean`
(`difftest/datetime_strptime_diff.py`, `fn` `slt_whole`): a sequence of calls that share the caches. The answer has the outcome of
each call, the log, and the formats in the cache at the end.
-/

namespace PyLean.Datetime.StrpTape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools.Eff

def strs (j : Json) : Except String (List String) := getStrList j

def optStr : Json → Except String (Option String)
  | .null => .ok none
  | j => some <$> j.getStr?

def decErr (j : Json) : Except String PyExc := do
  let msg ← getStr j "msg"
  return match ← getStr j "exc" with
    | "ValueError" => .valueError msg
    | "TypeError" => .typeError msg
    | "IndexError" => .indexError msg
    | "KeyError" => .keyError msg
    | "OverflowError" => .overflowError msg
    | c => .named c msg

def pair (j : Json) : Except String (Json × Json) := do
  let a ← j.getArr?
  return (a.getD 0 .null, a.getD 1 .null)

def decTz (j : Json) : Except String ((String × String) × Int) := do
  let a ← j.getArr?
  return ((← (a.getD 0 .null).getStr?, ← (a.getD 1 .null).getStr?), ← (a.getD 2 .null).getInt?)

def decLang (j : Json) : Except String (Option String × Option String) := do
  let (a, b) ← pair j
  return (← optStr a, ← optStr b)

def decObj (j : Json) : Except String LocaleObj := do
  let (tz, dl) ← decTz (← field j "zone")
  return { lang := ← decLang (← field j "lang"), tzname := tz, daylight := dl, v := ← decLocale j }

def decAnswer (j : Json) : Except String Answer := do
  let tz ← match j.getObjVal? "tz" with
    | .ok t => some <$> decTz t
    | .error _ => pure none
  if (j.getObjVal? "exc").isOk then return ⟨.error (← decErr j), tz⟩
  let v ← field j "v"
  let val : Val ← match ← getStr j "k" with
    | "lang" => .lang <$> decLang v
    | "locale" => .locale <$> decObj v
    | "bool" => .bool <$> v.getBool?
    | "regex" => .regex <$> v.getNat?
    | "found" => match v with
      | .null => pure (Val.found none)
      | v => pure (Val.found (some ⟨← getNat v "end", ← decFound (← field v "groups")⟩))
    | _ => pure .unit
  return ⟨.ok val, tz⟩

def decArg (j : Json) : Except String StrArg :=
  match j.getObjVal? "cls" with
  | .ok c => .other <$> c.getStr?
  | .error _ => .str <$> getStr j "s"

def out {α : Type} (enc : α → Json) : Py α → Json
  | .ok v => Json.arr #["ok", enc v]
  | .error e => Json.arr #[toJson e.className, toJson (if e.message.startsWith "~" then "~" else e.message)]

def runWhole (j : Json) : Except String Json := do
  let answers ← (← (← field j "answers").getArr?).toList.mapM decAnswer
  let given ← decObj (← field j "given")
  let keys ← strs (← field j "keys")
  let ops ← (← (← field j "ops").getArr?).toList.mapM fun j => do
    let a ← j.getArr?
    return (← (a.getD 0 .null).getStr?, a.getD 1 .null, a.getD 2 .null)
  let s : Tape := { answers := answers, tz := ← decTz (← field j "tz") }
  let (r, s) := timeREInit world (truth, given) s
  match r with
  | .error e => return Json.arr #[toJson [out (fun (_ : Unit) => .null) (.error e)], toJson s.log, toJson ([] : List String)]
  | .ok tre =>
    let mut outs := [out (fun (t : TimeREObj) => toJson (keys.map t.map)) (.ok tre)]
    let mut st : StrpGlobals Nat × Tape := (⟨tre, []⟩, s)
    for (op, a, b) in ops do
      match op with
      | "pattern" =>
        let (r, s) := patternE world st.1.timeRE.map (← a.getStr?) st.2
        outs := outs ++ [out toJson r]
        st := (st.1, s)
      | "compile" =>
        let (r, s) := compileE world st.1.timeRE.map (← a.getStr?) st.2
        outs := outs ++ [out toJson r]
        st := (st.1, s)
      | _ =>
        let (r, s) := strptimeE world (← decArg a) (← decArg b) st
        outs := outs ++ [out encStrp r]
        st := s
    return Json.arr #[toJson outs, toJson st.2.log, toJson (st.1.regexes.map (·.1))]

end PyLean.Datetime.StrpTape
