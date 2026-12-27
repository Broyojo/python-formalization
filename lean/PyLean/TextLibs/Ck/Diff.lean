import PyLean.JsonMod.AnyDiff
import PyLean.TextLibs.Ck.QuoteLaw

/-! The cases `cookies.` of difftest/textlibs_cookies.py. -/

namespace PyLean.TextLibs.Ck

open Lean PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.Diff PyLean.TextLibs.Gp
open PyLean.JsonMod.DecObj (JM)

def optV : Option PStr → V
  | some t => .str t
  | none => .none

def runText (name : String) (t : PStr) : V :=
  match name with
  | "rx.match" => match patMatch t with
    | some (c, u) => .tup (.chain [optV c.key, optV c.val, .int (t.length - u.length)])
    | none => .none
  | "rx.scan" => match cookieMatch t with
    | some (c, u) => .tup (.chain [optV c.key, optV c.val, .int (t.length - u.length)])
    | none => .none
  | "rx.legal" => .bool (isLegalKey t)
  | "rx.ctl" => .bool (ctlSearch t)
  | "rx.quote" => .str (quoteT t)
  | _ => .str (unquoteT t)

def run (fn : String) (j : Json) : Except String Json := do
  let args ← (← (← field j "args").getArr?).toList.mapM decV
  let name := (fn.drop 8).toString
  if name = "own" then
    let ps := args.filterMap fun v => match v with
      | .tup (.cons (.str k) (.cons (.str v) .nil)) => some (k, v)
      | _ => none
    let t := ownText ps
    return Json.mkObj [("ok", Json.arr #[encV (.str t), encLog (baParseP 100 jar (.glob "jar", .str t, .glob "_CookiePattern") {tape := []}).2])]
  if name = "load" then
    match args with
    | [.str t] => return Json.mkObj [("ok", encLog (baParseP 1000 jar (.glob "jar", .str t, .glob "_CookiePattern") {tape := []}).2)]
    | _ => throw "bad text"
  if name.startsWith "rx." then
    match args with
    | [.str t] => return Json.mkObj [("ok", encV (runText name t))]
    | _ => throw "bad text"
  let st ← getSt j
  let a := args.headD .none
  let b := args.getD 1 .none
  let c := args.getD 2 .none
  let d := args.getD 3 .none
  let out (r : JM St V V) : Json := outJson encV (match r st with | (.ok v, s) => (.ok (snap s v), s) | r => r)
  let n := 100
  match name with
  | "_has_control_character" => return out (hasCtlP ck args)
  | "_quote" => return out (quoteP ck a)
  | "_unquote_replace" => return out (unqReplaceP ck a)
  | "_unquote" => return out (unquoteP ck a)
  | "_getdate" => return out (getdateP ck (a, b, c))
  | "Morsel.__init__" => return out (moInitP ck a)
  | "Morsel.__setitem__" => return out (moSetitemP ck (a, b, c))
  | "Morsel.setdefault" => return out (moSetdefaultP ck (a, b, c))
  | "Morsel.__eq__" => return out (moEqP ck (a, b))
  | "Morsel.copy" => return out (moCopyP ck a)
  | "Morsel.update" => return out (moUpdateP n ck (a, b))
  | "Morsel.__ior__" => return out (moIorP ck (a, b))
  | "Morsel.isReservedKey" => return out (moIsReservedP ck (a, b))
  | "Morsel.set" => return out (moSetP ck (a, b, c, d))
  | "Morsel.__getstate__" => return out (moGetstateP ck a)
  | "Morsel.__setstate__" => return out (moSetstateP ck (a, b))
  | "Morsel.output" => return out (moOutputP ck (a, b, c))
  | "Morsel.__repr__" => return out (moReprP ck a)
  | "Morsel._js_output" => return out (moJsP ck (a, b))
  | "Morsel.js_output" => return out (moJsOutputP ck (a, b))
  | "Morsel.OutputString" => return out (osP n ck (a, b))
  | "BaseCookie.value_decode" => return out (baDecodeP ck (a, b))
  | "BaseCookie.value_encode" => return out (baEncodeP ck (a, b))
  | "SimpleCookie.value_decode" => return out (siDecodeP ck (a, b))
  | "SimpleCookie.value_encode" => return out (siEncodeP ck (a, b))
  | "BaseCookie.__init__" => return out (baInitP ck (a, b))
  | "BaseCookie._BaseCookie__set" => return out (baSetP ck (a, b, c, d))
  | "BaseCookie.__setitem__" => return out (baSetitemP ck (a, b, c))
  | "BaseCookie.output" => return out (baOutputP n ck (a, b, c, d))
  | "BaseCookie.__repr__" => return out (baReprP n ck a)
  | "BaseCookie.js_output" => return out (baJsP n ck (a, b))
  | "BaseCookie.load" => return out (baLoadP n ck (a, b))
  | "BaseCookie._BaseCookie__parse_string" => return out (baParseP n ck (a, b, c))
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Ck
