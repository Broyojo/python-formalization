import PyLean.TextLibs.EmailDiff
import PyLean.TextLibs.EmailFold

/-! `emailfold.*` difftest cases; see `EmailFoldArea` in `difftest/textlibs_diff.py`.

A case names a parser (`emailfold.<parser>`), the value `v`, the header name `name`, the policy
(`mll`: `max_line_length`, 0 for `None`; `utf8`; `ls`: `linesep`) and the `_ew.decode` table
(as for `email.*`, covering the decodes of the parse and of `_fold_as_ew`'s `get_unstructured`).
CPython builds the tree `BaseHeader.fold` builds and calls its `fold`; the answer is
`{"f": text}`, `{"err": [cls, msg]}`, or `{"hang": true}` when the fold had not returned after
a second, which the model shows as running out of fuel. -/

namespace PyLean.TextLibs.Email

open Lean PyLean PyLean.Diff

def parseFor (cfg : Cfg) (n : Nat) (fn : String) (v : Str) : Except String (EPy Tok) :=
  match fn with
  | "get_unstructured" => pure (getUnstructured cfg n v)
  | "get_address_list" => pure ((getAddressList cfg n v).map (·.1))
  | "parse_message_id" => pure (parseMessageId cfg n v)
  | "parse_message_ids" => pure (parseMessageIds cfg n v)
  | "parse_mime_version" => pure (parseMimeVersion cfg n v)
  | "parse_content_transfer_encoding_header" => pure (parseCteHeader cfg n v)
  | "parse_content_type_header" => pure (parseContentTypeHeader cfg n v)
  | "parse_content_disposition_header" => pure (parseContentDispositionHeader cfg n v)
  | _ => throw s!"unknown fold parser {fn}"

/-- A direct `_fold_as_ew(te, lines, maxlen, lew, comb, cs, lwe)` call: the answer is
`{"r": [lines, last_ew]}` (the mutated lines and the return value), `{"err": [cls, msg]}` or
`{"hang": true}`. -/
def runFoldAsEw (cfg : Cfg) (j : Json) : Except String Json := do
  let te ← natsJ (← field j "te")
  let lines ← (← (← field j "lines").getArr?).toList.mapM natsJ
  let lew : Option Nat ← match (← field j "lew") with
    | .null => pure none
    | x => some <$> x.getNat?
  let fuel := 40 * (te.length + (lines.map List.length).sum) + 400
  let out := match foldAsEw cfg fuel te lines (← getNat j "maxlen") lew (← getBool j "comb")
      (← natsJ (← field j "cs")) (← getBool j "lwe") with
    | .ok (ls, r) => Json.mkObj [("r", Json.arr #[Json.arr (ls.map strJ).toArray,
        match r with | some k => toJson k | none => Json.null])]
    | .error (.base .fuel) => Json.mkObj [("hang", toJson true)]
    | .error e => Json.mkObj [("err", Json.arr #[toJson e.cls, strJ e.msg])]
  return Json.mkObj [("ok", out)]

def runFold (fn : String) (j : Json) : Except String Json := do
  let cfg ← cfgJ j
  if fn == "emailfold._fold_as_ew" then return ← runFoldAsEw cfg j
  let v ← natsJ (← field j "v")
  let name ← natsJ (← field j "name")
  let pol : Pol := { mll := ← getNat j "mll", utf8 := ← getBool j "utf8", linesep := ← natsJ (← field j "ls") }
  let n := 8 * v.length + 64
  let tree ← parseFor cfg n (fn.drop 10).toString v
  let fuel := 40 * (v.length + name.length) + 400
  let out := match tree with
    | .error e => Json.mkObj [("err", excJ e)]
    | .ok t =>
      match headerFold cfg pol fuel name t with
      | .ok s => Json.mkObj [("f", strJ s)]
      | .error (.base .fuel) => Json.mkObj [("hang", toJson true)]
      | .error e => Json.mkObj [("err", Json.arr #[toJson e.cls, strJ e.msg])]
  return Json.mkObj [("ok", out)]

end PyLean.TextLibs.Email
