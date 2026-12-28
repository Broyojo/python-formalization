import PyLean.TextLibs.Em.FoldMp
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

/-- `[cls, msg]` or `null`. -/
def optErrJ (j : Json) : Except String (Option (String × Str)) :=
  match j with
  | .null => pure none
  | x => do
    let a ← x.getArr?
    pure (some (← (a.getD 0 Json.null).getStr?, ← natsJ (a.getD 1 Json.null)))

/-- `[[name, value], ...]`. -/
def pairsJ (j : Json) : Except String (List (Str × Str)) := do
  (← j.getArr?).toList.mapM (fun p => do
    let a ← p.getArr?
    pure (← natsJ (a.getD 0 Json.null), ← natsJ (a.getD 1 Json.null)))

/-- The lines a direct call left, or its exception or hang. -/
def linesOut (r : FPy (List Str)) : Json :=
  match r with
  | .ok ls => Json.mkObj [("r", Json.arr (ls.map strJ).toArray)]
  | .error (.base .fuel) => Json.mkObj [("hang", toJson true)]
  | .error e => Json.mkObj [("err", Json.arr #[toJson e.cls, strJ e.msg])]

/-- A direct `_fold_mime_parameters(part, lines, maxlen, enc)` call, `part.params` yielding `ps`
and then raising `ValueError(perr)` when `perr` is not null. -/
def runFoldMime (cfg : Cfg) (j : Json) : Except String Json := do
  let ps ← pairsJ (← field j "ps")
  let perr : Option (String × Str) ← match (← field j "perr") with
    | .null => pure none
    | x => pure (some ("ValueError", S (← x.getStr?)))
  let lines ← (← (← field j "lines").getArr?).toList.mapM natsJ
  let cfg := { cfg with params := fun _ => (ps, perr) }
  let fuel := 20 * (ps.map (fun p => p.1.length + p.2.length)).sum + 2000
  let r := foldMimeParams cfg fuel (.node .mimeParameters "mime-parameters" [] [] []) lines
    (← getNat j "maxlen") (← natsJ (← field j "enc"))
  return Json.mkObj [("ok", linesOut r)]

/-- A direct `_refold_with_ew(parts, lines, maxlen, encoding, policy=policy)` call, `parts` the
elements of `get_unstructured(pre)`, the node `parse_mime_parameters(v)` and the elements of
`get_unstructured(post)`; `params` gives `MimeParameters.params` of a node by its text. -/
def runRefoldMp (cfg : Cfg) (j : Json) : Except String Json := do
  let tbl ← (← (← field j "params").getArr?).toList.mapM (fun e => do
    let a ← e.getArr?
    pure (← natsJ (a.getD 0 Json.null), ← pairsJ (a.getD 1 Json.null), ← optErrJ (a.getD 2 Json.null)))
  let cfg := { cfg with params := fun t => match tbl.find? (·.1 == strs t.kids) with
    | some (_, ps, e) => (ps, e)
    | none => ([], some ("OracleMiss", strs t.kids)) }
  let pre ← natsJ (← field j "pre")
  let v ← natsJ (← field j "v")
  let post ← natsJ (← field j "post")
  let lines ← (← (← field j "lines").getArr?).toList.mapM natsJ
  let pol : Pol := { mll := ← getNat j "mll", utf8 := ← getBool j "utf8", linesep := ← natsJ (← field j "ls") }
  let n := 8 * (pre.length + v.length + post.length) + 64
  let parsed : EPy (List Tok) := do
    let a ← getUnstructured cfg n pre
    let m ← parseMimeParameters cfg n v
    let b ← getUnstructured cfg n post
    pure (a.kids ++ [m] ++ b.kids)
  let fuel := 40 * (pre.length + v.length + post.length + (lines.map List.length).sum) + 2000
  let out := match parsed with
    | .error e => Json.mkObj [("err", excJ e)]
    | .ok parts => linesOut (refoldWith cfg pol fuel (parts.map .t) lines {})
  return Json.mkObj [("ok", out)]

/-- A direct `_refold_with_ew(parts, lines, ...)` (`w`) or `_refold_without_ew(parts, lines, ...)`
call on the elements of the tree the parser `pfn` reads from `v`. -/
def runRefoldTree (cfg : Cfg) (j : Json) : Except String Json := do
  let v ← natsJ (← field j "v")
  let lines ← (← (← field j "lines").getArr?).toList.mapM natsJ
  let pol : Pol := { mll := ← getNat j "mll", utf8 := ← getBool j "utf8", linesep := ← natsJ (← field j "ls") }
  let w ← getBool j "w"
  let n := 8 * v.length + 64
  let tree ← parseFor cfg n (← getStr j "pfn") v
  let fuel := 40 * (v.length + (lines.map List.length).sum) + 400
  let out := match tree with
    | .error e => Json.mkObj [("err", excJ e)]
    | .ok t => linesOut (if w then refoldWith cfg pol fuel (t.kids.map .t) lines {}
        else refoldWithout pol pol.maxlen fuel t.kids lines)
  return Json.mkObj [("ok", out)]

def runFold (fn : String) (j : Json) : Except String Json := do
  let cfg ← cfgJ j
  if fn == "emailfold._refold_tree" then return ← runRefoldTree cfg j
  if fn == "emailfold._fold_as_ew" then return ← runFoldAsEw cfg j
  if fn == "emailfold._fold_mime_parameters" then return ← runFoldMime cfg j
  if fn == "emailfold._refold_with_ew" then return ← runRefoldMp cfg j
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

/-- `emr.*` cases, see difftest/textlibs_email_fold.py: `_refold_parse_tree` of the list at `path` in the tree that the parser `pfn` makes of `v`, or `BaseHeader.fold` of a header with this tree -/
def runRefoldAny (fn : String) (j : Json) : Except String Json := do
  let cfg ← cfgJ j
  let v ← natsJ (← field j "v")
  let name ← natsJ (← field j "name")
  let pol : Pol := { mll := ← getNat j "mll", utf8 := ← getBool j "utf8", linesep := ← natsJ (← field j "ls") }
  let path ← natsJ (← field j "path")
  let fuel := 40 * (v.length + name.length) + 400
  let out := match ← parseFor cfg (8 * v.length + 64) (← getStr j "pfn") v with
    | .error e => Json.mkObj [("err", excJ e)]
    | .ok t =>
      let t := path.foldl (fun t i => t.kids.getD i default) t
      match (if fn == "emr.header" then Fd.headerFoldP cfg pol fuel name t else Fd.foldP cfg pol fuel t) with
      | .ok s => Json.mkObj [("f", strJ s)]
      | .error (.base .fuel) => Json.mkObj [("hang", toJson true)]
      | .error e => Json.mkObj [("err", Json.arr #[toJson e.cls, strJ e.msg])]
  return Json.mkObj [("ok", out)]

end PyLean.TextLibs.Email
