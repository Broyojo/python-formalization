import PyLean.DiffCore
import PyLean.ImportSys.MetaRest

/-!
Differential-testing dispatch for `difftest/importsys_meta.py` (`importlib.metadata`'s text
bodies, `ImportSys/Meta*.lean`). Strings travel as arrays of code points.
-/

namespace PyLean.ImportSys.Meta

open Lean PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

def metaFns : List String := ["md_ep", "md_norm", "md_stem", "md_fh", "md_pair", "md_sp", "md_read",
  "md_reqs", "md_eps", "md_split", "md_kw", "md_lookup", "md_qm", "md_top"]

def getU (j : Json) : Except String UStr := do (← j.getArr?).toList.mapM (·.getNat?)
def encU (s : UStr) : Json := toJson s
def encOU : Option UStr → Json
  | some s => encU s
  | none => .null

/-- A dispatcher for the pure cases: `joinpath` returns its argument; nothing else is called. -/
def pureD : D Unit Empty where
  getattr v m := pure (.bound v m)
  call f args _ := match f, args with
    | .bound _ "joinpath", [x] => pure x
    | _, _ => RE.raise (mkE "SystemError" "unexpected call")
  truth v := pure (match v with | .none => false | .str t => t ≠ [] | .bool b => b | _ => true)
  iter v := pure v
  next _ := pure none
  fmt _ := pure []
  eq _ _ := pure .none
  repr _ := pure []
  split _ _ := pure none

def dummyMM : MM Unit Empty where
  lt _ _ := pure .none
  cmp _ _ _ := pure .none
  setHas _ _ := pure false
  hash _ := pure 0
  setAdd xs _ := pure xs
  importModule _ := pure .none
  epCls _ := pure .none
  assemble _ := pure .none
  linesOther _ := pure []
  mkContext _ := .none
  mkPathDist _ := pure .none
  strSub _ := none
  tpName _ := "object"
  getBuffer _ st := (st, none)
  mkList xs := pure (.tup xs)

def encExc (e : PE Empty) : Json :=
  let msg := match e.args with
    | [.str m] => String.ofList (m.map Char.ofNat)
    | _ => "?"
  Json.mkObj [("exc", toJson e.cls), ("msg", toJson msg)]

def encV : V Empty → Json
  | .str t => encU t
  | .none => .null
  | _ => toJson "?"

def runMeta (fn : String) (j : Json) : Except String Json := do
  let t ← getU (← j.getObjVal? "t")
  let ok (x : Json) := Json.mkObj [("ok", x)]
  match fn with
  | "md_ep" =>
    match epInitStr (O := Empty) (.str [110]) t (.str [103]) with
    | .ok ep => return ok (Json.arr #[encU ep.module, encOU ep.attr, encOU ep.extras,
        toJson ((epExtras ep).map encU)])
    | .error e =>
      if e.cls == "ValueError" ∧ e.args.length == 2 then
        return Json.mkObj [("exc", toJson "ValueError"), ("msg", toJson "args-ok")]
      else return encExc e
  | "md_norm" => return ok (Json.arr #[encU (normalize t), encU (legacyNormalize t)])
  | "md_stem" => return ok (encOU (nameFromStem t))
  | "md_fh" =>
    let (m, v) := fileHash t
    return ok (Json.arr #[encU m, encU v, encU (fileHashRepr m v)])
  | "md_pair" =>
    match pairParse (O := Empty) t with
    | .ok (a, b) => return ok (Json.arr #[encU a, encU b])
    | .error e => return encExc e
  | "md_sp" =>
    match sectionPairs (O := Empty) t with
    | .ok ps => return ok (toJson (ps.map fun (n, a, b) => Json.arr #[encU n, encU a, encU b]))
    | .error e => return encExc e
  | "md_read" =>
    let encP (p : Pair) := Json.arr #[encOU p.name, encU p.value]
    let r1 := (sectionedRead pureD none t ()).2
    let r2 := readValid (splitlinesS t) none []
    match r1 with
    | .ok ps => return ok (Json.arr #[toJson (ps.map encP), toJson (r2.map encP)])
    | .error e => return encExc e
  | "md_reqs" =>
    match (depsFromRequires pureD dummyMM
        (.str t) ()).2 with
    | .ok rs => return ok (toJson (rs.map encU))
    | .error e => return encExc e
  | "md_eps" =>
    match epsFromPairs (O := Empty) .none (namedLines (splitlinesS t)) with
    | .ok eps => return ok (toJson (eps.map fun ep => Json.arr #[encV ep.name, encV ep.value, encV ep.group]))
    | .error e =>
      if e.cls == "ValueError" ∧ e.args.length == 2 then
        return Json.mkObj [("exc", toJson "ValueError"), ("msg", toJson "args-ok")]
      else return encExc e
  | "md_split" => return ok (toJson ((splitWs t).map encU))
  | "md_kw" => return ok (toJson ((splitSpaceRe t).map encU))
  | "md_qm" => return ok (encU (quotedMarker (some t)))
  | "md_lookup" =>
    let cs ← (← (← j.getObjVal? "children").getArr?).toList.mapM getU
    let nameJ ← j.getObjVal? "name"
    let name ← if nameJ.isNull then pure none else some <$> getU nameJ
    match (lookupInit pureD .none t (pure cs) ()).2 with
    | .ok (infos, eggs) =>
      return ok (toJson ((lookupSearch infos eggs name).map encV))
    | .error e => return encExc e
  | "md_top" =>
    let parts ← (← (← j.getObjVal? "parts").getArr?).toList.mapM getU
    let str ← getU (← j.getObjVal? "s")
    let sfx ← (← (← j.getObjVal? "sfx").getArr?).toList.mapM getU
    let p : PPath := { parts, str }
    match (getToplevelName (S := Unit) (O := Empty) (pure ()) sfx p ()).2 with
    | .ok r =>
      match (topmost (S := Unit) (O := Empty) p ()).2 with
      | .ok tm => return ok (Json.arr #[encU r, encOU tm])
      | .error e => return encExc e
    | .error e => return encExc e
  | o => throw s!"unknown meta fn {o}"

end PyLean.ImportSys.Meta
