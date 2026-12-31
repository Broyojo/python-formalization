import PyLean.DiffCore
import PyLean.CoreLibs.Frm.Real
import PyLean.CoreLibs.Gta.Diff

/-! Difftest of Frm, difftest/corelibs_frm.py: after each call the answer, the exception, what was called, and the frames -/

namespace PyLean.CoreLibs.Frm.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (Exc T cs num)
open PyLean.CoreLibs.Frm.Real
open PyLean.CoreLibs.Gta.Diff (nats orNull int?)

abbrev J := Except String
def ornat (j : Json) : J (Option Nat) := orNull Json.getNat? j
def val (j : Json) : J Val := do match ← j.getArr? with
  | #[.str "none"] => return .none
  | #[.str "bool", b] => return .bool (← b.getBool?)
  | #[.str "str", t] => return .str (← t.getStr?)
  | #[.str "ssub", t, e] => return .ssub (← t.getStr?) (← ornat e)
  | #[.str "cell", _] => return .cell
  | #[.str "dict"] => return .dict
  | #[.str "globs", b] => return .globs (← ornat b)
  | #[.str "frame", _] => return .frame
  | #[.str "gen", _] => return .gen
  | #[.str "obj", c] => return .obj (← c.getStr?)
  | _ => throw s!"val {j}"
def sO (o : O) : String := if o < 500 then s!"v{o}" else if o < 700 then s!"F{o - 500}" else if o < 800 then s!"C{o - 700}" else if o < 900 then s!"D{o - 800}" else s!"N{o - 900}"
def sOpt : Option O → String | none => "NULL" | some o => sO o
def sExc : X → String | .out e => s!"E{e - 1000}" | .msg c t => s!"{c}: {String.ofList t}" | .key k => s!"key v{k}"
def sLoc : Loc O → String | .obj o => sO o | .proxy f => "proxy of " ++ sO f
def sObj (r : FObj O) : String := s!"{sO r.frame} {sOpt r.back} {sOpt r.trace} {if r.lines then 1 else 0} {if r.opcodes then 1 else 0} {r.lineno} {sOpt r.extra} {sOpt r.cache} {sOpt r.saved}"
def sIfr (r : IFr O) : String := s!"{r.owner} {sO r.code} {sOpt r.globals} {sOpt r.builtins} {sOpt r.locals} {r.fast.map sOpt} {match r.sp with | none => "NULL" | some n => toString n} {r.lasti} {sOpt r.obj}"
def pair {α : Type} (g : α → String) (r : Except X α × R) : String × R := match r with | (.ok a, s) => (g a, s) | (.error e, s) => ("raise " ++ sExc e, s)
def bit (b : Bool) : String := if b then "1" else "0"
def step (W : World O Out) (at_ : List O) (o : Json) (s : R) : J (String × R) := do
  let hook ← ornat (← o.getObjVal? "hook")
  let s : R := { s with out := { s.out with log := [], hook := hook } }
  let k ← (← o.getObjVal? "f").getNat?
  let f := at_.getD k 0
  let a ← (← (← o.getObjVal? "a").getArr?).toList.mapM ornat
  let A (i : Nat) : Option O := (a.getD i none)
  let u (r : Except X Unit × R) := pair (fun _ => "0") r
  let (r, s) ← match ← (← o.getObjVal? "op").getStr? with
    | "f_locals" => pure (pair sLoc (localsGet_ W f s))
    | "GetLocals" => pure (pair sLoc (cLocals_ W f s))
    | "_GetLocals" => pure (pair sLoc (getLocals_ W (500 + k) s))
    | "HasHidden" => pure (bit (hasHidden_ W (500 + k) s), s)
    | "GetLineNumber" => let (n, s) := lineNumber_ W f s; pure (toString n, s)
    | "f_lineno" => let (n, s) := linenoGet_ W f s; pure (match n with | none => sO 0 | some n => toString n, s)
    | "f_lasti" => pure (toString (lastiGet_ f s), s)
    | "GetLasti" => pure (toString (getLasti_ f s), s)
    | "f_globals" => pure (sO (globalsGet_ W f s), s)
    | "GetGlobals" => pure (sO (cGlobals_ W f s), s)
    | "f_builtins" => pure (sO (builtinsGet_ W f s), s)
    | "GetBuiltins" => pure (sO (cBuiltins_ W f s), s)
    | "f_code" => pure (pair sO (codeGet_ W f s))
    | "GetCode" => pure (sO (getCode_ f s), s)
    | "f_generator" => pure (sO (generatorGet_ W f s), s)
    | "GetGenerator" => pure (sO (cGenerator_ W f s), s)
    | "f_back" => pure (pair sO (backGet_ W f s))
    | "GetBack" => pure (pair sOpt (getBack_ W f s))
    | "IsEntry" => pure (bit (isEntry_ W f s), s)
    | "f_trace" => pure (sO (traceGet_ W f s), s)
    | "f_trace=" => pure (u (traceSet_ W f (A 0) s))
    | "f_trace_opcodes" => pure (sO (opcodesGet_ W f s), s)
    | "f_trace_opcodes=" => pure (u (opcodesSet_ W f ((A 0).getD 0) s))
    | "tp_clear" => pure ("0", tpClear_ f s)
    | "clear" => pure (pair sO (clear_ W f s))
    | "__sizeof__" => pure (toString (sizeof_ W f s), s)
    | "repr" => pure (pair String.ofList (repr_ W f s))
    | "GetVar" => pure (pair sO (getVarNamed_ W f ((A 0).getD 0) s))
    | "GetVarString" => pure (pair sO (getVarString_ W f (← nats (← o.getObjVal? "b")) s))
    | "FastToLocalsWithError" => let (n, s) := fastToLocalsWithError_ f s; pure (toString n, s)
    | "FastToLocals" => let (_, s) := fastToLocals_ f s; pure ("", s)
    | "LocalsToFast" => let (_, s) := localsToFast_ f 1 s; pure ("", s)
    | "New" => pure (pair (fun p => sObj { p.1 with frame := 500 } ++ " / " ++ sIfr p.2) (new_ W (700 + k) ((A 0).getD 0) (A 1) 500 s))
    | "_New" => let (_, r) := newNoTrack_ W (700 + k) 500; pure (sObj r, s)
    | op => throw op
  let frames := at_.zipIdx.map fun (o, k) => sObj (s.objs o) ++ " / " ++ sIfr (s.ifr (500 + k)) ++ " " ++ bit (s.out.traced.contains (700 + k))
  return (s!"{r} | {s.out.log} | {frames}", s)
def go (j : Json) : J Json := do
  let arr (j : Json) (k : String) : J (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let tab ← (← arr j "vals").mapM val
  let N (j : Json) (k : String) : J Nat := do (← j.getObjVal? k).getNat?
  let I (j : Json) (k : String) : J Int := do int? (← j.getObjVal? k)
  let Q (j : Json) (k : String) : J (Option Nat) := do ornat (← j.getObjVal? k)
  let B (j : Json) (k : String) : J Bool := do (← j.getObjVal? k).getBool?
  let fs ← arr j "frames"
  let codes ← fs.mapM fun f => do
    let c ← f.getObjVal? "code"
    return ({ names := ← nats (← c.getObjVal? "names"), kinds := ← nats (← c.getObjVal? "kinds"), optimized := ← B c "optimized", nfree := ← N c "nfree", copyFree := ← B c "copyfree", first := ← N c "first", stack := ← N c "stack", size := ← N c "size"
              filename := ← N c "filename", cname := ← N c "name", firstline := ← I c "firstline", lines := ← (← arr c "lines").mapM int? } : Code)
  let at_ ← fs.mapM fun f => N f "at"
  let prevs ← fs.mapM fun f => do nats (← f.getObjVal? "prevs")
  let gens ← fs.mapM fun f => N f "gen"
  let ifrs ← fs.zipIdx.mapM fun (f, k) => do
    return ({ owner := ← N f "owner", code := 700 + k, globals := ← Q f "globals", builtins := ← Q f "builtins", locals := ← Q f "locals", fast := ← (← arr f "fast").mapM ornat, sp := ← Q f "sp", lasti := ← I f "lasti"
              closure := ← orNull nats (← f.getObjVal? "closure"), obj := ← Q f "obj", gen := ← N f "gen", gstate := ← N f "gstate" } : IFr O)
  let objs ← fs.zipIdx.mapM fun (f, k) => do
    return ({ frame := 500 + k, back := ← Q f "back", trace := ← Q f "trace", lines := ← B f "tlines", opcodes := ← B f "opcodes", lineno := ← I f "lineno", extra := ← Q f "extra", cache := ← Q f "cache", saved := ← Q f "saved" } : FObj O)
  let cells ← (← arr j "vals").zipIdx.filterMapM fun (v, i) => do match v.getArr? with | .ok #[.str "cell", c] => return some (i, ← ornat c) | _ => return none
  let fresh : FObj O := ⟨0, none, none, true, false, 0, none, none, none⟩
  let blank : IFr O := ⟨0, 0, none, none, none, [], none, 0, none, none, 0, 0⟩
  let W := world tab codes prevs gens (← N j "defaults")
  let mut s : R := { ifr := fun x => (ifrs[x - 500]?).getD blank, objs := fun o => if o ≥ 900 then { fresh with frame := o - 400 } else match at_.idxOf? o with | some k => (objs[k]?).getD fresh | none => fresh, cells := fun c => (cells.lookup c).getD none, out := {} }
  let mut out := #[]
  for o in ← arr j "ops" do
    let (r, s') ← step W at_ o s
    out := out.push (.str r); s := s'
  return Json.mkObj [("ok", .arr out)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Frm.Diff
