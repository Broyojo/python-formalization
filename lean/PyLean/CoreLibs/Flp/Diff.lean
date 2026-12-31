import PyLean.DiffCore
import PyLean.CoreLibs.Flp.Real
import PyLean.CoreLibs.Gta.Diff

/-! Difftest of Flp, difftest/corelibs_flp.py: after each call the answer, the exception, what was called, and the frames and cells -/

namespace PyLean.CoreLibs.Flp.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp.Real
open PyLean.CoreLibs.Gta.Diff (nats orNull int?)

abbrev J := Except String
def pairs (j : Json) : J (List (O × O)) := do (← j.getArr?).toList.mapM fun p => do match ← nats p with | [a, b] => return (a, b) | _ => throw "pair"
def eq (j : Json) : J Real.Eq := do match ← j.getArr? with
  | #[.str "no"] => return .no
  | #[.str "yes"] => return .yes
  | #[.str "raise", k] => return .raise (← k.getNat?)
  | #[.str "poke", f, i, v] => return .poke (← f.getNat?) (← i.getNat?) (← orNull Json.getNat? v)
  | _ => throw "eq"
def val (j : Json) : J Val := do match ← j.getArr? with
  | #[.str "none"] => return .none
  | #[.str "bool", b] => return .bool (← b.getBool?)
  | #[.str "ni"] => return .ni
  | #[.str "int", i] => return .int (← int? i)
  | #[.str "name", t] => return .str (← t.getStr?)
  | #[.str "str", t] => return .str (← t.getStr?)
  | #[.str "ssub", t, e] => return .ssub (← t.getStr?) (← eq e)
  | #[.str "obj", h, e, r] => return .obj (← (match h with | .str t => return .ok t | k => return .error (← k.getNat?) : J (Except Nat String))) (← eq e) (← orNull Json.getNat? r)
  | #[.str "list"] => return .list
  | #[.str "cell"] => return .cell
  | #[.str "frame"] => return .frame
  | #[.str "proxy", f] => return .proxy (← f.getNat?)
  | #[.str "dict", l, k, a, ks] => return .dict (← pairs l) (← k.getNat?) (← a.getNat?) (← nats ks)
  | _ => throw s!"val {j}"
def sOpt : Option O → String | none => "NULL" | some o => s!"v{o}"
def sList (l : List O) : String := "[" ++ ", ".intercalate (l.map fun o => s!"v{o}") ++ "]"
def sPairs (l : List (O × O)) : String := "[" ++ ", ".intercalate (l.map fun p => s!"v{p.1}: v{p.2}") ++ "]"
def sExc : X → String | .out e => s!"E{e - 1000}" | .msg c t => s!"{c}: {String.ofList t}" | .key k => s!"key v{k}"
def sAns : Ans O → String
  | .obj o => s!"v{o}" | .bool b => s!"v{if b then 1 else 2}" | .list l => "list " ++ sList l | .iter l => "iter " ++ sList l | .pairs l => "pairs " ++ sPairs l | .dict d => "dict " ++ sPairs d | .proxy f => s!"proxy of v{f}" | .str t => "str " ++ String.ofList t | .notImplemented => "v3" | .lost e => "v3 with " ++ sExc e
def sFrame (r : Fr O) : String := s!"{r.fast.map sOpt} {match r.extra with | none => "NULL" | some d => sPairs d} {match r.saved with | none => "NULL" | some l => sList l}"
/-- A free variable whose place holds something that is no cell: the C code has no defined behaviour for an assignment to it. -/
def improper (W : World O Out) (fs : List O) (s : R) : Bool := fs.any fun f => (List.range (W.kinds f).length).any fun i => (W.kinds f).getD i 0 == 128 && match (s.frames f).fast.getD i none with | some o => !W.isCell o | none => false
/-- A comparison counts once in a row of comparisons. -/
def calls : List String → List String → List String
  | _, [] => []
  | row, a :: l => if a.startsWith "eq" then (if row.contains a then calls row l else a :: calls (a :: row) l) else a :: calls [] l
def step (W : World O Out) (fs cells : List O) (o : Json) (s : R) : J (String × R) := do
  if improper W fs s then return ("skip", s)
  let s : R := { s with out := { s.out with log := [] } }
  let a ← nats (← o.getObjVal? "a")
  let n ← (← o.getObjVal? "n").getNat?
  let A (i : Nat) := a.getD i 0
  let p := A 0
  let f := (W.proxy p).getD 0
  let fin (r : String) (s : R) : String × R := (s!"{r} | {calls [] s.out.log.reverse} | {fs.map fun f => sFrame (s.frames f)} | {cells.map fun c => sOpt (s.cells c)}", s)
  let res (r : Res O Out) : String × R := match r with | (.ok v, s) => fin (sAns v) s | (.error e, s) => fin ("raise " ++ sExc e) s
  let pure_ (v : Ans O) : String × R := fin (sAns v) s
  match ← (← o.getObjVal? "op").getStr? with
  | "getitem" => return match getitem_ W f (A 1) s with | (.ok v, s) => fin s!"v{v}" s | (.error e, s) => fin ("raise " ++ sExc e) s
  | "setitem" => return match setitem_ W f (A 1) (some (A 2)) s with | (.ok _, s) => fin "0" s | (.error e, s) => fin ("raise " ++ sExc e) s
  | "delitem" => return match setitem_ W f (A 1) none s with | (.ok _, s) => fin "0" s | (.error e, s) => fin ("raise " ++ sExc e) s
  | "in" => return match contains_ W f (A 1) s with | (.ok b, s) => fin (if b then "1" else "0") s | (.error e, s) => fin ("raise " ++ sExc e) s
  | "contains" => return res (containsMethod_ W f (A 1) s)
  | "keys" => return pure_ (.list (keys_ W f s))
  | "values" => return pure_ (.list (values_ W f s))
  | "items" => return pure_ (.pairs (items_ W f s))
  | "len" => return fin s!"{length_ W f s}" s
  | "iter" => return pure_ (iter_ W f s)
  | "reversed" => return pure_ (reversed_ W f s)
  | "copy" => return res (copy_ W f s)
  | "repr" => return res (repr_ W p f s)
  | "get" => return res (get_ W f (a.drop 1) s)
  | "setdefault" => return res (setdefault_ W f (a.drop 1) s)
  | "pop" => return res (pop_ W f (a.drop 1) s)
  | "update" => return res (update_ W f (A 1) s)
  | "or" => return res (or_ W (A 0) (A 1) s)
  | "ior" => return res (inplaceOr_ W p f (A 1) s)
  | "cmp" => return res (richcompare_ W f (A 1) n s)
  | "new" => return res (new_ W a n, s)
  | "f_locals" => return res (proxyNew_ W (A 0), s)
  | op => throw op
def go (j : Json) : J Json := do
  let arr (k : String) : J (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let tab ← (← arr "vals").mapM val
  let frames ← (← arr "frames").mapM fun f => do
    return (← (← f.getObjVal? "at").getNat?, ← nats (← f.getObjVal? "names"), ← nats (← f.getObjVal? "kinds"), ← (← (← f.getObjVal? "fast").getArr?).toList.mapM (orNull Json.getNat?))
  let cells ← (← arr "cells").mapM fun c => do match ← c.getArr? with | #[a, b] => return (← a.getNat?, ← orNull Json.getNat? b) | _ => throw "cell"
  let code := frames.map fun f => (f.1, f.2.1, f.2.2.1)
  let W := real tab code
  let s : R := { frames := fun o => { fast := ((frames.find? (·.1 = o)).map (·.2.2.2)).getD [], extra := none, saved := none }, cells := fun c => (cells.lookup c).getD none, reprs := [], out := { tab := tab, code := code } }
  let mut out := #[]
  let mut s := s
  for o in ← arr "ops" do
    let (r, s') ← step W (frames.map (·.1)) (cells.map (·.1)) o s
    out := out.push (.str r); s := s'
  return Json.mkObj [("ok", .arr out)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Flp.Diff
