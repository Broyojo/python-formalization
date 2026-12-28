import PyLean.DiffCore
import PyLean.CoreLibs.PstatsMod.Print

/-! `pstats.*` cases, see difftest/corelibs_pstats.py. -/

namespace PyLean.CoreLibs.PstatsMod
open Lean PyLean.Diff PyLean.Binary64

abbrev J (α : Type) := Except String α
def jl (j : Json) : J (List Json) := do return (← j.getArr?).toList
def jt (j : Json) : J Txt := do (← jl j).mapM (·.getNat?)
def ji (j : Json) : J Int := j.getInt?
def jnum (j : Json) : J Num := do
  match ← jl j with
  | [k, v] => if k == "i" then return .i (← ji v) else return .f (F64.ofBits (← v.getNat?))
  | _ => throw "num"
def jfun (j : Json) : J Func := do match ← jl j with | [a, b, c] => return ⟨← jt a, ← ji b, ← jt c⟩ | _ => throw "func"
def jcaller (j : Json) : J Caller := do
  match ← jl j with
  | [n] => return .calls (← ji n)
  | [a, b, c, d] => return .prof (← ji a) (← ji b) (← jnum c) (← jnum d)
  | _ => throw "caller"
def jcallers (j : Json) : J Callers := do (← jl j).mapM fun p => do return (← jfun (← p.getArrVal? 0), ← jcaller (← p.getArrVal? 1))
def jentry (j : Json) : J Entry := do
  match ← jl j with
  | [a, b, c, d, e] => return ⟨← ji a, ← ji b, ← jnum c, ← jnum d, ← jcallers e⟩
  | _ => throw "entry"
def jstats (j : Json) : J Stats := do (← jl j).mapM fun p => do return (← jfun (← p.getArrVal? 0), ← jentry (← p.getArrVal? 1))
def jobj (j : Json) : J Obj := do
  let g := field j
  let fcn ← match ← g "fcn" with
    | .null => pure Order.none | .arr a => do pure (Order.list (← a.toList.mapM jfun)) | _ => pure Order.zero
  let o : Obj := { sampled := ← getBool j "sampled", stats := ← jstats (← g "stats"), topLevel := ← (← jl (← g "top")).mapM jfun, totalCalls := ← getInt j "calls", primCalls := ← getInt j "prim"
                   totalTt := ← jnum (← g "tt"), maxNameLen := ← getNat j "width", files := ← (← jl (← g "files")).mapM jt, fcnList := fcn, sortType := (← jt (← g "sorttype")) }
  return if o.sampled then { o with sortArg := sortSampled } else o

def pt (t : Txt) : Json := toJson t
def pnum : Num → Json | .i n => .arr #["i", toJson n] | .f x => .arr #["f", if x.isNaN then "nan" else toJson x.bits]
def pfun (f : Func) : Json := .arr #[pt f.file, toJson f.line, pt f.name]
def pcaller : Caller → Json | .calls n => .arr #[toJson n] | .prof a b c d => .arr #[toJson a, toJson b, pnum c, pnum d]
def pcallers (d : Callers) : Json := .arr (d.map fun p => .arr #[pfun p.1, pcaller p.2]).toArray
def pentry (e : Entry) : Json := .arr #[toJson e.cc, toJson e.nc, pnum e.tt, pnum e.ct, pcallers e.callers]
def pobj (o : Obj) : Json := .arr #[.arr (o.stats.map fun p => .arr #[pfun p.1, pentry p.2]).toArray, .arr (o.topLevel.map pfun).toArray, toJson o.totalCalls, toJson o.primCalls, pnum o.totalTt,
  toJson o.maxNameLen, .arr (o.files.map pt).toArray, (match o.fcnList with | .none => .null | .zero => 0 | .list l => .arr (l.map pfun).toArray),
  (match o.allCallees with | none => .null | some d => .arr (d.map fun p => .arr #[pfun p.1, pcallers p.2]).toArray),
  .arr (o.sortArg.map fun p => .arr #[pt p.1, .arr (p.2.1.map fun q => .arr #[toJson q.1, toJson q.2]).toArray, pt p.2.2]).toArray, (match o.sortType with | none => .null | some t => pt t)]
def pexc : Exc → Json
  | .typeError t => .arr #["TypeError", pt t] | .keyError (.inl t) => .arr #["KeyError", pt t] | .keyError (.inr n) => .arr #["KeyError", toJson n]
  | .keyObj n => .arr #["KeyError", "obj", toJson n] | .keyFunc a b c => .arr #["KeyError", pfun ⟨a, b, c⟩] | .indexError t => .arr #["IndexError", pt t] | .ext n => .arr #["ext", n]
  | .raised c t => .arr #[String.ofList (c.map Char.ofNat), pt t] | .assertion t a b c l => .arr #["AssertionError", pt t, pfun ⟨a, b, c⟩, toJson l]
def pres {α : Type} (f : α → Json) : R α → Json | .ok a => .arr #["ok", f a] | .error e => pexc e
def unit : Unit → Json := fun _ => .null
def jsel (j : Json) : J Sel := do
  match ← jl j with
  | [k, v] => match k with
    | "t" => return .text (← jt v) | "f" => return .float (F64.ofBits (← v.getNat?)) | "i" => return .int false (← ji v) | "b" => return .int true (← ji v) | _ => return .other 0
  | _ => throw "sel"
/-- An exception with its class and text -/
def jtold (j : Json) : J Exc := do
  let c ← jt (← j.getArrVal? 0)
  let t ← jt (← j.getArrVal? 1)
  return if c = tx "TypeError" then .typeError t else .raised c t
def jfield (j : Json) : J Field := do
  match ← jl j with
  | [k, v] => match k with
    | "t" => return .text (← jt v) | "k" => return .key (← jt v) | "i" => return .int false (← ji v) | "b" => return .int true (← ji v) | _ => do
      let a ← jl v
      match a with
      | [ty, id, e] => return .other (← ty.getNat?) (← id.getNat?) (← match e with | .null => pure none | e => do pure (some (← jtold e)))
      | _ => throw "field"
  | _ => throw "field"
/-- The outside: for each pattern the texts in which it is found, and the repr of each restriction -/
def jout (j : Json) : J Outside := do
  let pats ← (← jl (← field j "pats")).mapM fun p => do
    let v ← p.getArrVal? 1
    return (← jt (← p.getArrVal? 0), ← match v with
      | .null => pure (.ok none) | .obj _ => do pure (.error (← jtold (← v.getObjVal? "exc"))) | v => do pure (.ok (some (← (← jl v).mapM jt))))
  let reprs ← (← jl (← field j "reprs")).mapM fun p => do return (← jsel (← p.getArrVal? 0), ← jt (← p.getArrVal? 1))
  return ⟨fun t => ((pats.lookup t).getD (.ok none) : R (Option (List Txt))).map (·.map fun l s => l.contains s), fun s => ((reprs.find? fun p => decide (p.1 = s)).map (·.2)).getD []⟩
/-- A stream that keeps what is written and fails at one of the writes -/
def logger (fail : Option Nat) : Stream (List Txt) := fun t l => if some l.length = fail then (some 7, l) else (none, t :: l)

def runCase (fn : String) (j : Json) : J Json := do
  let g := field j
  let stream (m : Stream (List Txt) → P (List Txt) Json) : J Json := do
    let r := m (logger ((← g "fail").getNat?.toOption)) (← jobj (← g "o"), [])
    return .arr #[pres id r.1, pobj r.2.1, .arr (r.2.2.reverse.map pt).toArray]
  let v ← match fn with
    | "std" => do pure (pres pt (stdR (← jfun (← g "f"))))
    | "strip_path" => do pure (pfun (stripPath (← jfun (← g "f"))))
    | "name" => do pure (pt (functionName (← jfun (← g "f"))))
    | "f8" => do pure (pt (f8 (← jnum (← g "x"))))
    | "count" => do pure (pres (toJson ·) (countCalls (← jcallers (← g "a"))))
    | "add_callers" => do pure (pres pcallers (addCallers (← jcallers (← g "a")) (← jcallers (← g "b"))))
    | "add_func" => do pure (pres pentry (addFuncStats (← jentry (← g "a")) (← jentry (← g "b"))))
    | "compare" => do
      let sel ← (← jl (← g "sel")).mapM fun p => do return ((← (← p.getArrVal? 0).getNat?), ← ji (← p.getArrVal? 1))
      let a ← (← jl (← g "a")).mapM ji
      let b ← (← jl (← g "b")).mapM ji
      pure (toJson (compare (fun x y : Int => decide (x < y)) sel (fun i => a.getD i 0) (fun i => b.getD i 0)))
    | "top" => do let r := topLevelStats (← jobj (← g "o")); pure (.arr #[pres unit r.2, pobj r.1])
    | "add" => do let r := addOne (← jobj (← g "o")) (← jobj (← g "p")); pure (.arr #[pres unit r.2, pobj r.1])
    | "strip" => do let r := stripDirs (← jobj (← g "o")); pure (.arr #[pres unit r.2, pobj r.1])
    | "reverse" => do pure (pobj (reverseOrder (← jobj (← g "o"))))
    | "callees" => do pure (pobj (calcCallees (calcCallees (← jobj (← g "o")))))
    | "sortdefs" => do pure (pobj (sortArgDefs sortDefault (← jobj (← g "o"))))
    | "sort" => do let r := sortStats sortDefault (← jobj (← g "o")) (← (← jl (← g "fields")).mapM jfield); pure (.arr #[pres unit r.2, pobj r.1])
    | "eval" => do
      let r := evalPrintAmount (← jout j) (← jsel (← g "sel")) (← (← jl (← g "l")).mapM jfun) (← jt (← g "msg"))
      pure (pres (fun r => .arr #[.arr (r.1.map pfun).toArray, pt r.2]) r)
    | "profile" => do
      pure (pres (fun s => .arr #[pnum s.totalTt, .arr (s.funcProfiles.map fun p => .arr #[pt p.1, pt p.2.ncalls, pnum (.f p.2.tottime), pnum p.2.percallTottime, pnum (.f p.2.cumtime), pnum p.2.percallCumtime,
        pt p.2.fileName, toJson p.2.lineNumber]).toArray]) (getStatsProfile (← jobj (← g "o"))))
    | "print_list" => do let X ← jout j; let s ← (← jl (← g "amount")).mapM jsel; stream fun W => do let r ← getPrintList W X s; pure (.arr #[toJson r.1, .arr (r.2.map pfun).toArray])
    | "print_stats" => do let X ← jout j; let s ← (← jl (← g "amount")).mapM jsel; stream fun W => do printStats W X s; pure .null
    | "print_callees" => do let X ← jout j; let s ← (← jl (← g "amount")).mapM jsel; stream fun W => do printCallees W X s; pure .null
    | "print_callers" => do let X ← jout j; let s ← (← jl (← g "amount")).mapM jsel; stream fun W => do printCallers W X s; pure .null
    | _ => throw s!"pstats.{fn}"
  return Json.mkObj [("ok", v)]
def handler : Handler := fun fn j => some (runCase fn j)
end PyLean.CoreLibs.PstatsMod
