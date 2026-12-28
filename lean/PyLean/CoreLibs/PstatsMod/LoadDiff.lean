import PyLean.CoreLibs.PstatsMod.Diff
import PyLean.CoreLibs.PstatsMod.All

/-! `pstats_load.*` cases, see difftest/corelibs_pstats_load.py: the calls of the world are logged, and their results come from the case. -/

namespace PyLean.CoreLibs.PstatsMod
open Lean PyLean.Diff PyLean.Binary64

structure LogW where
  log : List Json := []
  writes : Nat := 0
def LogW.add (w : LogW) (j : Json) : LogW := { w with log := j :: w.log }
def jexc (j : Json) : J Exc := do
  match ← jl j with
  | [k, v] => if k == "ext" then return .ext (← v.getNat?) else return .typeError (← jt v)
  | _ => throw "exc"
def jopt {α : Type} (f : Json → J α) (j : Json) : J (Option α) := match j with | .null => return none | j => do return some (← f j)
def jraw (j : Json) : J Raw := do
  (← jl j).mapM fun i => do match ← jl i with
    | [k, a] => if k == "m" then return .marker (← jexc a) else return .bad (← jexc a)
    | [_, a, b] => return .entry (← jfun a) (← jentry b)
    | _ => throw "raw"
def jres (j : Json) : J (R Raw) := do match ← jl j with
  | [k, v] => if k == "ok" then return .ok (← jraw v) else return .error (← jexc v)
  | _ => throw "res"
structure FileC where
  name : Txt
  opens : Option Exc
  raw : R Raw
  close : Option Exc
  stamp : Option Txt
  dump : Option Exc
structure ProfC where
  create : Option Exc
  raw : R Raw
  clear : Option Exc
def jfile (j : Json) : J FileC := do
  let g := field j
  return ⟨← jt (← g "name"), ← jopt jexc (← g "open"), ← jres (← g "raw"), ← jopt jexc (← g "close"), ← jopt jt (← g "stamp"), ← jopt jexc (← g "dump")⟩
def jprof (j : Json) : J ProfC := do
  let g := field j
  return ⟨← jopt jexc (← g "create"), ← jres (← g "raw"), ← jopt jexc (← g "clear")⟩
def praw (r : Raw) : Json := .arr (r.map fun | .entry f e => .arr #["e", pfun f, pentry e] | .marker _ => .arr #["m"] | .bad _ => .arr #["b"]).toArray
def table {α : Type} (j : Json) (k : String) (f : Json → J α) : J (List (Txt × α)) := do (← jl (← field j k)).mapM fun p => do return (← jt (← p.getArrVal? 0), ← f (← p.getArrVal? 1))
def jworld (j : Json) : J (World LogW) := do
  let g := field j
  let files ← (← jl (← g "files")).mapM jfile
  let profs ← (← jl (← g "profs")).mapM jprof
  let fail := (← g "fail").getNat?.toOption
  let wexc ← getNat j "wexc"
  let reprs ← table j "treprs" jt
  let split ← table j "split" fun v => do (← jl v).mapM jt
  let ints ← table j "ints" ji
  let floats ← table j "floats" fun v => do return F64.ofBits (← v.getNat?)
  let excs ← (← jl (← g "excs")).mapM fun e => do
    let h := field e
    return ((← getNat e "id"), (← getBool e "os"), (← getBool e "exc"), (← jt (← h "str")), (← jt (← h "cls")), (← jopt jt (← h "arg1")))
  let find (e : Exc) : Option (Nat × Bool × Bool × Txt × Txt × Option Txt) := match e with | .ext n => excs.find? (·.1 = n) | _ => none
  let file (t : Txt) := files.findIdx (·.name = t)
  return {
    write := fun s t w => if some w.writes = fail then (some wexc, { w with writes := w.writes + 1 }) else (none, { w.add (.arr #["write", toJson s, pt t]) with writes := w.writes + 1 })
    opens := fun t wb w => (match files[file t]? with | some f => (match f.opens with | some e => .error e | none => .ok (file t)) | none => .error (.ext 1), w.add (.arr #["open", pt t, if wb then "wb" else "rb"]))
    load := fun n w => (match files[n]? with | some f => f.raw | none => .error (.ext 1), w.add (.arr #["load", toJson n]))
    dump := fun n s w => (match (files[n]?).bind (·.dump) with | some e => .error e | none => .ok (), w.add (.arr #["dump", toJson n, .arr (s.map fun p => .arr #[pfun p.1, pentry p.2]).toArray]))
    close := fun n w => ((files[n]?).bind (·.close), w.add (.arr #["close", toJson n]))
    stamp := fun t w => ((files[file t]?).bind (·.stamp), w.add (.arr #["stamp", pt t]))
    create := fun n w => ((profs[n]?).bind (·.create), w.add (.arr #["create", toJson n]))
    getStats := fun n w => (match profs[n]? with | some p => p.raw | none => .error (.ext 1), w.add (.arr #["get", toJson n]))
    clear := fun n w => ((profs[n]?).bind (·.clear), w.add (.arr #["clear", toJson n]))
    repr := fun t => (reprs.lookup t).getD (tx "?"), reprObj := fun n => tx "<obj " ++ digits n ++ tx ">", reprCls := fun b => tx (if b then "<class '__main__.SampledStats'>" else "<class '__main__.Stats'>")
    isOS := fun e => ((find e).map (·.2.1)).getD false, isExc := fun e => ((find e).map (·.2.2.1)).getD true
    str := fun e => match e with | .typeError t => t | .raised _ t => t | e => ((find e).map (·.2.2.2.1)).getD [], cls := fun e => match e with | .typeError _ => tx "TypeError" | .raised c _ => c | e => ((find e).map (·.2.2.2.2.1)).getD []
    arg1 := fun e => (find e).bind (·.2.2.2.2.2), split := fun t => (split.lookup t).getD [], toInt := fun t => ints.lookup t, toFloat := fun t => floats.lookup t }
def jobj' (j : Json) : J Obj := do
  let a ← (← jl (← field j "sortarg")).mapM fun p => do
    return (← jt (← p.getArrVal? 0), ← (← jl (← p.getArrVal? 1)).mapM (fun q => do return ((← (← q.getArrVal? 0).getNat?), ← ji (← q.getArrVal? 1))), ← jt (← p.getArrVal? 2))
  return { ← jobj j with sortArg := a }
def jarg (j : Json) : J Arg := do match ← jl j with
  | [k, v] => match k with | "f" => return .file (← jt v) | "p" => return .profile (← v.getNat?) | "o" => return .other (← v.getNat?) | _ => return .none
  | _ => throw "arg"
def jitem (j : Json) : J (Option Item) := do match ← jl j with
  | [_] => return none
  | [_, o, n] => return some <| .stats (← jobj' o) (← n.getNat?)
  | _ => return some (.arg (← jarg j))
def pfull (o : Obj) : Json := .arr #[toJson o.sampled, pobj o]
def plog (w : LogW) : Json := .arr w.log.reverse.toArray

def runLoad (fn : String) (j : Json) : J Json := do
  let g := field j
  let W ← jworld j
  let w : LogW := {}
  let cmd (b : B LogW) : J Json := do
    let st ← jopt jobj' (← g "o")
    let s : Browser := { prompt := ← jt (← g "prompt"), stats := st }
    let r := b (s, w)
    return .arr #[pres (fun | none => .null | some n => toJson n) r.1, pt r.2.1.prompt, (match r.2.1.stats with | none => .null | some o => pfull o), plog r.2.2]
  let v ← match fn with
    | "load" => do 
      let o ← jobj' (← g "o")
      let r := loadStats W (o.sampled, o.stats.map fun p => .entry p.1 p.2, o.files) (← jarg (← g "arg")) w
      pure (.arr #[pres unit r.1, toJson r.2.1.1, praw r.2.1.2.1, .arr (r.2.1.2.2.map pt).toArray, plog r.2.2])
    | "new" => do
      let s ← jopt (fun j => do return ((← (← j.getArrVal? 0).getNat?), ← (← j.getArrVal? 1).getBool?)) (← g "stream")
      let items := (← (← jl (← g "items")).mapM jitem).filterMap id
      let r := if ← getBool j "sampled" then newSampled W items s w else newStats W false items s w
      pure (.arr #[pres (fun r => .arr #[pfull r.1, toJson r.2]) r.1, plog r.2])
    | "add" => do let r := addItems W (← jobj' (← g "o")) (← (← jl (← g "items")).mapM jitem) w; pure (.arr #[pres unit r.1, pfull r.2.1, plog r.2.2])
    | "dump" => do let r := dumpStats W (← jobj' (← g "o")) (← jt (← g "name")) w; pure (.arr #[pres unit r.1, plog r.2])
    | "factory" => do let r := factory W (← jraw (← g "raw")) w; pure (.arr #[pres pfull r.1, plog r.2])
    | "browser" => do let r := newBrowser W (← jopt jt (← g "profile")) w; pure (.arr #[pres (fun s => .arr #[pt s.prompt, (match s.stats with | none => .null | some o => pfull o)]) r.1, plog r.2])
    | "sortkey" => do
      let mem (m : Member) : Json := .arr #[pt m.value, .arr (m.all.map pt).toArray]
      let r := sortKeyNew (← (← jl (← g "values")).mapM jt) (← table j "map" fun v => do return ⟨← jt v, []⟩)
      pure (.arr #[pres mem r.1, .arr (r.2.map fun p => .arr #[pt p.1, mem p.2]).toArray])
    | "small" => do
      let a ← table j "attrs" ji
      let v ← getInt j "value"
      let r := match ← getStr j "kind" with | "comp" => (none, tupleCompInit a v) | "shim" => (none, shimInit a v) | _ => shimCreate a
      pure (.arr #[(match r.1 with | none => .null | some n => toJson n), .arr (r.2.map fun p => .arr #[pt p.1, toJson p.2]).toArray])
    | "complete" => do pure (.arr ((completeSort (← jt (← g "line"))).map pt).toArray)
    | "postcmd" => do let s ← getNat j "stop"; pure (match postcmd (· != 0) s [] with | none => .null | some n => toJson n)
    | "cmd" => do
      let line ← jt (← g "line")
      let X ← jout j
      match ← getStr j "name" with
      | "do_add" => cmd (doAdd W line) | "do_read" => cmd (doRead W line) | "do_reverse" => cmd (doReverse W line) | "do_strip" => cmd (doStrip W line) | "do_sort" => cmd (doSort W line)
      | "do_EOF" => cmd (doEOF W line) | "do_quit" => cmd (doQuit line) | "do_stats" => cmd (generic W X .stats line) | "do_callees" => cmd (generic W X .callees line) | "do_callers" => cmd (generic W X .callers line)
      | "generic_help" => cmd (genericHelp W) | "help_stats" => cmd (helpReport W .stats) | "help_callees" => cmd (helpReport W .callees) | "help_callers" => cmd (helpReport W .callers)
      | n => cmd (help W (n.drop 5).toString)
    | _ => throw s!"pstats_load.{fn}"
  return Json.mkObj [("ok", v)]
def loadHandler : Handler := fun fn j => some (runLoad fn j)
end PyLean.CoreLibs.PstatsMod
