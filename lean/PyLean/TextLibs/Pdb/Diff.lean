import PyLean.TextLibs.Bd.Diff
import PyLean.TextLibs.Pdb.FindWrong
import PyLean.TextLibs.Pdb.Cmd
import PyLean.TextLibs.Pdb.Run
import PyLean.TextLibs.Pdb.Show
import PyLean.TextLibs.Pdb.Stop
import PyLean.TextLibs.Pdb.OutDiff

/-! `pdb.*` difftest cases, see difftest/textlibs_pdb.py -/

namespace PyLean.TextLibs.Pdb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (W T E err ri ro rl rn rb jo jl ji jn je)
/-- A text; one with a lone surrogate comes, and goes back, as an object with its code points. -/
def rt (j : Json) : Except String T := match j with | .str _ => Dom.rt j | j => do rl rn (← field j "u")
def jt (t : T) : Json := if t.any (fun c => 0xd800 ≤ c && c < 0xe000) then Json.mkObj [("u", jl (t.map jn))] else Dom.jt t

def rinstr (j : Json) : Except String Instr := do return ⟨← rt (← Dom.ix j 0), ← ro ri (← Dom.ix j 1)⟩
def rcode (j : Json) : Except String Code := do return ⟨← rt (← Dom.ix j 0), ← ri (← Dom.ix j 1), ← rl rinstr (← Dom.ix j 2)⟩
def rexc (j : Json) : Except String E := do return err (← j.getStr?) []
/-- An exception of the reading or of compile: its class; the arguments are those that the test got. -/
def jans (args : Bool) (r : Ans) : Json := match r with
  | .ok v => jo (fun p => jl [jt p.1, jt p.2.1, ji p.2.2]) v
  | .error e => jl [toJson "exc", toJson e.cls, if args = true then jl (e.args.map Bd.jarg) else .null]
/-! ### The commands -/
def rcodeO (j : Json) : Except String CodeO := do return ⟨← rt (← Dom.ix j 0), ← rcode (← Dom.ix j 1)⟩
def rlook (f : Json → Except String α) (j : Json) : Except String (Look α) := match j with
  | .str "no" => pure .no
  | .str _ => pure .raises
  | j => .has <$> f j
def robj1 (j : Json) (f : Look Obj) : Except String Obj := do return .mk f (← rlook rcodeO (← Dom.ix j 1)) (← rlook (fun j => do rn (← Dom.ix j 0)) (← Dom.ix j 2))
def robj (j : Json) : Except String Obj := do robj1 j (← rlook (fun j => robj1 j .no) (← Dom.ix j 0))
def rraised (j : Json) : Except String Raised := do return ⟨⟨← (← Dom.ix j 0).getStr?, []⟩, ← rb (← Dom.ix j 1), ← rl rt (← Dom.ix j 2)⟩
def rpair (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do return (← f (← Dom.ix j 0), ← g (← Dom.ix j 1))
abbrev Op := C Json
def unit (c : C Unit) : Op := do c; return .null
def rop (env : Env) (j : Json) : Except String Op := do
  let t (i : Nat) := do rt (← Dom.ix j i)
  let place (r : Option (T × T × Int)) : Json := jo (fun p => jl [jt p.1, jt p.2.1, ji p.2.2]) r
  match ← (← Dom.ix j 0).getStr? with
  | "break" => return unit (doBreak env 9 (← t 1))
  | "tbreak" => return unit (doTbreak env 9 (← t 1))
  | "enable" => return unit (doEnable env (← t 1))
  | "disable" => return unit (doDisable env (← t 1))
  | "condition" => return unit (doCondition env (← t 1))
  | "ignore" => return unit (doIgnore env (← t 1))
  | "clear" => return unit (doClear env (← t 1))
  | "commands" =>
    let lines ← rl rt (← Dom.ix j 2); let e ← ro (fun j => do return (⟨← j.getStr?, []⟩ : E)) (← Dom.ix j 3)
    let rec loop : List T → C Unit
      | [] => match e with | some e => raise e | none => pure ()
      | l :: r => if l = 0 :: cs "del" then (do modify fun p => { p with cmds := match p.bnum with | some b => Bd.ddel b p.cmds | none => p.cmds }; loop r) else do if (← defLine env l) = true then pure () else loop r
    let seen : C Unit := do modify fun p => { p with out := p.out ++ p.prompt ++ (if p.defining = true then cs "+" else cs "-") }; loop lines
    return unit (doCommands env seen (← t 1))
  | "line" => let l ← t 1; return do return toJson (← defLine env l)
  | "silence" => return unit (silence (← t 1))
  | "last" => return unit (restoreLast (← t 1))
  | "lookup" => let n ← t 1; return pure (jo jt (lookup env 9 n))
  | "lineinfo" => let n ← t 1; return do return place (← lineinfo env 9 n)
  | "check" => let f ← t 1; let l ← ri (← Dom.ix j 2); let g ← ro rn (← Dom.ix j 3); return do return ji (← checkline env f l g)
  | "default" => return do return jt (← defaultFile)
  | "hit" => let i ← rn (← Dom.ix j 1); let n ← rn (← Dom.ix j 2); return unit (modify fun p => if i < p.w.top then { p with w := p.w.setBp i fun b => { b with hits := n } } else p)
  | "confirm" => let a ← t 1; let b ← t 2; return do return jt (← confirm env a b)
  | "doc" => let a ← t 1; let u ← rb (← Dom.ix j 2); return do return jt (helpDoc a u (← get))
  | "message" => let a ← t 1; let e ← ro rt (← Dom.ix j 2); return unit (match e with | none => message a | some e => message a e)
  | "error" => return unit (error (← t 1))
  | "compile" => let a ← t 1; return do return (match ← compileO env a with | .str t => jl [toJson "str", jt t] | .rstr t => jl [toJson "_rstr", jt t])
  | x => throw s!"pdb op {x}"
def dumpP (p : P) : Json := jl [jl (p.w.bynum.map (jo jn)), jl ((List.range p.w.top).map fun i => Bd.dumpBp (p.w.bp i)), jl (p.w.breaks.map fun x => jl [jt x.1, jl (x.2.map ji)]),
  jl (p.cmds.map fun x => jl [ji x.1, jl (x.2.map jt)]), toJson p.defining, jo ji p.bnum, jt p.prompt, jl (p.queue.map jt), jt p.lastcmd]
def runCmds (j : Json) : Except String Json := do
  let assoc {α : Type} (f : String) (g : Json → Except String α) : Except String (List (T × α)) := do rl (rpair rt g) (← field j f)
  let evals ← assoc "evals" (ro robj); let exists_ ← assoc "exists" rb; let links ← assoc "links" rt
  let evalC ← assoc "conds" (ro rraised); let docs ← assoc "docs" (ro rt); let meths ← assoc "methods" rt
  let inputs ← assoc "inputs" fun j => do match j with | .arr _ => return (.error ⟨← (← Dom.ix j 0).getStr?, []⟩ : Except E T) | _ => return .ok (← rt j)
  let files ← assoc "files" (rl rt)
  -- what linecache gave during each command
  let cached ← rl (rl fun p => do return ((← rt (← Dom.ix p 0), ← ro rn (← Dom.ix p 1)), ← rl rt (← Dom.ix p 2))) (← field j "cached")
  let rcomp (r : Json) : Except String Comp := match r with
    | .null => pure Comp.exc
    | r => do let l ← rl rcode r; pure (Comp.code l)
  let execs ← rl (fun p => do return ((← rt (← Dom.ix p 0), ← rt (← Dom.ix p 1)), ← rcomp (← Dom.ix p 2))) (← field j "execs")
  let glob ← ro rn (← field j "globals")
  let odd := err "NOT IN THE TABLE" []
  let path ← rl rt (← field j "path")
  let env (cached : List ((T × Option Nat) × List T)) : Env := {
    compile := fun t f m => match evalC.lookup t with | some r => if f = cs "<stdin>" ∧ m = cs "eval" then r else some ⟨odd, false, []⟩ | none => some ⟨odd, false, []⟩
    eval := fun t _ => (evals.lookup t).join
    globals := fun _ => glob.getD 99
    path := path
    exists_ := fun t => (exists_.lookup t).getD true
    link := fun t => links.lookup t
    lines := fun f g => (cached.lookup (f, g)).getD (List.replicate 100 (cs "NOT IN THE TABLE"))
    io := ⟨fun f => match files.lookup f with | some l => .lines l none | none => .os, fun _ => [], fun t f m => if m = cs "exec" then (execs.lookup (t, f)).getD (.base odd) else .base odd⟩
    input := fun t => (inputs.lookup t).getD (.error odd)
    doc := fun t => (docs.lookup t).join
    method := fun t => meths.lookup t }
  let w : W := { cwd := ← rt (← field j "cwd"), fr := fun _ => { line := 1, code := ⟨((do rt (← field j "curfile")).toOption.getD []), [], 1, false, []⟩ } }
  let p : P := { w := w, cur := if glob.isSome then some 0 else none, main := ← rt (← field j "main"), prompt := ← rt (← field j "prompt"), queue := ← rl rt (← field j "queue") }
  let ops ← (cached.zip (← (← field j "ops").getArr?).toList).mapM fun (c, o) => do return (c, ← rop (env c) o)
  let (out, p) := ops.foldl (fun (out, p) (c, o) => match o { p with out := [], w := { p.w with files := fun f => (c.lookup (f, none)).getD (List.replicate 100 (cs "NOT IN THE TABLE")) } } with
    | (.ok v, p) => (out ++ [jl [v, jt p.out, dumpP p]], p)
    | (.error e, p) => (out ++ [jl [jl [toJson "exc", toJson e.cls], jt p.out, dumpP p]], p)) (([] : List Json), p)
  return jl out
/-! ### Moving in the stack, and running -/
def jerr (e : E) : Json := jl [toJson "exc", toJson e.cls, jl (e.args.map fun a => match a with | .s t => jt t | _ => .null)]
def rerr (j : Json) : Except String E := do return ⟨← (← Dom.ix j 0).getStr?, ← rl (fun j => do return .s (← rt j)) (← Dom.ix j 1)⟩
def rtry (f : Json → Except String α) (j : Json) : Except String (Except E α) := do
  match j with | .arr #[.str "exc", e] => .error <$> rerr e | j => .ok <$> f j
def rstep (env : Env) (o : Json) : Except String Op := do
  let t (i : Nat) := do rt (← Dom.ix o i)
  let ans (c : C Answer) : Op := do return jo ji (← c)
  match ← (← Dom.ix o 0).getStr? with
  | "where" => return unit (doWhere env (← t 1))
  | "trace" => let n ← ro ri (← Dom.ix o 1); let given ← rb (← Dom.ix o 2); return unit (if given = true then printTrace env n else printTrace env)
  | "entry" => let f ← rn (← Dom.ix o 1); let l ← ro ri (← Dom.ix o 2); let q ← ro rt (← Dom.ix o 3); return unit (printEntry env (f, l) q)
  | "select" => return unit (selectFrame env (← ri (← Dom.ix o 1)))
  | "up" => return unit (doUp env (← t 1))
  | "down" => return unit (doDown env (← t 1))
  | "until" => return ans (doUntil env (← t 1))
  | "step" => return ans (doStep env (← t 1))
  | "next" => return ans (doNext env (← t 1))
  | "return" => return ans (doReturn env (← t 1))
  | "continue" => return ans (doContinue env (← t 1))
  | "run" => return ans (doRun (← t 1))
  | "jump" => return ans (doJump env (← t 1))
  | "quit" => return ans (doQuit env (← t 1))
  | "EOF" => return ans (doEOF env (← t 1))
  | "conv" => let f ← rn (← Dom.ix o 1); let v ← rn (← Dom.ix o 3); return unit (setConv env f (← t 2) v)
  | "hits" => return unit bpCommands
  | "onecmd" =>
    let l ← t 1; let e ← ro rerr (← Dom.ix o 2)
    let say (a b : T) (n : Int) : C Json := do message (a ++ b); match e with | some e => raise e | none => return ji n
    return do match ← onecmd env (fun t => say (cs "base:") t 7) (fun n => if n = cs "_pdbcmd_x" then some fun t => say (cs "x:") t 8 else none) l with | .inl j => return j | .inr b => return toJson b
  | x => throw s!"pdb step {x}"
def dumpS (n : Nat) (s : P) : Json :=
  let w := s.w
  jl [jl [jo jn w.stopf, jo jn w.retf, ji w.stopl, toJson w.quitting, jo jn w.cmdf, jo ji w.cmdl, toJson w.opcodes, jo jn w.current, toJson w.on.isSome],
    jl ((List.range n).map fun i => jl [ji (w.fr i).line, toJson (w.fr i).trace, toJson (w.fr i).ops, toJson (w.fr i).lns]), jl (w.saved.map fun p => jn p.1),
    jl [jl (s.stack.map fun x => jl [jn x.1, jo ji x.2]), jn s.index, jo jn s.cur, jo ji s.lineno, toJson s.userQuit, jl (s.queue.map jt), jt s.lastcmd],
    jl (s.cmds.map fun x => jl [ji x.1, jl (x.2.map jt)]), jl (s.conv.map fun x => jl [jn x.1, jl (x.2.map fun y => jl [jt y.1, jn y.2])]),
    jl (s.argv.map jt), jn s.handler, jo jn s.previous, jn s.replies.length]
def runSteps (j : Json) : Except String Json := do
  let frames ← rl Bd.rframe (← field j "frames")
  let fr := fun i => frames.getD i { line := 0, code := ⟨[], [], 0, false, []⟩ }
  let globals ← rl rn (← field j "globals")
  let rvs ← rl (rtry (ro rt)) (← field j "rvs")
  let files ← rl (rpair rt (rl rt)) (← field j "files")
  let jumps ← rl (rpair ri (rtry ri)) (← field j "jumps")
  let docs ← rl (rpair rt (ro rt)) (← field j "docs")
  let meths ← rl (rpair rt rt) (← field j "methods")
  let noLines ← rl rn (← field j "noLines")
  let caller ← ro rn (← field j "caller"); let sigErr ← ro rerr (← field j "sigErr"); let ps1 ← rb (← field j "ps1"); let pre ← rt (← field j "prefix")
  let env : Env := { io := ⟨fun _ => .os, fun _ => [], fun _ _ _ => .exc⟩
                     doc := fun t => (docs.lookup t).join
                     method := fun t => meths.lookup t
                     globals := fun f => globals.getD f 0
                     rv := fun f => rvs.getD f (.ok none)
                     color := fun t => cs "<" ++ t ++ cs ">"
                     linePrefix := pre, caller := caller, sigErr := sigErr, ps1 := ps1
                     noLine := fun f => noLines.contains f
                     setline := fun f n => if noLines.contains f then .error (err "ValueError" (cs "can only jump from a 'line' trace event")) else (jumps.lookup n).getD (.error (err "NOT IN THE TABLE" [])) }
  let b ← field j "bdb"
  let w : W := { fr := fr, cwd := ← rt (← field j "cwd"), files := fun f => (files.lookup f).getD [cs "NOT IN THE TABLE"], on := some .dispatch,
                 bot := ← ro rn (← Dom.ix b 0), enter := ← ro rn (← Dom.ix b 1), opcodes := ← rb (← Dom.ix b 2), current := ← ro rn (← Dom.ix b 3),
                 breaks := if ← rb (← Dom.ix b 4) then [(cs "f", [1])] else [], saved := ← rl (fun p => do return (← rn (← Dom.ix p 0), ← rb (← Dom.ix p 1), ← rb (← Dom.ix p 2))) (← Dom.ix b 5) }
  let q ← field j "pdb"
  let s : P := { w := w, stack := ← rl (rpair rn (ro ri)) (← Dom.ix q 0), index := ← rn (← Dom.ix q 1), cur := ← ro rn (← Dom.ix q 2), lineno := ← ro ri (← Dom.ix q 3), mode := ← ro rt (← Dom.ix q 4),
                 nosigint := ← rb (← Dom.ix q 5), colorize := ← rb (← Dom.ix q 6), queue := ← rl rt (← Dom.ix q 7), lastcmd := ← rt (← Dom.ix q 8), cmds := ← rl (rpair ri (rl rt)) (← Dom.ix q 9),
                 argv := ← rl rt (← Dom.ix q 10), replies := ← rl (rtry rt) (← Dom.ix q 11), prompt := ← rt (← Dom.ix q 12), defining := ← rb (← Dom.ix q 13), bnum := ← ro ri (← Dom.ix q 14) }
  let ops ← rl (rstep env) (← field j "ops")
  let (out, _) := ops.foldl (fun (out, s) o => match o { s with out := [] } with
    | (.ok v, s) => (out ++ [jl [v, jt s.out, dumpS frames.length s]], s)
    | (.error e, s) => (out ++ [jl [jerr e, jt s.out, dumpS frames.length s]], s)) (([] : List Json), s)
  return jl out
/-! ### Values, lines, display, aliases -/
def rbig (j : Json) : Except String Raised := do return ⟨← rerr j, ← rb (← Dom.ix j 2), ← rl rt (← Dom.ix j 3)⟩
def ranswer (f : Json → Except String α) (j : Json) : Except String (Except SrcErr α × List T) := match j with
  | .arr #[.str "exc", r, t, os, ty] => do let r ← rbig r; return (.error ⟨r.e, ← rb os, ← rb ty, ← rt t⟩, if r.exc = true then cs "e" :: r.lines else r.lines)
  | j => do return (.ok (← f j), [])
/-- The entry i of the log, when it is of this kind and has these arguments -/
def entry (log : Array (String × Json × Json)) (i : Nat) (kind : String) (args : Json) : Except String Json := match log[i]? with
  | some (k, a, r) => if k = kind ∧ a.compress = args.compress then .ok r else .error "other call"
  | none => .error "no call"
def notAsked (kind : String) : E := err "NOT ASKED" (cs kind)
def lookR (log : Array (String × Json × Json)) (kind : String) (f : Json → Except String α) (i : Nat) (args : Json) : Except Raised α :=
  match entry log i kind args >>= ranswer f with
  | .ok (.ok a, _) => .ok a
  | .ok (.error e, l) => .error ⟨e.e, l.head? == some (cs "e"), if l.head? == some (cs "e") then l.tail else l⟩
  | .error m => .error ⟨notAsked (kind ++ m), false, []⟩
def rcodeV (j : Json) : Except String CodeV := do
  let get {β : Type} (f : Json → Except String β) (j : Json) : Except String (Except E β) := match j with | .arr #[.str "exc", r] => .error <$> rerr r | j => .ok <$> f j
  return ⟨← get rb (← Dom.ix j 0), ← get rt (← Dom.ix j 1)⟩
def jval : Val → Json | .obj n => jl [toJson "o", jn n] | .failed t => jl [toJson "f", jt t]
def jgot : Val → Json | .obj n => jn n | .failed t => jl [toJson "f", jt t]
def rval (j : Json) : Except String Val := do match j with | .arr #[.str "o", n] => return .obj (← rn n) | j => return .failed (← rt (← Dom.ix j 1))
def rshow (env : Env) (o : Json) : Except String Op := do
  let t (i : Nat) := do rt (← Dom.ix o i)
  match ← (← Dom.ix o 0).getStr? with
  | "args" => return unit (doArgs env (← t 1))
  | "retval" => return unit (doRetval env (← t 1))
  | "getval" => let a ← t 1; return do return jn (← getval env a)
  | "except" => let a ← t 1; let f ← ro rn (← Dom.ix o 2); let g ← rb (← Dom.ix o 3); return do return jgot (← if f.isSome || g then getvalExcept env a f else getvalExcept env a)
  | "excepthook" => return unit (errorExc (← ro rbig (← Dom.ix o 1)))
  | "msg" => let a ← t 1; let b ← rb (← Dom.ix o 2); return unit (msgVal env a (if b = true then env.pretty else env.reprV))
  | "repr" => let v ← rval (← Dom.ix o 1); let x ← t 2; return do return jt (← safeRepr env v x)
  | "hook" => return unit (displayhook env (← ro rn (← Dom.ix o 1)))
  | "p" => return unit (doP env (← t 1))
  | "pp" => return unit (doPp env (← t 1))
  | "list" => return unit (doList env (← t 1))
  | "longlist" => return unit (doLonglist env (← t 1))
  | "source" => return unit (doSource env (← t 1))
  | "lines" =>
    let l ← rl rt (← Dom.ix o 1); let s ← ri (← Dom.ix o 2); let b ← ro (rl ri) (← Dom.ix o 3); let f ← ro rn (← Dom.ix o 4)
    return unit (match b with | none => (match f with | none => printLines env l s | some f => printLines env l s (frame := some f)) | some b => printLines env l s b f)
  | "getlines" =>
    let x := ← Dom.ix o 1; let n ← rn (← Dom.ix x 1); let v ← (← Dom.ix x 0).getStr?
    return fun s => match sourcelines env (if v = "o" then .inl n else .inr n) s with | (.ok (l, n), s) => (.ok (jl [jl (l.map jt), ji n]), s) | (.error e, s) => (.error e.e, s)
  | "whatis" => return unit (doWhatis env (← t 1))
  | "display" => return unit (doDisplay env (← t 1))
  | "undisplay" => return unit (doUndisplay (← t 1))
  | "show" => return unit (showDisplay env)
  | "status" => return unit do message (cs "trace 0"); validate env; showDisplay env
  | "nostack" => return unit (frameStatus env [])
  | "validate" => return unit (validate env)
  | "cundisplay" => let a ← t 1; return do return jl ((completeUndisplay a [] 1 2 (← get)).map jt)
  | "cunalias" => let a ← t 1; return do return jl ((completeUnalias a [] 1 2 (← get)).map jt)
  | "alias" => return unit (doAlias (← t 1))
  | "unalias" => return unit (doUnalias env (← t 1))
  | "frame" => let f ← ro rn (← Dom.ix o 1); return unit (modify fun s => { s with cur := f })
  | x => throw s!"pdb show {x}"
def runShow (j : Json) : Except String Json := do
  let log ← rl (fun p => do return (← (← Dom.ix p 0).getStr?, ← Dom.ix p 1, ← Dom.ix p 2)) (← field j "log")
  let log := log.toArray
  let frames ← rl (fun f => do
    let q ← Dom.ix f 2
    let c : Params := ⟨← rn (← Dom.ix q 0), ← rn (← Dom.ix q 1), ← rb (← Dom.ix q 2), ← rb (← Dom.ix q 3), ← rl rt (← Dom.ix q 4)⟩
    return (← ri (← Dom.ix f 0), ← rt (← Dom.ix f 1), c, ← rl (rpair rt rn) (← Dom.ix f 3))) (← field j "frames")
  let docs ← rl (rpair rt (ro rt)) (← field j "docs")
  let conds ← rl (rpair rt (ro rraised)) (← field j "conds")
  let noLines ← rl rn (← field j "noLines")
  let look {α : Type} (kind : String) (f : Json → Except String α) (i : Nat) (a : List Json) : Except Raised α := lookR log kind f i (jl a)
  let text (kind : String) (i v : Nat) : Except Raised T := look kind rt i [jn v]
  let env : Env := {
    io := ⟨fun _ => .os, fun _ => [], fun _ _ _ => .exc⟩
    doc := fun t => (docs.lookup t).join
    compile := fun t f m => match conds.lookup t with | some r => if f = cs "<stdin>" ∧ m = cs "eval" then r else some ⟨notAsked "", false, []⟩ | none => some ⟨notAsked "", false, []⟩
    color := fun t => cs "<" ++ t ++ cs ">"
    evalV := fun i t f => look "eval" rn i [jt t, jn f]
    reprV := text "repr"
    pretty := text "pformat"
    neV := fun i a b => match look "ne" rb i [jval a, jval b] with
      | .error r => if r.e.cls = "NOT ASKED" then look "ne" rb i [jval b, jval a] else .error r
      | r => r
    method_ := fun i v => look "method" rcodeV i [jn v]
    code_ := fun i v => look "code" rcodeV i [jn v]
    isType := fun i v => look "istype" rb i [jn v]
    qual := fun i v => look "qual" (rpair rt rt) i [jn v]
    typeText := text "type"
    source := fun i x =>
      let a := match x with | .inl v => [toJson "o", jn v] | .inr f => [toJson "r", jn f]
      match entry log i "source" (jl a) >>= ranswer (rpair (rl rt) ri) with
      | .ok (r, _) => r
      | .error m => .error ⟨notAsked m, false, false, []⟩
    noLine := fun f => noLines.contains f
    getlines := fun i f g => match look "lines" (rl rt) i [jt f, jn g] with | .ok l => .ok l | .error r => .error r.e
    mtime := fun i f => look "mtime" ri i [jt f]
    params := fun f => (frames[f]?.map (·.2.2.1)).getD {}
    locals := fun _ f => (frames[f]?.map (·.2.2.2)).getD [] }
  let q ← field j "pdb"
  let w : W := { cwd := ← rt (← field j "cwd"), breaks := ← rl (rpair rt (rl ri)) (← Dom.ix q 4)
                 fr := fun i => let f := frames.getD i (0, [], {}, []); { line := f.1, code := ⟨f.2.1, [], 1, false, []⟩ } }
  let s : P := { w := w, cur := ← ro rn (← Dom.ix q 0), lineno := ← ro ri (← Dom.ix q 1), colorize := ← rb (← Dom.ix q 2), prompt := ← rt (← Dom.ix q 3), tbLines := ← rl (rpair rn (ro ri)) (← Dom.ix q 5), mtimes := ← rl (rpair rt ri) (← Dom.ix q 6) }
  let ops ← rl (rshow env) (← field j "ops")
  let dump (s : P) : Json := jl [jt s.lastcmd, jo ji s.lineno, jl (s.displaying.map fun x => jl [jo jn x.1, jl (x.2.map fun y => jl [jt y.1, jval y.2])]), jl (s.aliases.map fun x => jl [jt x.1, jt x.2]), jl (s.mtimes.map fun x => jl [jt x.1, ji x.2]), jn s.tick]
  let (out, _) := ops.foldl (fun (out, s) o => match o { s with out := [] } with
    | (.ok v, s) => (out ++ [jl [v, jt s.out, dump s]], s)
    | (.error e, s) => (out ++ [jl [jerr e, jt s.out, dump s]], s)) (([] : List Json), s)
  return jl out
/-! ### Lines before they run, the chain of exceptions, the state of a stop -/
def rtok (j : Json) : Except String Tok := do
  let two (j : Json) := rpair rn rn j
  return ⟨← rb (← Dom.ix j 0), ← rb (← Dom.ix j 1), ← rt (← Dom.ix j 2), ← two (← Dom.ix j 3), ← two (← Dom.ix j 4)⟩
def rtbe (j : Json) : Except String TbE := do return ⟨← rn (← Dom.ix j 0), ← ri (← Dom.ix j 1), ← rl (rpair ri (ro ri)) (← Dom.ix j 2), ← ri (← Dom.ix j 3)⟩
def rchain (env : Env) (o : Json) : Except String Op := do
  let t (i : Nat) := do rt (← Dom.ix o i)
  match ← (← Dom.ix o 0).getStr? with
  | "vars" => let a ← t 1; return do return jt (← convVars env a)
  | "precmd" => let a ← t 1; return do return jt (← precmd env 8 a)
  | "chain" =>
    let x ← Dom.ix o 1; let k ← (← Dom.ix x 0).getStr?; let v ← Dom.ix x 1
    let x ← (if k = "x" then .inr <$> rn v else .inl <$> ro (rl rtbe) v : Except String (Option (List TbE) ⊕ Nat))
    return do let (l, t) ← tbAndExceptions env x; return jl [jl (l.map jn), jo (fun t => jl (t.map fun (e : TbE) => jl [jn e.frame, ji e.line])) t]
  | "hold" =>
    let l ← rl rn (← Dom.ix o 1); let e ← ro rerr (← Dom.ix o 2)
    return hold l do let s ← get; message (Bd.num s.chainIx ++ cs " " ++ Bd.num s.chained.length); match e with | some e => raise e | none => return .null
  | "forget" => return unit (forget env)
  | "reset" => return unit (reset env)
  | "save" => let f ← ro rn (← Dom.ix o 1); return unit (saveMtimes env (Bd.fuel f) f)
  | "setup" => return unit (setup env (← ro rn (← Dom.ix o 1)) (← ro (rl rtbe) (← Dom.ix o 2)))
  | "exceptions" => let a ← t 1; return unit fun s => doExceptions { env with rv := fun f => .ok ((((Bd.dget f s.locs).getD []).lookup (cs "__return__")).map fun l => cs "v" ++ Bd.num (l.headD 0)) } a s
  | "interaction" =>
    let f ← ro rn (← Dom.ix o 1); let x ← Dom.ix o 2; let k ← (← Dom.ix x 0).getStr?; let v ← Dom.ix x 1
    let x ← (if k = "x" then .inr <$> rn v else .inl <$> ro (rl rtbe) v : Except String (Option (List TbE) ⊕ Nat))
    let act ← (← Dom.ix o 3).getStr?; let e ← ro rerr (← Dom.ix o 4); let t ← Dom.ix o 5
    let sig ← ro rerr (← Dom.ix o 6)
    let task ← (do match t with
      | .arr _ => return Except.error (← rerr (← Dom.ix t 0), ← rb (← Dom.ix t 1))
      | _ => return .ok (← ro rn t) : Except String (Except (E × Bool) (Option Nat)))
    let loop : C Unit := do
      let s ← get
      message (Bd.num s.chainIx ++ cs " " ++ Bd.num s.chained.length ++ cs " " ++ Bd.num s.queue.length)
      modify fun s => if act = "empty" then { s with queue := [] } else if act = "more" then { s with queue := s.queue ++ [cs "x"] } else if act = "first" then { s with queue := s.queue.drop 1 } else s
      match e with | some e => raise e | none => pure ()
    return unit (interaction { env with taskNow := task, sigErr := sig, falsy := fun h => h = 7 } loop f x)
  | "task" =>
    let t ← Dom.ix o 1
    let task ← (do match t with
      | .arr _ => return Except.error (← rerr (← Dom.ix t 0), ← rb (← Dom.ix t 1))
      | _ => return .ok (← ro rn t) : Except String (Except (E × Bool) (Option Nat)))
    return do return jo jn (← asyncTask { env with taskNow := task })
  | "sigint" => return unit (sigint env (← rn (← Dom.ix o 2)) (← ro rn (← Dom.ix o 1)))
  | "set_trace" => return unit (setTraceP env (← rn (← Dom.ix o 3)) (← ro rn (← Dom.ix o 1)) (← ro (rl rt) (← Dom.ix o 2)))
  | "user" =>
    let k ← (← Dom.ix o 1).getStr?; let f ← rn (← Dom.ix o 2); let v ← rn (← Dom.ix o 3); let ty ← rn (← Dom.ix o 4); let tb ← ro (rl rtbe) (← Dom.ix o 5); let nl ← rb (← Dom.ix o 6); let e ← ro rerr (← Dom.ix o 7)
    let env := { env with noLine := fun _ => nl }
    let inter : Option Nat → Option (List TbE) ⊕ Nat → C Unit := fun g x => do
      message (cs "interaction " ++ (match g with | some g => Bd.num g | none => cs "None") ++ (match x with | .inl none => cs " None" | .inl (some t) => (t.map fun e => cs " " ++ Bd.num e.frame).flatten | .inr n => cs " x" ++ Bd.num n))
      match e with | some e => raise e | none => pure ()
    let d : Bd.Dbg := { fnm := fun a b => a = b, ev := fun _ _ => .raises, doClear := fun _ w => (.ok (), w), user := fun _ w => (.ok (), w) }
    match k with
    | "call" => return unit (userCall d inter f)
    | "line" => return unit (userLine env inter f)
    | "return" => return unit (userReturn env inter f v)
    | _ => return unit (userException env inter f (ty = 1) ty v tb)
  | x => throw s!"pdb chain {x}"
def runChain (j : Json) : Except String Json := do
  let log ← rl (fun p => do return (← (← Dom.ix p 0).getStr?, ← Dom.ix p 1, ← Dom.ix p 2)) (← field j "log")
  let log := log.toArray
  let frames ← rl (fun f => do return (← ro rn (← Dom.ix f 0), ← ri (← Dom.ix f 1), ← rt (← Dom.ix f 2), ← rn (← Dom.ix f 3))) (← field j "frames")
  let xs ← rl (fun x => do return (← ro rn (← Dom.ix x 0), ← ro rn (← Dom.ix x 1), ← rb (← Dom.ix x 2), ← ro (rl rtbe) (← Dom.ix x 3))) (← field j "excs")
  let toks ← rl (rpair rt (rpair (rl rtok) (ro rerr))) (← field j "tokens")
  let files ← rl (rpair rt (rl rt)) (← field j "files")
  let look {α : Type} (kind : String) (f : Json → Except String α) (i : Nat) (a : List Json) : Except Raised α := lookR log kind f i (jl a)
  let x (n : Nat) := xs.getD n (none, none, false, none)
  let env : Env := {
    io := ⟨fun _ => .os, fun _ => [], fun _ _ _ => .exc⟩
    globals := fun f => (frames.getD f (none, 0, [], 0)).2.2.2
    reprV := fun i v => look "repr" rt i [jn v]
    mtime := fun i f => look "mtime" ri i [jt f]
    cause := fun n => (x n).1, context := fun n => (x n).2.1, suppress := fun n => (x n).2.2.1, tb := fun n => (x n).2.2.2
    sameX := fun i a b => look "same" rb i [jn a, jn b]
    excLines := fun i v => look "lines" (rl rt) i [jn v]
    maxDepth := ← rn (← field j "max")
    tokens := fun t => (toks.lookup t).getD ([], some (notAsked "tokens")) }
  let q ← field j "pdb"
  let u ← field j "bdb"
  let w : W := { cwd := ← rt (← field j "cwd"), files := fun f => (files.lookup f).getD [], bot := ← ro rn (← Dom.ix q 0)
                 stopf := ← ro rn (← Dom.ix u 0), stopl := ← ri (← Dom.ix u 1), enter := ← ro rn (← Dom.ix u 2), opcodes := ← rb (← Dom.ix u 3), current := ← ro rn (← Dom.ix u 4), skip := ← rl rt (← Dom.ix u 5)
                 fr := fun i => let f := frames.getD i (none, 0, [], 0); { back := f.1, line := f.2.1, code := ⟨f.2.2.1, cs "f", 1, false, []⟩, mod := some (if f.2.2.2 = 0 then cs "m" else cs "k") } }
  let s : P := { w := w, cur := ← ro rn (← Dom.ix q 1), aliases := ← rl (rpair rt rt) (← Dom.ix q 2), queue := ← rl rt (← Dom.ix q 3), rc := ← rl rt (← Dom.ix q 4), task := ← ro rn (← Dom.ix q 5),
                 chained := ← rl rn (← Dom.ix q 6), chainIx := ← ri (← Dom.ix q 7), mtimes := ← rl (rpair rt ri) (← Dom.ix q 8), lineno := some 5, conv := ← rl (rpair rn (rl (rpair rt rn))) (← Dom.ix q 9)
                 waitMain := ← rb (← Dom.ix u 6), main := ← rt (← Dom.ix u 7), allowInt := ← rb (← Dom.ix u 8), previous := ← ro rn (← Dom.ix u 9), cmds := ← rl (rpair ri (rl rt)) (← Dom.ix u 10), lastcmd := cs "z" }
  let ops ← rl (rchain env) (← field j "ops")
  let dump (s : P) : Json := jl [jl (s.queue.map jt), jl (s.rc.map jt), jl (s.chained.map jn), ji s.chainIx, jo ji s.lineno, jl (s.stack.map fun x => jl [jn x.1, jo ji x.2]), jn s.index, jo jn s.cur,
    jl (s.tbLines.map fun x => jl [jn x.1, jo ji x.2]), jl ([0, 1, 2].filterMap fun g => (Bd.dget g s.conv).map fun l => jl [jn g, jl (l.map fun y => jl [jt y.1, jn y.2])]), jl (s.mtimes.map fun x => jl [jt x.1, ji x.2]), jo jn s.w.bot, jo jn s.w.stopf, ji s.w.stopl, jn s.tick,
    jl [jo jn s.w.retf, jo jn s.w.enter, .bool s.w.quitting, jo jn s.w.cmdf, jo ji s.w.cmdl, .bool s.w.opcodes, .bool s.w.on.isSome, jo jn s.w.current, .bool s.waitMain, .bool s.last, jo jn s.task, jn s.handler, jo jn s.previous],
    jl ((List.range frames.length).map fun i => let f := s.w.fr i; jl [.bool f.trace, .bool f.ops, .bool f.lns, jl (((Bd.dget i s.locs).getD []).map fun x => jl [jt x.1, jl (x.2.map jn)])]), jl (s.w.saved.map fun x => jn x.1)]
  let (out, _) := ops.foldl (fun (out, s) o => match o { s with out := [] } with
    | (.ok v, s) => (out ++ [jl [v, jt s.out, dump s]], s)
    | (.error e, s) => (out ++ [jl [jerr e, jt s.out, dump s]], s)) (([] : List Json), s)
  return jl out
def run (fn : String) (j : Json) : Except String Json := do
  let ok (v : Json) : Json := Json.mkObj [("ok", v)]
  match fn with
  | "pdb.cmds" => return ok (← runCmds j)
  | "pdb.out" => return ok (← Out.run j)
  | "pdb.show" => return ok (← runShow j)
  | "pdb.chain" => return ok (← runChain j)
  | "pdb.steps" => return ok (← runSteps j)
  | "pdb.first" => return ok (ji (ffel (← rcode (← field j "code"))))
  | "pdb.lasti" =>
    let l ← rl (fun p => do return (← ri (← Dom.ix p 0), ← ro ri (← Dom.ix p 1))) (← field j "starts")
    return ok (jl ((← rl ri (← field j "at")).map fun i => jo ji (lasti l i)))
  | "pdb.backend" =>
    let cur ← rt (← field j "cur")
    let (r, new) := setBackend (← rt (← field j "to")) cur
    return ok (jl [jt (getBackend cur).1, match r with | .ok () => .null | .error e => je e, jt (getBackend new).1, jn (rstrRepr 1)])
  | "pdb.find" =>
    let rcomp (r : Json) : Except String Comp := match r with
      | .null => pure Comp.exc
      | .str s => pure (Comp.base (err s []))
      | r => do let l ← rl rcode r; pure (Comp.code l)
    let table ← rl (fun p => do return (← rt (← Dom.ix p 0), ← rcomp (← Dom.ix p 1))) (← field j "table")
    let src ← field j "src"
    let lines ← rl rt (← Dom.ix src 1)
    let last ← ro rexc (← Dom.ix src 2)
    let s : Src := match ← (← Dom.ix src 0).getStr? with
      | "os" => .os
      | "bad" => .bad (last.getD (err "" []))
      | _ => .lines lines last
    -- A text that the test has not compiled is told apart from all else.
    let comp : T → Comp := fun t => match table.lookup t with | some c => c | none => .base (err "NOT IN THE TABLE" [])
    let file ← rt (← field j "file")
    let cache ← rl rt (← field j "cache")
    let bad := Comp.base (err "NOT ASKED" [])
    let r := findFunction ⟨fun f => if f = file then s else .bad (err "NOT ASKED" []), fun f => if f = file then cache else [], fun t f m => if f = file ∧ m = cs "exec" then comp t else bad⟩ (← rt (← field j "name")) file
    return ok (jl [jans false r, jl (lines.map fun l => toJson (isDef ((field j "name" >>= rt).toOption.getD []) l))])
  | x => throw x
end PyLean.TextLibs.Pdb
