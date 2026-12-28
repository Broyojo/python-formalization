import PyLean.TextLibs.Pdb.KeepLaw
import PyLean.TextLibs.Bd.Run

/-! Lib/pdb.py: a line before it runs (aliases, ';;', convenience variables), the chain of exceptions, and the state of a stop -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-! ### Convenience variables -/
/-- The loop over the tokens (:1163-1171); d is where the last '$' starts and ends, none for (-1, -1). -/
def dollars : Option ((Nat × Nat) × (Nat × Nat)) → List Tok → List (Nat × Nat × T)
  | _, [] => []
  | d, t :: r =>
    if t.op = true ∧ t.text = cs "$" then dollars (some (t.start, t.stop)) r
    else match d with
      | some (a, b) => if t.start = b ∧ t.name = true then (a.2, t.stop.2, t.text) :: dollars d r else dollars d r
      | none => dollars d r
/-- The loop over them (:1178-1184) -/
def pieces (line : T) : Nat → List (Nat × Nat × T) → T
  | last, [] => line.drop last
  | last, (a, b, name) :: r => (line.take a).drop last ++ cs "__pdb_convenience_variables[\"" ++ name ++ cs "\"]" ++ pieces line b r
/-- `_replace_convenience_variables` (:1153-1184) -/
def convVars (env : Env) (line : T) : C T := fun s =>
  if 36 ∉ line then (.ok line, s) else match env.tokens line with
  | (_, some e) => if e.cls = "TokenError" then (.ok line, s) else (.error e, s)
  | (l, none) => match dollars none l with
    | [] => (.ok line, s)
    | v => (.ok (pieces line 0 v), s)

/-! ### precmd -/
/-- `t.replace(old, new)` for an old that is not empty -/
def replaceN (old new : T) : Nat → T → T
  | 0, t => t
  | n + 1, t => match cutSub old t with
    | none => t
    | some (a, b) => a ++ new ++ replaceN old new n b
def replace (old new t : T) : T := replaceN old new t.length t
/-- The loop over %1 to %9 (:1192-1206): the line, or the message that ends the command -/
def fillIn (args : List T) : List Nat → T → Except T T
  | [], line => .ok line
  | idx :: r, line =>
    let name := args.headD []
    if (cutSub [37, 48 + idx] line).isSome = true then match args[idx]? with
      | none => .error (cs "Not enough arguments for alias '" ++ name ++ cs "'")
      | some a => fillIn args r (replace [37, 48 + idx] a line)
    else if (cutSub (cs "%*") line).isSome = false then
      if idx < args.length then .error (cs "Too many arguments for alias '" ++ name ++ cs "'") else .ok line
    else fillIn args r line
inductive Expanded | line (t : T) (first : T) | told (m : T) | empty
  deriving DecidableEq
/-- `while args[0] in self.aliases` (:1190-1209), at most n times; none when that is not enough -/
def expand (aliases : List (T × T)) : Nat → T → Option Expanded
  | n, line => match words line with
    | [] => some .empty
    | a :: args => match dget a aliases with
      | none => some (.line line a)
      | some body => match n with
        | 0 => none
        | n + 1 => match fillIn (a :: args) [1, 2, 3, 4, 5, 6, 7, 8, 9] body with
          | .error m => some (.told m)
          | .ok l => expand aliases n (replace (cs "%*") (spaced args) l)
def fuelOut : E := ⟨"modelFuel", []⟩
/-- `precmd` (:1186-1222) -/
def precmd (env : Env) (n : Nat) (line : T) : C T := fun s =>
  if strip line = [] then (.ok line, s) else match expand s.aliases n line with
  | none => (.error fuelOut, s)
  | some .empty => (.error (err "IndexError" (cs "list index out of range")), s)
  | some (.told m) => (do error m; return cs "!") s
  | some (.line line first) =>
    if first = cs "alias" then convVars env line s else match cutSub (cs ";;") line with
    | none => convVars env line s
    | some (a, b) => convVars env (rstrip a) { s with queue := lstrip b :: s.queue }

/-! ### The chain of exceptions -/
/-- `current in _exceptions` -/
def isIn (env : Env) (x : Nat) : List Nat → C Bool
  | [] => pure false
  | y :: r => if y = x then pure true else do if (← orRaise (← ask (env.sameX · y x))) = true then return true else isIn env x r
def tooDeep (env : Env) : T := cs "More than " ++ Bd.num env.maxDepth ++ cs " chained exceptions found, not all exceptionswill be browsable with `exceptions`."
/-- `current = ...` (:865-870) -/
def nextX (env : Env) (x : Nat) : Nat := match env.cause x with
  | some y => y
  | none => match env.context x with
    | some y => if env.suppress x = false then y else x
    | none => x
/-- The loop of `_get_tb_and_exceptions` (:861-878); it runs at most maxDepth times, or once. -/
def chain (env : Env) : Nat → List Nat → Nat → C (List Nat)
  | 0, l, _ => pure l
  | n + 1, l, x => do
    if (← isIn env x l) = true then return l
    let l := l ++ [x]
    if env.maxDepth ≤ l.length then message (tooDeep env); return l
    else chain env n l (nextX env x)
/-- `_get_tb_and_exceptions` (:847-881), for a traceback or None (inl), and for an exception (inr) -/
def tbAndExceptions (env : Env) (x : Option (List TbE) ⊕ Nat) : C (List Nat × Option (List TbE)) := match x with
  | .inl t => pure ([], t)
  | .inr x => do let l ← chain env (env.maxDepth + 1) [] x; return (l.reverse, env.tb x)
/-- `_hold_exceptions` (:884-902) around a body -/
def hold {α : Type} (l : List Nat) (body : C α) : C α := fun s =>
  match body { s with chained := l, chainIx := (l.length : Int) - 1 } with
  | (r, s) => (r, { s with chained := [], chainIx := 0 })

/-! ### The state of a stop -/
/-- `forget` (:645-652), `reset` (:641-643) -/
def forget (env : Env) : C Unit := modify fun s => { s with
  lineno := none, stack := [], index := 0, cur := none, tbLines := []
  conv := match s.cur with | some f => ddel (env.globals f) s.conv | none => s.conv }
def reset (env : Env) : C Unit := do modify fun s => { s with w := Bd.reset s.w }; forget env
/-- `_save_initial_file_mtime` (:805-815), for at most n frames -/
def saveMtimes (env : Env) : Nat → Option Nat → C Unit
  | 0, _ => pure ()
  | _, none => pure ()
  | n + 1, some f => fun s =>
    let file := (s.w.fr f).code.file
    match dget file s.mtimes with
    | some _ => saveMtimes env n (s.w.fr f).back s
    | none => match env.mtime s.tick file with
      | .ok m => saveMtimes env n (s.w.fr f).back { tock s with mtimes := dset file m s.mtimes }
      | .error r => if r.exc = true then saveMtimes env n (s.w.fr f).back (tock s) else (.error r.e, tock s)
/-- `line.strip() and not line.strip().startswith("#")` -/
def rcKeeps (line : T) : Bool := strip line != [] && (strip line).head? != some 35
/-- `setup` from the choice of the frame to the task (:665-668) -/
def takeFrame (env : Env) (g : Nat) : C Unit := do
  modify fun s => { s with cur := some g }
  setConv env g (cs "_frame") g
  match (← get).task with
  | some t => setConv env g (cs "_asynctask") t
  | none => pure ()
/-- `setup` from the exceptions on (:671-682) -/
def settle (env : Env) (g : Nat) : C Unit := do
  let s ← get
  if s.chained ≠ [] then match s.chained[s.chainIx.toNat]? with
    | some x => setConv env g (cs "_exception") x
    | none => raise (err "IndexError" (cs "tuple index out of range"))
  modify fun s => if s.rc = [] then s else { s with queue := s.rc.filter rcKeeps, rc := [] }
/-- `setup` (:654-682) -/
def setup (env : Env) (f : Option Nat) (tb : Option (List TbE)) : C Unit := do
  forget env
  let tb := tb.getD []
  modify fun s => let (l, i) := Bd.getStack f (tb.map fun t => (t.frame, t.line)) s.w; { s with stack := l.map fun x => (x.1, some x.2), index := i }
  modify fun s => { s with tbLines := tb.foldl (fun d t => dset t.frame (lasti t.starts t.lasti) d) s.tbLines }
  let s ← get
  match s.stack[s.index]? with
  | none => raise (err "IndexError" (cs "list index out of range"))
  | some (g, _) =>
    takeFrame env g
    saveMtimes env (Bd.fuel (some g)) (some g)
    settle env g
/-- One line of the list of do_exceptions (:1950-1961) -/
def chainLine (env : Env) (x : Nat × Nat) : C Unit := do
  let mark := if (x.1 : Int) = (← get).chainIx then cs ">" else cs " "
  let rep ← orRaise (← ask (env.reprV · x.2))
  let rep := if 80 < rep.length then rep.take 77 ++ cs "..." else rep
  let ix := if (env.tb x.2).isNone = true then cs "  -" else List.replicate (3 - (Bd.num x.1).length) 32 ++ Bd.num x.1
  message (mark ++ cs " " ++ ix ++ cs " " ++ rep)
def countFrom {α : Type} : Nat → List α → List (Nat × α) | _, [] => [] | n, x :: r => (n, x) :: countFrom (n + 1) r
/-- `do_exceptions` (:1932-1977) -/
def doExceptions (env : Env) (arg : T) : C Unit := fun s =>
  if s.chained = [] then message (cs "Did not find chained exceptions. To move between exceptions, pdb/post_mortem must be given an exception object rather than a traceback.") [10] s
  else if arg = [] then each (chainLine env) (countFrom 0 s.chained) s
  else match int arg with
  | none => error (cs "Argument must be an integer") s
  | some n => if 0 ≤ n then match s.chained[n.toNat]? with
      | some x => match env.tb x with
        | none => error (cs "This exception does not have a traceback, cannot jump to it") s
        | some t => (do
          setup env none (some t)
          let s ← get
          match s.stack[s.index]? with
          | some y => printEntry env y
          | none => raise (err "IndexError" (cs "list index out of range"))) { s with chainIx := n }
      | none => error (cs "No exception with that number") s
    else error (cs "No exception with that number") s
end PyLean.TextLibs.Pdb
