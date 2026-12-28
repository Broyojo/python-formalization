import PyLean.TextLibs.Pdb.RunLaw
import PyLean.TextLibs.Op.Cmd

/-! Lib/pdb.py: the commands that print values and source lines, display, and the aliases -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-- One more call of the outside -/
def tock (s : P) : P := { s with tick := s.tick + 1 }
/-- `for x in l: step(x)`, which ends at the first that raises -/
def each {α : Type} (step : α → C Unit) : List α → C Unit
  | [] => pure ()
  | x :: r => do step x; each step r
/-- `None.a` as an exception that is caught -/
def noneRaised (a : String) : Raised := ⟨noneAttr a, true, [cs ("AttributeError: 'NoneType' object has no attribute '" ++ a ++ "'\n")]⟩

/-! ### Values -/
/-- `_error_exc` (:2283-2285); r is sys.exception(). -/
def errorExc (r : Option Raised) : C Unit := error (formatExc (match r with | some r => r.lines | none => [cs "NoneType: None\n"]))
/-- `_getval` (:2267-2272) -/
def getval (env : Env) (arg : T) : C Nat := fun s =>
  let ans : Except Raised Nat × P := match s.cur with
    | none => (.error (noneRaised "f_globals"), s)
    | some f => (env.evalV s.tick arg f, tock s)
  match ans with
  | (.ok v, s) => (.ok v, s)
  | (.error r, s) => (do errorExc (some r); raise r.e) s
/-- `_getval_except` (:2274-2281) -/
def getvalExcept (env : Env) (arg : T) (frame : Option Nat := none) : C Val := fun s =>
  let ans : Except Raised Nat × P := match frame with
    | some f => (env.evalV s.tick arg f, tock s)
    | none => match s.cur with
      | none => (.error (noneRaised "f_globals"), s)
      | some f => (env.evalV s.tick arg f, tock s)
  match ans with
  | (.ok v, s) => (.ok (.obj v), s)
  | (.error r, s) => (.ok (.failed (cs "** raised " ++ formatExc r.lines ++ cs " **")), s)
/-- `_msg_val_func` (:2287-2295); func gets the number of calls before, and the value. -/
def msgVal (env : Env) (arg : T) (func : Nat → Nat → Except Raised T) : C Unit := fun s =>
  match getval env arg s with
  | (.error _, s) => (.ok (), s)
  | (.ok v, s) => match func s.tick v with
    | .ok t => message t [10] (tock s)
    | .error r => errorExc (some r) (tock s)
/-- `_safe_repr` (:2297-2301) -/
def safeRepr (env : Env) (v : Val) (expr : T) : C T := fun s => match v with
  | .failed t => (.ok t, s)
  | .obj n => match env.reprV s.tick n with
    | .ok t => (.ok t, tock s)
    | .error r => if r.exc = true then (.ok (cs "*** repr(" ++ expr ++ cs ") failed: " ++ formatExc r.lines ++ cs " ***"), tock s) else (.error r.e, tock s)
/-- `displayhook` (:940-946); none is None. -/
def displayhook (env : Env) (v : Option Nat) : C Unit := fun s => match v with
  | none => (.ok (), s)
  | some n => match env.reprV s.tick n with
    | .ok t => message t [10] (tock s)
    | .error r => (.error r.e, tock s)
/-- `do_p` (:2303-2311), `do_pp` (:2313-2321) -/
def doP (env : Env) (arg : T) : C Unit := if arg = [] then invalidArg env (cs "do_p") arg else msgVal env arg env.reprV
def doPp (env : Env) (arg : T) : C Unit := if arg = [] then invalidArg env (cs "do_pp") arg else msgVal env arg env.pretty
/-- `do_args` (:2232-2250) -/
def argLine (env : Env) (f : Nat) (names : List T) (i : Nat) : C Unit := do
  match names[i]? with
  | none => raise (err "IndexError" (cs "tuple index out of range"))
  | some name => match dget name (env.locals (← get).tick f) with
    | some v => message (name ++ cs " = " ++ (← safeRepr env (.obj v) name))
    | none => message (name ++ cs " = *** undefined ***")
def doArgs (env : Env) (arg : T) : C Unit := fun s =>
  if arg ≠ [] then invalidArg env (cs "do_args") arg s else match s.cur with
  | none => (.error (noneAttr "f_code"), s)
  | some f =>
    let c := env.params f
    let n := c.pos + c.kwonly
    let n := if c.varargs = true then n + 1 else n
    let n := if c.varkw = true then n + 1 else n
    each (argLine env f c.names) (List.range n) s
/-- `do_retval` (:2253-2264) -/
def doRetval (env : Env) (arg : T) : C Unit := fun s =>
  if arg ≠ [] then invalidArg env (cs "do_retval") arg s else match s.cur with
  | none => (.error (noneAttr "f_locals"), s)
  | some f => match dget (cs "__return__") (env.locals s.tick f) with
    | some v => (do message (← safeRepr env (.obj v) (cs "retval"))) s
    | none => error (cs "Not yet returned!") s
/-- `if code: self.message(word % code.co_name); return` (:2459-2476) -/
def named (word : T) (ans : Except Raised CodeV) (next : C Unit) : C Unit := match ans with
  | .error r => if r.exc = true then next else raise r.e
  | .ok c => match c.truth, c.name with
    | .error e, _ => raise e
    | .ok false, _ => next
    | .ok true, .ok t => message (word ++ t)
    | .ok true, .error e => raise e
/-- `do_whatis` (:2446-2481) -/
def ask {α : Type} (f : Nat → α) : C α := fun s => (.ok (f s.tick), tock s)
def orRaise {α : Type} : Except Raised α → C α | .ok a => pure a | .error r => raise r.e
def whatClass (env : Env) (v : Nat) : C Unit := do
  if (← orRaise (← ask (env.isType · v))) = true then
    let q ← orRaise (← ask (env.qual · v))
    message (cs "Class " ++ q.1 ++ cs "." ++ q.2)
  else message (← orRaise (← ask (env.typeText · v)))
def doWhatis (env : Env) (arg : T) : C Unit := fun s =>
  if arg = [] then invalidArg env (cs "do_whatis") arg s else match getval env arg s with
  | (.error _, s) => (.ok (), s)
  | (.ok v, s) => (do
    named (cs "Method ") (← ask (env.method_ · v)) do
    named (cs "Function ") (← ask (env.code_ · v)) (whatClass env v)) s

/-! ### Source lines -/
/-- `_validate_file_mtime` (:817-829) -/
def validate (env : Env) : C Unit := fun s => match s.cur with
  | none => (.ok (), s)
  | some f =>
    let file := (s.w.fr f).code.file
    match env.mtime s.tick file with
    | .error r => if r.exc = true then (.ok (), tock s) else (.error r.e, tock s)
    | .ok m => match dget file s.mtimes with
      | none => (.ok (), tock s)
      | some o => if m = o then (.ok (), tock s) else (.ok (), say (cs "*** WARNING: file '" ++ file ++ cs "' was edited, running stale code until the program is rerun") { tock s with mtimes := dset file m s.mtimes })
/-- `_getsourcelines` (:2783-2791) -/
def sourcelines (env : Env) (x : Nat ⊕ Nat) (s : P) : Except SrcErr (List T × Int) × P := match env.source s.tick x with
  | .ok (l, n) => (.ok (l, max 1 n), tock s)
  | .error e => (.error e, tock s)
/-- `s = str(lineno).rjust(3)`, and the blank behind it (:2427-2429) -/
def margin (d : T) : T :=
  let s := List.replicate (3 - d.length) 32 ++ d
  if s.length < 4 then s ++ [32] else s
/-- One line of `_print_lines` (:2426-2444) -/
def printLine (env : Env) (breaks : List Int) (current exc : Option Int) (x : Int × T) : C Unit := do
  let s := margin (← lift (numE x.1))
  let s := s ++ if x.1 ∈ breaks then cs "B" else cs " "
  let s := s ++ if some x.1 = current then cs "->" else if some x.1 = exc then cs ">>" else []
  let line := rstrip x.2
  let line := if (← get).colorize = true then env.color line else line
  message (s ++ [9] ++ line)
def enum : Int → List T → List (Int × T) | _, [] => [] | n, l :: r => (n, l) :: enum (n + 1) r
/-- `_print_lines` (:2419-2444) -/
def printLines (env : Env) (lines : List T) (start : Int) (breaks : List Int := []) (frame : Option Nat := none) : C Unit := fun s =>
  let (current, exc) := match frame with
    | some f => (lineOf env f s, (dget f s.tbLines).getD (some (-1)))
    | none => (some (-1), some (-1))
  each (printLine env breaks current exc) (enum start lines) s
/-- `l[a:b]` -/
def cutAt (n : Nat) (i : Int) : Nat := if i < 0 then (i + n).toNat else min i.toNat n
def slice (l : List T) (a b : Int) : List T := (l.take (cutAt l.length b)).drop (cutAt l.length a)
/-- The argument of do_list (:2345-2360): first, and last if it is given; none for the ValueError -/
def listArg (arg : T) : Option (Int × Option Int) :=
  if 44 ∈ arg then match splitC 44 arg with
    | [a, b] => match int (strip a), int (strip b) with
      | some first, some last => some (first, some (if last < first then first + last else last))
      | _, _ => none
    | _ => none
  else (int (strip arg)).map fun first => (max 1 (first - 5), none)
/-- `self.get_file_breaks(filename)` -/
def fileBreaks (file : T) : C (List Int) := bd1 (Bd.getFileBreaks file)
/-- do_list from :2365 on -/
def listFrom (env : Env) (first last : Int) : C Unit := fun s => match s.cur with
  | none => (.error (noneAttr "f_code"), s)
  | some f =>
    let file := (s.w.fr f).code.file
    match fileBreaks file s with
    | (.error e, s) => (.error e, s)
    | (.ok breaks, s) =>
      let body : C Unit := fun s => match env.getlines s.tick file (env.globals f) with
        | .error e => (.error e, tock s)
        | .ok lines => match printLines env (slice lines (first - 1) last) first breaks (some f) (tock s) with
          | (.error e, s) => (.error e, s)
          | (.ok _, s) =>
            let s := { s with lineno := some (min last lines.length) }
            if lines.length < last then message (cs "[EOF]") [10] s else (.ok (), s)
      match body s with
      | (.error e, s) => if e.cls = "KeyboardInterrupt" then validate env s else (.error e, s)
      | (.ok _, s) => validate env s
/-- `do_list` (:2327-2376) -/
def doList (env : Env) (arg : T) : C Unit := fun s =>
  let s := { s with lastcmd := cs "list" }
  if arg ≠ [] ∧ arg ≠ cs "." then match listArg arg with
    | none => error (cs "Error in argument: " ++ quoted arg) s
    | some (first, last) => listFrom env first (last.getD (first + 10)) s
  else if s.lineno = none ∨ arg = cs "." then match s.cur with
    | none => (.error (noneAttr "f_lineno"), s)
    | some f => match lineOf env f s with
      | none => (.error (err "TypeError" (cs "unsupported operand type(s) for -: 'NoneType' and 'int'")), s)
      | some line => let first := max 1 (line - 5); listFrom env first (first + 10) s
  else let first := s.lineno.getD 0 + 1; listFrom env first (first + 10) s
/-- `do_longlist` (:2379-2395) -/
def doLonglist (env : Env) (arg : T) : C Unit := fun s =>
  if arg ≠ [] then invalidArg env (cs "do_longlist") arg s else match s.cur with
  | none => (.error (noneAttr "f_code"), s)
  | some f => match fileBreaks (s.w.fr f).code.file s with
    | (.error e, s) => (.error e, s)
    | (.ok breaks, s) => match sourcelines env (.inr f) s with
      | (.error e, s) => if e.os = true then error e.text s else (.error e.e, s)
      | (.ok (lines, n), s) => (do printLines env lines n breaks (some f); validate env) s
/-- `do_source` (:2398-2415) -/
def doSource (env : Env) (arg : T) : C Unit := fun s =>
  if arg = [] then invalidArg env (cs "do_source") arg s else match getval env arg s with
  | (.error _, s) => (.ok (), s)
  | (.ok v, s) => match sourcelines env (.inl v) s with
    | (.error e, s) => if e.os = true ∨ e.type_ = true then error e.text s else (.error e.e, s)
    | (.ok (lines, n), s) => printLines env lines n [] none s

/-! ### display -/
/-- `self.displaying.get(self.curframe, {})` -/
def shownHere (s : P) : List (T × Val) := (dget s.cur s.displaying).getD []
def displayLine (env : Env) (x : T × Val) : C Unit := do message (x.1 ++ cs ": " ++ (← safeRepr env x.2 x.1))
/-- `do_display` (:2485-2506) -/
def doDisplay (env : Env) (arg : T) : C Unit := fun s =>
  if arg = [] then
    if s.displaying = [] then message (cs "No expression is being displayed") [10] s
    else (do message (cs "Currently displaying:"); each (displayLine env) (shownHere s)) s
  else (do
    let m ← compileMsg env arg
    if m ≠ [] then error (cs "Unable to display " ++ arg ++ cs ": " ++ m)
    else
      let v ← getvalExcept env arg
      modify fun s => { s with displaying := dset s.cur (dset arg v (shownHere s)) s.displaying }
      message (cs "display " ++ arg ++ cs ": " ++ (← safeRepr env v arg))) s
/-- `do_undisplay` (:2510-2523) -/
def doUndisplay (arg : T) : C Unit := fun s =>
  if arg = [] then (.ok (), { s with displaying := ddel s.cur s.displaying })
  else match dget arg (shownHere s) with
  | none => error (cs "not displaying " ++ arg) s
  | some _ => (.ok (), { s with displaying := dset s.cur (ddel arg (shownHere s)) s.displaying })
/-- `complete_undisplay` (:2525-2527), `complete_unalias` (:2614-2615) -/
def completeUndisplay (text _line : T) (_begidx _endidx : Int) (s : P) : List T := ((shownHere s).map (·.1)).filter fun e => text.isPrefixOf e
def completeUnalias (text _line : T) (_begidx _endidx : Int) (s : P) : List T := (s.aliases.map (·.1)).filter fun a => text.isPrefixOf a
/-- `new is not old and new != old`; an _rstr of _getval_except is a new object each time. -/
def differs (env : Env) (new old : Val) : C Bool := match new, old with
  | .failed a, .failed b => pure (decide (a ≠ b))
  | new, old => if new = old then pure false else do orRaise (← ask (env.neV · new old))
/-- The body of the loop of `_show_display` (:836-845) -/
def showOne (env : Env) (x : T × Val) : C Unit := do
  let new ← getvalExcept env x.1
  if (← differs env new x.2) = true then
    modify fun s => { s with displaying := dset s.cur (dset x.1 new (shownHere s)) s.displaying }
    let a ← safeRepr env new x.1
    let b ← safeRepr env x.2 x.1
    message (cs "display " ++ x.1 ++ cs ": " ++ a ++ cs "  [old: " ++ b ++ cs "]")
def showDisplay (env : Env) : C Unit := fun s => each (showOne env) (shownHere s) s
/-- `_pdbcmd_print_frame_status` (:1438-1441) -/
def frameStatus (env : Env) (_arg : T) : C Unit := do printTrace env (some 0); validate env; showDisplay env

/-! ### Aliases -/
/-- The loop of :2589-2596 from idx on: true for the error -/
def skips (alias : T) : Bool → List Nat → Bool
  | _, [] => false
  | consecutive, idx :: r =>
    let has : Bool := (cutSub [37, 48 + idx] alias).isSome
    let consecutive := if has = false then false else consecutive
    if has = true ∧ consecutive = false then true else skips alias consecutive r
/-- `do_alias` (:2552-2600) -/
def aliasLine (x : T × T) : C Unit := message (x.1 ++ cs " = " ++ x.2)
def spaced (l : List T) : T := (l.intersperse [32]).flatten
def doAlias (arg : T) : C Unit := fun s => match words arg with
  | [] => each (fun k => aliasLine (k, (dget k s.aliases).getD [])) (Op.sortT (s.aliases.map (·.1))) s
  | [name] => match dget name s.aliases with
    | some v => aliasLine (name, v) s
    | none => error (cs "Unknown alias '" ++ name ++ cs "'") s
  | name :: rest =>
    let alias := spaced rest
    if (cutSub (cs "%*") alias).isSome = false ∧ skips alias true [1, 2, 3, 4, 5, 6, 7, 8, 9] = true then error (cs "Replaceable parameters must be consecutive") s
    else (.ok (), { s with aliases := dset name alias s.aliases })
/-- `do_unalias` (:2602-2612) -/
def doUnalias (env : Env) (arg : T) : C Unit := fun s => match words arg with
  | [] => invalidArg env (cs "do_unalias") arg s
  | name :: _ => (.ok (), { s with aliases := ddel name s.aliases })
end PyLean.TextLibs.Pdb
