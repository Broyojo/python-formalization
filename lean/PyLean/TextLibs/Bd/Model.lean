import PyLean.CoreLibs.HttpMod.Base
import PyLean.TextLibs.PathModel
import PyLean.TextLibs.Digits

/-! Lib/bdb.py: the breakpoints, the places where the debugger stops, and the commands. The class Breakpoint with its lists, one Bdb, the frames and the files are one state `W`. Numbers of objects stand for the objects. -/

namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

abbrev T := PStr
/-- A key of `Breakpoint.bplist`: (file, line) -/
abbrev Key := T × Int
inductive Arg | s (t : T) | k (key : Key)
  deriving DecidableEq, Repr
structure E where
  cls : String
  args : List Arg := []
  deriving DecidableEq, Repr
def err (c : String) (m : T) : E := ⟨c, [.s m]⟩
/-- What the text of an int of more than 4300 digits raises -/
def limitE : E := err "ValueError" (cs limitMsg)
def quit : E := ⟨"BdbQuit", []⟩

/-- What the code reads of a code object: co_filename, co_name, co_firstlineno, whether co_flags has a flag of generators and coroutines, the line numbers of co_lines -/
structure Code where
  file : T
  name : T
  first : Int
  gen : Bool := false
  lines : List Int := []
  deriving DecidableEq, Repr
/-- What the code reads and writes of a frame: f_back, f_lineno, f_code, `f_globals.get('__name__')`; whether f_trace is set, f_trace_opcodes, f_trace_lines -/
structure Fr where
  back : Option Nat := none
  line : Int
  code : Code
  mod : Option T := none
  trace : Bool := false
  ops : Bool := false
  lns : Bool := true
  deriving DecidableEq, Repr
/-- A Breakpoint -/
structure BP where
  file : T
  line : Int
  temp : Bool := false
  cond : Option T := none
  func : Option T := none
  first : Option Int := none
  enabled : Bool := true
  ignore : Int := 0
  hits : Nat := 0
  number : Nat
  deriving DecidableEq, Repr
/-- The exc_info of an event: the class of the exception, and whether there is a traceback -/
structure Exc where
  cls : T
  tb : Bool
  deriving DecidableEq, Repr
/-- The methods of the Bdb that the interpreter, or the tracer, could be given to call -/
inductive Meth | dispatch | line | call | ret | exc | opcode
  deriving DecidableEq, Repr
/-- What the debugger calls: the user methods, and the two methods for sys.monitoring -/
inductive Call | line (f : Nat) | call (f : Nat) (arg : Option T) | ret (f : Nat) (v : T) | exc (f : Nat) (e : Exc) | opcode (f : Nat) | restart | disable
  deriving DecidableEq, Repr
structure W where
  /- class Breakpoint: next, bplist, bpbynumber, and its instances -/
  next : Nat := 1
  bplist : List (Key × List Nat) := []
  bynum : List (Option Nat) := [none]
  bp : Nat → BP := fun _ => { file := [], line := 0, number := 0 }
  top : Nat := 0
  /- the Bdb -/
  skip : List T := []
  mon : Bool := false
  breaks : List (T × List Int) := []
  cache : List (T × T) := []
  stopf : Option Nat := none
  retf : Option Nat := none
  stopl : Int := 0
  quitting : Bool := false
  cmdf : Option Nat := none
  cmdl : Option Int := none
  bot : Option Nat := none
  enter : Option Nat := none
  opcodes : Bool := false
  returning : Option Nat := none
  current : Option Nat := none
  saved : List (Nat × Bool × Bool) := []
  /- the program and the interpreter -/
  fr : Nat → Fr := fun _ => { line := 0, code := ⟨[], [], 0, false, []⟩ }
  cwd : T := cs "/"
  files : T → List T := fun _ => []
  /- `on`: what sys.settrace was given; `tool`: what the start_trace of the _MonitoringTracer was given -/
  on : Option Meth := none
  tool : Option Meth := none
  log : List Call := []

abbrev R (α : Type) := Except E α × W
def bnd {α β : Type} (r : R α) (k : α → W → R β) : R β := match r with | (.ok a, w) => k a w | (.error e, w) => (.error e, w)
def updN {α : Type} (g : Nat → α) (i : Nat) (f : α → α) : Nat → α := fun j => if j = i then f (g j) else g j
def W.setBp (w : W) (i : Nat) (f : BP → BP) : W := { w with bp := updN w.bp i f }
def W.setFr (w : W) (i : Nat) (f : Fr → Fr) : W := { w with fr := updN w.fr i f }

/-! ### Dictionaries -/
section
variable {K V : Type} [DecidableEq K]
def dget (k : K) : List (K × V) → Option V
  | [] => none
  | (a, v) :: r => if a = k then some v else dget k r
def dset (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | (a, x) :: r => if a = k then (a, v) :: r else (a, x) :: dset k v r
def ddel (k : K) : List (K × V) → List (K × V)
  | [] => []
  | (a, x) :: r => if a = k then r else (a, x) :: ddel k r
end

/-! ### Names of files -/
/-- `filename == "<" + filename[1:-1] + ">"` -/
def angle (f : T) : Bool := f == 60 :: ((f.drop 1).take (f.length - 2) ++ [62])
/-- `os.path.abspath` for a text, on Posix; `os.path.normcase` gives it back as it is. -/
def abspath (cwd f : T) : T := if f.head? = some 47 then PyLean.TextLibs.Path.normpathC f else PyLean.TextLibs.Path.normpathC (if cwd.getLast? = some 47 then cwd ++ f else cwd ++ 47 :: f)
/-- `canonic` (:215-230) -/
def canonic (f : T) (w : W) : T × W :=
  if angle f = true then (f, w) else
  match dget f w.cache with
  | some (c :: r) => (c :: r, w)
  | _ => let c := abspath w.cwd f; (c, { w with cache := dset f c w.cache })

/-! ### Breakpoint -/
/-- `Breakpoint.__init__` (:996-1014): gives the object. -/
def mkBp (file : T) (line : Int) (temp : Bool) (cond func : Option T) (w : W) : Nat × W :=
  let b : BP := { file := file, line := line, temp := temp, cond := cond, func := func, number := w.next }
  let i := w.top
  let w := { w with bp := updN w.bp i (fun _ => b), top := i + 1, next := w.next + 1, bynum := w.bynum ++ [some i] }
  (i, { w with bplist := match dget (file, line) w.bplist with | some l => dset (file, line) (l ++ [i]) w.bplist | none => dset (file, line) [i] w.bplist })
/-- `Breakpoint.clearBreakpoints` (:1017-1020) -/
def clearBreakpoints (w : W) : W := { w with next := 1, bplist := [], bynum := [none] }
def keyErr (k : Key) : E := ⟨"KeyError", [.k k]⟩
/-- `Breakpoint.deleteMe` (:1022-1034) -/
def deleteMe (i : Nat) (w : W) : R Unit :=
  let b := w.bp i
  let index := (b.file, b.line)
  if w.bynum.length ≤ b.number then (.error (err "IndexError" (cs (if 2 ^ 63 ≤ b.number then "cannot fit 'int' into an index-sized integer" else "list assignment index out of range"))), w) else
  let w := { w with bynum := w.bynum.set b.number none }
  match dget index w.bplist with
  | none => (.error (keyErr index), w)
  | some l =>
    if i ∉ l then (.error (err "ValueError" (cs "list.remove(x): x not in list")), w) else
    let l := l.erase i
    if l = [] then (.ok (), { w with bplist := ddel index w.bplist }) else (.ok (), { w with bplist := dset index l w.bplist })
/-- `enable` (:1036-1038) and `disable` (:1040-1042) -/
def enable (i : Nat) (w : W) : W := w.setBp i fun b => { b with enabled := true }
def disable (i : Nat) (w : W) : W := w.setBp i fun b => { b with enabled := false }
def num (n : Int) : T := cs (toString n)
/-- `str(n)`, `'%d' % n`, `'%r' % n` -/
def numE (n : Int) : Except E T := if Long n then .error limitE else .ok (num n)
/-- `'%-4d'`, given the digits -/
def left4 (d : T) : T := d ++ List.replicate (4 - d.length) 32
def truthy (o : Option T) : Bool := match o with | some (_ :: _) => true | _ => false
/-- `bpformat` (:1054-1082) -/
def bpformat (b : BP) : Except E T := do
  let disp := if b.temp = true then cs "del  " else cs "keep "
  let disp := if b.enabled = true then disp ++ cs "yes  " else disp ++ cs "no   "
  let n ← numE b.number
  let l ← numE b.line
  let ret := left4 n ++ cs "breakpoint   " ++ disp ++ cs " at " ++ b.file ++ cs ":" ++ l
  let ret := if truthy b.cond = true then ret ++ cs "\n\tstop only if " ++ b.cond.getD [] else ret
  let ret ← if b.ignore ≠ 0 then (numE b.ignore).map fun i => ret ++ cs "\n\tignore next " ++ i ++ cs " hits" else .ok ret
  if b.hits ≠ 0 then (numE b.hits).map fun h => ret ++ cs "\n\tbreakpoint already hit " ++ h ++ cs " time" ++ (if b.hits > 1 then cs "s" else []) else .ok ret
/-- `__str__` (:1084-1086) -/
def bpstr (b : BP) : Except E T := do
  let n ← numE b.number
  let l ← numE b.line
  return cs "breakpoint " ++ n ++ cs " at " ++ b.file ++ cs ":" ++ l

/-! ### The breakpoints of the Bdb -/
/-- `_add_to_breaks` (:664-668) -/
def addToBreaks (f : T) (l : Int) (w : W) : W :=
  let ls := (dget f w.breaks).getD []
  { w with breaks := dset f (if l ∈ ls then ls else ls ++ [l]) w.breaks }
/-- `_load_breaks` (:694-703) -/
def loadBreaks (w : W) : W := w.bplist.foldl (fun w p => addToBreaks p.1.1 p.1.2 w) w
/-- `_lineno_in_frame` (:491-499); the lines of a code object that were asked for are kept, but they do not change. -/
def linenoIn (l : Int) (c : Code) : Bool := if l < c.first then false else l ∈ c.lines
/-- `break_anywhere` (:480-489) -/
def breakAnywhere (f : Nat) (w : W) : Bool × W :=
  let (file, w) := canonic (w.fr f).code.file w
  match dget file w.breaks with
  | none => (false, w)
  | some ls => (ls.any fun l => linenoIn l (w.fr f).code, w)
/-- The loop of set_break over the frames (:687-691); a frame is older than the one that it called. -/
def traceFrames : Nat → Option Nat → W → W
  | 0, _, w => w
  | _, none, w => w
  | n + 1, some f, w =>
    let (b, w) := breakAnywhere f w
    let w := if b = true then w.setFr f fun x => { x with trace := true } else w
    traceFrames n (w.fr f).back w
def fuel (f : Option Nat) : Nat := match f with | some f => f + 1 | none => 0
/-- `linecache.getline` for a file that can be read -/
def getline (f : T) (l : Int) (w : W) : T := if 1 ≤ l ∧ l ≤ (w.files f).length then (w.files f).getD (l.toNat - 1) [] else []
/-- `set_break` (:670-692): gives the text of the error, or None. -/
def setBreak (f : T) (l : Int) (temp : Bool) (cond func : Option T) (w : W) : R (Option T) :=
  let (f, w) := canonic f w
  if getline f l w = [] then ((numE l).map fun n => some (cs "Line " ++ f ++ cs ":" ++ n ++ cs " does not exist"), w) else
  let w := addToBreaks f l w
  let (_, w) := mkBp f l temp cond func w
  (.ok none, traceFrames (fuel w.enter) w.enter w)
def keyF (f : T) : E := ⟨"KeyError", [.s f]⟩
/-- `_prune_breaks` (:705-716) -/
def prune (f : T) (l : Int) (w : W) : R Unit :=
  bnd (match dget (f, l) w.bplist with
    | some _ => (.ok (), w)
    | none => match dget f w.breaks with
      | none => (.error (keyF f), w)
      | some ls => if l ∉ ls then (.error (err "ValueError" (cs "list.remove(x): x not in list")), w) else (.ok (), { w with breaks := dset f (ls.erase l) w.breaks }) : R Unit) fun _ w =>
  match dget f w.breaks with
  | none => (.error (keyF f), w)
  | some ls => if ls = [] then (.ok (), { w with breaks := ddel f w.breaks }) else (.ok (), w)
/-- `for bp in l: bp.deleteMe()` -/
def delAll : List Nat → W → R Unit
  | [], w => (.ok (), w)
  | i :: r, w => bnd (deleteMe i w) fun _ w => delAll r w
/-- `clear_break` (:718-733) -/
def clearBreak (f : T) (l : Int) (w : W) : R (Option T) :=
  let (f, w) := canonic f w
  match dget f w.breaks with
  | none => (.ok (some (cs "There are no breakpoints in " ++ f)), w)
  | some ls =>
    if l ∉ ls then ((numE l).map fun n => some (cs "There is no breakpoint at " ++ f ++ cs ":" ++ n), w) else
    match dget (f, l) w.bplist with
    | none => (.error (keyErr (f, l)), w)
    | some bs => bnd (delAll bs w) fun _ w => bnd (prune f l w) fun _ w => (.ok none, w)
/-- The argument of get_bpbynumber: None, a text or an int -/
inductive Num | none | text (t : T) | int (n : Int)
  deriving DecidableEq, Repr
def Num.falsy : Num → Bool | .none => true | .text t => t.isEmpty | .int n => n == 0
def Num.toInt : Num → Option Int | .none => Option.none | .text t => CoreLibs.HttpMod.intOfStr t | .int n => some n
def Num.str : Num → T | .none => cs "None" | .text t => t | .int n => num n
/-- `raise ValueError(a + '%d' % n + b)`: its text, or that of the ValueError which the number itself raises -/
def sayNum (a : T) (n : Int) (b : T) : T := match numE n with | .ok d => a ++ d ++ b | .error _ => cs limitMsg
/-- `get_bpbynumber` (:776-794): the object, or the text of the ValueError -/
def getByNumber (a : Num) (w : W) : Except T Nat :=
  if a.falsy = true then .error (cs "Breakpoint number expected") else
  match a.toInt with
  | none => .error (cs "Non-numeric breakpoint number " ++ a.str)
  | some n =>
    let i := if n < 0 then n + w.bynum.length else n
    if i < 0 ∨ w.bynum.length ≤ i then .error (sayNum (cs "Breakpoint number ") n (cs " out of range")) else
    match w.bynum[i.toNat]? with
    | some (some b) => .ok b
    | _ => .error (sayNum (cs "Breakpoint ") n (cs " already deleted"))
/-- `clear_bpbynumber` (:735-746) -/
def clearByNumber (a : Num) (w : W) : R (Option T) := match getByNumber a w with
  | .error m => (.ok (some m), w)
  | .ok b => bnd (deleteMe b w) fun _ w => bnd (prune (w.bp b).file (w.bp b).line w) fun _ w => (.ok none, w)
/-- The loop of clear_all_file_breaks (:756-759) -/
def delLines (f : T) : List Int → W → R Unit
  | [], w => (.ok (), w)
  | l :: r, w => match dget (f, l) w.bplist with
    | none => (.error (keyErr (f, l)), w)
    | some bs => bnd (delAll bs w) fun _ w => delLines f r w
/-- `clear_all_file_breaks` (:748-761) -/
def clearFile (f : T) (w : W) : R (Option T) :=
  let (f, w) := canonic f w
  match dget f w.breaks with
  | none => (.ok (some (cs "There are no breakpoints in " ++ f)), w)
  | some ls => bnd (delLines f ls w) fun _ w => (.ok none, { w with breaks := ddel f w.breaks })
/-- The loop of clear_all_breaks (:770-772) over the list by its places, which deleteMe writes to -/
def delByNum : Nat → Nat → W → R Unit
  | 0, _, w => (.ok (), w)
  | n + 1, k, w => match w.bynum[k]? with
    | none => (.ok (), w)
    | some none => delByNum n (k + 1) w
    | some (some i) => bnd (deleteMe i w) fun _ w => delByNum n (k + 1) w
/-- `clear_all_breaks` (:763-774) -/
def clearAll (w : W) : R (Option T) :=
  if w.breaks = [] then (.ok (some (cs "There are no breakpoints")), w) else
  bnd (delByNum w.bynum.length 0 w) fun _ w => (.ok none, { w with breaks := [] })
/-- `get_break` (:796-800), `get_breaks` (:802-810), `get_file_breaks` (:812-821), `get_all_breaks` (:823-825) -/
def getBreak (f : T) (l : Int) (w : W) : Bool × W :=
  let (f, w) := canonic f w
  (match dget f w.breaks with | some ls => decide (l ∈ ls) | none => false, w)
def getBreaks (f : T) (l : Int) (w : W) : R (List Nat) :=
  let (f, w) := canonic f w
  match dget f w.breaks with
  | none => (.ok [], w)
  | some ls => if l ∉ ls then (.ok [], w) else match dget (f, l) w.bplist with
    | none => (.error (keyErr (f, l)), w)
    | some bs => (.ok bs, w)
def getFileBreaks (f : T) (w : W) : List Int × W :=
  let (f, w) := canonic f w
  ((dget f w.breaks).getD [], w)
def getAllBreaks (w : W) : List (T × List Int) := w.breaks

/-! ### Which breakpoint is in effect -/
/-- `checkfuncname` (:1091-1120): the answer, and the breakpoint, which keeps the first line that it has seen -/
def checkfuncname (b : BP) (x : Fr) : Bool × BP :=
  if truthy b.func = false then (b.line == x.line, b) else
  if b.func ≠ some x.code.name then (false, b) else
  let b := if b.first = none ∨ b.first = some 0 then { b with first := some x.line } else b
  (b.first == some x.line, b)
/-- What a condition does: true, false, or an exception -/
inductive Ans | yes | no | raises
  deriving DecidableEq, Repr
/-- `effective` (:1123-1171): the loop over the breakpoints of the line. `ev` is eval of a condition in the frame, and the test of its value. -/
def effLoop (ev : T → Ans) (x : Fr) : List Nat → W → Option (Nat × Bool) × W
  | [], w => (none, w)
  | i :: r, w =>
    if (w.bp i).enabled = false then effLoop ev x r w else
    let (c, b) := checkfuncname (w.bp i) x
    let w := w.setBp i fun _ => b
    if c = false then effLoop ev x r w else
    let w := w.setBp i fun b => { b with hits := b.hits + 1 }
    if truthy b.cond = false then
      if b.ignore > 0 then effLoop ev x r (w.setBp i fun b => { b with ignore := b.ignore - 1 }) else (some (i, true), w)
    else match ev (b.cond.getD []) with
      | .yes => if b.ignore > 0 then effLoop ev x r (w.setBp i fun b => { b with ignore := b.ignore - 1 }) else (some (i, true), w)
      | .no => effLoop ev x r w
      | .raises => (some (i, false), w)
def effective (ev : T → Ans) (f : T) (l : Int) (x : Fr) (w : W) : R (Option (Nat × Bool)) := match dget (f, l) w.bplist with
  | none => (.error (keyErr (f, l)), w)
  | some bs => let (r, w) := effLoop ev x bs w; (.ok r, w)
/-- `do_clear` (:473-478) of Bdb itself; a debugger has its own, as pdb has clear_bpbynumber. -/
def doClear0 (_ : T) (w : W) : R Unit := (.error (err "NotImplementedError" (cs "subclass of bdb must implement do_clear()")), w)
/-- `break_here` (:446-471) -/
def breakHere (ev : T → Ans) (doClear : T → W → R Unit) (f : Nat) (w : W) : R Bool :=
  let x := w.fr f
  let (file, w) := canonic x.code.file w
  match dget file w.breaks with
  | none => (.ok false, w)
  | some ls =>
    let l := x.line
    if l ∉ ls ∧ x.code.first ∉ ls then (.ok false, w) else
    let l := if l ∈ ls then l else x.code.first
    bnd (effective ev file l x w) fun r w => match r with
      | none => (.ok false, w)
      | some (i, flag) =>
        let w := { w with current := some (w.bp i).number }
        if flag = true ∧ (w.bp i).temp = true then bnd (numE (w.bp i).number, w) fun n w => bnd (doClear n w) fun _ w => (.ok true, w) else (.ok true, w)
end PyLean.TextLibs.Bd
