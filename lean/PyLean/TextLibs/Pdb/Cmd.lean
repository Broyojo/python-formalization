import PyLean.TextLibs.Bd.Step
import PyLean.TextLibs.Pdb.Find
import PyLean.TextLibs.Tb.Anchors
import PyLean.TextLibs.PathPxJoin

/-! Lib/pdb.py: the commands for breakpoints, with the parsing of their arguments and all that they print -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W BP Num num numE bnd dget dset ddel canonic getByNumber strip)

/-! ### What is outside -/
/-- What a look for an attribute gives: a value, no such attribute (AttributeError), or another exception -/
inductive Look (α : Type) | has (a : α) | no | raises
/-- A code object: co_filename, and the rest -/
structure CodeO where
  file : T
  code : Code
/-- A value of the program, as far as do_break looks at it: `__func__`, `__code__` and `__globals__`; a dict is its number. Something that is no code object is `raises` in the place of `__code__`. -/
inductive Obj | mk (func : Look Obj) (code : Look CodeO) (globals : Look Nat)
/-- An exception that compile raises: itself, whether it is an Exception, and what traceback.format_exception_only gives for it -/
structure Raised where
  e : E
  exc : Bool
  lines : List T
/-- A value that is displayed: an object, by its number, or the _rstr that _getval_except makes, by its text -/
inductive Val | obj (n : Nat) | failed (t : T)
  deriving DecidableEq
/-- What `__code__` gave, as do_whatis reads it: whether it is true, and `'%s' % code.co_name` -/
structure CodeV where
  truth : Except E Bool
  name : Except E T
/-- What inspect.getsourcelines raises: itself, whether it is an OSError, a TypeError, and its text -/
structure SrcErr where
  e : E
  os : Bool
  type_ : Bool
  text : T
/-- co_argcount, co_kwonlyargcount, the flags CO_VARARGS and CO_VARKEYWORDS, co_varnames -/
structure Params where
  pos : Nat := 0
  kwonly : Nat := 0
  varargs : Bool := false
  varkw : Bool := false
  names : List T := []
/-- An entry of a traceback: tb_frame, tb_lineno, what dis.findlinestarts gives for the code of the frame, tb_lasti -/
structure TbE where
  frame : Nat
  line : Int
  starts : List (Int × Option Int) := []
  lasti : Int := 0
  deriving DecidableEq
/-- A token, as _replace_convenience_variables reads it: whether its type is OP, whether it is NAME, its text, where it starts and ends -/
structure Tok where
  op : Bool
  name : Bool
  text : T
  start : Nat × Nat
  stop : Nat × Nat
def outside : Raised := ⟨⟨"NameError", []⟩, true, []⟩
structure Env where
  /-- `compile(text, filename, mode)`: none when it raises nothing -/
  compile : T → T → T → Option Raised := fun _ _ _ => none
  /-- `eval(text, f.f_globals, f.f_locals)` for the frame f: none when it raises -/
  eval : T → Nat → Option Obj := fun _ _ => none
  /-- the number of the dict `f.f_globals` -/
  globals : Nat → Nat := fun f => f
  /-- sys.path, os.path.exists, and where a symbolic link leads (none: it is no link) -/
  path : List T := []
  exists_ : T → Bool := fun _ => false
  link : T → Option T := fun _ => none
  /-- the lines that linecache has for a file, with these module globals or None -/
  lines : T → Option Nat → List T := fun _ _ => []
  /-- what find_function reads -/
  io : Io
  /-- `input(prompt)` -/
  input : T → Except E T := fun _ => .error ⟨"EOFError", []⟩
  /-- `inspect.getdoc` of a method, by its name -/
  doc : T → Option T := fun _ => none
  /-- `getattr(self, name).__name__`, none for AttributeError -/
  method : T → Option T := fun _ => none
  /-- reprlib.repr of `__return__` in the locals of a frame: none without it; the repr can raise -/
  rv : Nat → Except E (Option T) := fun _ => .ok none
  /-- `line_prefix`, a name of the module that may be set -/
  linePrefix : T := cs "\n-> "
  /-- `_colorize_code` -/
  color : T → T := fun t => t
  /-- The frame that called the debugger; what signal.signal raises, if it does; `hasattr(sys, 'ps1')` -/
  caller : Option Nat := none
  sigErr : Option E := none
  ps1 : Bool := false
  /-- `frame.f_lineno = n`: the line at which the frame is then, or what is raised -/
  setline : Nat → Int → Except E Int := fun _ n => .ok n
  /-- Calls that run code of the program, or look at files: the first argument is the number of such calls before, so that the same call may give another answer later. `eval(arg, f.f_globals, f.f_locals)`; `repr(v)`; `pprint.pformat(v)`; `new != old`, as a truth -/
  evalV : Nat → T → Nat → Except Raised Nat := fun _ _ _ => .error outside
  reprV : Nat → Nat → Except Raised T := fun _ _ => .error outside
  pretty : Nat → Nat → Except Raised T := fun _ _ => .error outside
  neV : Nat → Val → Val → Except Raised Bool := fun _ _ _ => .error outside
  /-- `v.__func__.__code__`; `v.__code__`; `v.__class__ is type`; `v.__module__` and `v.__qualname__`; the text of `type(v)` -/
  method_ : Nat → Nat → Except Raised CodeV := fun _ _ => .error outside
  code_ : Nat → Nat → Except Raised CodeV := fun _ _ => .error outside
  isType : Nat → Nat → Except Raised Bool := fun _ _ => .error outside
  qual : Nat → Nat → Except Raised (T × T) := fun _ _ => .error outside
  typeText : Nat → Nat → Except Raised T := fun _ _ => .error outside
  /-- inspect.getsourcelines of a value (inl) or of a frame (inr); linecache.getlines with the globals of the frame; os.path.getmtime -/
  source : Nat → Nat ⊕ Nat → Except SrcErr (List T × Int) := fun _ _ => .error ⟨⟨"OSError", []⟩, true, false, []⟩
  getlines : Nat → T → Nat → Except E (List T) := fun _ _ _ => .ok []
  mtime : Nat → T → Except Raised Int := fun _ _ => .error outside
  /-- What f_code of a frame says of its parameters, and what f_locals holds then -/
  params : Nat → Params := fun _ => {}
  locals : Nat → Nat → List (T × Nat) := fun _ _ => []
  /-- Of an exception, which is a number: `__cause__`, `__context__`, `__suppress_context__`, `__traceback__`; `x == y`, one more call that runs code of the program; MAX_CHAINED_EXCEPTION_DEPTH -/
  cause : Nat → Option Nat := fun _ => none
  context : Nat → Option Nat := fun _ => none
  suppress : Nat → Bool := fun _ => false
  tb : Nat → Option (List TbE) := fun _ => none
  sameX : Nat → Nat → Nat → Except Raised Bool := fun _ _ _ => .ok false
  maxDepth : Nat := 999
  /-- tokenize.generate_tokens of a text: the tokens, and what ends them early -/
  tokens : T → List Tok × Option E := fun _ => ([], none)
  /-- asyncio.current_task(): a task or None, or what is raised and whether that is a RuntimeError; `not h` for a handler of signals (SIG_DFL is 0); traceback.format_exception_only of an exception; `f.f_lineno is None` -/
  taskNow : Except (E × Bool) (Option Nat) := .ok none
  falsy : Nat → Bool := fun _ => false
  excLines : Nat → Nat → Except Raised (List T) := fun _ _ => .error outside
  noLine : Nat → Bool := fun _ => false
/-- The debugger: the breakpoints and the frames (bdb), what was written to stdout, curframe, mainpyfile, commands, commands_defining, commands_bnum, prompt, cmdqueue, lastcmd; then stack, curindex, lineno, mode, nosigint, colorize, _user_requested_quit; the convenience variables of each dict of globals; and of the process: sys.argv, the handler of SIGINT (0 is that of the debugger), Pdb._previous_sigint_handler, and what input will give, after which it is at the end -/
structure P where
  w : W := {}
  out : T := []
  cur : Option Nat := none
  main : T := []
  cmds : List (Int × List T) := []
  defining : Bool := false
  bnum : Option Int := none
  prompt : T := cs "(Pdb) "
  queue : List T := []
  lastcmd : T := []
  stack : List (Nat × Option Int) := []
  index : Nat := 0
  lineno : Option Int := none
  mode : Option T := none
  nosigint : Bool := true
  colorize : Bool := false
  userQuit : Bool := false
  conv : List (Nat × List (T × Nat)) := []
  argv : List T := []
  handler : Nat := 1
  previous : Option Nat := none
  replies : List (Except E T) := []
  /-- displaying, by frame; aliases; _file_mtime_table; tb_lineno; and the number of calls of the outside that were made -/
  displaying : List (Option Nat × List (T × Val)) := []
  aliases : List (T × T) := []
  mtimes : List (T × Int) := []
  tbLines : List (Nat × Option Int) := []
  tick : Nat := 0
  /-- _chained_exceptions, _chained_exception_index, _current_task, rcLines -/
  chained : List Nat := []
  chainIx : Int := 0
  task : Option Nat := none
  rc : List T := []
  /-- _wait_for_mainpyfile, allow_kbdint; whether this is Pdb._last_pdb_instance; what pdb wrote into f_locals of a frame: a value, or a pair of type and value -/
  waitMain : Bool := false
  allowInt : Bool := false
  last : Bool := false
  locs : List (Nat × List (T × List Nat)) := []
abbrev C (α : Type) := P → Except E α × P
def C.bind {α β : Type} (m : C α) (k : α → C β) : C β := fun p => match m p with | (.ok a, p) => k a p | (.error e, p) => (.error e, p)
instance : Monad C where
  pure a := fun p => (.ok a, p)
  bind := C.bind
def raise {α : Type} (e : E) : C α := fun p => (.error e, p)
def get : C P := fun p => (.ok p, p)
def modify (f : P → P) : C Unit := fun p => (.ok (), f p)
def lift {α : Type} : Except E α → C α | .ok a => pure a | .error e => raise e
/-- A method of the Bdb -/
def bd {α : Type} (f : W → Bd.R α) : C α := fun p => match f p.w with | (r, w) => (r, { p with w := w })
def bd1 {α : Type} (f : W → α × W) : C α := fun p => match f p.w with | (r, w) => (.ok r, { p with w := w })

/-! ### Texts -/
/-- `t.split(c)` for one character -/
def splitC (c : Nat) : T → List T
  | [] => [[]]
  | x :: r => if x = c then [] :: splitC c r else match splitC c r with
    | [] => [[x]]
    | p :: l => (x :: p) :: l
/-- `t.split()`; n is a bound for the words -/
def wordsN : Nat → T → List T
  | 0, _ => []
  | n + 1, t => match t.dropWhile UnicodeObj.isSpace with
    | [] => []
    | c :: r => (c :: r).takeWhile (fun c => !UnicodeObj.isSpace c) :: wordsN n ((c :: r).dropWhile fun c => !UnicodeObj.isSpace c)
def words (t : T) : List T := wordsN t.length t
def lstrip (t : T) : T := t.dropWhile UnicodeObj.isSpace
def rstrip (t : T) : T := (t.reverse.dropWhile UnicodeObj.isSpace).reverse
/-- `t.find(c)`: what is before the first c, and what is behind it -/
def cutL (c : Nat) : T → Option (T × T)
  | [] => none
  | x :: r => if x = c then some ([], r) else (cutL c r).map fun p => (x :: p.1, p.2)
/-- `t.rfind(c)`: what is before the last c, and what is behind it -/
def cutR (c : Nat) (t : T) : Option (T × T) := (cutL c t.reverse).map fun p => (p.2.reverse, p.1.reverse)
def int (t : T) : Option Int := CoreLibs.HttpMod.intOfStr t
def quoted (t : T) : T := UnicodeObj.unicodeRepr t

/-! ### Output -/
/-- `message` (:1277-1278) -/
def message (msg : T) (end_ : T := [10]) : C Unit := modify fun p => { p with out := p.out ++ msg ++ end_ }
/-- `error` (:1280-1281) -/
def error (msg : T) : C Unit := modify fun p => { p with out := p.out ++ cs "***" ++ cs " " ++ msg ++ [10] }
/-- `_help_message_from_doc` (:2793-2813); the prompt says how far the text is moved in. -/
def helpLines (indent : T) (usageOnly : Bool) (usageEnd : Nat) : Nat → List T → List T
  | _, [] => []
  | i, l :: r =>
    if i = 0 then (indent ++ cs "Usage: " ++ l) :: helpLines indent usageOnly usageEnd (i + 1) r
    else if i < usageEnd then (indent ++ cs "       " ++ l) :: helpLines indent usageOnly usageEnd (i + 1) r
    else if usageOnly = true then [] else (indent ++ l) :: helpLines indent usageOnly usageEnd (i + 1) r
def helpDoc (doc : T) (usageOnly : Bool) (p : P) : T :=
  let lines := (Tb.lines (rstrip doc)).map strip
  if lines = [] then cs "No help message found." else
  let usageEnd := if [] ∈ lines then lines.idxOf [] else 1
  Tb.join (helpLines (List.replicate p.prompt.length 32) usageOnly usageEnd 0 lines)
/-- `_print_invalid_arg` (:2815-2828); `caller` is the name of the method that calls it. -/
def invalidArg (env : Env) (caller arg : T) : C Unit := do
  if arg = [] then error (cs "Argument is required for this command") else error (cs "Invalid argument: " ++ arg)
  match env.doc caller with
  | some doc => message (helpDoc doc true (← get))
  | none => pure ()
/-- `_format_exc` (:2772-2773), for the lines of traceback.format_exception_only -/
def formatExc (lines : List T) : T := strip (lines.getLast?.getD [])
/-- A str or an _rstr -/
inductive Str | str (t : T) | rstr (t : T)
  deriving DecidableEq
def Str.text : Str → T | .str t | .rstr t => t
/-- What `%r` writes for it -/
def Str.repr : Str → T | .str t => quoted t | .rstr t => t
/-- `_compile_error_message` (:2775-2781) -/
def compileO (env : Env) (expr : T) : C Str := match env.compile expr (cs "<stdin>") (cs "eval") with
  | some r => if r.exc = true then pure (.rstr (formatExc r.lines)) else raise r.e
  | none => pure (.str [])
/-- What do_break, do_condition and do_display do with the answer: its `%r` when it is true, and an empty text when it is not (compile_used) -/
def compileE (env : Env) (expr : T) : Except E T := match env.compile expr (cs "<stdin>") (cs "eval") with
  | some r => if r.exc = true then .ok (formatExc r.lines) else .error r.e
  | none => .ok []
def compileMsg (env : Env) (expr : T) : C T := lift (compileE env expr)

/-! ### Places -/
/-- `f.f_lineno`. When env.noLine says that it is None, the number that the frame has in the model is not read. -/
def lineOf (env : Env) (f : Nat) (s : P) : Option Int := if env.noLine f = true then none else some (s.w.fr f).line
def noneAttr (a : String) : E := err "AttributeError" (cs ("'NoneType' object has no attribute '" ++ a ++ "'"))
/-- `while os.path.islink(dirname): dirname = os.readlink(dirname)`, at most n times -/
def follow (link : T → Option T) : Nat → T → T
  | 0, d => d
  | n + 1, d => match link d with | some e => follow link n e | none => d
def firstFound (env : Env) (n : Nat) (name : T) : List T → Option T
  | [] => none
  | d :: r => let full := PyLean.TextLibs.Path.glue (follow env.link n d) name; if env.exists_ full = true then some full else firstFound env n name r
/-- `lookupmodule` (:2718-2746) -/
def lookup (env : Env) (n : Nat) (name : T) : Option T :=
  let name := if (cs ".py").isSuffixOf name = true then name else name.map (fun c => if c = 46 then 47 else c) ++ cs ".py"
  if name.head? = some 47 then (if env.exists_ name = true then some name else none) else firstFound env n name env.path
/-- `defaultFile` (:1638-1643) -/
def defaultFile : C T := fun p => match p.cur with
  | none => (.error (noneAttr "f_code"), p)
  | some f => let name := (p.w.fr f).code.file; (.ok (if name = cs "<string>" ∧ p.main ≠ [] then p.main else name), p)
/-- `lineinfo` (:1660-1693); none is (None, None, None). -/
def lineinfo (env : Env) (n : Nat) (identifier : T) : C (Option (T × T × Int)) :=
  let id : Option T := match splitC 39 identifier with
    | [a] => some (strip a)
    | [_, b, _] => some (strip b)
    | _ => none
  match id with
  | none | some [] => pure none
  | some id =>
    let parts := splitC 46 id
    let parts := if parts.head? = some (cs "self") then parts.tail else parts
    if parts = [] then pure none else do
    let fname ← defaultFile
    let found : Option (T × T) := match parts with
      | [item] => some (item, fname)
      | m :: item :: _ => (lookup env n m).map fun f => (item, f)
      | [] => none
    match found with
    | none => pure none
    | some (item, fname) => do
      let file ← bd1 (canonic fname)
      lift (findFunction env.io item file)
/-- `linecache.getline` for the lines of the file -/
def lineAt (l : List T) (n : Int) : T := if 1 ≤ n ∧ n ≤ l.length then l.getD (n.toNat - 1) [] else []
/-- `checkline` (:1695-1716) -/
def checkline (env : Env) (file : T) (lineno : Int) (globals : Option Nat) : C Int := do
  let p ← get
  let globals := match globals with | some g => some g | none => p.cur.map env.globals
  let line := lineAt (env.lines file globals) lineno
  if line = [] then message (cs "End of file"); return 0
  let line := strip line
  if line = [] ∨ line.head? = some 35 ∨ line.take 3 = [34, 34, 34] ∨ line.take 3 = [39, 39, 39] then error (cs "Blank or comment"); return 0
  return lineno

/-! ### break -/
/-- What `eval` gave, as :1600-1609 reads it: the name, the line, the file and the globals; none for any exception -/
def plain : Obj → Option (T × Int × T × Nat) | .mk _ (.has c) (.has g) => some (c.code.name, ffel c.code, c.file, g) | _ => none
def ofObj : Obj → Option (T × Int × T × Nat)
  | .mk (.has f) _ _ => plain f
  | .mk .no c g => plain (.mk .no c g)
  | .mk .raises _ _ => none
/-- filename, lineno, funcname, module_globals before :1620; none when an error was printed -/
structure Place where
  file : T
  line : Int
  func : Option T := none
  globals : Option Nat := none
  deriving DecidableEq
/-- The part before the comma (:1576-1619) -/
def place (env : Env) (n : Nat) (arg : T) : C (Option Place) :=
  match cutR 58 arg with
  | some (a, b) => do
    let name := rstrip a
    match lookup env n name with
    | none => error (quoted name ++ cs " not found from sys.path"); return none
    | some f =>
      let arg := lstrip b
      match int arg with
      | none => error (cs "Bad lineno: " ++ arg); return none
      | some l => return some ⟨f, l, none, none⟩
  | none => match int arg with
    | some l => pure (some ⟨[], l, none, none⟩)
    | none => do
      match ((← get).cur.bind (env.eval arg)).bind ofObj with
      | some (name, l, file, g) => return some ⟨file, l, some name, some g⟩
      | none =>
        match ← lineinfo env n arg with
        | none | some ([], _) => error (cs "The specified object " ++ quoted arg ++ cs " is not a function or was not found along sys.path."); return none
        | some (c :: r, file, l) => return some ⟨file, l, some (c :: r), none⟩
/-- `if not filename: filename = self.defaultFile()` -/
def fileOr (f : T) : C T := if f = [] then defaultFile else pure f
/-- :1620-1635 -/
def setAt (env : Env) (temporary : Bool) (cond : Option T) (x : Place) : C Unit := do
  let file ← fileOr x.file
  let file ← bd1 (canonic file)
  let line ← checkline env file x.line x.globals
  if line ≠ 0 then
    match ← bd (Bd.setBreak file line temporary cond x.func) with
    | some (c :: r) => error (c :: r)
    | _ =>
      match (← bd (Bd.getBreaks file line)).getLast? with
      | none => raise (err "IndexError" (cs "list index out of range"))
      | some i =>
        let b := (← get).w.bp i
        message (cs "Breakpoint " ++ (← lift (numE b.number)) ++ cs " at " ++ b.file ++ cs ":" ++ (← lift (numE b.line)))
/-- `for bp in bdb.Breakpoint.bpbynumber: if bp: self.message(bp.bpformat())` -/
def listAll : List (Option Nat) → C Unit
  | [] => pure ()
  | none :: r => listAll r
  | some i :: r => do message (← lift (Bd.bpformat ((← get).w.bp i))); listAll r
/-- :1576-1635 -/
def spot (env : Env) (n : Nat) (arg : T) (temporary : Bool) (cond : Option T) : C Unit := do
  match ← place env n arg with
  | none => return ()
  | some x => setAt env temporary cond x
/-- `do_break` (:1538-1635) -/
def doBreak (env : Env) (n : Nat) (arg : T) (temporary : Bool := false) : C Unit := do
  if arg = [] then
    if (← get).w.breaks ≠ [] then
      message (cs "Num Type         Disp Enb   Where")
      listAll (← get).w.bynum
    return ()
  let (arg, cond) := match cutL 44 arg with
    | some (c :: a, b) => (rstrip (c :: a), some (lstrip b))
    | _ => (arg, none)
  let bad ← match cond with | some c => compileMsg env c | none => pure []
  if bad ≠ [] then error (cs "Invalid condition " ++ cond.getD [] ++ cs ": " ++ bad) else
  spot env n arg temporary cond
/-- `do_tbreak` (:1650-1656) -/
def doTbreak (env : Env) (n : Nat) (arg : T) : C Unit := doBreak env n arg true

/-! ### enable, disable, condition, ignore -/
/-- The loop of do_enable (:1727-1735), do_disable (:1749-1757) and do_clear (:1888-1896): for each word the breakpoint of this number, or the text of the ValueError -/
def eachNum (f : T → Nat → C Unit) : List T → C Unit
  | [] => pure ()
  | i :: r => do
    match getByNumber (.text i) (← get).w with
    | .error m => error m
    | .ok b => f i b
    eachNum f r
def onBp (word : String) (i : Nat) : C Unit := do message (cs word ++ (← lift (Bd.bpstr ((← get).w.bp i))))
/-- `do_enable` (:1718-1735) -/
def doEnable (env : Env) (arg : T) : C Unit :=
  if arg = [] then invalidArg env (cs "do_enable") arg else
  eachNum (fun _ i => do modify fun p => { p with w := Bd.enable i p.w }; onBp "Enabled " i) (words arg)
/-- `do_disable` (:1739-1757) -/
def doDisable (env : Env) (arg : T) : C Unit :=
  if arg = [] then invalidArg env (cs "do_disable") arg else
  eachNum (fun _ i => do modify fun p => { p with w := Bd.disable i p.w }; onBp "Disabled " i) (words arg)
/-- `do_condition` (:1763-1791) -/
def doCondition (env : Env) (arg : T) : C Unit := do
  if arg = [] then return ← invalidArg env (cs "do_condition") arg
  let (a, cond) := match cutL 32 arg with | some (a, b) => (a, some b) | none => (arg, none)
  let bad ← match cond with | some c => compileMsg env c | none => pure []
  if bad ≠ [] then error (cs "Invalid condition " ++ cond.getD [] ++ cs ": " ++ bad) else
  match getByNumber (.text (strip a)) (← get).w with
  | .error m => error m
  | .ok i =>
    modify fun p => { p with w := p.w.setBp i fun b => { b with cond := cond } }
    let n ← lift (numE ((← get).w.bp i).number)
    if Bd.truthy cond = false then message (cs "Breakpoint " ++ n ++ cs " is now unconditional.")
    else message (cs "New condition set for breakpoint " ++ n ++ cs ".")
/-- `do_ignore` (:1797-1838) -/
def doIgnore (env : Env) (arg : T) : C Unit :=
  let go (a : T) (count : Int) : C Unit := do
    match getByNumber (.text (strip a)) (← get).w with
    | .error m => error m
    | .ok i =>
      modify fun p => { p with w := p.w.setBp i fun b => { b with ignore := count } }
      let number := ((← get).w.bp i).number
      if count > 0 then
        let text ← if count > 1 then (do return (← lift (numE count)) ++ cs " crossings") else pure (cs "1 crossing")
        message (cs "Will ignore next " ++ text ++ cs " of breakpoint " ++ (← lift (numE number)) ++ cs ".")
      else message (cs "Will stop next time breakpoint " ++ (← lift (numE number)) ++ cs " is reached.")
  if arg = [] then invalidArg env (cs "do_ignore") arg else
  match words arg with
  | [] => error (cs "Breakpoint number expected")
  | [a] => go a 0
  | [a, b] => match int b with
    | some count => go a count
    | none => invalidArg env (cs "do_ignore") arg
  | _ => invalidArg env (cs "do_ignore") arg

/-! ### clear -/
/-- `_prompt_for_confirmation` (:1844-1849) -/
def confirm (env : Env) (prompt dflt : T) : C T := match env.input prompt with
  | .ok r => pure (CoreLibs.HttpMod.lower (strip r))
  | .error e => if e.cls = "EOFError" then pure (CoreLibs.HttpMod.lower (strip dflt)) else raise e
/-- `for bp in bplist: self.message('Deleted %s' % bp)` -/
def told : List Nat → C Unit
  | [] => pure ()
  | i :: r => do onBp "Deleted " i; told r
/-- `do_clear` (:1851-1896) -/
def doClear (env : Env) (arg : T) : C Unit := do
  if arg = [] then
    let reply ← confirm env (cs "Clear all breaks? ") (cs "no")
    if reply = cs "y" ∨ reply = cs "yes" then
      let l := (← get).w.bynum.filterMap id
      let _ ← bd Bd.clearAll
      told l
    return ()
  match cutR 58 arg with
  | some (file, arg) => match int arg with
    | none => error (cs "Invalid line number (" ++ arg ++ cs ")")
    | some line =>
      let l ← bd (Bd.getBreaks file line)
      match ← bd (Bd.clearBreak file line) with
      | some (c :: r) => error (c :: r)
      | _ => told l
  | none => eachNum (fun i b => do let _ ← bd (Bd.clearByNumber (.text i)); onBp "Deleted " b) (words arg)

/-! ### commands -/
/-- The `except KeyboardInterrupt` of do_commands (:1524-1530): `del self.commands[bnum]` is a KeyError without an entry. -/
def restoreCmds (old : Option (List T)) (bnum : Int) : C Unit := fun p =>
  let told (p : P) : Except E Unit × P := error (cs "command definition aborted, old commands restored") p
  match old with
  | some (c :: r) => told { p with cmds := dset bnum (c :: r) p.cmds }
  | _ => match dget bnum p.cmds with
    | some _ => told { p with cmds := ddel bnum p.cmds }
    | none => (.error ⟨"KeyError", []⟩, p)
/-- `do_commands` (:1454-1534). `loop` is `self.cmdloop()`, which reads the lines and gives each to `handle_command_def`: any function. -/
def doCommands (env : Env) (loop : C Unit) (arg : T) : C Unit := do
  let bnum : Option Int ← if arg = [] then
      match (← get).w.bynum.reverse.filterMap id with
      | i :: _ => pure (some ((← get).w.bp i).number)
      | [] => error (cs "cannot set commands: no existing breakpoint"); pure none
    else match int arg with
      | some n => pure (some n)
      | none => invalidArg env (cs "do_commands") arg; pure none
  match bnum with
  | none => return ()
  | some bnum =>
    match getByNumber (.int bnum) (← get).w with
    | .error m => error (cs "cannot set commands: " ++ m)
    | .ok _ =>
      let old := dget bnum (← get).cmds
      let back := (← get).prompt
      modify fun p => { p with bnum := some bnum, cmds := dset bnum [] p.cmds, prompt := cs "(com) ", defining := true }
      fun p => match (match loop p with
        | (.error e, p) => if e.cls = "KeyboardInterrupt" then
            restoreCmds old bnum p
          else (.error e, p)
        | r => r) with
        | (r, p) => (r, { p with defining := false, prompt := back })
/-- `self.identchars` (:532) -/
def identchars : T := cs "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_=.[](),\"'+-*/%@&|<>~^"
/-- `cmd.Cmd.parseline` (Lib/cmd.py:183-201) for a Pdb, which has no do_shell: the command and its argument, or none for (None, None, line) -/
def parseline (line : T) : Option (T × T) :=
  let cut (l : T) : T × T := (l.takeWhile (identchars.contains ·), strip (l.dropWhile (identchars.contains ·)))
  match strip line with
  | [] => none
  | c :: r => if c = 63 then some (cut (cs "help " ++ r)) else if c = 33 then none else some (cut (c :: r))
/-- `commands_resuming` (:2618-2619) -/
def resuming : List T := [cs "do_continue", cs "do_step", cs "do_next", cs "do_return", cs "do_until", cs "do_quit", cs "do_jump"]
/-- `handle_command_def` (:1240-1266) -/
def defLine (env : Env) (line : T) : C Bool := do
  match parseline line with
  | none => return false
  | some ([], _) => return false
  | some (cmd, arg) =>
    if cmd = cs "end" then return true
    if cmd = cs "EOF" then message []; return true
    let p ← get
    match p.bnum.bind fun b => (dget b p.cmds).map fun l => (b, l) with
    | none => raise ⟨"KeyError", []⟩
    | some (b, l) =>
      let add (x : T) : C Unit := modify fun p => { p with cmds := dset b (l ++ [x]) p.cmds }
      if cmd = cs "silent" then add (cs "_pdbcmd_silence_frame_status"); return false
      if arg ≠ [] then add (cmd ++ cs " " ++ arg) else add cmd
      return decide (((env.method (cs "do_" ++ cmd)).getD (cs "default")) ∈ resuming)
/-- `_pdbcmd_silence_frame_status` (:1443-1445) and `_pdbcmd_restore_lastcmd` (:1447-1448) -/
def silence (_arg : T) : C Unit := modify fun p => if p.queue.getLast? = some (cs "_pdbcmd_print_frame_status") then { p with queue := p.queue.dropLast } else p
def restoreLast (arg : T) : C Unit := modify fun p => { p with lastcmd := arg }
end PyLean.TextLibs.Pdb
