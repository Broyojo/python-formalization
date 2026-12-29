import PyLean.TextLibs.Pdb.Out

/-! Lib/pdb.py: the command loop, the input with _pyrepl, the console of interact, and `Pdb.__init__` -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Attributes for the time of a with statement -/
def swapIn : List (T × V) → List (T × V) → M (List (T × V))
  | [], old => pure old
  | (n, v) :: r, old => do let o ← getA n; fun _ s => (.ok (), s.put [(n, v)]); swapIn r (old ++ [(n, o)])
/-- `_replace_attribute` (:766-776); the names are those of a dict, body is what stands in the with statement. -/
def replaceAttribute (attrs : List (T × V)) (body : M V) : M V := do
  let old ← swapIn attrs []
  finally_ body fun _ s => (.ok (), s.put old)
def replInput (v : V) : List (T × V) := [(cs "self.stdin", v), (cs "self.use_rawinput", .bool false), (cs "self.prompt", .str [])]
/-- `_maybe_use_pyrepl_as_stdin` (:778-789) -/
def maybePyrepl (body : M V) : M V := do
  let v ← getA (cs "self.pyrepl_input")
  if v = .none then body else replaceAttribute (replInput v) body
def fuelX : X := ⟨[cs "modelFuel"], []⟩
/-- `_cmdloop` (:792-803); n bounds the turns. -/
def cmdloopP : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do
    let again ← tryX (do
        set "self.allow_kbdint" (.bool true)
        let _ ← maybePyrepl (call "self.cmdloop")
        set "self.allow_kbdint" (.bool false)
        return false) ["KeyboardInterrupt"] fun _ => do
      let _ ← call "self.message" [st "--KeyboardInterrupt--"]
      return true
    if again = true then cmdloopP n else return .none

/-! ### _pyrepl -/
/-- `_pyrepl_available` (:377-386) -/
def pyreplAvailable : M V := do
  if (← call "os.getenv" [st "PYTHON_BASIC_REPL"]).truth = true then return .bool false else
  tryX (call "import _pyrepl.main CAN_USE_PYREPL") ["ModuleNotFoundError"] fun _ => return .bool false
def delims : T := cs " \t\n`@#%^&*()=+[{]}\\|;:'\",<>?"
/-- The same characters in the order of their code points -/
def delimSet : T := cs "\t\n \"#%&'()*+,:;<=>?@[\\]^`{|}"
/-- `PdbPyReplInput.__init__` (:390-405). A frozenset of characters is the text of them, in their order. -/
def replInit (pdb stdin stdout prompt : V) : M V := do
  let _ ← call "import _pyrepl.readline"
  set "self.pdb_instance" pdb
  set "self.prompt" prompt
  set "self.console" (← call "_PdbInteractiveConsole")
  if (← call "os.isatty" [← call "fileno" [stdin]]).truth = false then raise (builtinX "ValueError" [] (cs "stdin is not a TTY")) else
  let i ← call "fileno" [stdin]
  let o ← call "fileno" [stdout]
  let c ← call "ReadlineConfig" [] [(cs "completer_delims", .str delimSet)]
  let r ← call "_ReadlineWrapper" [] [(cs "f_in", i), (cs "f_out", o), (cs "config", c)]
  set "self.readline_wrapper" r
  let _ ← call "setattr" [← call "get_reader" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"], st "gen_colors", .meth (cs "gen_colors")]
  return .none
def badShape : X := ⟨[cs "NOT THE SHAPE"], []⟩
def text (v : V) : M T := match v with | .str t => pure t | _ => raise badShape
def number (v : V) : M Int := match v with | .int t => pure t | _ => raise badShape
def triple (v : V) : M (V × V × V) := match v with | .cons a (.cons b (.cons c .nil)) => pure (a, b, c) | _ => raise badShape
/-- more_lines in `readline` (:409-421) -/
def moreLines (t : T) : M V := do
  if Bd.strip t = [26] then raise (builtinX "EOFError" []) else
  let (cmd, _, line) ← triple (← call "parseline" [.str t])
  if line.truth = false ∨ cmd.truth = false then return .bool false else
  if ((← attr (cs "pdb.do_" ++ (← text cmd))).getD .none) ≠ .none then return .bool false else
  call "console.more_lines" [.str t]
def unbound : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'pyrepl_completer' where it is not associated with a value")
/-- `PdbPyReplInput.readline` (:407-436). When get_completer raises, the finally clause has no completer to give back. -/
def replReadline : M V := fun w s => match (do call "get_completer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"] : M V) w s with
  | (.error _, s) => (.error unbound, s)
  | (.ok old, s) => (finally_ (tryX (do
        let _ ← call "set_completer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput", .meth (cs "complete")]
        let wr ← getA (cs "self.readline_wrapper") "PdbPyReplInput"
        let p ← text (← getA (cs "self.prompt") "PdbPyReplInput")
        let t ← text (← call "multiline_input" [wr, .meth (cs "more_lines"), .str p, .str (cs "... " ++ List.replicate (p.length - 4) 32)])
        return .str (t ++ [10])) ["EOFError"] fun _ => return st "EOF")
      (do let _ ← call "set_completer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput", old]; return ())) w s
/-- `l[i]` of a list: a negative number counts from the end -/
def item (l : List V) (i : Int) : Option V := if i < 0 then (if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) else l[i.toNat]?
def notSub : X := builtinX "TypeError" [] (cs "'NoneType' object is not subscriptable")
/-- Which method completes: that of the command word, completedefault without one, completenames at the start of the line -/
def completerFor (line : T) (begidx : Int) : M T := do
  if begidx > 0 then
    let (cmd, _, _) ← triple (← call "parseline" [.str line])
    if cmd.truth = false then return cs "completedefault" else
    let name := cs "complete_" ++ (← text cmd)
    if (← attr (cs "pdb." ++ name)) = none then return cs "completedefault" else return name
  else return cs "completenames"
/-- `PdbPyReplInput.complete` (:438-465) -/
def replComplete (t : V) (state : Int) : M V := do
  if state = 0 then
    let orig ← text (← call "get_line_buffer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"])
    let line := lstrip orig
    let stripped : Int := orig.length - line.length
    let b := (← number (← call "get_begidx" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"])) - stripped
    let e := (← number (← call "get_endidx" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"])) - stripped
    let f ← completerFor line b
    set "self.completion_matches" (← callT f [t, .str line, .int b, .int e])
  match ← getA (cs "self.completion_matches") "PdbPyReplInput" with
  | .none => raise notSub
  | v => match v.members with
    | some l => return (item l state).getD .none
    | none => raise badShape
/-- `PdbPyReplInput.gen_colors` (:467-485): the spans, as (first, last, tag), and what `_pyrepl.utils.gen_colors` gives behind them -/
def genColors (buffer : T) : M (List (Nat × Nat × T) × V) := do
  match words buffer with
  | [] => return ([], .nil)
  | lead :: _ =>
    let n := buffer.length - (lstrip buffer).length
    if (← attr (cs "pdb.do_" ++ lead)) = none then return ([], ← call "_pyrepl.utils.gen_colors" [.str buffer]) else
    let m := n + lead.length
    return ([(n, m - 1, cs "soft_keyword")], ← call "_pyrepl.utils.gen_colors" [.str (List.replicate m 32 ++ buffer.drop m)])

/-! ### The console of interact -/
/-- `_PdbInteractiveConsole.__init__` (:321-323) -/
def consoleInit (ns message : V := .none) : M V := do
  set "self._message" message
  let _ ← call "InteractiveConsole.__init__" [] [(cs "locals", ns), (cs "local_exit", .bool true)]
  return .none
/-- `write` (:325-329) -/
def consoleWrite (data : V) : M V := do
  let _ ← if (← getA (cs "self._message") "_PdbInteractiveConsole") ≠ .none then call "self._message" [data] [(cs "end", .str [])] else call "InteractiveConsole.write" [data]
  return .none
def rstripBlank (t : T) : T := (t.reverse.dropWhile fun c => c = 32 ∨ c = 9).reverse
/-- The try statement of `more_lines` (:339-348) -/
def wants (t : T) : M V := tryX (do
    let v ← call "self.compile" [.str t, st "<stdin>", st "single"]
    if v = .none then return .bool true else return .bool false) ["OverflowError", "SyntaxError", "ValueError"] fun _ =>
  let lines := StrSearch.strSplitlines t true
  if lines.length = 1 then return .bool false else
  match lines.getLast? with
  | none => raise (builtinX "IndexError" ["LookupError"] (cs "list index out of range"))
  | some last => return .bool (decide ((last.head? = some 32 ∨ last.head? = some 9 ∨ Bd.strip last ≠ []) ∧ last.getLast? ≠ some 10))
/-- `more_lines` (:331-348) -/
def consoleMore (t : T) : M V :=
  let src := rstripBlank t
  let n := src.length
  wants (if n > 0 ∧ src[n - 1]? = some 10 then src else t)

/-! ### Two small ones, and `__init__` -/
def noLocals (v : V) : X := builtinX "AttributeError" [] (match v with | .none => cs "'NoneType' object has no attribute 'f_locals'" | _ => [])
/-- `curframe_locals` (:684-687): the warning, then f_locals of the current frame, which `f_locals` gives -/
def localsGet : M V := do
  let _ ← call "warn" [st "The frame locals reference is no longer cached. Use 'curframe.f_locals' instead."]
  let f ← getA (cs "self.curframe")
  if f = .none then raise (noLocals f) else call "f_locals" [f]
/-- Its setter (:689-692) -/
def localsSet (_value : V) : M V := do
  let _ ← call "warn" [st "Setting 'curframe_locals' no longer has any effect. Update the contents of 'curframe.f_locals' instead."]
  return .none
/-- `"".join(l)` for texts -/
def joinV : V → M T | v => match v.members with
  | some l => fun _ s => if l.all (fun | .str _ => true | _ => false) = true then (.ok (l.flatMap fun | .str t => t | _ => []), s) else (.error badShape, s)
  | none => raise badShape
def pair (v : V) : M (V × V) := match v with | .cons a (.cons b .nil) => pure (a, b) | _ => raise badShape
/-- `_colorize_code` (:1267-1273) -/
def colorizeCode (code : V) : M V := do
  if (← getA (cs "self.colorize")).truth = true then
    if ((← attr (cs "pdb._pyrepl")).getD .none).truth = true then
      let colors ← call "_pyrepl.utils.gen_colors" [code]
      let (chars, _) ← pair (← call "_pyrepl.utils.disp_str" [code] [(cs "colors", colors), (cs "force_color", .bool true)])
      return .str (← joinV chars)
    else return code
  else return code

/-- cmd.Cmd.identchars (Lib/cmd.py:50-53, 68) and what pdb adds -/
def identText : T := cs "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_=.[](),\"'+-*/%@&|<>~^"
/-- The arguments of `Pdb()` with their defaults -/
structure Init where
  completekey : V := st "tab"
  stdin : V := .none
  stdout : V := .none
  skip : V := .none
  nosigint : V := .bool false
  readrc : V := .bool true
  mode : V := .none
  backend : V := .none
  colorize : V := .bool false
/-- `with open(path, encoding='utf-8') as f: self.rcLines.extend(f)`, where an OSError is passed over; the lines read before an exception stay. -/
def grown (old : Option V) (l : List T) : V := V.list (((old.bind V.members).getD []) ++ l.map .str)
def readRc (path : V) : M Unit := tryX (do
    let f ← call "open" [path] [(cs "encoding", st "utf-8")]
    finally_ (fun w s => ((match (w.lines f s).2 with | some e => .error e | none => .ok ()), s.put [(cs "self.rcLines", grown (s.attrs (cs "self.rcLines")) (w.lines f s).1)]))
      (do let _ ← call "close" [f]; return ())) ["OSError"] fun _ => return ()
/-- Attributes that are set one after the other -/
def puts (l : List (T × V)) : M Unit := fun _ s => (.ok (), s.put l)
/-- What `__init__` sets behind the Bdb and the Cmd (:507-513), before the prompt can be read (:530-535), and at the end (:553-571) -/
def firstSets (a : Init) : List (T × V) := [(cs "self.prompt", st "(Pdb) "), (cs "self.aliases", .dict .nil), (cs "self.displaying", .dict .nil), (cs "self.mainpyfile", .str []), (cs "self._wait_for_mainpyfile", .bool false), (cs "self.tb_lineno", .dict .nil), (cs "self.mode", a.mode)]
def middleSets (a : Init) : List (T × V) := [(cs "self.allow_kbdint", .bool false), (cs "self.nosigint", a.nosigint), (cs "self.identchars", .str identText), (cs "self.rcLines", .nil)]
def lastSets : List (T × V) := [(cs "self.commands", .dict .nil), (cs "self.commands_defining", .bool false), (cs "self.commands_bnum", .none), (cs "self.async_shim_frame", .none), (cs "self.async_awaitable", .none), (cs "self._chained_exceptions", .nil),
  (cs "self._chained_exception_index", .int 0), (cs "self._current_task", .none), (cs "self.lineno", .none), (cs "self.stack", .nil), (cs "self.curindex", .int 0), (cs "self.curframe", .none), (cs "self._user_requested_quit", .bool false)]
def backendOf (a : Init) : M V := if a.backend.truth = true then pure a.backend else call "get_default_backend"
def sysV (s : S) (n : String) : V := (s.attrs (cs n)).getD .none
def rawOf (a : Init) : M Unit := fun _ s => if a.stdin ≠ .none ∧ a.stdin ≠ sysV s "sys.stdin" then (.ok (), s.put [(cs "self.use_rawinput", .bool false)]) else (.ok (), s)
def colorOf (a : Init) : M V := fun w s => if a.colorize.truth = true then call "_colorize.can_colorize" [] [(cs "file", if a.stdout.truth = true then a.stdout else sysV s "sys.stdout")] w s else (.ok a.colorize, s)
def loadReadline : M Unit := tryX (do let _ ← call "import readline"; let _ ← call "readline.set_completer_delims" [.str delims]; return ()) ["ImportError"] fun _ => return ()
def loadPyrepl : M Unit := do
  let v ← pyreplAvailable
  if v.truth = true then
    tryX (do
      let i ← getA (cs "self.stdin"); let o ← getA (cs "self.stdout"); let p ← getA (cs "self.prompt")
      puts [(cs "self.pyrepl_input", ← call "PdbPyReplInput" [.meth (cs "self"), i, o, p])]) ["Exception"] fun _ => return ()
  else return ()
def rcFiles (a : Init) : M Unit := if a.readrc.truth = true then do
    let home ← call "os.path.expanduser" [st "~/.pdbrc"]
    let here ← call "os.path.abspath" [st ".pdbrc"]
    readRc home
    if here ≠ home then readRc here else return ()
  else return ()
/-- `__init__` (:499-571) -/
def pdbInit (a : Init) : M V := do
  let b ← backendOf a
  let _ ← call "bdb.Bdb.__init__" [] [(cs "skip", a.skip), (cs "backend", b)]
  let _ ← call "cmd.Cmd.__init__" [a.completekey, a.stdin, a.stdout]
  let _ ← call "sys.audit" [st "pdb.Pdb"]
  rawOf a
  puts (firstSets a)
  let c ← colorOf a
  puts [(cs "self.colorize", c)]
  loadReadline
  puts [(cs "self.pyrepl_input", .none)]
  loadPyrepl
  puts (middleSets a)
  rcFiles a
  puts lastSets
  return .none

/-! ### Arguments that are left out -/
def consoleInitA (ns message : Option V) : M V := consoleInit (dflt ns .none) (dflt message .none)
/-- The arguments of `Pdb.__init__`, none for one that is left out -/
structure Given where
  completekey : Option V := none
  stdin : Option V := none
  stdout : Option V := none
  skip : Option V := none
  nosigint : Option V := none
  readrc : Option V := none
  mode : Option V := none
  backend : Option V := none
  colorize : Option V := none
def filled (g : Given) : Init := ⟨dflt g.completekey (st "tab"), dflt g.stdin .none, dflt g.stdout .none, dflt g.skip .none, dflt g.nosigint (.bool false), dflt g.readrc (.bool true), dflt g.mode .none, dflt g.backend .none, dflt g.colorize (.bool false)⟩
def pdbInitA (g : Given) : M V := pdbInit (filled g)
end PyLean.TextLibs.Pdb.Out
