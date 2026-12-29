import PyLean.TextLibs.Pdb.ReadLaw
import PyLean.TextLibs.Pdb.InputWrong

/-! Wrong functions for the laws of Pdb/ExecLaw.lean and Pdb/ReadLaw.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def IndentLaw (p : M V) : Prop := ∀ w s, IndentAt w s (p w s)
def MultiLaw (p : M V → M V) : Prop := ∀ body w s, MultiAt body w s (p body w s)
def ClosureLaw (p : T → V → V → M V) : Prop := ∀ a b c w s, ClosureAt a b c w s (p a b c w s)
def AwaitLaw (p : T → V → V → M V) : Prop := ∀ a b c w s, AwaitAt a b c w s (p a b c w s)
def DefaultLaw (p : T → M V) : Prop := ∀ l w s, DefaultAt l w s (p l w s)
def NewLaw (p : M V) : Prop := ∀ w s, NewAt w s (p w s)
def DebugLaw (p : T → M V) : Prop := ∀ a w s, DebugAt a w s (p a w s)
def InteractLaw (p : V → M V) : Prop := ∀ a w s, InteractAt w s (p a w s)
/-- m, with each call c made as f c -/
def altered {α : Type} (f : Call → Call) (m : M α) : M α := fun w s =>
  match m { w with run := fun c s => w.run (f c) { s with log := s.log.map f } } s with | (r, s1) => (r, { s1 with log := s1.log.map f })
def renamed (n : String) (f : Call → Call) (c : Call) : Call := if c.fn = cs n then f c else c

/-! ### _enable_multiline_input -/
theorem indent_wrong {p : M V} (t : T) (d : look [] (p (tell [.ok (.int 1), .ok (.str t)]) ab) ≠ look [] (autoIndent (tell [.ok (.int 1), .ok (.str t)]) ab)) : ¬IndentLaw p := fun L => off _ (indent_iff.1 (L _ _)) d
def indentW (strip : T → T) (blank : T → Bool) (more : Nat) : M V := do
  let i ← call "readline.get_current_history_length"
  let last ← call "readline.get_history_item" [i]
  if last.truth = true then
    let t ← text last
    if blank t = true then return .none else
    let t := strip t
    let n := t.length - (lstrip t).length
    let _ ← call "readline.insert_text" [.str (List.replicate (if t.getLast? = some 58 then n + more else n) 32)]
    return .none
  else return .none
def noEnd (t : T) : T := noTail t
/-- A tab counts for eight blanks. -/
theorem indent_wrong5 : ¬IndentLaw (do
    let i ← call "readline.get_current_history_length"
    let t ← text (← call "readline.get_history_item" [i])
    let _ ← call "readline.insert_text" [.str (List.replicate (((noEnd t).takeWhile UnicodeObj.isSpace).map fun c => if c = 9 then 8 else 1).sum 32)]
    return .none) := indent_wrong (cs "\tx") (by decide +kernel)
/-- A colon makes no difference. -/
theorem indent_wrong1 : ¬IndentLaw (indentW noEnd isspace 0) := indent_wrong (cs "  if x:") (by decide +kernel)
/-- The line end is left, so that the colon is not seen. -/
theorem indent_wrong2 : ¬IndentLaw (indentW id isspace 4) := indent_wrong (cs "  if x:\n") (by decide +kernel)
/-- Behind a blank line there are blanks too. -/
theorem indent_wrong3 : ¬IndentLaw (indentW noEnd (fun _ => false) 4) := indent_wrong (cs "  ") (by decide +kernel)
/-- All blanks at the end are taken off. -/
theorem indent_wrong4 : ¬IndentLaw (indentW rstrip isspace 4) := indent_wrong (cs "if x: ") (by decide +kernel)
theorem multi_wrong {p : M V → M V} (l) (d : look ["self.completenames"] (p (call "body") (tell l) (have_ [("self.completenames", .obj 1)])) ≠ look ["self.completenames"] (multilineInput (call "body") (tell l) (have_ [("self.completenames", .obj 1)]))) : ¬MultiLaw p :=
  fun L => off _ (multi_iff.1 (L _ _ _)) d
/-- An ImportError goes on. -/
theorem multi_wrong1 : ¬MultiLaw (fun b => do let _ ← call "import readline"; multilineInput b) := multi_wrong [.error noImp] (by decide +kernel)
/-- There is no finally clause. -/
theorem multi_wrong2 : ¬MultiLaw (fun b => do
    let _ ← call "import readline"; let old ← getA (cs "self.completenames")
    set "self.completenames" (.meth (cs "complete_multiline_names")); let _ ← call "readline.set_startup_hook" [.meth (cs "input_auto_indent")]
    let v ← b; let _ ← call "readline.set_startup_hook"; set "self.completenames" old; return v) := multi_wrong [ok, ok, .error RT] (by decide +kernel)
/-- The hook stays. -/
theorem multi_wrong3 : ¬MultiLaw (fun b => do let _ ← call "import readline"; replaceAttribute [(cs "self.completenames", .meth (cs "complete_multiline_names"))] (do let _ ← call "readline.set_startup_hook" [.meth (cs "input_auto_indent")]; b)) := multi_wrong [] (by decide +kernel)
/-- completenames stays as it is while the body runs. -/
theorem multi_wrong4 : ¬MultiLaw (fun b => multilineInput (do set "self.completenames" (.obj 1); b)) := fun L => off ["self.completenames"]
  (multi_iff.1 (L (getA (cs "self.completenames")) (tell []) (have_ [("self.completenames", .obj 1)]))) (by decide +kernel)

/-! ### _exec_in_closure, _exec_await -/
theorem closure_wrong {p : T → V → V → M V} (l) (d : look [] (p (cs "x") (.obj 1) (.obj 2) (tell l) ab) ≠ look [] (execInClosure (cs "x") (.obj 1) (.obj 2) (tell l) ab)) : ¬ClosureLaw p := fun L => off _ (closure_iff.1 (L _ _ _ _ _)) d
def closureW (looked : Bool) (value : T → M T) (run : M V → M (Option V)) (back : V → V → M V) (src : T) (globals locals : V) : M V := do
  let code ← call "compile" [.str src, st "<string>", st "exec"]
  let consts ← listM (← call "co_consts" [code])
  if looked = true ∧ consts.any isCode = false then return .bool false else
  let copy ← namesM (← call "dict" [locals])
  let src ← value src
  let copy := upd copy evalName (dictV [(cs "result", .none), (cs "write_back", .dict .nil)])
  match ← attempt (call "exec" [.str (closureText (copy.map (·.1)) (tried src)), .dict .nil, .dict .nil]) with
  | none => return .bool false
  | some _ =>
    let code ← call "__pdb_outer"
    let free ← listM (← call "co_freevars" [code])
    let cells := free.map fun v => V.list [match v with | .str n => (copy.lookup n).getD .none | _ => .none]
    match ← run (call "exec" [code, globals, dictV copy] [(cs "closure", V.list cells)]) with
    | none => return .bool false
    | some left => back locals left
def leftV (result : V) : V := V.list [result, dictV [(cs "y", .int 2), (evalName, .none)]]
def goodRun (result : V) : List A := [ok, .ok (V.list [.meth (cs "f")]), .ok (dictV [(cs "y", .int 1)]), ok, ok, ok, .ok (V.list [st "y"]), .ok (leftV result)]
/-- The constants are not looked at. -/
theorem closure_wrong1 : ¬ClosureLaw (closureW false asResult attempt writeBack) := closure_wrong [ok, .ok .nil, .ok (dictV [])] (by decide +kernel)
/-- The value of an expression is not kept. -/
theorem closure_wrong2 : ¬ClosureLaw (closureW true (fun t => do let _ ← asResult t; return t) attempt writeBack) := closure_wrong (goodRun .none) (by decide +kernel)
/-- An Exception of the code goes on. -/
theorem closure_wrong3 : ¬ClosureLaw (closureW true asResult (fun m => do return some (← m)) writeBack) := closure_wrong ((goodRun .none).take 7 ++ [.error RT]) (by decide +kernel)
/-- __pdb_eval__ comes into the locals. -/
theorem closure_wrong4 : ¬ClosureLaw (closureW true asResult attempt fun l v => do let (_, b) ← pair v; let _ ← call "update" [l, b]; return .bool true) := closure_wrong (goodRun .none) (by decide +kernel)
/-- A KeyboardInterrupt is passed over too. -/
theorem closure_wrong5 : ¬ClosureLaw (closureW true asResult (fun m => tryX (do return some (← m)) ["BaseException"] fun _ => return none) writeBack) := closure_wrong ((goodRun .none).take 7 ++ [.error KI]) (by decide +kernel)
/-- A None is told. -/
theorem closure_wrong6 : ¬ClosureLaw (closureW true asResult attempt fun l v => do let r ← writeBack l v; let _ ← call "self.message" [st "None"]; return r) := closure_wrong (goodRun .none) (by decide +kernel)
/-- The cells are left out. -/
theorem closure_wrong7 : ¬ClosureLaw (fun a b c => altered (fun c => { c with kw := [] }) (execInClosure a b c)) := closure_wrong (goodRun .none) (by decide +kernel)
theorem await_wrong {p : T → V → V → M V} (d : look ["self.async_awaitable"] (p (cs "await f()") (.obj 1) (.obj 2) (tell [.ok (dictV [(cs "y", .int 1)]), ok, o 5]) ab) ≠ look ["self.async_awaitable"] (execAwait (cs "await f()") (.obj 1) (.obj 2) (tell [.ok (dictV [(cs "y", .int 1)]), ok, o 5]) ab)) : ¬AwaitLaw p :=
  fun L => off _ (await_iff.1 (L _ _ _ _ _)) d
def awaitW (text : T → T) (args : List V → List V) (withLocals : Bool) (kept : Bool) (src : T) (globals locals : V) : M V := do
  let ns ← namesM (← call "|" (args [globals, locals]))
  let _ ← call "exec" [.str (text src), dictV (if withLocals = true then upd ns (cs "__pdb_locals") locals else ns)]
  let a ← call "__pdb_await"
  if kept = true then set "self.async_awaitable" a
  return .none
/-- The names are not written back. -/
theorem await_wrong1 : ¬AwaitLaw (awaitW (fun t => cs "async def __pdb_await():\n" ++ indented (cs "    ") t ++ cs "\n") id true true) := await_wrong (by decide +kernel)
/-- The globals go before the locals. -/
theorem await_wrong2 : ¬AwaitLaw (awaitW awaitText List.reverse true true) := await_wrong (by decide +kernel)
/-- __pdb_locals is not there. -/
theorem await_wrong3 : ¬AwaitLaw (awaitW awaitText id false true) := await_wrong (by decide +kernel)
/-- The awaitable is dropped. -/
theorem await_wrong4 : ¬AwaitLaw (awaitW awaitText id true false) := await_wrong (by decide +kernel)
theorem merge_wrong1 : ¬MergeLaw (fun a b => merged b a) := fun L => absurd ((L [(cs "x", .int 1)] [(cs "x", .int 2)] (by decide +kernel) (by decide +kernel)).2 (cs "x")) (by decide +kernel)

/-! ### _read_code -/
def readS1 (shim : V) : S := have_ [("self.use_rawinput", .bool true), ("self.async_shim_frame", shim), ("self.lastcmd", st "old"), ("self.stdin", .obj 1), ("self.stdout", .obj 2)]
theorem read_wrong {p : Nat → T → World → S → Option (R V)} (line w s) (h1 : (p 9 line w s).isSome = true) (h2 : (readCode 9 line w s).isSome = true) (d : (p 9 line w s).map (look ["self.lastcmd"]) ≠ (readCode 9 line w s).map (look ["self.lastcmd"])) : ¬ReadLaw p := fun L => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  exact d (by rw [ha, hb, fin_one (L line w s) ((L line w s).2 9 a ha) ((read_proven line w s).2 9 b hb)])
def readW1 (first : T → T) (turn : T → M (T ⊕ Option V)) (refuse : T → X → M V) (last : Bool) (n : Nat) (line : T) (w : World) (s : S) : Option (R V) :=
  ElseO (compileC (first line) w s) ["SyntaxError"] (fun e s => refuse line e w s) fun code s =>
  if code ≠ .none then some (.ok (V.list [code, .str line, .bool false]), s) else
  ElseO (call "enter _enable_multiline_input" [] [] w s) ["SyntaxError"] (fun e s => refuse line e w s) fun _ s =>
  (iter turn n line w s).map fun q => if last = true then readEnd q.1 q.2 w else match readEnd q.1 q.2 w with | (r, s1) => (r, s1.put [(cs "self.lastcmd", st "old")])
def awaitX : A := .error (builtinX "SyntaxError" [] awaitOutside)
def nl (t : T) : T := t ++ cs "\n"
/-- The first text has no line end. -/
theorem read_wrong1 : ¬ReadLaw (readW1 id readTurn (refused .none) true) := read_wrong (cs "x") (tell [o 1]) (readS1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A blank line comes with its blanks. -/
theorem read_wrong2 : ¬ReadLaw (readW1 nl (fun b => do let c ← compileC b; if c ≠ .none then return .inr (some c) else match ← nextLine with | none => return .inr none | some l => return .inl (b ++ (cs "\n" ++ l))) (refused .none) true) :=
  read_wrong (cs "if x:") (tell [ok, ok, ok, .ok (st "  "), o 1]) (readS1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An await is taken without a shim too. -/
theorem read_wrong3 : ¬ReadLaw (readW1 nl readTurn (fun b e => if e.text = awaitOutside then return V.list [.none, .str b, .bool true] else raise e) true) := read_wrong (cs "await x") (tell [awaitX]) (readS1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Any SyntaxError in a shim is an await. -/
theorem read_wrong4 : ¬ReadLaw (readW1 nl readTurn (fun b e => do if (← getA (cs "self.async_shim_frame")) ≠ .none then return V.list [.none, .str b, .bool true] else raise e) true) :=
  read_wrong (cs "x y") (tell [SE]) (readS1 (.obj 1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- lastcmd is not the whole text. -/
theorem read_wrong5 : ¬ReadLaw (readW1 nl readTurn (refused .none) false) := read_wrong (cs "if x:") (tell [ok, ok, ok, .ok (st "  y"), o 1]) (readS1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An EOFError of input goes on. -/
theorem read_wrong6 : ¬ReadLaw (readW1 nl (fun b => do let c ← compileC b; if c ≠ .none then return .inr (some c) else let l ← text (← call "input" [st "...   "]); return .inl (b ++ 10 :: if isspace l = true then [] else l)) (refused .none) true) :=
  read_wrong (cs "if x:") (tell [ok, ok, ok, .error (builtinX "EOFError" [])]) (readS1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The code is None again when leaving the with statement raises. -/
theorem read_wrong7 : ¬ReadLaw (fun n line w s => ElseO (compileC (nl line) w s) ["SyntaxError"] (fun e s => refused .none line e w s) fun code s =>
    if code ≠ .none then some (.ok (V.list [code, .str line, .bool false]), s) else
    ElseO (call "enter _enable_multiline_input" [] [] w s) ["SyntaxError"] (fun e s => refused .none line e w s) fun _ s =>
    (iter readTurn n line w s).map fun q => match q.2 with
      | (.ok (some code), s) => Else (leaving "_enable_multiline_input" w ((.ok (some code), s.put [(cs "self.lastcmd", .str q.1)]) : R (Option V))) ["SyntaxError"] (fun e s => refused .none q.1 e w s) fun _ s => (.ok (V.list [code, .str q.1, .bool false]), s)
      | r => readEnd q.1 r w) := read_wrong (cs "if x:") (tell [ok, ok, o 7, awaitX]) (readS1 (.obj 1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### default -/
def defS : S := have_ [("self.curframe", .obj 1), ("self.stdin", .obj 2), ("self.stdout", .obj 3), ("sys.stdin", .obj 4), ("sys.stdout", .obj 5), ("sys.displayhook", .obj 6)]
theorem default_wrong {p : T → M V} (line l) (d : look ["sys.stdin", "sys.stdout", "sys.displayhook"] (p line (tell l) defS) ≠ look ["sys.stdin", "sys.stdout", "sys.displayhook"] (pdbDefault line (tell l) defS)) : ¬DefaultLaw p := fun L => off _ (default_iff.1 (L _ _ _)) d
def defaultW (start : T → T) (run : V → V → V → V → V → M V) (back : Bool) (told : Bool) (line : T) : M V := do
  let locals ← ofFrame "f_locals"
  let globals ← ofFrame "f_globals"
  tryX (do
    let (code, buffer, aw) ← triple (← call "self._read_code" [.str (start line)])
    if buffer = .none then return .none else
    fun w s => finally_ (run code buffer aw globals locals) (if back = true then puts [(cs "sys.stdout", sysV s "sys.stdout"), (cs "sys.stdin", sysV s "sys.stdin"), (cs "sys.displayhook", sysV s "sys.displayhook")] else return ()) w s)
    (if told = true then ["BaseException"] else ["Exception"]) fun e => do
    let _ ← errorExc e
    return .none
/-- _error_exc is called behind the except clause, where no exception is handled. -/
theorem default_wrong7 : ¬DefaultLaw (fun l => altered (renamed "self._error_exc" fun c => { c with kw := [(cs "sys.exception()", .none)] }) (pdbDefault l)) := default_wrong (cs "x") [ok, ok, .error RT] (by decide +kernel)
/-- Another exception is handled then. -/
theorem default_wrong8 : ¬DefaultLaw (fun l => altered (renamed "self._error_exc" fun c => { c with kw := handling (builtinX "ValueError" [] (cs "x")) }) (pdbDefault l)) := default_wrong (cs "x") [ok, ok, .error RT] (by decide +kernel)
def unbang (t : T) : T := if t.take 1 = [33] then Bd.strip (t.drop 1) else t
def lineA (aw : Bool) : List A := [ok, ok, .ok (V.list [.obj 7, st "x", .bool aw])]
/-- The blanks behind '!' stay. -/
theorem default_wrong1 : ¬DefaultLaw (defaultW (fun t => if t.take 1 = [33] then t.drop 1 else t) runIn true true) := default_wrong (cs "! x") (lineA false) (by decide +kernel)
/-- sys keeps the files of pdb. -/
theorem default_wrong2 : ¬DefaultLaw (defaultW unbang runIn false true) := default_wrong (cs "x") (lineA false) (by decide +kernel)
/-- A KeyboardInterrupt of the code goes on. -/
theorem default_wrong3 : ¬DefaultLaw (defaultW unbang runIn true false) := default_wrong (cs "x") (lineA false ++ [.error KI]) (by decide +kernel)
/-- exec runs also what was run in the closure. -/
theorem default_wrong4 : ¬DefaultLaw (defaultW unbang (fun c b a g l => do let v ← runIn c b a g l; let _ ← call "exec" [c, g, l]; return v) true true) := default_wrong (cs "x") (lineA false ++ [.ok (.bool true)]) (by decide +kernel)
/-- An await gives None, so that the loop of commands goes on. -/
theorem default_wrong5 : ¬DefaultLaw (defaultW unbang (fun c b a g l => do let _ ← runIn c b a g l; return .none) true true) := default_wrong (cs "x") (lineA true) (by decide +kernel)
/-- globals and locals are exchanged. -/
theorem default_wrong6 : ¬DefaultLaw (defaultW unbang (fun c b a g l => runIn c b a l g) true true) := default_wrong (cs "x") [o 8, o 9, .ok (V.list [.obj 7, st "x", .bool false])] (by decide +kernel)

/-! ### debug and interact -/
def debS : S := have_ [("self.curframe", .obj 1), ("self.stdin", .obj 2), ("self.stdout", .obj 3), ("self.completekey", st "tab"), ("self.prompt", st "(Pdb) "), ("self.lastcmd", st "old"), ("self.pyrepl_input", .obj 4)]
theorem new_wrong {p : M V} (d : look [] (p (tell []) debS) ≠ look [] (newDebugger (tell []) debS)) : ¬NewLaw p := fun L => off _ (new_iff.1 (L _ _)) d
/-- The files are left out. -/
theorem new_wrong1 : ¬NewLaw (do call "Pdb" [← getA (cs "self.completekey")]) := new_wrong (by decide +kernel)
/-- They are exchanged. -/
theorem new_wrong2 : ¬NewLaw (do call "Pdb" [← getA (cs "self.completekey"), ← getA (cs "self.stdout"), ← getA (cs "self.stdin")]) := new_wrong (by decide +kernel)
/-- The key is always tab: another state shows it. -/
theorem new_wrong3 : ¬NewLaw (do call "Pdb" [st "tab", ← getA (cs "self.stdin"), ← getA (cs "self.stdout")]) := fun L => off [] (new_iff.1 (L (tell []) (debS.put [(cs "self.completekey", .none)]))) (by decide +kernel)
theorem debug_wrong {p : T → M V} (a l) (d : look ["self.lastcmd"] (p a (tell l) debS) ≠ look ["self.lastcmd"] (doDebug a (tell l) debS)) : ¬DebugLaw p := fun L => off _ (debug_iff.1 (L _ _ _)) d
def debugW (prompt : T → T) (caught : List String) (last : Bool) (arg : T) : M V := do
  let _ ← call "self.stop_trace"
  let globals ← ofFrame "f_globals"
  let locals ← ofFrame "f_locals"
  let p ← call "self._create_recursive_debugger"
  let _ ← call "setattr" [p, st "prompt", .str (prompt (← text (← getA (cs "self.prompt"))))]
  let _ ← call "self.message" [st "ENTERING RECURSIVE DEBUGGER"]
  let _ ← tryX (do call "sys.call_tracing" [← call "run" [p], V.list [.str arg, globals, locals]]) caught errorExc
  let _ ← call "self.message" [st "LEAVING RECURSIVE DEBUGGER"]
  let _ ← call "self.start_trace"
  let c ← call "lastcmd" [p]
  if last = true then set "self.lastcmd" c
  return .none
def bracket (t : T) : T := cs "(" ++ Bd.strip t ++ cs ") "
/-- An empty argument is run. -/
theorem debug_wrong1 : ¬DebugLaw (debugW bracket ["Exception"] true) := debug_wrong [] [] (by decide +kernel)
/-- The blanks of the prompt stay. -/
theorem debug_wrong2 : ¬DebugLaw (debugW (fun t => cs "(" ++ t ++ cs ") ") ["Exception"] true) := debug_wrong (cs "x") [] (by decide +kernel)
/-- An Exception goes on, and tracing does not start again. -/
theorem debug_wrong3 : ¬DebugLaw (debugW bracket [] true) := debug_wrong (cs "x") [ok, ok, ok, ok, ok, ok, ok, .error RT] (by decide +kernel)
/-- lastcmd stays. -/
theorem debug_wrong4 : ¬DebugLaw (fun a => if a = [] then doDebug a else debugW bracket ["Exception"] false a) := debug_wrong (cs "x") [] (by decide +kernel)
/-- _error_exc is called behind the except clause. -/
theorem debug_wrong5 : ¬DebugLaw (fun a => altered (renamed "self._error_exc" fun c => { c with kw := [(cs "sys.exception()", .none)] }) (doDebug a)) := debug_wrong (cs "x") [ok, ok, ok, ok, ok, ok, ok, .error RT] (by decide +kernel)
theorem interact_wrong {p : V → M V} (l) (d : look [] (p .none (tell l) debS) ≠ look [] (doInteract .none (tell l) debS)) : ¬InteractLaw p := fun L => off _ (interact_iff.1 (L _ _ _)) d
def interactW (over : Names → Names → Names) (kw : List (T × V)) (caught : List String) (_ : V) : M V := do
  let g ← namesM (← ofFrame "f_globals")
  let l ← namesM (← ofFrame "f_locals")
  let console ← call "_PdbInteractiveConsole" [dictV (over g l)] kw
  let _ ← getA (cs "self.pyrepl_input")
  let _ ← call "import _pyrepl.simple_interact"
  let _ ← call "self.message" [st "*pdb interact start*"]
  let _ ← tryX (call "run_multiline_interactive_console" [console]) caught fun _ => return .none
  let _ ← call "self.message" [st "*exit from pdb interact command*"]
  return .none
def twoNames : List A := [.ok (dictV [(cs "x", .int 1)]), .ok (dictV [(cs "x", .int 2)])]
def msgKw : List (T × V) := [(cs "message", .meth (cs "message"))]
/-- The globals go before the locals. -/
theorem interact_wrong1 : ¬InteractLaw (interactW (fun a b => merged b a) msgKw ["SystemExit"]) := interact_wrong twoNames (by decide +kernel)
/-- The console does not get message. -/
theorem interact_wrong2 : ¬InteractLaw (interactW merged [] ["SystemExit"]) := interact_wrong twoNames (by decide +kernel)
/-- A SystemExit ends pdb. -/
theorem interact_wrong3 : ¬InteractLaw (interactW merged msgKw []) := interact_wrong (twoNames ++ [ok, ok, ok, .error (⟨[cs "SystemExit", cs "BaseException"], []⟩)]) (by decide +kernel)
/-- pyrepl_input is not looked at. -/
theorem interact_wrong4 : ¬InteractLaw (interactW merged msgKw ["SystemExit"]) := fun L => off [] (interact_iff (a := .none) |>.1 (L .none (tell twoNames) (debS.put [(cs "self.pyrepl_input", .none)]))) (by decide +kernel)

/-! ### set_trace_async -/
def asyS (l : Names) : S := (have_ [("self.async_awaitable", .none), ("self.breaks", .dict .nil), ("self.returnframe", .none), ("self.stoplineno", .int (-1)), ("self.stopframe", .none)]).put l
/-- The first trace_dispatch, which is call k, leaves something to wait for. -/
def asyW (k : Nat) (e : Nat → A) : World := ⟨fun _ s => (e s.log.length, if s.log.length = k then (s.put [(cs "self.async_awaitable", .obj 9)]).attrs else s.attrs), fun _ _ => ([], none)⟩
theorem async_wrong {p : Nat → V → V → World → S → Option (R V)} (f c w s) (h1 : (p 9 f c w s).isSome = true) (h2 : (setTraceAsync 9 f c w s).isSome = true) (d : (p 9 f c w s).map (look ["self.async_shim_frame"]) ≠ (setTraceAsync 9 f c w s).map (look ["self.async_shim_frame"])) : ¬AsyncLaw p := fun L => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  exact d (by rw [ha, hb, fin_one (L f c w s) ((L f c w s).2 9 a ha) ((async_proven f c w s).2 9 b hb)])
def asyncW (looked : Bool) (turn : V → Unit → M (Unit ⊕ Unit)) (last : M V) (n : Nat) (frame commands : V) (w : World) (s : S) : Option (R V) :=
  ThenO (getA (cs "self.async_awaitable") "Pdb" w s) fun v s => if looked = true ∧ v ≠ .none then some (.ok .none, s) else
  ThenO (asyncStart frame commands w s) fun frame s =>
  (iter (turn frame) n () w s).map fun q => Then q.2 fun _ s => last w s
/-- It begins anew while something is waited for. -/
theorem async_wrong1 : ¬AsyncLaw (asyncW false asyncTurn asyncEnd) := async_wrong (.obj 1) .none (tell []) (asyS [(cs "self.async_awaitable", .obj 3)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Tracing starts always. -/
theorem async_wrong2 : ¬AsyncLaw (asyncW true asyncTurn (do set "self.async_shim_frame" .none; let _ ← call "self.start_trace"; return .none)) := async_wrong (.obj 1) .none (tell []) (asyS []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- An Exception of what is waited for goes on. -/
theorem async_wrong3 : ¬AsyncLaw (asyncW true (fun f _ => do
    set "self.async_awaitable" .none; let _ ← call "self.trace_dispatch" [f, st "opcode", .none]
    if (← getA (cs "self.async_awaitable")) ≠ .none then awake f else return .inr ()) asyncEnd) := async_wrong (.obj 1) .none (asyW 3 fun n => if n = 4 then .error RT else ok) (asyS []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The commands are dropped. -/
theorem async_wrong4 : ¬AsyncLaw (fun n f _ => setTraceAsync n f .none) := async_wrong (.obj 1) (.obj 2) (tell []) (asyS []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- With breaks nothing goes on before the waiting. -/
theorem async_wrong5 : ¬AsyncLaw (asyncW true (fun f _ => do
    set "self.async_awaitable" .none; let _ ← call "self.trace_dispatch" [f, st "opcode", .none]
    if (← getA (cs "self.async_awaitable")) ≠ .none then tryX awaited ["Exception"] (fun e => do let _ ← errorExc e; return .inl ()) else return .inr ()) asyncEnd) :=
  async_wrong (.obj 1) .none (asyW 3 fun _ => ok) (asyS [(cs "self.breaks", .dict (.cons .none .nil))]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The shim stays. -/
theorem async_wrong6 : ¬AsyncLaw (asyncW true asyncTurn (return .none)) := async_wrong (.obj 1) .none (tell [ok, ok, o 4]) (asyS []) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An exception that is not the one of the await is told. -/
theorem async_wrong7 : ¬AsyncLaw (asyncW true (fun f _ => do
    set "self.async_awaitable" .none; let _ ← call "self.trace_dispatch" [f, st "opcode", .none]
    if (← getA (cs "self.async_awaitable")) ≠ .none then tryX (awake f) ["Exception"] (fun _ => do let _ ← call "self._error_exc" [] [(cs "sys.exception()", .none)]; return .inl ()) else return .inr ()) asyncEnd) :=
  async_wrong (.obj 1) .none (asyW 3 fun n => if n = 4 then .error RT else ok) (asyS []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem asyncArgs_law {p} (L : AsyncArgs p) : AsyncLaw fun n f c => p n (some f) (some c) := fun f c w s => L _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) w s
/-- What is wrong with the arguments given is wrong. -/
theorem asyncArgs_body {p} (h : ¬AsyncLaw p) : ¬AsyncArgs fun n f c => p n (dflt f .none) (dflt c .none) := fun L => h (asyncArgs_law L)
theorem asyncArgs_wrong {p : Nat → Option V → Option V → World → S → Option (R V)} (w s) (h1 : (p 9 none none w s).isSome = true) (h2 : (setTraceAsync 9 .none .none w s).isSome = true) (d : (p 9 none none w s).map (look []) ≠ (setTraceAsync 9 .none .none w s).map (look [])) : ¬AsyncArgs p := fun L => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  exact d (by rw [ha, hb, fin_one (L none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) w s) ((L none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) w s).2 9 a ha) ((async_proven .none .none w s).2 9 b hb)])
/-- commands is an empty list when it is left out. -/
theorem asyncArgs_wrong1 : ¬AsyncArgs (fun n f c => setTraceAsync n (dflt f .none) (dflt c .nil)) := asyncArgs_wrong (tell []) (asyS []) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The statements of the entries -/
def ReadHere : Prop := IndentLaw autoIndent ∧ MultiLaw multilineInput ∧ ReadLaw readCode
theorem readHere : ReadHere := ⟨fun _ _ => indent_iff.2 rfl, fun _ _ _ => multi_iff.2 rfl, read_proven⟩
def DefaultHere : Prop := ClosureLaw execInClosure ∧ AwaitLaw execAwait ∧ DefaultLaw pdbDefault
theorem defaultHere : DefaultHere := ⟨fun _ _ _ _ _ => closure_iff.2 rfl, fun _ _ _ _ _ => await_iff.2 rfl, fun _ _ _ => default_iff.2 rfl⟩
def InnerHere : Prop := NewLaw newDebugger ∧ DebugLaw doDebug ∧ InteractLaw doInteract ∧ MergeLaw merged
theorem innerHere : InnerHere := ⟨fun _ _ => new_iff.2 rfl, fun _ _ _ => debug_iff.2 rfl, fun _ _ _ => interact_iff.2 rfl, merge_proven⟩
def AsyncHere : Prop := AsyncArgs setTraceAsyncA
theorem asyncHere : AsyncHere := asyncArgs_proven
end PyLean.TextLibs.Pdb.Out
