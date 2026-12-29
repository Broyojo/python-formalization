import PyLean.TextLibs.Pdb.TargetLaw
import PyLean.TextLibs.Pdb.HelpWrong

/-! Wrong functions for the laws of Pdb/TargetLaw.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ScriptInitLaw (p : V → M V) : Prop := ∀ t w s, ScriptInitAt t w s (p t w s)
def CheckLaw (p : T → M V) : Prop := ∀ t w s, CheckAt t w s (p t w s)
def RealLaw (p : V → M V) : Prop := ∀ t w s, RealAt t w s (p t w s)
def GivesLaw (n c : String) (p : M V) : Prop := ∀ w s, GivesAt n c s (p w s)
def CodeLaw (p : M V) : Prop := ∀ w s, CodeAt w s (p w s)
def SpaceLaw (p : M V) : Prop := ∀ w s, SpaceAt s (p w s)
def ModuleInitLaw (p : V → M V) : Prop := ∀ t w s, ModuleInitAt t w s (p t w s)
def ZipInitLaw (p : V → M V) : Prop := ∀ t w s, ZipInitAt t w s (p t w s)
def FileNameLaw (c : String) (p : M V) : Prop := ∀ w s, FileNameAt c w s (p w s)
def NamespaceLaw (c : String) (p : M V) : Prop := ∀ w s, NamespaceAt c w s (p w s)
theorem gives_iff {n c w s y} : GivesAt n c s y ↔ y = getA (cs n) c w s := self_iff

/-! ### The targets -/
def sysS (safe : Bool) (path : List V := [.obj 1, .obj 2]) : S := have_ [("sys.flags.safe_path", .bool safe), ("sys.path", V.list path)]
def scriptW (real : Bool) (safe : Bool) (join : V → List V → List V) (t : V) : M V := do
  let _ ← call "self._check" [t]
  let p ← call "self._safe_realpath" [t]
  let p := if real = true then p else t
  set "self._target" p
  if safe = true ∧ (← getS "sys.flags.safe_path").truth = true then return .none else
  let d ← call "os.path.dirname" [p]
  set "sys.path" (V.list (join d (← listM (← getS "sys.path"))))
  return .none
/-- safe_path is not looked at. -/
theorem scriptInit_wrong1 : ¬ScriptInitLaw (scriptW true false fun d l => d :: l.tail) := fun L => off ["sys.path"] (scriptInit_iff.1 (L (.obj 3) (tell []) (sysS true))) (by decide +kernel)
/-- The directory is put before the first item. -/
theorem scriptInit_wrong2 : ¬ScriptInitLaw (scriptW true true fun d l => d :: l) := fun L => off ["sys.path"] (scriptInit_iff.1 (L (.obj 3) (tell []) (sysS false))) (by decide +kernel)
/-- The target is kept as it is. -/
theorem scriptInit_wrong3 : ¬ScriptInitLaw (scriptW false true fun d l => d :: l.tail) := fun L => off ["self._target"] (scriptInit_iff.1 (L (.obj 3) (tell []) (sysS false))) (by decide +kernel)
/-- An empty sys.path gets the directory. -/
theorem scriptInit_wrong4 : ¬ScriptInitLaw (scriptW true true fun d l => d :: l.tail) := fun L => off ["sys.path"] (scriptInit_iff.1 (L (.obj 3) (tell []) (sysS false []))) (by decide +kernel)
/-- A directory is taken. -/
theorem check_wrong1 : ¬CheckLaw (fun t => do present t (← call "os.path.exists" [.str t])) := fun L => off [] (check_iff.1 (L (cs "x") (tell [.ok (.bool true), .ok (.bool true)]) ab)) (by decide +kernel)
/-- The program ends with 0. -/
theorem check_wrong2 : ¬CheckLaw (fun t => altered (renamed "sys.exit" fun c => { c with args := [.int 0] }) (scriptCheck t)) := fun L => off [] (check_iff.1 (L (cs "x") (tell [.ok (.bool false)]) ab)) (by decide +kernel)
/-- The name comes with quotes. -/
theorem check_wrong3 : ¬CheckLaw (fun t => do let _ ← call "os.path.exists" [.str t]; exitWith (cs "Error: " ++ quoted t ++ cs " does not exist")) := fun L => off [] (check_iff.1 (L (cs "x") (tell [.ok (.bool false), ok, .error RT]) ab)) (by decide +kernel)
theorem real_wrong1 : ¬RealLaw (fun p => call "os.path.realpath" [p]) := fun L => off [] (real_iff.1 (L (.obj 1) (tell [o 2]) ab)) (by decide +kernel)
theorem real_wrong2 : ¬RealLaw (fun p => return p) := fun L => off [] (real_iff.1 (L (.obj 1) (tell []) ab)) (by decide +kernel)
/-- The path is looked at in place of the real path. -/
theorem real_wrong3 : ¬RealLaw (fun p => do let r ← call "os.path.realpath" [p]; if (← call "os.path.exists" [p]).truth = true then return r else return p) := fun L => off [] (real_iff.1 (L (.obj 1) (tell [o 2]) ab)) (by decide +kernel)
def giveS : S := have_ [("self._target", st "x"), ("self._code", .obj 2), ("self._spec", .obj 3)]
/-- Any fixed value, another attribute, and None for a missing one, are wrong for each of the methods that give an attribute. -/
theorem gives_wrong1 (n c : String) (v : V) : ¬GivesLaw n c (return v) := fun L => by
  have h := (L (tell []) ({ attrs := fun _ => some (.cons v .nil) })).2 _ rfl
  injection h with h _; injection h with h; have := congrArg sizeOf h; simp at this; omega
theorem gives_wrong2 (n m c : String) (h : cs n ≠ cs m) : ¬GivesLaw n c (getA (cs m) c) := fun L => by
  have k := (L (tell []) { attrs := fun a => if a = cs n then some (.obj 1) else some (.obj 2) }).2 (.obj 1) (by simp)
  unfold getA at k; simp only [if_neg (Ne.symm h)] at k; injection k with k _; injection k with k; injection k with k; cases k
theorem gives_wrong3 (n c : String) : ¬GivesLaw n c (do return (← attr (cs n)).getD .none) := fun L => by
  have k := (L (tell []) { attrs := fun _ => none }).1 rfl
  injection k with k _; cases k
def codeS : S := have_ [("self._target", st "x")]
/-- The file is left open when the reading raises. -/
theorem code_wrong1 : ¬CodeLaw (do let f ← call "io.open_code" [← getA (cs "self._target") "_ScriptTarget"]; let b ← call "read" [f]; let r ← text (← call "repr" [b]); let _ ← call "close" [f]; return .str (cs "exec(compile(" ++ r ++ cs ", 'x', 'exec'))")) :=
  fun L => off [] (scriptCode_iff.1 (L (tell [ok, .error RT]) codeS)) (by decide +kernel)
/-- The name of the file comes without quotes. -/
theorem code_wrong2 : ¬CodeLaw (do let f ← call "io.open_code" [← getA (cs "self._target") "_ScriptTarget"]; let b ← call "read" [f]; let r ← text (← call "repr" [b]); let _ ← call "close" [f]; return .str (cs "exec(compile(" ++ r ++ cs ", x, 'exec'))")) :=
  fun L => off [] (scriptCode_iff.1 (L (tell [ok, ok, .ok (st "b''")]) codeS)) (by decide +kernel)
/-- The file is never closed. -/
theorem code_wrong3 : ¬CodeLaw (do let f ← call "io.open_code" [← getA (cs "self._target") "_ScriptTarget"]; let b ← call "read" [f]; let r ← text (← call "repr" [b]); return .str (cs "exec(compile(" ++ r ++ cs ", 'x', 'exec'))")) :=
  fun L => off [] (scriptCode_iff.1 (L (tell [ok, ok, .ok (st "b''")]) codeS)) (by decide +kernel)
def spaceW (name : V) (file : Bool) (spec : Names) : M V := do
  let t ← getA (cs "self._target") "_ScriptTarget"
  return dictV ([(cs "__name__", name), (cs "__file__", if file = true then t else .none), (cs "__builtins__", ← getS "pdb.__builtins__")] ++ spec)
theorem space_wrong1 : ¬SpaceLaw (spaceW (st "pdb") true [(cs "__spec__", .none)]) := fun L => off [] ((space_iff (w := tell [])).1 (L (tell []) codeS)) (by decide +kernel)
theorem space_wrong2 : ¬SpaceLaw (spaceW (st "__main__") false [(cs "__spec__", .none)]) := fun L => off [] ((space_iff (w := tell [])).1 (L (tell []) codeS)) (by decide +kernel)
theorem space_wrong3 : ¬SpaceLaw (spaceW (st "__main__") true []) := fun L => off [] ((space_iff (w := tell [])).1 (L (tell []) codeS)) (by decide +kernel)
def three : A := .ok (V.list [.obj 1, .obj 2, .obj 3])
def detailsW (swap : Bool) (all : Bool) (told : Bool) (m : M V) : M V := tryX (do
    let (_, a, b) ← triple (← m)
    puts [(cs "self._spec", if swap = true then b else a), (cs "self._code", if swap = true then a else b)]
    return .none) (if all = true then ["Exception"] else ["ImportError"]) fun e => exitWith (if told = true then cs "ImportError: " ++ e.text else cs "ImportError")
def initW1 (swap all told : Bool) (t : V) : M V := do set "self._target" t; let _ ← call "import runpy"; detailsW swap all told (call "runpy._get_module_details" [t])
def initNs : List String := ["self._target", "self._spec", "self._code", "sys.path"]
/-- _spec and _code are exchanged. -/
theorem moduleInit_wrong1 : ¬ModuleInitLaw (initW1 true true true) := fun L => off initNs (moduleInit_iff.1 (L (.obj 1) (tell [ok, three]) ab)) (by decide +kernel)
/-- An Exception that is no ImportError goes on. -/
theorem moduleInit_wrong2 : ¬ModuleInitLaw (initW1 false false true) := fun L => off initNs (moduleInit_iff.1 (L (.obj 1) (tell [ok, .error RT]) ab)) (by decide +kernel)
/-- The text of the ImportError is dropped. -/
theorem moduleInit_wrong3 : ¬ModuleInitLaw (initW1 false true false) := fun L => off initNs (moduleInit_iff.1 (L (.obj 1) (tell [ok, .error noImp]) ab)) (by decide +kernel)
def zipW (join : V → List V → List V) (swap all : Bool) (t : V) : M V := do
  let _ ← call "import runpy"
  let p ← call "os.path.realpath" [t]
  set "self._target" p
  set "sys.path" (V.list (join p (← listM (← getS "sys.path"))))
  detailsW swap all true (call "runpy._get_main_module_details")
/-- The archive comes to the end of sys.path. -/
theorem zipInit_wrong1 : ¬ZipInitLaw (zipW (fun p l => l ++ [p]) false true) := fun L => off initNs (zipInit_iff.1 (L (.obj 1) (tell [ok, o 7, three]) (sysS false))) (by decide +kernel)
/-- It takes the place of the first item. -/
theorem zipInit_wrong2 : ¬ZipInitLaw (zipW (fun p l => p :: l.tail) false true) := fun L => off initNs (zipInit_iff.1 (L (.obj 1) (tell [ok, o 7, three]) (sysS false))) (by decide +kernel)
/-- An Exception that is no ImportError goes on. -/
theorem zipInit_wrong3 : ¬ZipInitLaw (zipW (fun p l => p :: l) false false) := fun L => off initNs (zipInit_iff.1 (L (.obj 1) (tell [ok, o 7, .error RT]) (sysS false))) (by decide +kernel)
def TwoClasses (F : String → M V → Prop) (p : String → M V) : Prop := F "_ModuleTarget" (p "_ModuleTarget") ∧ F "_ZipTarget" (p "_ZipTarget")
/-- filename is the target, the code itself, or asked of _spec. -/
theorem fileName_wrong1 : ¬FileNameLaw "_ModuleTarget" (getA (cs "self._target") "_ModuleTarget") ∧ ¬FileNameLaw "_ZipTarget" (getA (cs "self._target") "_ZipTarget") :=
  ⟨fun L => off [] (fileName_iff.1 (L (tell []) giveS)) (by decide +kernel), fun L => off [] (fileName_iff.1 (L (tell []) giveS)) (by decide +kernel)⟩
def spaceW2 (abs : Bool) (spec : Bool) (package : Bool) (c : String) : M V := do
  let f ← codeFile c
  let f ← if abs = true then call "os.path.abspath" [f] else pure f
  let f ← call "os.path.normcase" [f]
  let p ← call "parent" [← getA (cs "self._spec") c]
  let l ← call "loader" [← getA (cs "self._spec") c]
  let s ← getA (cs "self._spec") c
  return dictV ([(cs "__name__", st "__main__"), (cs "__file__", f)] ++ (if package = true then [(cs "__package__", p)] else []) ++ [(cs "__loader__", l), (cs "__spec__", if spec = true then s else .none), (cs "__builtins__", ← getS "pdb.__builtins__")])
theorem namespace_wrong1 : ¬NamespaceLaw "_ModuleTarget" (spaceW2 false true true "_ModuleTarget") ∧ ¬NamespaceLaw "_ZipTarget" (spaceW2 false true true "_ZipTarget") :=
  ⟨fun L => off [] (namespace_iff.1 (L (tell []) giveS)) (by decide +kernel), fun L => off [] (namespace_iff.1 (L (tell []) giveS)) (by decide +kernel)⟩
theorem namespace_wrong2 : ¬NamespaceLaw "_ModuleTarget" (spaceW2 true false true "_ModuleTarget") ∧ ¬NamespaceLaw "_ZipTarget" (spaceW2 true false true "_ZipTarget") :=
  ⟨fun L => off [] (namespace_iff.1 (L (tell []) giveS)) (by decide +kernel), fun L => off [] (namespace_iff.1 (L (tell []) giveS)) (by decide +kernel)⟩
theorem namespace_wrong3 : ¬NamespaceLaw "_ModuleTarget" (spaceW2 true true false "_ModuleTarget") ∧ ¬NamespaceLaw "_ZipTarget" (spaceW2 true true false "_ZipTarget") :=
  ⟨fun L => off [] (namespace_iff.1 (L (tell []) giveS)) (by decide +kernel), fun L => off [] (namespace_iff.1 (L (tell []) giveS)) (by decide +kernel)⟩
theorem fileName_wrong2 : ¬FileNameLaw "_ModuleTarget" (getA (cs "self._code") "_ModuleTarget") ∧ ¬FileNameLaw "_ZipTarget" (getA (cs "self._code") "_ZipTarget") :=
  ⟨fun L => off [] (fileName_iff.1 (L (tell []) giveS)) (by decide +kernel), fun L => off [] (fileName_iff.1 (L (tell []) giveS)) (by decide +kernel)⟩
theorem fileName_wrong3 : ¬FileNameLaw "_ModuleTarget" (do call "co_filename" [← getA (cs "self._spec") "_ModuleTarget"]) ∧ ¬FileNameLaw "_ZipTarget" (do call "co_filename" [← getA (cs "self._spec") "_ZipTarget"]) :=
  ⟨fun L => off [] (fileName_iff.1 (L (tell []) giveS)) (by decide +kernel), fun L => off [] (fileName_iff.1 (L (tell []) giveS)) (by decide +kernel)⟩

/-! ### _run and the functions of the module -/
def RunTargetLaw (p : V → M V) : Prop := ∀ t w s, RunTargetAt t w s (p t w s)
def RunLaw3 (p : V → V → V → M V) : Prop := ∀ a g l w s, Dropped (NewPdbAt "run" [a, g, l] [] w s) (p a g l w s)
def RunevalLaw (p : V → V → V → M V) : Prop := ∀ a g l w s, NewPdbAt "runeval" [a, g, l] [] w s (p a g l w s)
def RunctxLaw (p : V → V → V → M V) : Prop := ∀ a g l w s, Dropped (fun x => x = w.ask "pdb.run" [a, g, l] s) (p a g l w s)
def RuncallLaw (p : List V → Names → M V) : Prop := ∀ a k w s, NewPdbAt "runcall" a k w s (p a k w s)
def TraceLaw2 (p : V → V → M V) : Prop := ∀ h c w s, TraceAt h c w s (p h c w s)
def TraceAsyncLaw (p : V → V → M V) : Prop := ∀ h c w s, TraceAsyncAt h c w s (p h c w s)
def PostLaw (p : V → M V) : Prop := ∀ t w s, PostAt t w s (p t w s)
def MortemLaw (p : V → V → M V) : Prop := ∀ t q w s, MortemAt t q w s (p t q w s)
def PmLaw (p : M V) : Prop := ∀ w s, PmAt w s (p w s)
def TestLaw (p : M V) : Prop := ∀ w s, Dropped (fun x => x = w.ask "pdb.run" [st "import x; x.main()"] s) (p w s)
def PagerLaw (p : M V) : Prop := ∀ w s, PagerAt w s (p w s)
def PermissionLaw (p : M V) : Prop := ∀ w s, ExitAt deniedText w s (p w s)
def ParseLaw (p : M V) : Prop := ∀ w s, ParseAt w s (p w s)
def runW (flags : Bool) (order : List String) (t : V) : M V := do
  if flags = true then puts [(cs "self._wait_for_mainpyfile", .bool true), (cs "self._user_requested_quit", .bool false)] else return .none
  set "self.mainpyfile" (← call "self.canonic" [← call "filename" [t]])
  let _ ← call "import __main__"
  let n ← call "namespace" [t]
  let _ ← forL (fun _ (f : String) => if f = "update" then call "__main__.__dict__.update" [n] else call f) order V.none
  let _ ← call "self.run" [← call "code" [t]]
  return .none
/-- The names of __main__ are emptied behind the update. -/
theorem runTarget_wrong1 : ¬RunTargetLaw (runW true ["update", "__main__.__dict__.clear", "self._file_mtime_table.clear"]) := fun L => off [] (runTarget_iff.1 (L (.obj 1) (tell []) ab)) (by decide +kernel)
/-- The names of the run before stay. -/
theorem runTarget_wrong2 : ¬RunTargetLaw (runW true ["update", "self._file_mtime_table.clear"]) := fun L => off [] (runTarget_iff.1 (L (.obj 1) (tell []) ab)) (by decide +kernel)
/-- A quit of the run before stays. -/
theorem runTarget_wrong3 : ¬RunTargetLaw (fun t w s => match runTarget t w s with | (r, s1) => (r, s1.put [(cs "self._user_requested_quit", .bool true)])) := fun L => off ["self._user_requested_quit"] (runTarget_iff.1 (L (.obj 1) (tell []) ab)) (by decide +kernel)
def vs (w : World := tell [o 8, o 9]) : World := w
/-- The answer is given. -/
theorem modRun_wrong1 : ¬RunLaw3 (fun a g l => do call "run" [← call "Pdb", a, g, l]) := fun L => off [] (modRun_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
/-- The locals are dropped. -/
theorem modRun_wrong2 : ¬RunLaw3 (fun a g _ => modRun a g) := fun L => off [] (modRun_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
/-- globals and locals are exchanged. -/
theorem modRun_wrong3 : ¬RunLaw3 (fun a g l => modRun a l g) := fun L => off [] (modRun_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
theorem modRuneval_wrong1 : ¬RunevalLaw (fun a g l => do let _ ← modRuneval a g l; return .none) := fun L => off [] (modRuneval_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
theorem modRuneval_wrong2 : ¬RunevalLaw (fun a g _ => modRuneval a g) := fun L => off [] (modRuneval_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
theorem modRuneval_wrong3 : ¬RunevalLaw (fun a g l => modRuneval a l g) := fun L => off [] (modRuneval_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
theorem modRunctx_wrong1 : ¬RunctxLaw (fun a g l => call "pdb.run" [a, g, l]) := fun L => off [] (modRunctx_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
theorem modRunctx_wrong2 : ¬RunctxLaw (fun a g _ => modRunctx a g .none) := fun L => off [] (modRunctx_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
theorem modRunctx_wrong3 : ¬RunctxLaw (fun a g l => modRunctx a l g) := fun L => off [] (modRunctx_iff.1 (L (.obj 1) (.obj 2) (.obj 3) vs ab)) (by decide +kernel)
theorem modRuncall_wrong1 : ¬RuncallLaw (fun a _ => modRuncall a []) := fun L => off [] (modRuncall_iff.1 (L [.obj 1] [(cs "k", .none)] vs ab)) (by decide +kernel)
theorem modRuncall_wrong2 : ¬RuncallLaw (fun a k => do let _ ← modRuncall a k; return .none) := fun L => off [] (modRuncall_iff.1 (L [.obj 1] [] vs ab)) (by decide +kernel)
/-- The arguments come as one list. -/
theorem modRuncall_wrong3 : ¬RuncallLaw (fun a k => modRuncall [V.list a] k) := fun L => off [] (modRuncall_iff.1 (L [.obj 1] [] vs ab)) (by decide +kernel)
def lastS (v : V) : S := have_ [("Pdb._last_pdb_instance", v)]
def traceW (used : Bool) (back : Bool) (header commands : V) : M V := do
  let p ← if used = true then lastOrNew header else call "Pdb" [] [(cs "mode", st "inline"), (cs "backend", st "monitoring"), (cs "colorize", .bool true)]
  let f ← call "sys._getframe"
  let f ← if back = true then call "f_back" [f] else pure f
  let _ ← call "set_trace" [p, f] [(cs "commands", commands)]
  return .none
/-- There is always a new instance. -/
theorem trace_wrong1 : ¬TraceLaw2 (traceW false true) := fun L => off [] (trace_iff.1 (L .none .none (tell []) (lastS (.obj 1)))) (by decide +kernel)
/-- It stops in this function. -/
theorem trace_wrong2 : ¬TraceLaw2 (traceW true false) := fun L => off [] (trace_iff.1 (L .none .none (tell []) (lastS (.obj 1)))) (by decide +kernel)
/-- An empty header is not told. -/
theorem trace_wrong3 : ¬TraceLaw2 (fun h c => modSetTrace (if h.truth = true then h else .none) c) := fun L => off [] (trace_iff.1 (L (.str []) .none (tell []) (lastS (.obj 1)))) (by decide +kernel)
/-- The commands are dropped. -/
theorem trace_wrong4 : ¬TraceLaw2 (fun h _ => modSetTrace h) := fun L => off [] (trace_iff.1 (L .none (.obj 2) (tell []) (lastS (.obj 1)))) (by decide +kernel)
/-- set_trace, which does not wait -/
theorem traceAsync_wrong1 : ¬TraceAsyncLaw (fun h c => modSetTrace h c) := fun L => off [] (traceAsync_iff.1 (L .none .none (tell []) (lastS (.obj 1)))) (by decide +kernel)
/-- What set_trace_async gives is not waited for. -/
theorem traceAsync_wrong2 : ¬TraceAsyncLaw (fun h c => do let p ← lastOrNew h; let _ ← call "set_trace_async" [p, ← call "f_back" [← call "sys._getframe"]] [(cs "commands", c)]; return .none) := fun L => off [] (traceAsync_iff.1 (L .none .none (tell []) (lastS (.obj 1)))) (by decide +kernel)
theorem traceAsync_wrong3 : ¬TraceAsyncLaw (fun _ c => modSetTraceAsync .none c) := fun L => off [] (traceAsync_iff.1 (L (st "h") .none (tell []) (lastS (.obj 1)))) (by decide +kernel)
theorem traceAsync_wrong4 : ¬TraceAsyncLaw (fun h _ => modSetTraceAsync h) := fun L => off [] (traceAsync_iff.1 (L .none (.obj 2) (tell []) (lastS (.obj 1)))) (by decide +kernel)
theorem post_wrong1 : ¬PostLaw (fun _ => modPostMortem) := fun L => off [] (post_iff.1 (L (.obj 1) vs ab)) (by decide +kernel)
theorem post_wrong2 : ¬PostLaw (fun t => do let _ ← modPostMortem t; return .none) := fun L => off [] (post_iff.1 (L (.obj 1) vs ab)) (by decide +kernel)
theorem post_wrong3 : ¬PostLaw (fun t => do call "pdb._post_mortem" [← call "Pdb", t]) := fun L => off [] (post_iff.1 (L (.obj 1) vs ab)) (by decide +kernel)
/-- An exception without a traceback is taken. -/
theorem mortem_wrong1 : ¬MortemLaw (fun t p => do let t ← traceOf t; if t = .none then raise noTrace else let _ ← call "isinstance BaseException" [t]; let _ ← call "reset" [p]; let _ ← call "interaction" [p, .none, t]; return .none) :=
  fun L => off [] (mortem_iff.1 (L (.obj 1) (.obj 2) (tell [.ok (.bool true)]) ab)) (by decide +kernel)
/-- The exception that is being handled is not asked for. -/
theorem mortem_wrong2 : ¬MortemLaw (fun t p => if t = .none then raise noTrace else postMortem t p) := fun L => off [] (mortem_iff.1 (L .none (.obj 2) (tell []) ab)) (by decide +kernel)
/-- interaction gets the exception as its frame. -/
theorem mortem_wrong3 : ¬MortemLaw (fun t p => altered (renamed "interaction" fun c => { c with args := [p, t, .none] }) (postMortem t p)) := fun L => off [] (mortem_iff.1 (L (.obj 1) (.obj 2) (tell []) ab)) (by decide +kernel)
def errS : S := have_ [("sys.last_exc", .obj 1)]
theorem pm_wrong1 : ¬PmLaw (do call "pdb.post_mortem" [← getS "sys.last_exc"]) := fun L => off [] (pm_iff.1 (L vs errS)) (by decide +kernel)
/-- Without an exception post_mortem gets None. -/
theorem pm_wrong2 : ¬PmLaw (do let _ ← call "pdb.post_mortem" [← getS "sys.last_exc"]; return .none) := fun L => off [] (pm_iff.1 (L vs ab)) (by decide +kernel)
theorem pm_wrong3 : ¬PmLaw (do match ← attr (cs "sys.last_exc") with | none => raise noLast | some _ => let _ ← call "pdb.post_mortem"; return .none) := fun L => off [] (pm_iff.1 (L vs errS)) (by decide +kernel)
theorem test_wrong1 : ¬TestLaw (call "pdb.run" [st "import x; x.main()"]) := fun L => off [] (modTest_iff.1 (L vs ab)) (by decide +kernel)
theorem test_wrong2 : ¬TestLaw (do let _ ← call "pdb.run" [st "import x"]; return .none) := fun L => off [] (modTest_iff.1 (L vs ab)) (by decide +kernel)
theorem test_wrong3 : ¬TestLaw (return .none) := fun L => off [] (modTest_iff.1 (L vs ab)) (by decide +kernel)
def docS : S := have_ [("pdb.__doc__", .obj 1)]
theorem pager_wrong1 : ¬PagerLaw (do let _ ← call "import pydoc"; call "pydoc.pager" [← getS "pdb.__doc__"]) := fun L => off [] (pager_iff.1 (L vs docS)) (by decide +kernel)
theorem pager_wrong2 : ¬PagerLaw (do let _ ← call "import pydoc"; let _ ← call "pydoc.pager" [.none]; return .none) := fun L => off [] (pager_iff.1 (L vs docS)) (by decide +kernel)
theorem pager_wrong3 : ¬PagerLaw (tryX modHelp ["ImportError"] fun _ => return .none) := fun L => off [] (pager_iff.1 (L (tell [.error noImp]) docS)) (by decide +kernel)
theorem permission_wrong1 : ¬PermissionLaw (do let _ ← call "print" [.str permissionText]; return .none) := fun L => off [] (permission_iff.1 (L vs ab)) (by decide +kernel)
theorem permission_wrong2 : ¬PermissionLaw (do let _ ← call "print" [.str permissionText]; let _ ← call "sys.exit" [.int 2]; return .none) := fun L => off [] (permission_iff.1 (L vs ab)) (by decide +kernel)
theorem permission_wrong3 : ¬PermissionLaw (do let _ ← call "sys.exit" [.int 1]; return .none) := fun L => off [] (permission_iff.1 (L vs ab)) (by decide +kernel)

/-! ### parse_args -/
def argW (l : List String) (more : List A := []) : World := tell ([ok, o 1, ok, .ok (V.list [.obj 2, V.list (l.map st)])] ++ more)
/-- What stands behind a module is read as options of pdb. -/
theorem parse_wrong1 : ¬ParseLaw (altered (renamed "parse_args" fun c => { c with args := [.obj 1, V.list [st "-m", st "a", st "-p"]] }) parseArgs) := fun L => off [] (parse_iff.1 (L (argW ["-m", "a", "-p"]) ab)) (by decide +kernel)
/-- Without arguments the program ends with 0. -/
theorem parse_wrong2 : ¬ParseLaw (altered (renamed "sys.exit" fun c => { c with args := [.int 0] }) parseArgs) := fun L => off [] (parse_iff.1 (L (argW []) ab)) (by decide +kernel)
/-- '--' stays. -/
theorem parse_wrong3 : ¬ParseLaw (do let v ← parseArgs; match v with | .cons o (.cons l .nil) => return V.list [o, .cons (st "--") l] | v => return v) := fun L => off [] (parse_iff.1 (L (argW ["--", "a"]) ab)) (by decide +kernel)
/-- More arguments behind a pid are taken. -/
theorem parse_wrong4 : ¬ParseLaw (tryX parseArgs ["SystemExit"] fun _ => return V.list [.obj 2, .nil]) := fun L => off [] (parse_iff.1 (L (argW ["-p", "1"] [ok, .ok (V.list [.obj 2, V.list [st "x"]]), .error ⟨[cs "SystemExit", cs "BaseException"], []⟩]) ab)) (by decide +kernel)

/-! ### main -/
def argvS : S := have_ [("sys.argv", V.list [st "pdb.py", st "a.py"])]
theorem main_wrong {p : Nat → World → S → Option (R V)} (w) (h1 : (p 9 w argvS).isSome = true) (h2 : (pdbMain 9 w argvS).isSome = true) (d : (p 9 w argvS).map (look ["sys.argv"]) ≠ (pdbMain 9 w argvS).map (look ["sys.argv"])) : ¬MainLaw p := fun L => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1; obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  exact d (by rw [ha, hb, fin_one (L w argvS) ((L w argvS).2 9 a ha) ((main_proven w argvS).2 9 b hb)])
def mainW (attach : V → M V) (hide : Bool) (turn : V → V → Unit → M (Unit ⊕ V)) (n : Nat) (w : World) (s : S) : Option (R V) :=
  ThenO (mainHead w s) fun x s => ThenO (call "getattr" [x.1, st "pid", .none] [] w s) fun pid s =>
  if pid ≠ .none then some (attach x.1 w s) else
  ThenO (mainStart x.1 x.2 w s) fun y s => (iter (turn y.1 y.2) n () w (if hide = true then s else s.put [(cs "sys.argv", V.list [st "pdb.py", st "a.py"])])).map (·.2)
/-- parse_args, getattr twice, _ScriptTarget, Pdb, commands, extend; then the run -/
def runA (l : List A) : World := tell ([.ok (V.list [.obj 1, V.list [st "a.py", st "x"]]), ok, ok, o 2, o 3, ok, ok] ++ l)
def sysExit : A := .error ⟨[cs "SystemExit", cs "BaseException"], cs "3"⟩
def restartA : A := .error (builtinX "Restart" [])
def yes : A := .ok (.bool true)
/-- A SystemExit leads to the post-mortem session. -/
theorem main_wrong1 : ¬MainLaw (mainW mainAttach true fun p t _ => do
    let b ← tryX (do let _ ← call "_run" [p, t]; return false) ["BaseException"] fun e => afterwards p t e
    if b = true then return .inl () else if (← call "_user_requested_quit" [p]).truth = true then return .inr .none else let _ ← call "print" [st "The program finished and will be restarted"]; return .inl ()) := main_wrong (runA [sysExit, ok, ok, ok, ok, ok, yes, yes, yes, yes]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- Behind a restart of the post-mortem session the end is looked at. -/
theorem main_wrong2 : ¬MainLaw (mainW mainAttach true fun p t _ => do
    let _ ← mainRun p t
    if (← call "_user_requested_quit" [p]).truth = true then return .inr .none else let _ ← call "print" [st "The program finished and will be restarted"]; return .inl ()) :=
  main_wrong (runA [.error RT, ok, ok, ok, ok, restartA, ok, ok, yes, yes, yes, yes]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- sys.argv keeps the arguments of pdb. -/
theorem main_wrong3 : ¬MainLaw (mainW mainAttach false mainTurn) := main_wrong (runA [ok, yes]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The loop is over after one run. -/
theorem main_wrong4 : ¬MainLaw (mainW mainAttach true fun p t _ => do let _ ← mainRun p t; let _ ← call "_user_requested_quit" [p]; return .inr .none) := main_wrong (runA [ok, .ok (.bool false), ok, ok, yes]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- A PermissionError goes on. -/
theorem main_wrong5 : ¬MainLaw (mainW (fun o => do let p ← call "pid" [o]; let _ ← call "attach" [p, ← call "commands" [o]]; return .none) true mainTurn) :=
  main_wrong (tell [.ok (V.list [.obj 1, .nil]), .ok (.int 5), .ok (.int 5), ok, .error (builtinX "PermissionError" ["OSError"] [])]) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The traceback is printed behind the except clause, where there is none: "NoneType: None". -/
theorem moduleInit_wrong4 : ¬ModuleInitLaw (fun t => altered (renamed "traceback.print_exc" fun c => { c with kw := [(cs "sys.exception()", .none)] }) (moduleInit t)) := fun L => off [] (moduleInit_iff.1 (L (st "m") (tell [ok, .error RT]) ab)) (by decide +kernel)
theorem zipInit_wrong4 : ¬ZipInitLaw (fun t => altered (renamed "traceback.print_exc" fun c => { c with kw := [(cs "sys.exception()", .none)] }) (zipInit t)) := fun L => off [] (zipInit_iff.1 (L (st "m") (tell [ok, st "p" |> .ok, .error RT]) (sysS false))) (by decide +kernel)
/-- `filename` gives the directory; gives_wrong1 to 3 are for it too. -/
theorem scriptFilename_wrong1 : ¬GivesLaw "self._target" "_ScriptTarget" (do call "os.path.dirname" [← getA (cs "self._target") "_ScriptTarget"]) := fun L => off [] ((gives_iff (w := tell [])).1 (L (tell []) giveS)) (by decide +kernel)

/-! ### Arguments that are left out: a function that is wrong with all arguments is wrong, and so is one with another default. -/
theorem runArgs_body {p} (h : ¬RunLaw3 p) : ¬RunArgs fun a g l => p a (dflt g .none) (dflt l .none) := fun L => h fun a g l w s => L a (some g) (some l) g l (arg_iff.2 rfl) (arg_iff.2 rfl) w s
theorem runevalArgs_body {p} (h : ¬RunevalLaw p) : ¬RunevalArgs fun a g l => p a (dflt g .none) (dflt l .none) := fun L => h fun a g l w s => L a (some g) (some l) g l (arg_iff.2 rfl) (arg_iff.2 rfl) w s
theorem traceArgs_body {p} (h : ¬TraceLaw2 p) : ¬TraceArgs fun a c => p (dflt a .none) (dflt c .none) := fun L => h fun a c w s => L (some a) (some c) a c (arg_iff.2 rfl) (arg_iff.2 rfl) w s
theorem traceAsyncArgs_body {p} (h : ¬TraceAsyncLaw p) : ¬TraceAsyncArgs fun a c => p (dflt a .none) (dflt c .none) := fun L => h fun a c w s => L (some a) (some c) a c (arg_iff.2 rfl) (arg_iff.2 rfl) w s
theorem postArgs_body {p} (h : ¬PostLaw p) : ¬PostArgs fun t => p (dflt t .none) := fun L => h fun t w s => L (some t) t (arg_iff.2 rfl) w s
/-- globals is {} when it is left out. -/
theorem runArgs_wrong1 : ¬RunArgs (fun a g l => modRun a (dflt g (.dict .nil)) (dflt l .none)) := fun L => off [] (modRun_iff.1 (L (.obj 1) none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) vs ab)) (by decide +kernel)
theorem runevalArgs_wrong1 : ¬RunevalArgs (fun a g l => modRuneval a (dflt g (.dict .nil)) (dflt l .none)) := fun L => off [] (modRuneval_iff.1 (L (.obj 1) none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) vs ab)) (by decide +kernel)
/-- locals are the globals when they are left out. -/
theorem runArgs_wrong2 : ¬RunArgs (fun a g l => modRun a (dflt g .none) (dflt l (dflt g .none))) := fun L => off [] (modRun_iff.1 (L (.obj 1) (some (.obj 2)) none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) vs ab)) (by decide +kernel)
theorem runevalArgs_wrong2 : ¬RunevalArgs (fun a g l => modRuneval a (dflt g .none) (dflt l (dflt g .none))) := fun L => off [] (modRuneval_iff.1 (L (.obj 1) (some (.obj 2)) none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) vs ab)) (by decide +kernel)
/-- header is '' when it is left out, and an empty line is told. -/
theorem traceArgs_wrong1 : ¬TraceArgs (fun h c => modSetTrace (dflt h (.str [])) (dflt c .none)) := fun L => off [] (trace_iff.1 (L none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) (lastS (.obj 1)))) (by decide +kernel)
theorem traceAsyncArgs_wrong1 : ¬TraceAsyncArgs (fun h c => modSetTraceAsync (dflt h (.str [])) (dflt c .none)) := fun L => off [] (traceAsync_iff.1 (L none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) (lastS (.obj 1)))) (by decide +kernel)
/-- commands is an empty list when it is left out. -/
theorem traceArgs_wrong2 : ¬TraceArgs (fun h c => modSetTrace (dflt h .none) (dflt c .nil)) := fun L => off [] (trace_iff.1 (L none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) (lastS (.obj 1)))) (by decide +kernel)
theorem traceAsyncArgs_wrong2 : ¬TraceAsyncArgs (fun h c => modSetTraceAsync (dflt h .none) (dflt c .nil)) := fun L => off [] (traceAsync_iff.1 (L none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell []) (lastS (.obj 1)))) (by decide +kernel)
/-- t is sys.last_exc when it is left out. -/
theorem postArgs_wrong1 : ¬PostArgs (fun t => do modPostMortem (dflt t (← getS "sys.last_exc"))) := fun L => off [] (post_iff.1 (L none _ (arg_iff.2 rfl) vs (have_ [("sys.last_exc", .obj 5)]))) (by decide +kernel)
/-- An argument that is left out is an error. -/
theorem postArgs_wrong2 : ¬PostArgs (fun t => match t with | some t => modPostMortem t | none => raise (builtinX "TypeError" [] (cs "post_mortem() missing 1 required positional argument: 't'"))) := fun L => off [] (post_iff.1 (L none _ (arg_iff.2 rfl) vs ab)) (by decide +kernel)

/-! ### The statements of the entries -/
def ScriptHere : Prop := ScriptInitLaw scriptInit ∧ CheckLaw scriptCheck ∧ RealLaw safeRealpath ∧ GivesLaw "self._target" "_ScriptTarget" (targetOf "_ScriptTarget") ∧ GivesLaw "self._target" "_ScriptTarget" scriptFilename ∧ CodeLaw scriptCode ∧ SpaceLaw scriptNamespace
theorem scriptHere : ScriptHere := ⟨fun _ _ _ => scriptInit_iff.2 rfl, fun _ _ _ => check_iff.2 rfl, fun _ _ _ => real_iff.2 rfl, fun _ _ => gives_iff.2 rfl, fun _ _ => gives_iff.2 rfl, fun _ _ => scriptCode_iff.2 rfl, fun _ _ => space_iff.2 rfl⟩
def ModuleHere : Prop := ModuleInitLaw moduleInit ∧ ZipInitLaw zipInit ∧ TwoClasses (GivesLaw "self._target") targetOf ∧ TwoClasses FileNameLaw codeFile ∧ TwoClasses (GivesLaw "self._code") codeOf ∧ TwoClasses NamespaceLaw codeNamespace
theorem moduleHere : ModuleHere := ⟨fun _ _ _ => moduleInit_iff.2 rfl, fun _ _ _ => zipInit_iff.2 rfl, ⟨fun _ _ => gives_iff.2 rfl, fun _ _ => gives_iff.2 rfl⟩, ⟨fun _ _ => fileName_iff.2 rfl, fun _ _ => fileName_iff.2 rfl⟩,
  ⟨fun _ _ => gives_iff.2 rfl, fun _ _ => gives_iff.2 rfl⟩, ⟨fun _ _ => namespace_iff.2 rfl, fun _ _ => namespace_iff.2 rfl⟩⟩
def RunHere : Prop := RunTargetLaw runTarget ∧ RunArgs modRunA ∧ RunevalArgs modRunevalA ∧ RunctxLaw modRunctx ∧ RuncallLaw modRuncall ∧ TestLaw modTest
theorem runHere : RunHere := ⟨fun _ _ _ => runTarget_iff.2 rfl, runArgs_proven, runevalArgs_proven, fun _ _ _ _ _ => modRunctx_iff.2 rfl, fun _ _ _ _ => modRuncall_iff.2 rfl, fun _ _ => modTest_iff.2 rfl⟩
def ModuleTraceHere : Prop := TraceArgs modSetTraceA ∧ TraceAsyncArgs modSetTraceAsyncA ∧ PostArgs modPostMortemA ∧ MortemLaw postMortem ∧ PmLaw modPm ∧ PagerLaw modHelp
theorem moduleTraceHere : ModuleTraceHere := ⟨traceArgs_proven, traceAsyncArgs_proven, postArgs_proven, fun _ _ _ _ => mortem_iff.2 rfl, fun _ _ => pm_iff.2 rfl, fun _ _ => pager_iff.2 rfl⟩
def MainHere : Prop := MainLaw pdbMain ∧ ParseLaw parseArgs ∧ PermissionLaw permissionExit
theorem mainHere : MainHere := ⟨main_proven, fun _ _ => parse_iff.2 rfl, fun _ _ => permission_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out
