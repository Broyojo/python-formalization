import PyLean.TextLibs.Pyd.Lists

/-! Lib/pydoc.py: the command line (:2715-2840): ispath, _get_revised_path, _adjust_cli_sys_path and cli, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### ispath (:2715-2716) -/
def isPath (x : V) : M V := if isStr x = true then do
    let t ← text x
    let sep ← text (← modA "os" "sep")
    return .bool (decide (sep <:+: t))
  else return .bool false
/-- A text that has the separator in it -/
def IsPathAt (x : V) (s : S) (y : R V) : Prop := (∀ t, x = .str t → OfMod s "os" "sep" y fun v => IsText v s y fun sep => (sep <:+: t → y = (.ok (.bool true), s)) ∧ (¬sep <:+: t → y = (.ok (.bool false), s))) ∧ ((∀ t, x ≠ .str t) → y = (.ok (.bool false), s))
theorem isPath_iff {x w s y} : IsPathAt x s y ↔ y = isPath x w s := by
  unfold isPath IsPathAt; rw [ite_run]; simp only [bind_run]
  exact isStr_iff (w := w) (a := fun t s => Then (modA "os" "sep" w s) fun v s => Then (text v w s) fun sep s => (.ok (V.bool (decide (sep <:+: t))), s))
    (fun t => ofMod_iff fun _ => isText_iff fun sep => by by_cases h : sep <:+: t <;> simp [h]) Iff.rfl

/-! ### _get_revised_path, _adjust_cli_sys_path (:2718-2753) -/
/-- `revised_path.insert(0, os.getcwd())` for the new list n, which is the result -/
def cwdFirst (n : Nat) : M V := do
  let d ← call "os.getcwd"
  let l ← itemsM (.obj n)
  setItems (.obj n) (d :: l)
  return .obj n
def revisedPath (old argv0 : V) : M V := do
  let l ← itemsM old
  if st "" ∈ l then return .none else
  if (← modA "os" "curdir") ∈ l then return .none else
  let d ← call "os.getcwd"
  if d ∈ (← itemsM old) then return .none else
  let lib ← call "os.path.dirname" [← modA "pydoc" "__file__"]
  let dir ← call "os.path.dirname" [argv0]
  let n ← copyM old
  if dir ∈ (← itemsM old) then
    if (← call "os.path.samefile" [dir, lib]).truth = true then cwdFirst n else
    let l ← itemsM (.obj n)
    if dir ∈ l then do setItems (.obj n) (l.erase dir); cwdFirst n else raise (builtinX "ValueError" [] (cs "list.remove(x): x not in list"))
  else cwdFirst n
def CwdFirst (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.getcwd" [] s) y fun d s => Items (.obj n) s y fun l => y = (.ok (.obj n), s.put [(slot n, V.list (d :: l))])
/-- given is a list by its number. Nothing to do when the current directory is there under one of three names. Else a new list with its members is the result: the current directory comes first, and the first entry that is the directory of the script goes, unless this is the directory of the library. Only this new list is changed. -/
def RevisedPathAt (old argv0 : V) (w : World) (s : S) (y : R V) : Prop := Items old s y fun l => (.str [] ∈ l → y = (.ok .none, s)) ∧ (¬.str [] ∈ l → OfMod s "os" "curdir" y fun c => (c ∈ l → y = (.ok .none, s)) ∧ (¬c ∈ l →
  On (w.ask "os.getcwd" [] s) y fun d s => Items old s y fun l => (d ∈ l → y = (.ok .none, s)) ∧ (¬d ∈ l → OfMod s "pydoc" "__file__" y fun f => On (w.ask "os.path.dirname" [f] s) y fun lib s => On (w.ask "os.path.dirname" [argv0] s) y fun dir s =>
  Copied old w s y fun n s => Items old s y fun l => (dir ∈ l → On (w.ask "os.path.samefile" [dir, lib] s) y fun same s => (same.truth = true → CwdFirst n w s y) ∧ (¬same.truth = true → Items (.obj n) s y fun l =>
    (dir ∈ l → ∀ a b, l = a ++ dir :: b → ¬dir ∈ a → CwdFirst n w (s.put [(slot n, V.list (a ++ b))]) y) ∧ (¬dir ∈ l → y = (.error (builtinX "ValueError" [] (cs "list.remove(x): x not in list")), s)))) ∧
  (¬dir ∈ l → CwdFirst n w s y))))
theorem cwdFirst_iff {n w s y} : CwdFirst n w s y ↔ y = cwdFirst n w s := by
  unfold cwdFirst; simp only [bind_run, ask_run]; exact on_iff fun _ _ => items_iff fun _ => Iff.rfl
theorem first_iff {l : List V} {d : V} {P : List V → Prop} (h : d ∈ l) : (∀ a b, l = a ++ d :: b → ¬d ∈ a → P (a ++ b)) ↔ P (l.erase d) := by
  constructor
  · intro q
    obtain ⟨a, b, n, e, r⟩ := List.exists_erase_eq h
    rw [r]; exact q a b e n
  · rintro q a b rfl n
    rwa [List.erase_append_right _ n, List.erase_cons_head] at q
theorem revisedPath_iff {g a w s y} : RevisedPathAt g a w s y ↔ y = revisedPath g a w s := by
  unfold revisedPath; simp only [bind_run, ite_run, ask_run, then_ite]
  refine items_iff fun l => if_iff Iff.rfl (ofMod_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => items_iff fun _ => if_iff Iff.rfl (ofMod_iff fun _ => on_iff fun _ _ => on_iff fun dir _ => copied_iff fun n _ => items_iff fun _ =>
    if_iff (on_iff fun same _ => if_iff cwdFirst_iff (items_iff fun l => if_iff2 (fun h => ?_) fun _ => Iff.rfl)) cwdFirst_iff)))
  rename_i s
  rw [first_iff (P := fun r => CwdFirst n w (s.put [(slot n, V.list r)]) y) h]; exact cwdFirst_iff
def adjustPath : M V := do
  let p ← modA "sys" "path"
  let a ← nth (← listM (← modA "sys" "argv")) 0 "list"
  let r ← call "_get_revised_path" [p, a]
  if r = .none then return .none else
  let q ← modA "sys" "path"
  let l ← itemsM r
  setItems q l
  return .none
/-- sys.path is a list by its number. It is not set: the list that it is after the call gets the members of the other one, so that all who hold it see them. -/
def AdjustPathAt (w : World) (s : S) (y : R V) : Prop := OfMod s "sys" "path" y fun p => OfMod s "sys" "argv" y fun v => IsList v s y fun v => Nth v 0 "list" s y fun a => On (w.ask "_get_revised_path" [p, a] s) y fun r s =>
  (r = .none → y = (.ok .none, s)) ∧ (¬r = .none → OfMod s "sys" "path" y fun q => Items r s y fun l => SetItems q l s y fun s => y = (.ok .none, s))
theorem adjustPath_iff {w s y} : AdjustPathAt w s y ↔ y = adjustPath w s := by
  unfold adjustPath; simp only [bind_run, ite_run, ask_run]
  exact ofMod_iff fun _ => ofMod_iff fun _ => isList_iff fun _ => nth_iff fun _ => on_iff fun _ _ => if_iff Iff.rfl (ofMod_iff fun _ => items_iff fun _ => setItems_iff fun _ => Iff.rfl)

/-! ### cli (:2756-2840) -/
structure Opts where
  writing : Bool := false
  start : Bool := false
  browser : Bool := false
  port : V := .int 0
  host : V := st "localhost"
def usageText (cmd sep : T) : T := cs "pydoc - the Python documentation tool\n\n" ++ (cmd ++ (cs " <name> ...\n    Show text documentation on something.  <name> may be the name of a\n    Python keyword, topic, function, module, or package, or a dotted\n    reference to a class or function within a module or module in a\n    package.  If <name> contains a '" ++ (sep ++ (cs "', it is used as the path to a\n    Python source file to document. If name is 'keywords', 'topics',\n    or 'modules', a listing of these things is displayed.\n\n" ++ (cmd ++ (cs " -k <keyword>\n    Search for a keyword in the synopsis lines of all available modules.\n\n" ++ (cmd ++ (cs " -n <hostname>\n    Start an HTTP server with the given hostname (default: localhost).\n\n" ++ (cmd ++ (cs " -p <port>\n    Start an HTTP server on the given port on the local machine.  Port\n    number 0 can be used to get an arbitrary unused port.\n\n" ++ (cmd ++ (cs " -b\n    Start an HTTP server on an arbitrary unused port and open a web browser\n    to interactively browse documentation.  This option can be used in\n    combination with -n and/or -p.\n\n" ++ (cmd ++ (cs " -w <name> ...\n    Write out the HTML documentation for a module to a file in the current\n    directory.  If <name> contains a '" ++ (sep ++ (cs "', it is treated as a filename; if\n    it names a directory, documentation is written for all the contents.\n"))))))))))))))))
def usage : M V := do
  let a ← nth (← listM (← modA "sys" "argv")) 0 "list"
  let b ← call "os.path.splitext" [← call "os.path.basename" [a]]
  let cmd ← text (← nth (← listM b) 0 "tuple")
  let sep ← text (← modA "os" "sep")
  let _ ← call "print" [.str (usageText cmd sep)]
  return .none
/-- The help text names the program without its directory and its ending, and the separator. -/
def UsageAt (w : World) (s : S) (y : R V) : Prop := OfMod s "sys" "argv" y fun v => IsList v s y fun v => Nth v 0 "list" s y fun a => On (w.ask "os.path.basename" [a] s) y fun b s => On (w.ask "os.path.splitext" [b] s) y fun p s => IsList p s y fun p => Nth p 0 "tuple" s y fun c =>
  IsText c s y fun cmd => OfMod s "os" "sep" y fun v => IsText v s y fun sep => On (w.ask "print" [.str (usageText cmd sep)] s) y fun _ s => y = (.ok .none, s)
theorem usage_iff {w s y} : UsageAt w s y ↔ y = usage w s := by
  unfold usage; simp only [bind_run, ask_run]
  exact ofMod_iff fun _ => isList_iff fun _ => nth_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => nth_iff fun _ => isText_iff fun _ => ofMod_iff fun _ => isText_iff fun _ => on_iff fun _ _ => Iff.rfl
/-- `ispath(arg) and f(arg)` -/
def pathAnd (f : String) (arg : V) : M V := do let p ← call "ispath" [arg]; if p.truth = true then call f [arg] else return p
def PathAnd (f : String) (arg : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := On (w.ask "ispath" [arg] s) y fun p s => (p.truth = true → On (w.ask f [arg] s) y K) ∧ (¬p.truth = true → K p s)
theorem pathAnd_iff {f a w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PathAnd f a w s y K ↔ y = Then (pathAnd f a w s) k := by
  unfold pathAnd; simp only [bind_run, ite_run, ask_run, then_then, then_ite]; exact on_iff fun _ _ => if_iff (on_iff h) (h _ _)
def exit1 (args : List V) : M V := do let _ ← call "print" args; call "sys.exit" [.int 1]
def Exit1 (args : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "print" args s) y fun _ s => y = w.ask "sys.exit" [.int 1] s
theorem exit1_iff {a w s y} : Exit1 a w s y ↔ y = exit1 a w s := by unfold exit1; simp only [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- A path that does not exist is told; when the exit comes back, it goes on. -/
def lost (arg : V) : M V := do
  let p ← call "ispath" [arg]
  if p.truth = true then
    let e ← call "os.path.exists" [arg]
    if e.truth = true then return .none else exit1 [.str (cs "file " ++ ((← reprM arg) ++ cs " does not exist"))]
  else return .none
def Lost (arg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ispath" [arg] s) y fun p s => (p.truth = true → On (w.ask "os.path.exists" [arg] s) y fun e s => (e.truth = true → y = (.ok .none, s)) ∧
  (¬e.truth = true → Repr arg w s y fun r s => Exit1 [.str (cs "file " ++ (r ++ cs " does not exist"))] w s y)) ∧ (¬p.truth = true → y = (.ok .none, s))
theorem lost_iff {a w s y} : Lost a w s y ↔ y = lost a w s := by
  unfold lost; simp only [bind_run, ite_run, ask_run]; exact on_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff Iff.rfl (repr_iff fun _ _ => exit1_iff)) Iff.rfl
def shows (writing : Bool) (arg : V) : M V := do
  let f ← pathAnd "os.path.isfile" arg
  let arg ← (if f.truth = true then call "importfile" [arg] else return arg)
  if writing = true then do
    let d ← pathAnd "os.path.isdir" arg
    if d.truth = true then call "writedocs" [arg] else call "writedoc" [arg]
  else call "help.help" [arg] [(cs "is_cli", .bool true)]
def ShowIt (writing : Bool) (arg : V) (w : World) (s : S) (y : R V) : Prop :=
  (writing = true → PathAnd "os.path.isdir" arg w s y fun d s => (d.truth = true → y = w.ask "writedocs" [arg] s) ∧ (¬d.truth = true → y = w.ask "writedoc" [arg] s)) ∧ (¬writing = true → y = w.ask "help.help" [arg] s [(cs "is_cli", .bool true)])
/-- A file is imported first. With -w a directory has all its modules written, and anything else its page; else it is shown as by help. -/
def ShowsAt (writing : Bool) (arg : V) (w : World) (s : S) (y : R V) : Prop := PathAnd "os.path.isfile" arg w s y fun f s => (f.truth = true → On (w.ask "importfile" [arg] s) y fun m s => ShowIt writing m w s y) ∧ (¬f.truth = true → ShowIt writing arg w s y)
theorem shows_iff {b a w s y} : ShowsAt b a w s y ↔ y = shows b a w s := by
  unfold shows ShowsAt ShowIt; simp only [bind_run, ite_run, ask_run, then_ite, pure_run, then_ok]
  exact pathAnd_iff fun _ _ => if_iff (on_iff fun _ _ => if_iff (pathAnd_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl) (if_iff (pathAnd_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl)
def cliArg (writing : Bool) (arg : V) : M V := do let _ ← lost arg; tryX (shows writing arg) ["ImportError", "ErrorDuringImport"] fun e => exit1 [excObj e]
def CliArg (writing : Bool) (arg : V) (w : World) (s : S) (y : R V) : Prop := Step (Lost arg w s) y fun _ s => Tried (ShowsAt writing arg w s) ["ImportError", "ErrorDuringImport"] y (fun e s => Exit1 [excObj e] w s y) fun v s => y = (.ok v, s)
theorem cliArg_iff {b a w s y} : CliArg b a w s y ↔ y = cliArg b a w s := by
  unfold cliArg; simp only [bind_run, try_else]; exact step_iff (fun _ => lost_iff) fun _ _ => tried_iff (fun _ => shows_iff) (fun _ _ => exit1_iff) fun _ _ => Iff.rfl
def badUsage : X := builtinX "BadUsage" []
def cliRun (args : V) (o : Opts) : M V :=
  if o.start = true then do let _ ← call "browse" [o.port] [(cs "hostname", o.host), (cs "open_browser", .bool o.browser)]; return .none else do
    let l ← listM args
    if l = [] then raise badUsage else eachP (cliArg o.writing) l
def CliRun (args : V) (o : Opts) (w : World) (s : S) (y : R V) : Prop := (o.start = true → On (w.ask "browse" [o.port] s [(cs "hostname", o.host), (cs "open_browser", .bool o.browser)]) y fun _ s => y = (.ok .none, s)) ∧
  (¬o.start = true → IsList args s y fun l => (l = [] → y = (.error (builtinX "BadUsage" []), s)) ∧ (¬l = [] → Every (fun x s z => CliArg o.writing x w s z) y l s))
theorem cliRun_iff {a o w s y} : CliRun a o w s y ↔ y = cliRun a o w s := by
  unfold cliRun; simp only [bind_run, ite_run, ask_run]
  exact if_iff (on_iff fun _ _ => Iff.rfl) (isList_iff fun _ => if_iff Iff.rfl (every_iff (f := cliArg o.writing) (fun x _ _ => cliArg_iff (a := x)) _ _))
def cliOpts (args : V) : List V → Opts → M V
  | [], o => cliRun args o
  | x :: l, o => do
    let (opt, val) ← pair x
    if opt = st "-k" then do let _ ← call "apropos" [val]; return .none else
    if opt = st "-b" then cliOpts args l { o with start := true, browser := true } else
    if opt = st "-p" then cliOpts args l { o with start := true, port := val } else
    if opt = st "-w" then cliOpts args l { o with writing := true } else
    if opt = st "-n" then cliOpts args l { o with start := true, host := val } else cliOpts args l o
/-- The options in their order: -k searches at once and ends; -b asks for the server and a browser, -p and -n for the server at a port or a host, the last one counts; -w asks for files. -/
def CliOpts (args : V) (w : World) (y : R V) : List V → Opts → S → Prop
  | [], o, s => CliRun args o w s y
  | x :: l, o, s => IsPair x s y fun opt val => (opt = .str (cs "-k") → On (w.ask "apropos" [val] s) y fun _ s => y = (.ok .none, s)) ∧ (¬opt = .str (cs "-k") →
    (opt = .str (cs "-b") → CliOpts args w y l { o with start := true, browser := true } s) ∧ (¬opt = .str (cs "-b") → (opt = .str (cs "-p") → CliOpts args w y l { o with start := true, port := val } s) ∧ (¬opt = .str (cs "-p") →
    (opt = .str (cs "-w") → CliOpts args w y l { o with writing := true } s) ∧ (¬opt = .str (cs "-w") → (opt = .str (cs "-n") → CliOpts args w y l { o with start := true, host := val } s) ∧ (¬opt = .str (cs "-n") → CliOpts args w y l o s)))))
theorem cliOpts_iff {a w y} : ∀ l o s, CliOpts a w y l o s ↔ y = cliOpts a l o w s
  | [], _, _ => cliRun_iff
  | x :: l, o, s => by
    unfold CliOpts cliOpts; simp only [bind_run, ite_run, ask_run]
    refine isPair_iff (k := fun p s => if p.1 = st "-k" then Then (w.ask "apropos" [p.2] s) fun _ s => (.ok .none, s) else if p.1 = st "-b" then cliOpts a l { o with start := true, browser := true } w s else
      if p.1 = st "-p" then cliOpts a l { o with start := true, port := p.2 } w s else if p.1 = st "-w" then cliOpts a l { o with writing := true } w s else if p.1 = st "-n" then cliOpts a l { o with start := true, host := p.2 } w s else cliOpts a l o w s) fun _ _ => ?_
    exact if_iff (on_iff fun _ _ => Iff.rfl) (if_iff (cliOpts_iff l _ _) (if_iff (cliOpts_iff l _ _) (if_iff (cliOpts_iff l _ _) (if_iff (cliOpts_iff l _ _) (cliOpts_iff l _ _)))))
def cliMain : M V := do
  let v ← listM (← modA "sys" "argv")
  let (opts, args) ← pair (← call "getopt.getopt" [V.list (v.drop 1), st "bk:n:p:w"])
  cliOpts args (← listM opts) {}
def CliMain (w : World) (s : S) (y : R V) : Prop := OfMod s "sys" "argv" y fun v => IsList v s y fun v => On (w.ask "getopt.getopt" [V.list (v.drop 1), .str (cs "bk:n:p:w")] s) y fun p s => IsPair p s y fun opts args => IsList opts s y fun l =>
  CliOpts args w y l ⟨false, false, false, .int 0, .str (cs "localhost")⟩ s
theorem cliMain_iff {w s y} : CliMain w s y ↔ y = cliMain w s := by
  unfold cliMain; simp only [bind_run, ask_run]; exact ofMod_iff fun _ => isList_iff fun _ => on_iff fun _ _ => isPair_iff fun _ _ => isList_iff fun _ => cliOpts_iff _ _ _
def cli : M V := do let _ ← call "_adjust_cli_sys_path"; tryX cliMain ["GetoptError", "BadUsage"] fun _ => usage
/-- The path first; then the options and the names. Options that are wrong, and no name, give the help text. -/
def CliAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "_adjust_cli_sys_path" [] s) y fun _ s => Tried (CliMain w s) ["GetoptError", "BadUsage"] y (fun _ s => UsageAt w s y) fun v s => y = (.ok v, s)
theorem cli_iff {w s y} : CliAt w s y ↔ y = cli w s := by
  unfold cli; simp only [bind_run, ask_run, try_else]; exact on_iff fun _ _ => tried_iff (fun _ => cliMain_iff) (fun _ _ => usage_iff) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd
