import PyLean.TextLibs.Pyd.ServeWrong

/-! Wrong functions for the laws of Cli.lean, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def IsPathLaw (p : V → M V) : Prop := ∀ x w s, IsPathAt x s (p x w s)
theorem isPath_here : IsPathLaw isPath := fun _ _ _ => isPath_iff.2 rfl
def sepS : S := have_ [("os.sep", st "/"), ("os.curdir", st "."), ("pydoc.__file__", st "/lib/pydoc.py")]
theorem isPath_wrong {p} (x : V) (d : look [] (p x w0 sepS) ≠ look [] (isPath x w0 sepS)) : ¬IsPathLaw p := fun L => law_wrong (At := fun _ s y => IsPathAt x s y) (fun w _ _ => isPath_iff (w := w)) [] w0 sepS d (L x w0 sepS)
/-- Only what begins with the separator is a path. -/
theorem isPath_wrong1 : ¬IsPathLaw (fun x => match x with | .str t => return .bool (t.head? = some 47) | _ => return .bool false) := isPath_wrong (st "a/b") (by decide +kernel)
/-- What is no text is an error. -/
theorem isPath_wrong2 : ¬IsPathLaw (fun x => match x with | .str _ => isPath x | _ => raise (noAttrOf x "find")) := isPath_wrong .none (by decide +kernel)
/-- A separator at the beginning, where find gives 0, does not count. -/
theorem isPath_wrong3 : ¬IsPathLaw (fun x => match x with | .str t => return .bool (47 ∈ t.tail) | _ => return .bool false) := isPath_wrong (st "/a") (by decide +kernel)
def RevisedPathLaw (p : V → V → M V) : Prop := ∀ l a w s, RevisedPathAt l a w s (p l a w s)
theorem revisedPath_here : RevisedPathLaw revisedPath := fun _ _ _ _ => revisedPath_iff.2 rfl
/-- The list 1 is the path that is given, and 2 a new one. -/
def pathNs : List String := ["list 1", "list 2", "sys.path"]
def pathS (l : List String) : S := have_ [("os.sep", st "/"), ("os.curdir", st "."), ("pydoc.__file__", st "/lib/pydoc.py"), ("list 1", V.list (l.map st))]
theorem revisedPath_wrong {p} (l : List String) (w) (d : look pathNs (p (.obj 1) (st "/s/x.py") w (pathS l)) ≠ look pathNs (revisedPath (.obj 1) (st "/s/x.py") w (pathS l))) : ¬RevisedPathLaw p := fun L => law_wrong (fun _ _ _ => revisedPath_iff) pathNs w (pathS l) d (L _ _ w (pathS l))
def pathsW : World := tell [tx "/cwd", tx "/lib", tx "/s", o 2, no, tx "/cwd"]
def thenItems (f : List V → List V) (m : M V) : M V := do let r ← m; if r = .none then return r else (do setItems r (f (← itemsM r)); return r)
/-- The current directory comes last. -/
theorem revisedPath_wrong1 : ¬RevisedPathLaw (fun l a => thenItems (fun l => l.drop 1 ++ l.take 1) (revisedPath l a)) := revisedPath_wrong ["/a", "/s"] pathsW (by decide +kernel)
/-- All entries that are the directory of the script go. -/
theorem revisedPath_wrong2 : ¬RevisedPathLaw (fun l a => thenItems (·.filter (· ≠ st "/s")) (revisedPath l a)) := revisedPath_wrong ["/s", "/a", "/s"] pathsW (by decide +kernel)
/-- The directory of the script goes also when it is that of the library. -/
theorem revisedPath_wrong3 : ¬RevisedPathLaw (fun l a w s => revisedPath l a { w with run := fun c s => if c.fn = cs "os.path.samefile" then (.ok (.bool false), s.attrs) else w.run c s } s) := revisedPath_wrong ["/s"] (tell [tx "/cwd", tx "/lib", tx "/s", o 2, yes, tx "/cwd"]) (by decide +kernel)
/-- A path with a dot gets the current directory too. -/
theorem revisedPath_wrong4 : ¬RevisedPathLaw (fun l a w s => revisedPath l a w { s with attrs := fun n => if n = cs "os.curdir" then some (st "") else s.attrs n }) := revisedPath_wrong ["."] pathsW (by decide +kernel)
/-- The list that is given is changed and given back (no .copy()). -/
theorem revisedPath_wrong5 : ¬RevisedPathLaw (fun g a => do
    let r ← revisedPath g a
    if r = .none then return r else do setItems g (← itemsM r); return g) := revisedPath_wrong ["/a", "/s"] pathsW (by decide +kernel)
/-- The new list is the result, but the one that is given is changed too. -/
theorem revisedPath_wrong6 : ¬RevisedPathLaw (fun g a => do
    let r ← revisedPath g a
    if r = .none then return r else do setItems g (← itemsM r); return r) := revisedPath_wrong ["/a", "/s"] pathsW (by decide +kernel)
def AdjustPathLaw (p : M V) : Prop := ∀ w s, AdjustPathAt w s (p w s)
theorem adjustPath_here : AdjustPathLaw adjustPath := fun _ _ => adjustPath_iff.2 rfl
/-- sys.path is the list 1, and the list 2 is the one that comes from _get_revised_path. -/
def argS (argv : List String) : S := have_ [("sys.path", .obj 1), ("list 1", V.list [st "/a"]), ("list 2", V.list [st "/b", st ""]), ("sys.argv", V.list (argv.map st)), ("os.sep", st "/")]
theorem adjustPath_wrong {p} (l) (w) (d : look pathNs (p w (argS l)) ≠ look pathNs (adjustPath w (argS l))) : ¬AdjustPathLaw p := fun L => law_wrong (fun _ _ _ => adjustPath_iff) pathNs w (argS l) d (L w (argS l))
def askedPath : M V := do let p ← modA "sys" "path"; let a ← nth (← listM (← modA "sys" "argv")) 0 "list"; call "_get_revised_path" [p, a]
/-- The path is not changed. -/
theorem adjustPath_wrong1 : ¬AdjustPathLaw (do let _ ← askedPath; return .none) := adjustPath_wrong ["x"] (tell [o 2]) (by decide +kernel)
/-- None empties the path. -/
theorem adjustPath_wrong2 : ¬AdjustPathLaw (do if (← askedPath) = .none then (do setItems (← modA "sys" "path") []; return .none) else return .none) := adjustPath_wrong ["x"] (tell [ok]) (by decide +kernel)
/-- sys.path becomes the other list (`sys.path = revised_path`), and all who hold the old one keep the old entries. -/
theorem adjustPath_wrong4 : ¬AdjustPathLaw (do let r ← askedPath; if r = .none then return .none else (do set "sys.path" r; return .none)) := adjustPath_wrong ["x"] (tell [o 2]) (by decide +kernel)
/-- Without a name of the program the path stays as it is. -/
theorem adjustPath_wrong3 : ¬AdjustPathLaw (tryX adjustPath ["IndexError"] fun _ => return .none) := adjustPath_wrong [] (tell []) (by decide +kernel)
def CliLaw (p : M V) : Prop := ∀ w s, CliAt w s (p w s)
theorem cli_here : CliLaw cli := fun _ _ => cli_iff.2 rfl
theorem cli_wrong {p} (w) (d : look [] (p w (argS ["d/p.py"])) ≠ look [] (cli w (argS ["d/p.py"]))) : ¬CliLaw p := fun L => law_wrong (fun _ _ _ => cli_iff) [] w (argS ["d/p.py"]) d (L w (argS ["d/p.py"]))
def optW (opts : List (String × String)) (args : List String) (l : List A) : World := tell (ok :: duo (V.list (opts.map fun x => V.list [st x.1, st x.2])) (V.list (args.map st)) :: l)
/-- -p opens a browser too. -/
theorem cli_wrong1 : ¬CliLaw (altered (renamed "browse" fun c => { c with kw := [(cs "hostname", st "localhost"), (cs "open_browser", .bool true)] }) cli) := cli_wrong (optW [("-p", "1")] [] [KE]) (by decide +kernel)
/-- The help is shown as for help(), where an ImportError is printed and no exit follows. -/
theorem cli_wrong2 : ¬CliLaw (altered (renamed "help.help" fun c => { c with kw := [] }) cli) := cli_wrong (optW [] ["a"] [no, no, KE]) (by decide +kernel)
/-- An ImportError goes on. -/
theorem cli_wrong3 : ¬CliLaw (do let _ ← call "_adjust_cli_sys_path"; let v ← call "getopt.getopt" [.nil, st "bk:n:p:w"]; let (_, a) ← pair v; let _ ← eachP (fun a => do let _ ← lost a; shows false a) (← listM a); return .none) := cli_wrong (optW [] ["a"] [no, no, gone]) (by decide +kernel)
/-- Nothing is said of a missing name. -/
theorem cli_wrong4 : ¬CliLaw (do let r ← call "_adjust_cli_sys_path"; tryX cliMain ["BadUsage"] fun _ => return r) := cli_wrong (optW [] [] []) (by decide +kernel)
/-- A wrong option goes on as its error. -/
theorem cli_wrong5 : ¬CliLaw (do let _ ← call "_adjust_cli_sys_path"; tryX cliMain ["BadUsage"] fun _ => usage) := cli_wrong (tell [ok, .error (builtinX "GetoptError" [])]) (by decide +kernel)
/-- With -w a directory is written as one module. -/
theorem cli_wrong6 : ¬CliLaw (altered (renamed "writedocs" fun c => { c with fn := cs "writedoc" }) cli) := cli_wrong (optW [("-w", "")] ["a/"] [no, yes, no, yes, yes, KE]) (by decide +kernel)
/-- The exit for a file that is not there says that all is well. -/
theorem cli_wrong7 : ¬CliLaw (altered (renamed "sys.exit" fun c => { c with args := [.int 0] }) cli) := cli_wrong (optW [] ["a/"] [yes, no, ok, KE]) (by decide +kernel)
def CliHere : Prop := IsPathLaw isPath ∧ RevisedPathLaw revisedPath ∧ AdjustPathLaw adjustPath ∧ CliLaw cli
theorem cliHere : CliHere := ⟨isPath_here, revisedPath_here, adjustPath_here, cli_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
