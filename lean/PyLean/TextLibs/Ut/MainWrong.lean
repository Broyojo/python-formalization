import PyLean.TextLibs.Ut.RunnerWrong
import PyLean.TextLibs.Ut.SuiteWrong
import PyLean.TextLibs.Ut.MainRun

/-! The laws of Lib/unittest/main.py and of `unittest.__dir__` and `__getattr__`, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def mnNs : List String := ["self.module", "self.verbosity", "self.failfast", "self.catchbreak", "self.buffer", "self.progName", "self.warnings", "self.testNamePatterns", "self._discovery_parser", "self._main_parser", "self.exit", "self.tb_locals", "self.durations", "self.defaultTest", "self.testRunner", "self.testLoader",
  "self.testNames", "self.start", "self.pattern", "self.top", "self.test", "self.result", "unittest.IsolatedAsyncioTestCase"]
def mnS (more : List (String × V) := []) : S := have_ (more ++ [("self.module", .none), ("self.progName", st "prog"), ("self._main_parser", .obj 50), ("self._discovery_parser", .obj 51), ("self.tests", .nil), ("self.defaultTest", .none), ("self.testLoader", .obj 52), ("self.testNames", .none), ("self.start", .int 1), ("self.pattern", .int 2),
  ("self.top", .int 3), ("self.test", .obj 53), ("self.exit", .bool true), ("self.testRunner", .obj 54), ("self.tb_locals", .bool false), ("self.durations", .none), ("self.verbosity", .int 1), ("sys.argv", V.list [st "a", st "b"]), ("sys.warnoptions", .nil)])

/-! ### Names -/
def ConvertNameL (p : V → M V) : Prop := Obeys ConvertNameAt p
theorem convertName_law : ConvertNameL convertName := obeys fun _ _ _ _ => convertName_iff
theorem convertName_wrong {p} (n w) (d : look mnNs (p n w ab) ≠ look mnNs (convertName n w ab)) : ¬ConvertNameL p := not_obeys (At := ConvertNameAt) (fun _ _ _ _ => convertName_iff) mnNs n w ab d
/-- A file whose path is absolute or not, and what os.path makes of it -/
def pathW (abs : Bool) (rel : String) : World := by_ [("os.path.isfile", yes), ("os.path.isabs", .ok (.bool abs)), ("os.path.relpath", .ok (st rel)), ("os.path.normpath", .ok (st "a/b.py")), ("os.getcwd", .ok (st "/x"))]
/-- The case of the ending counts. -/
theorem convertName_wrong1 : ¬ConvertNameL (fun n => if n = st "a/b.PY" then do let _ ← call "os.path.isfile" [n]; return n else convertName n) := convertName_wrong (st "a/b.PY") (pathW false "") (by decide +kernel)
/-- What is no file is converted too. -/
theorem convertName_wrong2 : ¬ConvertNameL (fun n => do let _ ← call "os.path.isfile" [n]; dottedName n) := convertName_wrong (st "a/b.py") (by_ [("os.path.isfile", no), ("os.path.normpath", .ok (st "a/b.py"))]) (by decide +kernel)
/-- A file outside of the current directory: `...x` -/
theorem convertName_wrong3 : ¬ConvertNameL (fun n => do let _ ← call "os.path.isfile" [n]; let _ ← call "os.path.isabs" [n]; let r ← call "os.path.relpath" [n, ← call "os.getcwd"]; let _ ← call "os.path.isabs" [r]; dottedName r) :=
  convertName_wrong (st "/y/b.py") (by_ [("os.path.isfile", yes), ("os.path.isabs", .ok (.str [])), ("os.path.relpath", .ok (st "../y/b.py")), ("os.path.normpath", .ok (st "../y/b.py"))]) (by decide +kernel)
/-- The backslash stays. -/
theorem convertName_wrong4 : ¬ConvertNameL (fun n => do let _ ← convertName n; let _ ← fun _ s => (.ok V.none, s); return st "a\\b") := convertName_wrong (st "a\\b.py") (by_ [("os.path.isfile", yes), ("os.path.isabs", no), ("os.path.normpath", .ok (st "a\\b.py"))]) (by decide +kernel)
/-- The ending is asked first. -/
theorem convertName_wrong5 : ¬ConvertNameL (fun n => do if (← endsPy n) = true then convertName n else return n) := convertName_wrong (.int 5) w0 (by decide +kernel)
def ConvertNamesL (names : V) (p : Nat → World → S → Option (R V)) : Prop := LoopFrom (NamesStepAt names) (.start, []) p
theorem convertNames_law : ∀ names, ConvertNamesL names fun n => loopM (namesStep names) n (.start, []) := fun _ => loop_from namesStep_iff _
theorem convertNames_wrong {names} {p : Nat → World → S → Option (R V)} (n w) (d : (seen mnNs (p n w ab)).isSome = true ∧ (seen mnNs (loopM (namesStep names) n (.start, []) w ab)).isSome = true ∧ seen mnNs (p n w ab) ≠ seen mnNs (loopM (namesStep names) n (.start, []) w ab)) :
    ¬ConvertNamesL names p := loop_wrong (p := fun n _ => p n) namesStep_iff mnNs n (.start, []) w ab d
/-- The names are given back as they are. -/
theorem convertNames_wrong1 : ¬ConvertNamesL (V.list [.int 1]) (always (newM 0 (V.list [.int 1]))) := convertNames_wrong 9 w0 (by decide +kernel)
/-- All names are taken from the iterator before the first is converted. -/
theorem convertNames_wrong2 : ¬ConvertNamesL (.obj 1) (always (do let i ← call "iter" [.obj 1]; let a ← call "next" [i]; let b ← call "next" [i]; let _ ← call "next" [i]; let a ← call "_convert_name" [a]; let b ← call "_convert_name" [b]; newM 0 (V.list [a, b]))) := convertNames_wrong 9 (tell [o 3, o 4, .error RT]) (by decide +kernel)
/-- A tuple -/
theorem convertNames_wrong3 : ¬ConvertNamesL (V.list [.int 1]) (always (do return V.list [← call "_convert_name" [.int 1]])) := convertNames_wrong 9 w0 (by decide +kernel)
/-- A name that fails is left out. -/
theorem convertNames_wrong4 : ¬ConvertNamesL (V.list [.int 1]) (always (do let _ ← quiet (call "_convert_name" [.int 1]); newM 0 .nil)) := convertNames_wrong 9 (tell [VE]) (by decide +kernel)
def SelectL (p : V → M V) : Prop := Obeys SelectPatternAt p
theorem selectPattern_law : SelectL selectPattern := obeys fun _ _ _ _ => selectPattern_iff
theorem selectPattern_wrong {p} (v w) (s := ab) (d : look mnNs (p v w s) ≠ look mnNs (selectPattern v w s)) : ¬SelectL p := not_obeys (At := SelectPatternAt) (fun _ _ _ _ => selectPattern_iff) mnNs v w s d
theorem selectPattern_wrong1 : ¬SelectL (fun p => do let t ← oneS p; return .str (cs "*" ++ (t ++ cs "*"))) := selectPattern_wrong (st "a*") w0 (d := by decide +kernel)
/-- `a*`, so that only the beginning counts -/
theorem selectPattern_wrong2 : ¬SelectL (fun p => do if (← hasStar p) = true then return p else return .str ((← oneS p) ++ cs "*")) := selectPattern_wrong (st "a") w0 (d := by decide +kernel)
/-- An empty pattern stays empty. -/
theorem selectPattern_wrong3 : ¬SelectL (fun p => if p = st "" then return p else selectPattern p) := selectPattern_wrong (st "") w0 (d := by decide +kernel)
/-- `'*' + pattern + '*'` -/
theorem selectPattern_wrong4 : ¬SelectL (fun p => do if p = V.list [st "a"] then raise (typeX (cs "can only concatenate str (not \"tuple\") to str")) else selectPattern p) := selectPattern_wrong (V.list [st "a"]) w0 (d := by decide +kernel)
/-- `any(k == '*' for k in pattern)`: a key that is an object is asked for ==, though its hash is another. -/
theorem selectPattern_wrong5 : ¬SelectL (fun p => do if (← (do anyStar (← iterM p) : M Bool)) = true then return p else selectPattern p) := selectPattern_wrong (.dict (V.list [V.list [.obj 1, .int 1]])) (by_ [("==", yes), ("in", no), ("str", .ok (st "x"))]) (d := by decide +kernel)
/-- `'*%s*' % (pattern,)` -/
theorem selectPattern_wrong6 : ¬SelectL (fun p => asWhole (selectPattern p)) := selectPattern_wrong (.obj 7) (by_ [("in", no), ("str", .ok (st "x"))]) (have_ [("%7", V.list [st "q"])]) (d := by decide +kernel)

/-! ### The parsers -/
def ParentL (p : M V) : Prop := Obeys (fun _ : Unit => ParentParserAt) fun _ => p
theorem parent_law : ParentL parentParser := obeys fun _ _ _ _ => parentParser_iff
theorem parent_wrong {p} (s) (d : look mnNs (p w0 s) ≠ look mnNs (parentParser w0 s)) : ¬ParentL p := not_obeys (At := fun _ : Unit => ParentParserAt) (f := fun _ => parentParser) (fun _ _ _ _ => parentParser_iff) mnNs () w0 s d
/-- The options that a parser gets: the parser is obj 9, and what it is asked for obj 8. -/
def optW : World := by_ [("argparse.ArgumentParser", o 9), ("getattr", o 8)]
theorem parent_wrongW {p} (s) (d : look mnNs (p optW s) ≠ look mnNs (parentParser optW s)) : ¬ParentL p := not_obeys (At := fun _ : Unit => ParentParserAt) (f := fun _ => parentParser) (fun _ _ _ _ => parentParser_iff) mnNs () optW s d
/-- The help would be there twice. -/
theorem parent_wrong1 : ¬ParentL (altered (renamed "argparse.ArgumentParser" fun c => { c with kw := [] }) parentParser) := parent_wrongW ab (by decide +kernel)
/-- `-v` is 1. -/
theorem parent_wrong2 : ¬ParentL (altered (renamed "()" fun c => { c with kw := c.kw.map fun x => if x = (cs "const", V.int 2) then (cs "const", .int 1) else x }) parentParser) := parent_wrongW ab (by decide +kernel)
/-- `--durations` without its type -/
theorem parent_wrong3 : ¬ParentL (altered (renamed "()" fun c => { c with kw := c.kw.filter fun x => x ≠ (cs "type", cls "int") }) parentParser) := parent_wrongW ab (by decide +kernel)
/-- `-f` is there although failfast was given. -/
theorem parent_wrong4 : ¬ParentL (do set "self.failfast" .none; parentParser) := parent_wrongW (have_ [("self.failfast", .bool true)]) (by decide +kernel)
/-- testNamePatterns stays None, and argparse makes the list. -/
theorem parent_wrong5 : ¬ParentL (clAfter parentParser [("self.testNamePatterns", .none)]) := parent_wrongW ab (by decide +kernel)
def MainParserL (p : V → M V) : Prop := Obeys MainParserAt p
theorem mainParser_law : MainParserL mainParser := obeys fun _ _ _ _ => mainParser_iff
theorem mainParser_wrong {p} (s) (d : look mnNs (p (.obj 1) optW s) ≠ look mnNs (mainParser (.obj 1) optW s)) : ¬MainParserL p := not_obeys (At := MainParserAt) (fun _ _ _ _ => mainParser_iff) mnNs (.obj 1) optW s d
theorem mainParser_wrong1 : ¬MainParserL (fun _ => altered (renamed "argparse.ArgumentParser" fun c => { c with kw := [] }) (mainParser (.obj 1))) := mainParser_wrong (mnS) (by decide +kernel)
/-- One name at most -/
theorem mainParser_wrong2 : ¬MainParserL (fun p => altered (renamed "()" fun c => { c with kw := c.kw.map fun x => if x.1 = cs "nargs" then (x.1, st "?") else x }) (mainParser p)) := mainParser_wrong (mnS) (by decide +kernel)
/-- argparse's own help is printed. -/
theorem mainParser_wrong3 : ¬MainParserL (fun a => do let p ← childParser a; let _ ← setV p "prog" (← orClass "self.progName" .none); giveOpts p [testsArg]; return p) := mainParser_wrong (mnS) (by decide +kernel)
def DiscoveryParserL (p : V → M V) : Prop := Obeys DiscoveryParserAt p
theorem discoveryParser_law : DiscoveryParserL discoveryParser := obeys fun _ _ _ _ => discoveryParser_iff
theorem discoveryParser_wrong {p} (s) (d : look mnNs (p (.obj 1) optW s) ≠ look mnNs (discoveryParser (.obj 1) optW s)) : ¬DiscoveryParserL p := not_obeys (At := DiscoveryParserAt) (fun _ _ _ _ => discoveryParser_iff) mnNs (.obj 1) optW s d
/-- The name of the program without ` discover` -/
theorem discoveryParser_wrong1 : ¬DiscoveryParserL (fun a => do let p ← childParser a; let _ ← setV p "prog" (← orClass "self.progName" .none); let _ ← setV p "epilog" (st epilog); giveOpts p discoverArgs; return p) := discoveryParser_wrong (mnS) (by decide +kernel)
/-- The arguments by place have the default None, which would take the place of the options. -/
theorem discoveryParser_wrong2 : ¬DiscoveryParserL (fun a => altered (renamed "()" fun c => { c with kw := c.kw.filter fun x => x.1 ≠ cs "default" }) (discoveryParser a)) := discoveryParser_wrong (mnS) (by decide +kernel)
/-- `pattern` before `start` -/
theorem discoveryParser_wrong3 : ¬DiscoveryParserL (fun a => altered (renamed "()" fun c => { c with args := c.args.map fun x => if x = st "start" then st "pattern" else if x = st "pattern" then st "start" else x }) (discoveryParser a)) := discoveryParser_wrong (mnS) (by decide +kernel)
/-- `'%s discover' % (self.progName,)` -/
theorem discoveryParser_wrong4 : ¬DiscoveryParserL (fun a => asWhole (discoveryParser a)) := discoveryParser_wrong (mnS [("self.progName", .obj 7), ("%7", V.list [st "q"])]) (by decide +kernel)
def InitParsersL (p : M V) : Prop := Obeys (fun _ : Unit => InitParsersAt) fun _ => p
theorem initParsers_law : InitParsersL initParsers := obeys fun _ _ _ _ => initParsers_iff
theorem initParsers_wrong {p} (d : look mnNs (p (tell [o 1, o 2, o 3]) ab) ≠ look mnNs (initParsers (tell [o 1, o 2, o 3]) ab)) : ¬InitParsersL p := not_obeys (At := fun _ : Unit => InitParsersAt) (f := fun _ => initParsers) (fun _ _ _ _ => initParsers_iff) mnNs () _ ab d
/-- Each parser has a parent of its own: the second call finds the options taken. -/
theorem initParsers_wrong1 : ¬InitParsersL (do set "self._main_parser" (← call "self._getMainArgParser" [← call "self._getParentArgParser"]); set "self._discovery_parser" (← call "self._getDiscoveryArgParser" [← call "self._getParentArgParser"]); return .none) := initParsers_wrong (by decide +kernel)
/-- The two are changed for each other. -/
theorem initParsers_wrong2 : ¬InitParsersL (do let p ← call "self._getParentArgParser"; set "self._discovery_parser" (← call "self._getMainArgParser" [p]); set "self._main_parser" (← call "self._getDiscoveryArgParser" [p]); return .none) := initParsers_wrong (by decide +kernel)
/-- The parser for discovery hangs on the main one. -/
theorem initParsers_wrong3 : ¬InitParsersL (do let p ← call "self._getParentArgParser"; let m ← call "self._getMainArgParser" [p]; set "self._main_parser" m; set "self._discovery_parser" (← call "self._getDiscoveryArgParser" [m]); return .none) := initParsers_wrong (by decide +kernel)
abbrev HelpArgs := T × List V × Names
def PrintHelpL (p : HelpArgs → M V) : Prop := Obeys (fun a => PrintHelpAt a.1 a.2) p
theorem printHelp_law : PrintHelpL fun a => printHelp a.1 a.2 := obeys fun _ _ _ _ => printHelp_iff
theorem printHelp_wrong {p} (a s) (d : look mnNs (p (C1, a) optW s) ≠ look mnNs (printHelp C1 a optW s)) : ¬PrintHelpL p := not_obeys (f := fun a : HelpArgs => printHelp a.1 a.2) (fun _ _ _ _ => printHelp_iff) mnNs _ _ s d
/-- The help of the discovery is not told. -/
theorem printHelp_wrong1 : ¬PrintHelpL (fun a => do if (← orClass "self.module" .none) = .none then do helpOf a.1 mainExamples; return .none else printHelp a.1 a.2) := printHelp_wrong ([], []) (mnS) (by decide +kernel)
/-- The examples of the other form -/
theorem printHelp_wrong2 : ¬PrintHelpL (fun a => do helpOf a.1 mainExamples; if (← orClass "self.module" .none) = .none then do let _ ← meth (← orClass "self._discovery_parser" .none) "print_help"; return .none else return .none) := printHelp_wrong ([], []) (mnS [("self.module", .obj 5)]) (by decide +kernel)
/-- The file that argparse gives is used. -/
theorem printHelp_wrong3 : ¬PrintHelpL (fun a => altered (renamed "print" fun c => { c with kw := (a.2.1.head?.map fun f => (cs "file", f)).toList }) (printHelp a.1 a.2)) := printHelp_wrong ([.obj 7], []) (mnS) (by decide +kernel)
/-- Without the name of the program -/
theorem printHelp_wrong4 : ¬PrintHelpL (fun a => do let n ← orClass "self.progName" .none; set "self.progName" (st "python -m unittest"); let r ← printHelp a.1 a.2; set "self.progName" n; return r) := printHelp_wrong ([], []) (mnS) (by decide +kernel)

/-! ### The object, the arguments, the discovery, the tests -/
def ProgL (p : ProgArgs → M V) : Prop := Obeys ProgAt p
theorem prog_law : ProgL prog := obeys fun _ _ _ _ => prog_iff
theorem prog_wrong {p} (a w) (s := mnS) (d : look mnNs (p a w s) ≠ look mnNs (prog a w s)) : ¬ProgL p := not_obeys (At := ProgAt) (fun _ _ _ _ => prog_iff) mnNs a w s d
/-- The module None is `__main__` too: then nothing would be discovered. -/
theorem prog_wrong1 : ¬ProgL (fun a => prog { a with module := if a.module = some .none then none else a.module }) := prog_wrong { module := some .none } w0 (d := by decide +kernel)
/-- `__import__('a.b')` is taken for a.b. -/
theorem prog_wrong2 : ¬ProgL (fun a => prog { a with module := a.module.map fun m => match m with | .str t => .str (t.takeWhile (· ≠ 46)) | m => m }) := prog_wrong { module := some (st "a.b") } (by_ [("isinstance", yes)]) (d := by decide +kernel)
/-- Other defaults: no exit, verbosity 2 -/
theorem prog_wrong3 : ¬ProgL (fun a => prog { a with exit := some (dflt a.exit (.bool false)) }) := prog_wrong {} w0 (d := by decide +kernel)
theorem prog_wrong4 : ¬ProgL (fun a => prog { a with verbosity := some (dflt a.verbosity (.int 2)) }) := prog_wrong {} w0 (d := by decide +kernel)
/-- The warnings are 'default' although -W was given. -/
theorem prog_wrong5 : ¬ProgL (fun a => do let l ← sysM "warnoptions"; set "sys.warnoptions" .nil; let r ← prog a; set "sys.warnoptions" l; return r) := prog_wrong {} w0 (mnS [("sys.warnoptions", V.list [st "error"])]) (d := by decide +kernel)
/-- The arguments without the name of the program -/
theorem prog_wrong6 : ¬ProgL (fun a => altered (renamed "self.parseArgs" fun c => { c with args := [st "b"] }) (prog a)) := prog_wrong {} w0 (d := by decide +kernel)
/-- An argv that is given is not looked at. -/
theorem prog_wrong7 : ¬ProgL (fun a => prog { a with argv := none }) := prog_wrong { argv := some (V.list [st "z"]) } w0 (d := by decide +kernel)
/-- `if type(module) is str`: a module of a subclass of str is kept as it is. -/
theorem prog_wrong8 : ¬ProgL (fun a => altered (fun c => c) (match a.module with | some (.obj n) => (fun w s => prog a { w with run := fun c s => if c = ⟨cs "isinstance", [.obj n, cls "str"], []⟩ then (no, s.attrs) else w.run c s } s) | _ => prog a)) := prog_wrong { module := some (.obj 7) } (by_ [("isinstance", yes), ("getattr", o 8), ("()", .ok (V.list [st "a", st "b"]))]) (d := by decide +kernel)
/-- What is asked for is obj 8. -/
def askW : World := by_ [("getattr", o 8)]
def ParseArgsL (p : T × V → M V) : Prop := Obeys (fun a => ParseArgsAt a.1 a.2) p
theorem parseArgs_law : ParseArgsL fun a => parseArgsU a.1 a.2 := obeys fun _ _ _ _ => parseArgsU_iff
theorem parseArgs_wrong {p} (l : List String) (s) (w := askW) (d : look mnNs (p (C1, V.list (l.map st)) w s) ≠ look mnNs (parseArgsU C1 (V.list (l.map st)) w s)) : ¬ParseArgsL p := not_obeys (f := fun a : T × V => parseArgsU a.1 a.2) (fun _ _ _ _ => parseArgsU_iff) mnNs _ w s d
/-- `discover` with a big letter is a name. -/
theorem parseArgs_wrong1 : ¬ParseArgsL (fun a => if a.2 = V.list [st "p", st "Discover"] then do let _ ← call "self._initArgParsers"; mainParse a.1 a.2; if (← truthM (← sf a.1 "tests")) = true then chooseNames a.1 else do let _ ← call "self._do_discovery" [← newM 0 .nil]; return .none else parseArgsU a.1 a.2) :=
  parseArgs_wrong ["p", "Discover"] (mnS) (d := by decide +kernel)
/-- The word discover is handed on. -/
theorem parseArgs_wrong2 : ¬ParseArgsL (fun a => altered (renamed "self._do_discovery" fun c => { c with args := [V.list [st "discover", st "x"]] }) (parseArgsU a.1 a.2)) := parseArgs_wrong ["p", "discover", "x"] (mnS) (d := by decide +kernel)
/-- With a module too -/
theorem parseArgs_wrong3 : ¬ParseArgsL (fun a => do let m ← orClass "self.module" .none; set "self.module" .none; let r ← parseArgsU a.1 a.2; set "self.module" m; return r) := parseArgs_wrong ["p", "discover"] (mnS [("self.module", .obj 5)]) (d := by decide +kernel)
/-- Without tests nothing is discovered. -/
theorem parseArgs_wrong4 : ¬ParseArgsL (fun a => do let _ ← call "self._initArgParsers"; mainParse a.1 a.2; chooseNames a.1) := parseArgs_wrong ["p"] (mnS) (d := by decide +kernel)
/-- defaultTest comes before the tests of the command line. -/
theorem parseArgs_wrong5 : ¬ParseArgsL (fun a => do let t ← sf a.1 "tests"; set "self.tests" .nil; let r ← parseArgsU a.1 a.2; set "self.tests" t; return r) := parseArgs_wrong ["p", "a"] (mnS [("self.module", .obj 5), ("self.tests", V.list [st "a"]), ("self.defaultTest", st "d")]) (d := by decide +kernel)
/-- A defaultTest that is a text is a list of its letters. -/
theorem parseArgs_wrong6 : ¬ParseArgsL (fun a => clAfter (parseArgsU a.1 a.2) [("self.testNames", V.list [st "a", st "b"])]) := parseArgs_wrong ["p"] (mnS [("self.module", .obj 5), ("self.defaultTest", st "ab")]) (d := by decide +kernel)
/-- `if type(self.defaultTest) is str`: a name of a subclass of str is taken letter by letter. -/
theorem parseArgs_wrong7 : ¬ParseArgsL (fun a w s => parseArgsU a.1 a.2 { w with run := fun c s => if c.fn = cs "isinstance" then (no, s.attrs) else w.run c s } s) := parseArgs_wrong ["p"] (mnS [("self.module", .obj 5), ("self.defaultTest", .obj 7)]) (by_ [("getattr", o 8), ("isinstance", yes), ("iter", .ok (V.list [st "a"]))]) (d := by decide +kernel)
def DoDiscoveryL (p : V × Option V → M V) : Prop := Obeys DoDiscoveryAt p
theorem doDiscovery_law : DoDiscoveryL doDiscovery := obeys fun _ _ _ _ => doDiscovery_iff
theorem doDiscovery_wrong {p} (a s) (d : look mnNs (p a askW s) ≠ look mnNs (doDiscovery a askW s)) : ¬DoDiscoveryL p := not_obeys (At := DoDiscoveryAt) (fun _ _ _ _ => doDiscovery_iff) mnNs a askW s d
/-- Another pattern -/
theorem doDiscovery_wrong1 : ¬DoDiscoveryL (fun a => clAfter (doDiscovery a) [("self.pattern", st "test_*.py")]) := doDiscovery_wrong (.nil, none) (mnS) (d := by decide +kernel)
/-- The defaults come behind the arguments: `discover -s tests` begins in '.'. -/
theorem doDiscovery_wrong2 : ¬DoDiscoveryL (fun a => do let _ ← meth (← orClass "self._discovery_parser" .none) "parse_args" [a.1, me]; doDiscovery (.none, a.2)) :=
  not_obeys (At := DoDiscoveryAt) (fun _ _ _ _ => doDiscovery_iff) mnNs (.nil, none) ⟨fun c s => (o 8, if c.fn = cs "()" then fun n => if n = cs "self.start" then some (st "tests") else s.attrs n else s.attrs), fun _ _ => ([], none)⟩ mnS (d := by decide +kernel)
/-- The class Loader is dropped. -/
theorem doDiscovery_wrong3 : ¬DoDiscoveryL (fun a => doDiscovery (a.1, none)) := doDiscovery_wrong (.nil, some (.obj 7)) (mnS) (d := by decide +kernel)
/-- An empty list of arguments is taken for None. -/
theorem doDiscovery_wrong4 : ¬DoDiscoveryL (fun a => if a.1 = .nil then doDiscovery (.none, a.2) else doDiscovery a) := doDiscovery_wrong (.nil, none) (mnS) (d := by decide +kernel)
abbrev TestsArgs := T × Option V × Option V
def CreateTestsL (p : TestsArgs → M V) : Prop := Obeys CreateTestsAt p
theorem createTests_law : CreateTestsL createTests := obeys fun _ _ _ _ => createTests_iff
theorem createTests_wrong {p} (a : Option V × Option V) (s) (d : look mnNs (p (C1, a) askW s) ≠ look mnNs (createTests (C1, a) askW s)) : ¬CreateTestsL p := not_obeys (At := CreateTestsAt) (fun _ _ _ _ => createTests_iff) mnNs _ askW s d
/-- The patterns of -k are not handed to the loader. -/
theorem createTests_wrong1 : ¬CreateTestsL (fun a => makeTests a.1 (dflt a.2.1 (.bool false)) (dflt a.2.2 .none)) := createTests_wrong (none, none) (mnS [("self.testNamePatterns", V.list [st "*a*"])]) (d := by decide +kernel)
/-- The class Loader is not used. -/
theorem createTests_wrong2 : ¬CreateTestsL (fun a => createTests (a.1, a.2.1, none)) := createTests_wrong (some (.bool true), some (.obj 7)) (mnS) (d := by decide +kernel)
/-- The names are looked for without the module. -/
theorem createTests_wrong3 : ¬CreateTestsL (fun a => altered (renamed "()" fun c => { c with args := c.args.take 2 }) (createTests a)) := createTests_wrong (none, none) (mnS [("self.testNames", V.list [st "a"]), ("self.module", .obj 5)]) (d := by decide +kernel)
/-- Another default: discovery -/
theorem createTests_wrong4 : ¬CreateTestsL (fun a => createTests (a.1, some (dflt a.2.1 (.bool true)), a.2.2)) := createTests_wrong (none, none) (mnS) (d := by decide +kernel)
/-- An empty tuple of names is taken for None. -/
theorem createTests_wrong5 : ¬CreateTestsL (fun a => do (if (← sf a.1 "testNames") = .nil then set "self.testNames" .none else return () : M Unit); createTests a) := createTests_wrong (none, none) (mnS [("self.testNames", .nil)]) (d := by decide +kernel)

/-! ### The run -/
def RunTestsL (p : T → M V) : Prop := Obeys RunTestsAt p
theorem runTests_law : RunTestsL runTests := obeys fun _ _ _ _ => runTests_iff
theorem runTests_wrong {p} (w s) (d : look mnNs (p C1 w s) ≠ look mnNs (runTests C1 w s)) : ¬RunTestsL p := not_obeys (At := RunTestsAt) (fun _ _ _ _ => runTests_iff) mnNs C1 w s d
/-- A runner that is an object or a class; how the run ended, how many tests ran, and what was skipped. The runner is obj 54. -/
def endW (isType : Bool) (good : A) (n : Int) (skips : List V) : World := ⟨fun c s => if c.fn = cs "()" then (if c.kw ≠ [] then o 56 else if c.args.length = 2 then o 55 else good, s.attrs) else
  (rnW [("testsRun", .ok (.int n)), ("skipped", .ok (V.list skips))] [("isinstance", .ok (.bool isType))]).run c s, fun _ _ => ([], none)⟩
/-- A run without tests is a success, as before 3.12. -/
theorem runTests_wrong1 : ¬RunTestsL (fun c => tryX (runTests c) ["SystemExit"] fun e => raise (if e = exitX 5 then exitX 0 else e)) := runTests_wrong (endW false yes 0 []) (mnS) (by decide +kernel)
/-- When all were skipped the code is 5 as well. -/
theorem runTests_wrong2 : ¬RunTestsL (fun c => tryX (runTests c) ["SystemExit"] fun e => raise (if e = exitX 0 then exitX 5 else e)) := runTests_wrong (endW false yes 0 [.int 1]) (mnS) (by decide +kernel)
/-- A failure has the code 0. -/
theorem runTests_wrong3 : ¬RunTestsL (fun c => tryX (runTests c) ["SystemExit"] fun e => raise (if e = exitX 1 then exitX 0 else e)) := runTests_wrong (endW false no 1 []) (mnS) (by decide +kernel)
/-- exit=False is not looked at. -/
theorem runTests_wrong4 : ¬RunTestsL (fun c => do let _ ← runTests c; raise (exitX 0)) := runTests_wrong (endW false yes 1 []) (mnS [("self.exit", .bool false)]) (by decide +kernel)
/-- Ctrl-C is caught always. -/
theorem runTests_wrong5 : ¬RunTestsL (fun c => do let _ ← call "installHandler"; pickRunner c) := runTests_wrong (endW false yes 1 []) (mnS) (by decide +kernel)
/-- A TypeError of the runner goes on: old runners do not know tb_locals. -/
theorem runTests_wrong6 : ¬RunTestsL (fun c => do let _ ← call "isinstance" [← sf c "testRunner", cls "type"]; runWith c (← runnerWith c (moreArgs c))) := runTests_wrong (tell [yes, .error TE]) (mnS) (by decide +kernel)
/-- A runner that is no class is called too. -/
theorem runTests_wrong7 : ¬RunTestsL (fun c => altered (renamed "isinstance" fun c => { c with args := c.args.take 1 }) (runTests c)) := runTests_wrong (endW false yes 1 []) (mnS) (by decide +kernel)
/-- The flag buffer is not handed on. -/
theorem runTests_wrong8 : ¬RunTestsL (fun c => altered (renamed "()" fun c => { c with kw := c.kw.filter fun x => x.1 ≠ cs "buffer" }) (runTests c)) := runTests_wrong (endW true yes 1 []) (mnS) (by decide +kernel)
/-- The result is not kept. -/
theorem runTests_wrong9 : ¬RunTestsL (fun c => tryX (runTests c) ["SystemExit"] fun e => do set "self.result" .none; raise e) := runTests_wrong (endW false yes 1 []) (mnS) (by decide +kernel)

/-! ### The package -/
def PackageDirL (p : List T → List T) : Prop := ∀ names, names.Nodup → PackageDirAt names (p names)
theorem packageDir_holds : PackageDirL packageDir := fun _ h => packageDir_law h
/-- The names as they are: the lazy one is missing. -/
theorem packageDir_wrong1 : ¬PackageDirL id := fun h => absurd ((h [] (by decide)).2 (cs "IsolatedAsyncioTestCase")) (by decide)
/-- The name is put behind the others although it is there. -/
theorem packageDir_wrong2 : ¬PackageDirL (fun l => l ++ [lazyName]) := fun h => absurd (h [lazyName] (by decide)).1 (by decide)
/-- Only the public names -/
theorem packageDir_wrong3 : ¬PackageDirL (fun l => packageDir (l.filter fun t => t.head? ≠ some 95)) := fun h => absurd ((h [cs "__name__"] (by decide)).2 (cs "__name__")) (by decide)
def PackageAttrL (p : V → M V) : Prop := Obeys PackageAttrAt p
theorem packageAttr_law : PackageAttrL packageAttr := obeys fun _ _ _ _ => packageAttr_iff
theorem packageAttr_wrong {p} (n w) (d : look mnNs (p n w ab) ≠ look mnNs (packageAttr n w ab)) : ¬PackageAttrL p := not_obeys (At := PackageAttrAt) (fun _ _ _ _ => packageAttr_iff) mnNs n w ab d
/-- The class is not kept: each access imports again. -/
theorem packageAttr_wrong1 : ¬PackageAttrL (fun n => if n = .str lazyName then call "from .async_case import IsolatedAsyncioTestCase" else packageAttr n) := packageAttr_wrong (.str lazyName) (tell [o 1]) (by decide +kernel)
/-- The name without quotes -/
theorem packageAttr_wrong2 : ¬PackageAttrL (fun n => if n = st "x" then raise (builtinX "AttributeError" [] (cs "module 'unittest' has no attribute x")) else packageAttr n) := packageAttr_wrong (st "x") w0 (by decide +kernel)
/-- An error of the import is an AttributeError. -/
theorem packageAttr_wrong3 : ¬PackageAttrL (fun n => tryX (packageAttr n) ["Exception"] fun _ => raise (builtinX "AttributeError" [] (cs "module 'unittest' has no attribute " ++ quoted lazyName))) := packageAttr_wrong (.str lazyName) (tell [VE]) (by decide +kernel)

/-! ### What the entries say -/
def MainNamesHere : Prop := ConvertNameL convertName ∧ (∀ names, ConvertNamesL names fun n => loopM (namesStep names) n (.start, [])) ∧ SelectL selectPattern
theorem mainNamesHere : MainNamesHere := ⟨convertName_law, convertNames_law, selectPattern_law⟩
def MainParsersHere : Prop := InitParsersL initParsers ∧ ParentL parentParser ∧ MainParserL mainParser ∧ DiscoveryParserL discoveryParser ∧ PrintHelpL fun a => printHelp a.1 a.2
theorem mainParsersHere : MainParsersHere := ⟨initParsers_law, parent_law, mainParser_law, discoveryParser_law, printHelp_law⟩
def MainArgsHere : Prop := ProgL prog ∧ (ParseArgsL fun a => parseArgsU a.1 a.2) ∧ DoDiscoveryL doDiscovery ∧ CreateTestsL createTests
theorem mainArgsHere : MainArgsHere := ⟨prog_law, parseArgs_law, doDiscovery_law, createTests_law⟩
def MainRunHere : Prop := RunTestsL runTests
theorem mainRunHere : MainRunHere := runTests_law
def PackageHere : Prop := PackageDirL packageDir ∧ (∀ names a b, PackageDirAt names a → PackageDirAt names b → a.Perm b) ∧ PackageAttrL packageAttr
theorem packageHere : PackageHere := ⟨packageDir_holds, fun _ _ _ => packageDir_one, packageAttr_law⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
