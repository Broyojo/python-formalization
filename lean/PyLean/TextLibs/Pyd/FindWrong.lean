import PyLean.TextLibs.Pyd.Find
import PyLean.TextLibs.Pyd.KindsWrong

/-! Wrong functions for the laws of Find.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def IsPackageLaw (p : V → M V) : Prop := ∀ o w s, IsPackageAt o w s (p o w s)
theorem isPackage_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (isPackage (.obj 1) w ab)) : ¬IsPackageLaw p := fun L => off [] (isPackage_iff.1 (L _ w ab)) d
/-- Every directory is a package. -/
theorem isPackage_wrong1 : ¬IsPackageLaw (fun p => do let _ ← isPackage p; return .bool (← call "os.path.isdir" [p]).truth) := isPackage_wrong (tell [ok, no]) (by decide +kernel)
/-- `__init__.pyc` is not looked for. -/
theorem isPackage_wrong2 : ¬IsPackageLaw (fun p => do
    let _ ← call "warnings.warn" [st "The pydoc.ispackage() function is deprecated", .meth (cs "DeprecationWarning")] [(cs "stacklevel", .int 2)]; if (← call "os.path.isdir" [p]).truth = true then initIn p [".py"] else return .bool false) := isPackage_wrong (tell [ok, yes]) (by decide +kernel)
/-- There is no warning. -/
theorem isPackage_wrong3 : ¬IsPackageLaw (fun p => do if (← call "os.path.isdir" [p]).truth = true then initIn p [".py", ".pyc"] else return .bool false) := isPackage_wrong (tell []) (by decide +kernel)
def SourceSynopsisLaw (p : V → M V) : Prop := ∀ o w s, SourceSynopsisAt o w s (p o w s)
theorem sourceSynopsis_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (sourceSynopsis (.obj 1) w ab)) : ¬SourceSynopsisLaw p := fun L => off [] (sourceSynopsis_iff.1 (L _ w ab)) d
def toks (l : List (String × String)) (last : V := .none) : A := .ok (V.list [V.list (l.map fun x => V.list [tok x.1, st x.2]), last])
/-- A value that is no text is written as by str. -/
theorem sourceSynopsis_wrong1 : ¬SourceSynopsisLaw (fun f => do let r ← sourceSynopsis f; if r = .none then return st "3" else return r) := sourceSynopsis_wrong (tell [o 2, toks [("STRING", "3"), ("NEWLINE", "")], o 3, ok, ok, .ok (.int 3)]) (by decide +kernel)
/-- The whole docstring is given. -/
theorem sourceSynopsis_wrong2 : ¬SourceSynopsisLaw (fun f => tryX (do
    let _ ← call "tokenize.generate_tokens" [← readP f "readline"]; let c ← call "warnings.catch_warnings"; let _ ← call "__enter__" [c]; let _ ← call "warnings.simplefilter" [st "ignore", .meth (cs "SyntaxWarning")]
    let d ← call "ast.literal_eval" [st "x"]; let _ ← call "__exit__" [c, .none]; return d) ["SyntaxError"] fun _ => return .none) := sourceSynopsis_wrong (tell [o 2, toks [("STRING", "x"), ("NEWLINE", "")], o 3, ok, ok, tx "a\nb"]) (by decide +kernel)
def SE : X := builtinX "SyntaxError" []
/-- A SyntaxError of the tokenizer goes on. -/
theorem sourceSynopsis_wrong3 : ¬SourceSynopsisLaw (fun f => do let (l, last) ← pair (← call "tokenize.generate_tokens" [← readP f "readline"]); tokensGo last (← listM l) []) := sourceSynopsis_wrong (tell [o 2, toks [] (excObj SE)]) (by decide +kernel)
/-- The warnings are not switched off. -/
theorem sourceSynopsis_wrong4 : ¬SourceSynopsisLaw (fun f => altered (renamed "warnings.simplefilter" fun c => { c with args := [st "default", .meth (cs "SyntaxWarning")] }) (sourceSynopsis f)) := sourceSynopsis_wrong (tell [o 2, toks [("STRING", "x"), ("NEWLINE", "")]]) (by decide +kernel)
def SynopsisLaw (p : V → Option V → M V) : Prop := ∀ f a c w s, Arg a (.meth (cs "synopsis.cache")) c → SynopsisAt f c w s (p f a w s)
def suffixes : S := have_ [("importlib.machinery.BYTECODE_SUFFIXES", V.list [st ".pyc"]), ("importlib.machinery.EXTENSION_SUFFIXES", V.list [st ".so"])]
theorem synopsis_wrong {p} (f a) (w) (d : look [] (p f a w suffixes) ≠ look [] (synopsisA f a w suffixes)) : ¬SynopsisLaw p := fun L => off [] (synopsis_iff.1 (L f a _ w suffixes (arg_iff.2 rfl))) d
def twoV (a b : V) : A := .ok (V.list [a, b])
def tn_ (n : Int) : A := .ok (.int n)
def OSE : A := .error (builtinX "OSError" [])
/-- What is kept is always given. -/
theorem synopsis_wrong1 : ¬SynopsisLaw (fun f a => do let _ ← readP (← call "os.stat" [f]) "st_mtime"; let (_, r) ← pair (← call "cache.get" [dflt a (.meth (cs "synopsis.cache")), f, V.list [.none, .none]]); return r) := synopsis_wrong (st "m.py") none (tell [o 1, tn_ 5, twoV (.int 4) (st "old")]) (by decide +kernel)
/-- A file with the same time is read again. -/
theorem synopsis_wrong2 : ¬SynopsisLaw (fun f a => do let r ← synopsisA f a; let _ ← call "tokenize.open" [f]; return r) := synopsis_wrong (st "m.py") none (tell [o 1, tn_ 5, twoV (.int 5) (st "old")]) (by decide +kernel)
/-- Each call has its own cache. -/
theorem synopsis_wrong3 : ¬SynopsisLaw (fun f a => synopsis f (dflt a (.dict .nil))) := synopsis_wrong (st "m.py") none (tell [o 1, tn_ 5, twoV .none .none, OSE]) (by decide +kernel)
/-- A file that cannot be opened is kept as one without a line. -/
theorem synopsis_wrong4 : ¬SynopsisLaw (fun f a => do let r ← synopsisA f a; let _ ← call "setitem" [dflt a (.meth (cs "synopsis.cache")), f, V.list [.int 5, r]]; return r) := synopsis_wrong (st "m.py") none (tell [o 1, tn_ 5, twoV .none .none, OSE]) (by decide +kernel)
/-- The module stays in sys.modules. -/
theorem synopsis_wrong5 : ¬SynopsisLaw (fun f a => altered (renamed "del sys.modules" fun c => { c with fn := cs "sys.modules[]" }) (synopsisA f a)) := synopsis_wrong (st "m.so") none (tell [o 1, tn_ 5, twoV .none .none, o 2, o 3, o 4]) (by decide +kernel)

def ImportErrLaw (p : V → V → M V) : Prop := ∀ f i w s, ImportErrAt f i w s (p f i w s)
def edNs : List String := ["self.exc", "self.value", "self.tb", "self.filename"]
theorem importErr_wrong {p} (i w) (d : look edNs (p (st "f") i w ab) ≠ look edNs (importErr (st "f") i w ab)) : ¬ImportErrLaw p := fun L => off edNs (importErr_iff.1 (L _ i w ab)) d
/-- The traceback is not kept. -/
theorem importErr_wrong1 : ¬ImportErrLaw (fun f i => clAfter (importErr f i) [("self.tb", .none)]) := importErr_wrong (excObj SE) w0 (by decide +kernel)
/-- The filename is not kept. -/
theorem importErr_wrong2 : ¬ImportErrLaw (fun _ i => importErr .none i) := importErr_wrong (excObj SE) w0 (by decide +kernel)
/-- There is no warning for a tuple. -/
theorem importErr_wrong3 : ¬ImportErrLaw (fun f i => match tupleOf i with | some [a, b, c] => clAfter (return .none) [("self.exc", a), ("self.value", b), ("self.tb", c), ("self.filename", f)] | _ => importErr f i) := importErr_wrong (tupleV [.obj 1, .obj 2, .obj 3]) w0 (by decide +kernel)
/-- Any value is taken for an exception. -/
theorem importErr_wrong4 : ¬ImportErrLaw (fun f i => if i = .none then return .none else importErr f i) := importErr_wrong .none w0 (by decide +kernel)
def ImportErrStrLaw (p : M V) : Prop := ∀ w s, ImportErrStrAt w s (p w s)
def edS (exc : V := .meth (cs "KeyError")) : S := have_ [("self.exc", exc), ("self.value", st "v"), ("self.tb", .none), ("self.filename", st "f")]
theorem importErrStr_wrong {p} (w s) (d : look [] (p w s) ≠ look [] (importErrStr w s)) : ¬ImportErrStrLaw p := fun L => off [] (importErrStr_iff.1 (L w s)) d
/-- The class is written as by repr. -/
theorem importErrStr_wrong1 : ¬ImportErrStrLaw (do return .str (cs "problem in f - <class 'KeyError'>: v")) := importErrStr_wrong w0 (edS) (by decide +kernel)
/-- The filename is left out. -/
theorem importErrStr_wrong2 : ¬ImportErrStrLaw (do match ← importErrStr with | .str t => return .str (t.drop 16) | v => return v) := importErrStr_wrong w0 (edS) (by decide +kernel)
/-- Without a class there is no name. -/
theorem importErrStr_wrong3 : ¬ImportErrStrLaw (tryX importErrStr ["AttributeError"] fun _ => return st "") := importErrStr_wrong w0 (edS .none) (by decide +kernel)

def ImportFileLaw (p : V → M V) : Prop := ∀ f w s, ImportFileAt f w s (p f w s)
def magicS : S := have_ [("importlib.util.MAGIC_NUMBER", V.list [.meth (cs "bytes"), st "abcd"])]
theorem importFile_wrong {p} (w) (d : look [] (p (st "f") w magicS) ≠ look [] (importFile (st "f") w magicS)) : ¬ImportFileLaw p := fun L => off [] (importFile_iff.1 (L _ w magicS)) d
/-- Two bytes are read. -/
theorem importFile_wrong1 : ¬ImportFileLaw (fun p => altered (renamed "read" fun c => { c with args := c.args.take 1 ++ [.int 2] }) (importFile p)) := importFile_wrong (tell [o 1, o 1]) (by decide +kernel)
def RTE : A := .error (builtinX "RuntimeError" [])
def EDI : A := .ok (excObj (builtinX "ErrorDuringImport" []))
/-- The exception of the module goes on as it is. -/
theorem importFile_wrong2 : ¬ImportFileLaw (fun p => do
    let file ← call "open" [p, st "rb"]; let _ ← withM file fun file => call "read" [file, .int 4]; let filename ← call "os.path.basename" [p]; let (name, _) ← pair (← call "os.path.splitext" [filename])
    let loader ← call "importlib._bootstrap_external.SourceFileLoader" [name, p]; let spec ← call "importlib.util.spec_from_file_location" [name, p] [(cs "loader", loader)]; call "importlib._bootstrap._load" [spec]) :=
  importFile_wrong (tell [o 1, o 1, ok, ok, tx "f", twoV (st "f") (st ""), o 5, o 6, RTE, EDI]) (by decide +kernel)
/-- The loader is that for source in any case. -/
theorem importFile_wrong3 : ¬ImportFileLaw (fun p => altered (renamed "importlib._bootstrap_external.SourcelessFileLoader" fun c => { c with fn := cs "importlib._bootstrap_external.SourceFileLoader" }) (importFile p)) :=
  importFile_wrong (tell [o 1, o 1, .ok (V.list [.meth (cs "bytes"), st "abcd"]), ok, tx "f", twoV (st "f") (st ""), o 5]) (by decide +kernel)
/-- The spec has no loader. -/
theorem importFile_wrong4 : ¬ImportFileLaw (fun p => altered (renamed "importlib.util.spec_from_file_location" fun c => { c with kw := [] }) (importFile p)) := importFile_wrong (tell [o 1, o 1, ok, ok, tx "f", twoV (st "f") (st ""), o 5]) (by decide +kernel)

def SafeImportLaw (p : T → Option V → Option V → M V) : Prop := ∀ path a b force cache w s, Arg a (.int 0) force → Arg b (.meth (cs "safeimport.cache")) cache → SafeImportAt path force cache w s (p path a b w s)
theorem safeImport_wrong {p} (a b w) (d : look [] (p (cs "m") a b w ab) ≠ look [] (safeImportA (cs "m") a b w ab)) : ¬SafeImportLaw p := fun L => off [] (safeImport_iff.1 (L _ a b _ _ w ab (arg_iff.2 rfl) (arg_iff.2 rfl))) d
def IE : A := .error (builtinX "ImportError" [])
/-- Every ImportError gives None, also one of a module that the module imports. -/
theorem safeImport_wrong1 : ¬SafeImportLaw (fun p a b => do let r ← tryX (safeImportA p a b) ["ErrorDuringImport"] fun _ => return .none; return r) := safeImport_wrong none none (tell [IE, no, tx "other", EDI]) (by decide +kernel)
/-- forceload is dropped. -/
theorem safeImport_wrong2 : ¬SafeImportLaw (fun p _ b => safeImportA p none b) := safeImport_wrong (some (.bool true)) none (tell []) (by decide +kernel)
/-- The submodules stay. -/
theorem safeImport_wrong3 : ¬SafeImportLaw (fun p a b => altered (renamed "del sys.modules" fun c => if c.args = [st "m.a"] then { c with args := [st "m"] } else c) (safeImportA p a b)) :=
  safeImport_wrong (some (.bool true)) none (tell [yes, no, .ok (V.list [st "m", st "m.a", st "mb"])]) (by decide +kernel)
/-- Built-in modules are loaded again too. -/
theorem safeImport_wrong4 : ¬SafeImportLaw (fun p a b => do let r ← safeImportA p a b; let _ ← call "del sys.modules" [.str p]; return r) := safeImport_wrong (some (.bool true)) none (tell [yes, yes]) (by decide +kernel)
/-- An IndentationError has the filename too. -/
theorem safeImport_wrong5 : ¬SafeImportLaw (fun p a b => altered (renamed "ErrorDuringImport" fun c => { c with args := [st "f.py"] ++ c.args.drop 1 }) (safeImportA p a b)) := safeImport_wrong none none (tell [.error (builtinX "IndentationError" ["SyntaxError"]), no, EDI]) (by decide +kernel)

def DescribeLaw (p : V → M V) : Prop := ∀ o w s, DescribeAt o w s (p o w s)
theorem describe_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (describe (.obj 1) w ab)) : ¬DescribeLaw p := fun L => off [] (describe_iff.1 (L _ w ab)) d
/-- A package is a module. -/
theorem describe_wrong1 : ¬DescribeLaw (fun o => do let r ← describe o; if r = st "package p" then return st "module p" else return r) := describe_wrong (tell [yes, tx "p", no, yes, tx "p"]) (by decide +kernel)
/-- A method descriptor without a name is an error. -/
theorem describe_wrong2 : ¬DescribeLaw (fun o => firstKind o (typeNamed o) [("inspect.ismodule", withKind "module " o), ("inspect.isbuiltin", withKind "" o), ("inspect.isgetsetdescriptor", withKind "" o), ("inspect.ismemberdescriptor", withKind "" o), ("inspect.isclass", withKind "" o),
    ("inspect.isfunction", withKind "" o), ("inspect.ismethod", withKind "" o), ("inspect.ismethodwrapper", withKind "" o), ("inspect.ismethoddescriptor", withKind "method descriptor " o)]) := describe_wrong (tell [no, no, no, no, no, no, no, no, yes, AE, o 2, tx "C"]) (by decide +kernel)
/-- The module of a descriptor is left out. -/
theorem describe_wrong3 : ¬DescribeLaw (fun o => do let r ← describe o; if r = st "getset descriptor m.C.x" then return st "getset descriptor C.x" else return r) := describe_wrong (tell [no, no, yes, o 2, tx "m", o 2, tx "C", tx "x"]) (by decide +kernel)
def LocateLaw (p : V → Option V → M V) : Prop := ∀ path a force w s, Arg a (.int 0) force → LocateAt path force w s (p path a w s)
theorem locate_wrong {p} (path a w) (d : look [] (p path a w ab) ≠ look [] (locateA path a w ab)) : ¬LocateLaw p := fun L => off [] (locate_iff.1 (L path a _ w ab (arg_iff.2 rfl))) d
/-- builtins are not looked into. -/
theorem locate_wrong1 : ¬LocateLaw (fun p a => do let t ← asText p "split"; let (m, rest) ← descend (dflt a (.int 0)) .none [] ((splitC 46 t).filter (· ≠ [])); if m.truth = true then walk m rest else return .none) := locate_wrong (st "len") none (tell []) (by decide +kernel)
/-- An empty name is nothing. -/
theorem locate_wrong2 : ¬LocateLaw (fun p a => if p = st "" then return .none else locateA p a) := locate_wrong (st "") none (tell []) (by decide +kernel)
/-- Empty parts are imported. -/
theorem locate_wrong3 : ¬LocateLaw (fun p a => do let t ← asText p "split"; let (m, rest) ← descend (dflt a (.int 0)) .none [] (splitC 46 t); walk (if m.truth = true then m else .meth (cs "builtins")) rest) := locate_wrong (st "a..b") none (tell [o 1, o 2]) (by decide +kernel)
/-- forceload is dropped. -/
theorem locate_wrong4 : ¬LocateLaw (fun p _ => locateA p none) := locate_wrong (st "a") (some (.bool true)) (tell []) (by decide +kernel)
def ResolveLaw (p : V → Option V → M V) : Prop := ∀ t a force w s, Arg a (.int 0) force → ResolveAt t force w s (p t a w s)
theorem resolve_wrong {p} (t a w) (d : look [] (p t a w ab) ≠ look [] (resolveA t a w ab)) : ¬ResolveLaw p := fun L => off [] (resolve_iff.1 (L t a _ w ab (arg_iff.2 rfl))) d
/-- Nothing is found without an error. -/
theorem resolve_wrong1 : ¬ResolveLaw (fun t a => tryX (resolveA t a) ["ImportError"] fun _ => return V.list [.none, t]) := resolve_wrong (st "x") none (tell []) (by decide +kernel)
/-- A `__name__` that is no text is given. -/
theorem resolve_wrong2 : ¬ResolveLaw (fun t a => match t with | .str _ => resolveA t a | t => do return V.list [t, ← call "getattr" [t, st "__name__", .none]]) := resolve_wrong (.obj 1) none (tell [tn_ 3]) (by decide +kernel)
/-- The name is that of the object that was found. -/
theorem resolve_wrong3 : ¬ResolveLaw (fun t a => do match (← resolveA t a).members with | some [x, _] => return V.list [x, ← call "getattr" [x, st "__name__", .none]] | _ => return .none) := resolve_wrong (st "x") none (tell [o 2, tx "y"]) (by decide +kernel)

def SynopsisHere : Prop := IsPackageLaw isPackage ∧ SourceSynopsisLaw sourceSynopsis ∧ SynopsisLaw synopsisA
theorem synopsisHere : SynopsisHere := ⟨fun _ _ _ => isPackage_iff.2 rfl, fun _ _ _ => sourceSynopsis_iff.2 rfl, fun _ _ _ _ _ h => by rw [arg_iff.1 h]; exact synopsis_iff.2 rfl⟩
def ImportHere : Prop := ImportErrLaw importErr ∧ ImportErrStrLaw importErrStr ∧ ImportFileLaw importFile ∧ SafeImportLaw safeImportA
theorem importHere : ImportHere := ⟨fun _ _ _ _ => importErr_iff.2 rfl, fun _ _ => importErrStr_iff.2 rfl, fun _ _ _ => importFile_iff.2 rfl, fun _ _ _ _ _ _ _ h1 h2 => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact safeImport_iff.2 rfl⟩
def LocateHere : Prop := DescribeLaw describe ∧ LocateLaw locateA ∧ ResolveLaw resolveA
theorem locateHere : LocateHere := ⟨fun _ _ _ => describe_iff.2 rfl, fun _ _ _ _ _ h => by rw [arg_iff.1 h]; exact locate_iff.2 rfl, fun _ _ _ _ _ h => by rw [arg_iff.1 h]; exact resolve_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
