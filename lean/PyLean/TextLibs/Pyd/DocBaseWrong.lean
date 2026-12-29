import PyLean.TextLibs.Pyd.DocBase

/-! Wrong functions for the laws of DocBase.lean, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- Two functions that differ in the world w from the state s cannot both keep a law with one result. -/
theorem law_wrong {At : World → S → R V → Prop} {p m : M V} (h : ∀ w s y, At w s y ↔ y = m w s) (ns w s) (d : look ns (p w s) ≠ look ns (m w s)) : ¬At w s (p w s) := fun L => off ns ((h w s _).1 L) d

def DocumentLaw (p : V → Option V → List V → M V) : Prop := ∀ o x l n, Arg x .none n → ∀ w s, DocumentAt o n l w s (p o x l w s)
theorem document_here : DocumentLaw documentA := fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact document_iff.2 rfl
theorem document_wrong {p} (x l w) (d : look [] (p (.obj 1) x l w ab) ≠ look [] (documentA (.obj 1) x l w ab)) : ¬DocumentLaw p := fun L => law_wrong (fun _ _ _ => document_iff) [] w ab d (L _ x l _ (arg_iff.2 rfl) w ab)
/-- The further arguments are dropped. -/
theorem document_wrong1 : ¬DocumentLaw (fun o x _ => documentA o x []) := document_wrong none [.obj 2] (tell [yes]) (by decide +kernel)
/-- An AttributeError of the method goes on. -/
theorem document_wrong2 : ¬DocumentLaw (fun o x l => do
    if (← call "inspect.ismodule" [o]).truth = true then call "self.docmodule" (o :: dflt x .none :: l) else documentA o x l) := document_wrong none [] (tell [yes, AE]) (by decide +kernel)
/-- Any exception is passed over. -/
theorem document_wrong3 : ¬DocumentLaw (fun o x l => tryX (documentA o x l) ["Exception"] fun _ => documentRest o (o :: dflt x .none :: l)) := document_wrong none [] (tell [yes, KE]) (by decide +kernel)
/-- A name that is left out is the empty text. -/
theorem document_wrong4 : ¬DocumentLaw (fun o x l => documentA o (some (dflt x (st ""))) l) := document_wrong none [] (tell [yes]) (by decide +kernel)
/-- Data descriptors are documented as other objects. -/
theorem document_wrong5 : ¬DocumentLaw (fun o x l => altered (renamed "self.docdata" fun c => { c with fn := cs "self.docother" }) (documentA o x l)) := document_wrong none [] (tell [no, no, no, yes]) (by decide +kernel)

def FailLaw (p : V → Option V → List V → M V) : Prop := ∀ o x l n, Arg x .none n → ∀ w s, FailAt o n w s (p o x l w s)
theorem fail_here : FailLaw failA := fun _ _ l _ h _ _ => by rw [arg_iff.1 h]; exact (fail_iff (l := l)).2 rfl
theorem fail_wrong {p} (x w) (d : look [] (p (.obj 1) x [] w ab) ≠ look [] (failA (.obj 1) x [] w ab)) : ¬FailLaw p := fun L => law_wrong (fun _ _ _ => fail_iff (l := [])) [] w ab d (L _ x [] _ (arg_iff.2 rfl) w ab)
/-- Without a name nothing stands there: 3.15.2 writes objectNone. -/
theorem fail_wrong1 : ¬FailLaw (fun o x l => failA o (some (dflt x (st ""))) l) := fail_wrong none (tell [o 2, tx "int"]) (by decide +kernel)
/-- The name is written without quotes. -/
theorem fail_wrong2 : ¬FailLaw (fun o x l => do let n ← strM (dflt x .none); failA o (some (if n = cs "a" then .int 0 else st "")) l) := fail_wrong (some (st "a")) (tell [o 2, tx "int"]) (by decide +kernel)
/-- It gives None. -/
theorem fail_wrong3 : ¬FailLaw (fun o x l => swallowed (failA o x l)) := fail_wrong none (tell [o 2, tx "int"]) (by decide +kernel)
/-- The type is that of the name. -/
theorem fail_wrong4 : ¬FailLaw (fun _ x l => failA (dflt x .none) x l) := fail_wrong none (tell [o 2, tx "int"]) (by decide +kernel)

def docS : S := have_ [("self.STDLIB_DIR", st "/lib"), ("self.PYTHONDOCS", st "https://d/")]
def GetDocLocLaw (p : V → Option V → M V) : Prop := ∀ o x b, Arg x .none b → ∀ w s, GetDocLocAt o b w s (p o x w s)
theorem getDocLoc_here : GetDocLocLaw getDocLocA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact getDocLoc_iff.2 rfl
theorem getDocLoc_wrong {p} (x w) (d : look [] (p (.obj 1) x w docS) ≠ look [] (getDocLocA (.obj 1) x w docS)) : ¬GetDocLocLaw p := fun L => law_wrong (fun _ _ _ => getDocLoc_iff) [] w docS d (L _ x _ (arg_iff.2 rfl) w docS)
/-- docloc, the question, the name, the tables, the name, the table, the question, the table, the name, the page -/
def locW (docloc : String) : World := tell [tx docloc, yes, tx "os", o 2, tx "os", o 3, yes, o 3, tx "os", tx "os.html"]
/-- The slash at the end of the address stays. -/
theorem getDocLoc_wrong1 : ¬GetDocLocLaw (fun o x => do let r ← getDocLocA o x; return if r = st "https://d/os.html" then st "https://d//os.html" else r) := getDocLoc_wrong none (locW "https://d/") (by decide +kernel)
/-- The page is put before the directory. -/
theorem getDocLoc_wrong2 : ¬GetDocLocLaw (fun o x => altered (renamed "os.path.join" fun c => { c with args := c.args.reverse }) (getDocLocA o x)) := getDocLoc_wrong none (locW "/d") (by decide +kernel)
/-- An address is known by http:// only. -/
theorem getDocLoc_wrong3 : ¬GetDocLocLaw (fun o x => do let r ← getDocLocA o x; if r = st "https://d/os.html" then call "os.path.join" [st "https://d/", st "os.html"] else return r) := getDocLoc_wrong none (locW "https://d/") (by decide +kernel)
/-- A missing table is an error. -/
theorem getDocLoc_wrong4 : ¬GetDocLocLaw (fun o x w s => match getDocLocA o x w s with | (.ok .none, t) => (.error (builtinX "ImportError" []), t) | r => r) := getDocLoc_wrong none (tell [tx "/d", yes, tx "os", .error (builtinX "ModuleNotFoundError" ["ImportError"])]) (by decide +kernel)
/-- The directory that is given is not handed on. -/
theorem getDocLoc_wrong5 : ¬GetDocLocLaw (fun o _ => getDocLocA o none) := getDocLoc_wrong (some (st "/x")) (tell [tx "/d", no]) (by decide +kernel)

def GetVersionLaw (p : V → M V) : Prop := ∀ o w s, GetVersionAt o w s (p o w s)
theorem getVersion_here : GetVersionLaw getVersion := fun _ _ _ => getVersion_iff.2 rfl
theorem getVersion_wrong {p} (w) (d : look [] (p (.obj 1) w ab) ≠ look [] (getVersion (.obj 1) w ab)) : ¬GetVersionLaw p := fun L => law_wrong (fun _ _ _ => getVersion_iff) [] w ab d (L _ w ab)
/-- None is written as a text. -/
theorem getVersion_wrong1 : ¬GetVersionLaw (fun o => do let r ← getVersion o; return if r = st "" then st "None" else r) := getVersion_wrong (tell [no, ok]) (by decide +kernel)
/-- The version is given as it is. -/
theorem getVersion_wrong2 : ¬GetVersionLaw (fun o => do let r ← getVersion o; return if r = st "3" then .int 3 else r) := getVersion_wrong (tell [no, tn 3]) (by decide +kernel)
/-- The warnings are off for each module. -/
theorem getVersion_wrong3 : ¬GetVersionLaw (fun o w s => getVersion o { w with run := fun c s => if c.fn = cs "self._is_stdlib_module" then (.ok (.bool true), s.attrs) else w.run c s } s) := getVersion_wrong (tell [no, ok]) (by decide +kernel)
/-- The warnings stay on. -/
theorem getVersion_wrong4 : ¬GetVersionLaw (fun o => altered (renamed "warnings.simplefilter" fun c => { c with args := [st "default", .meth (cs "DeprecationWarning")] }) (getVersion o)) := getVersion_wrong (tell [yes, o 2, ok, ok, tx "1"]) (by decide +kernel)

def IsStdlibLaw (p : V → Option V → M V) : Prop := ∀ o x b, Arg x .none b → ∀ w s, IsStdlibAt o b w s (p o x w s)
theorem isStdlib_here : IsStdlibLaw isStdlibA := fun _ _ _ h _ _ => by rw [arg_iff.1 h]; exact isStdlib_iff.2 rfl
theorem isStdlib_wrong {p} (x w) (d : look [] (p (.obj 1) x w docS) ≠ look [] (isStdlibA (.obj 1) x w docS)) : ¬IsStdlibLaw p := fun L => law_wrong (fun _ _ _ => isStdlib_iff) [] w docS d (L _ x _ (arg_iff.2 rfl) w docS)
/-- The file, no build, the normal directory, a module, its name, and site-packages in the directory -/
def libW (file name : String) : World := tell [tx file, no, tx "/lib", yes, tx name, tx "/lib/site-packages"]
def answer (f : V → V) (m : M V) : M V := do return f (← m)
/-- What is in site-packages counts. -/
theorem isStdlib_wrong1 : ¬IsStdlibLaw (fun o x => answer (fun _ => .bool true) (isStdlibA o x)) := isStdlib_wrong none (libW "/lib/site-packages/x.py" "x") (by decide +kernel)
/-- The modules without a file are left out. -/
theorem isStdlib_wrong2 : ¬IsStdlibLaw (fun o x => answer (fun v => if v = .bool true then .bool false else v) (isStdlibA o x)) := isStdlib_wrong none (tell [.error (typeX []), no, tx "/lib", yes, tx "sys"]) (by decide +kernel)
/-- A TypeError of getabsfile goes on. -/
theorem isStdlib_wrong3 : ¬IsStdlibLaw (fun o x => do let _ ← call "inspect.getabsfile" [o]; isStdlibA o x) := isStdlib_wrong none (tell [.error (typeX []), no, tx "/lib", yes, tx "sys"]) (by decide +kernel)
/-- The directory of the sources is not looked at. -/
theorem isStdlib_wrong4 : ¬IsStdlibLaw (fun o x w s => isStdlibA o x { w with run := fun c s => if c.fn = cs "sysconfig.is_python_build" then (.ok (.bool false), s.attrs) else w.run c s } s) := isStdlib_wrong none (tell [tx "/src/Lib/os.py", yes, tx "/src"]) (by decide +kernel)
/-- The directory that is given is not used. -/
theorem isStdlib_wrong5 : ¬IsStdlibLaw (fun o _ => isStdlibA o none) := isStdlib_wrong (some (st "/x")) (tell [tx "/x/os.py", no]) (by decide +kernel)
def DocBaseHere : Prop := DocumentLaw documentA ∧ FailLaw failA ∧ GetDocLocLaw getDocLocA ∧ GetVersionLaw getVersion ∧ IsStdlibLaw isStdlibA
theorem docBaseHere : DocBaseHere := ⟨document_here, fail_here, getDocLoc_here, getVersion_here, isStdlib_here⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd
