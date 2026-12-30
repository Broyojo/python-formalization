import PyLean.TextLibs.Sc.Vars

/-! The laws of Sc/Body.lean, Sc/Paths.lean and Sc/Vars.lean (Lib/sysconfig/__init__.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

/-! ### What the wrong functions are made of. The objects of the state: 0 is _INSTALL_SCHEMES, 1 the paths of its posix_prefix, 2 the variables, 3 sys.modules; 4 is the next one. -/
def nsc : List String := ["_CONFIG_VARS", "_CONFIG_VARS_INITIALIZED", "object 0", "object 1", "object 2", "object 3", "object 4", "object 5", "the missing key"]
def state (l : List (String × V)) : S := have_ (l ++ [("_INSTALL_SCHEMES", refV 0), ("object 0", dictV [(st "posix_prefix", refV 1), (st "nt", dictV [(st "data", st "{base}")]), (st "venv", dictV []), (st "posix_home", dictV [])]), ("object 1", dictV [(st "stdlib", st "{base}/lib"), (st "data", st "{base}")]),
  ("object 2", dictV [(st "prefix", st "/p"), (st "exec_prefix", st "/p"), (st "a", .int 1)]), ("sys.modules", refV 3), ("object 3", dictV [(st "m", .obj 5)]), ("the next object", .int 4), ("_CONFIG_VARS", refV 2), ("_CONFIG_VARS_INITIALIZED", .bool true), ("_CONFIG_VARS_LOCK", .obj 7), ("_PROJECT_BASE", st "/b"),
  ("_PYTHON_BUILD", .bool false), ("_PY_VERSION", st "3.15.2"), ("_PY_VERSION_SHORT", st "3.15"), ("_PY_VERSION_SHORT_NO_DOT", st "315"), ("_BASE_PREFIX", st "/p"), ("_BASE_EXEC_PREFIX", st "/p"), ("_HAS_USER_BASE", .bool false), ("_SCHEME_KEYS", Dt.tupleV [st "stdlib", st "data"]), ("the default scheme", st "posix_prefix"),
  ("os.name", st "posix"), ("os.uname", .meth (cs "os.uname")), ("os.environ", dictV []), ("sys.platform", st "linux"), ("sys._framework", st ""), ("sys.version_info", Dt.tupleV [.int 3, .int 15]), ("sys.prefix", st "/p"), ("sys.exec_prefix", st "/p"), ("sys.base_prefix", st "/p"), ("sys.base_exec_prefix", st "/p"),
  ("sys.abiflags", st "t"), ("sys.implementation._multiarch", st "x"), ("sys.platlibdir", st "lib"), ("sys.executable", st "/p/python"), ("sys.maxsize", .int 9223372036854775807)])
def sc0 : S := state []
def env1 (l : List (String × String)) : V := dictV (l.map fun p => (st p.1, st p.2))
def envS (l : List (String × String)) : S := state [("os.environ", env1 l)]
def osX (n : String) : A := .error (builtinX n [] (cs "m"))
/-- m hears f v for each answer v. -/
def hears (f : V → V) (m : M V) : M V := fun w s => m { w with run := fun c s => match w.run c s with | (.ok v, a) => (.ok (f v), a) | x => x } s
/-- b in the place of a among the arguments of f -/
def arg1 (f a b : String) (m : M V) : M V := withArgs f (fun l => l.map fun v => if v = st a then st b else v) m
/-- Behind m the dict that it gave has v under k. -/
def thenPut (k : String) (v : V) (m : M V) : M V := do let r ← m; let _ ← setAt r (st k) v; return r
def thenNone (m : M V) : M V := do let _ ← m; return .none
/-- The answer of m is a copy. -/
def copied (m : M V) : M V := do let r ← m; onPairs r newDict (return r)

/-- m, but an error for a d that is no dict -/
def onlyDict (d : V) (m : M V) : M V := onPairs d (fun _ => m) (raise (noMap d))
/-- m, but an error for a v that is an object, also one of a subclass of str -/
def onlyKnown (v : V) (m : M V) : M V := if known v = true then m else raise (typeX (cs "str expected"))
/-- Object 6 is an instance of a subclass of str with the text t. -/
def subS (t : String) (l : List (String × V) := []) : S := state (("text of 6", st t) :: l)

/-! ### _get_implementation, _getuserbase, _safe_realpath, is_python_build, get_config_var, get_python_version, _get_python_version_abi -/
def ImplementationLaw (p : M V) : Prop := ∀ w s, ImplementationAt w s (p w s)
theorem implementationLaw : ImplementationLaw implementation := fun _ _ => implementation_iff.2 rfl
theorem imp_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (implementation w s)) : ¬ImplementationLaw p := fun L => law_wrong (fun _ _ _ => implementation_iff) nsc w s dif (L w s)
/-- Another name -/
theorem imp_wrong1 : ¬ImplementationLaw (turn (st "Python") (st "CPython") implementation) := imp_wrong (tell []) sc0 (by decide +kernel)
/-- None -/
theorem imp_wrong2 : ¬ImplementationLaw (thenNone implementation) := imp_wrong (tell []) sc0 (by decide +kernel)
/-- An error -/
theorem imp_wrong3 : ¬ImplementationLaw (failed "RuntimeError" implementation) := imp_wrong (tell []) sc0 (by decide +kernel)
/-- A change of the state -/
theorem imp_wrong4 : ¬ImplementationLaw (do let _ ← keep [("_CONFIG_VARS", .none)]; implementation) := imp_wrong (tell []) sc0 (by decide +kernel)
def JoinUserLaw (p : List V → M V) : Prop := ∀ (a : List V), ∀ w s, JoinUser a w s (p a w s)
theorem joinUserLaw : JoinUserLaw joinUser := fun _ _ _ => joinUser_iff.2 rfl
theorem ju_wrong {p : List V → M V} (a : List V) (w : World) (s : S) (dif : look nsc (p a w s) ≠ look nsc (joinUser a w s)) : ¬JoinUserLaw p := fun L => law_wrong (fun _ _ _ => joinUser_iff) nsc w s dif (L a w s)
/-- No expanduser -/
theorem ju_wrong1 : ¬JoinUserLaw (fun a => without "os.path.expanduser" (joinUser a)) := ju_wrong [st "~", st "x"] (tell [okS "~/x", okS "/h/x"]) sc0 (by decide +kernel)
/-- The first argument is lost. -/
theorem ju_wrong2 : ¬JoinUserLaw (fun a => joinUser a.tail) := ju_wrong [st "~", st "x"] (tell []) sc0 (by decide +kernel)
/-- An error is the empty text. -/
theorem ju_wrong3 : ¬JoinUserLaw (fun a => calm "OSError" (st "") (joinUser a)) := ju_wrong [st "~"] (tell [osX "OSError"]) sc0 (by decide +kernel)
def UserBaseLaw (p : M V) : Prop := ∀ w s, UserBaseAt w s (p w s)
theorem userBaseLaw : UserBaseLaw userBase := fun _ _ => userBase_iff.2 rfl
theorem ub_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (userBase w s)) : ¬UserBaseLaw p := fun L => law_wrong (fun _ _ _ => userBase_iff) nsc w s dif (L w s)
/-- PYTHONUSERBASE is not looked at. -/
theorem ub_wrong1 : ¬UserBaseLaw (seen "os.environ" (dictV []) userBase) := ub_wrong (tell []) (envS [("PYTHONUSERBASE", "/u")]) (by decide +kernel)
/-- An empty PYTHONUSERBASE is an answer. -/
theorem ub_wrong2 : ¬UserBaseLaw (do let e ← envGet "PYTHONUSERBASE" .none; if e = .none then userBase else return e) := ub_wrong (tell [okS "~/.local", okS "/h/.local"]) (envS [("PYTHONUSERBASE", "")]) (by decide +kernel)
/-- WASI has a home directory. -/
theorem ub_wrong3 : ¬UserBaseLaw (seen "sys.platform" (st "linux") userBase) := ub_wrong (tell []) (state [("sys.platform", st "wasi")]) (by decide +kernel)
/-- _PYTHON_HOST_PLATFORM is not looked at. -/
theorem ub_wrong4 : ¬UserBaseLaw (seen "os.environ" (dictV []) userBase) := ub_wrong (tell []) (envS [("_PYTHON_HOST_PLATFORM", "ios-13.0")]) (by decide +kernel)
/-- local for .local -/
theorem ub_wrong5 : ¬UserBaseLaw (arg1 "os.path.join" ".local" "local" userBase) := ub_wrong (tell []) sc0 (by decide +kernel)
/-- The framework of macOS is not looked at. -/
theorem ub_wrong6 : ¬UserBaseLaw (seen "sys._framework" (st "") userBase) := ub_wrong (tell []) (state [("sys.platform", st "darwin"), ("sys._framework", st "Python")]) (by decide +kernel)
/-- APPDATA is not looked at. -/
theorem ub_wrong7 : ¬UserBaseLaw (seen "os.environ" (dictV []) userBase) := ub_wrong (tell []) (state [("os.name", st "nt"), ("os.environ", env1 [("APPDATA", "C:/a")])]) (by decide +kernel)
/-- An error of expanduser is None. -/
theorem ub_wrong8 : ¬UserBaseLaw (calm "OSError" .none userBase) := ub_wrong (tell [okS "x", osX "OSError"]) sc0 (by decide +kernel)
def SafeRealLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, SafeRealAt a w s (p a w s)
theorem safeRealLaw : SafeRealLaw safeReal := fun _ _ _ => safeReal_iff.2 rfl
theorem sr_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsc (p a w s) ≠ look nsc (safeReal a w s)) : ¬SafeRealLaw p := fun L => law_wrong (fun _ _ _ => safeReal_iff) nsc w s dif (L a w s)
/-- An OSError goes out. -/
theorem sr_wrong1 : ¬SafeRealLaw (fun a => call "realpath" [a]) := sr_wrong (st "x") (tell [osX "OSError"]) sc0 (by decide +kernel)
/-- Each error is passed over. -/
theorem sr_wrong2 : ¬SafeRealLaw (fun a => calm "ValueError" a (safeReal a)) := sr_wrong (st "x") (tell [osX "ValueError"]) sc0 (by decide +kernel)
/-- None for an OSError -/
theorem sr_wrong3 : ¬SafeRealLaw (fun a => tryX (call "realpath" [a]) ["OSError"] fun _ => return .none) := sr_wrong (st "x") (tell [osX "OSError"]) sc0 (by decide +kernel)
/-- The path as it was given -/
theorem sr_wrong4 : ¬SafeRealLaw (fun a => return a) := sr_wrong (st "x") (tell [okS "/x"]) sc0 (by decide +kernel)
def IsBuildLaw (p : M V) : Prop := ∀ w s, IsBuildAt w s (p w s)
theorem isBuildLaw : IsBuildLaw isBuild := fun _ _ => isBuild_iff.2 rfl
theorem ib_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (isBuild w s)) : ¬IsBuildLaw p := fun L => law_wrong (fun _ _ _ => isBuild_iff) nsc w s dif (L w s)
/-- Setup.local is not looked for. -/
theorem ib_wrong1 : ¬IsBuildLaw (anyFile ["Setup"]) := ib_wrong (tell [okS "s", no_, okS "l", yes_]) sc0 (by decide +kernel)
/-- Setup.local first -/
theorem ib_wrong2 : ¬IsBuildLaw (anyFile ["Setup.local", "Setup"]) := ib_wrong (tell []) sc0 (by decide +kernel)
/-- The directory Modules is left out. -/
theorem ib_wrong3 : ¬IsBuildLaw (withArgs "os.path.join" (fun l => l.filter (· ≠ st "Modules")) isBuild) := ib_wrong (tell []) sc0 (by decide +kernel)
/-- The answer of isfile itself -/
theorem ib_wrong4 : ¬IsBuildLaw (do let b ← isBuild; if b = .bool true then return .int 5 else return b) := ib_wrong (tell [okS "s", .ok (.int 5)]) sc0 (by decide +kernel)
/-- An error of isfile is False. -/
theorem ib_wrong5 : ¬IsBuildLaw (calm "ValueError" (.bool false) isBuild) := ib_wrong (tell [okS "s", osX "ValueError"]) sc0 (by decide +kernel)
def ConfigVarLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → ConfigVarAt a w s (p a w s)
theorem configVarLaw : ConfigVarLaw configVar := fun _ _ _ _ => configVar_iff.2 rfl
theorem cv_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsc (p a w s) ≠ look nsc (configVar a w s)) (u : Usual w s := by usual) : ¬ConfigVarLaw p := fun L => law_wrong (fun _ _ _ => configVar_iff) nsc w s dif (L a w s u)
/-- 0 for a name that is not there -/
theorem cv_wrong1 : ¬ConfigVarLaw (fun a => do let d ← call "get_config_vars"; getOf d a [.int 0]) := cv_wrong (st "z") (tell [.ok (refV 2)]) sc0 (by decide +kernel)
/-- A KeyError for it -/
theorem cv_wrong2 : ¬ConfigVarLaw (fun a => do let d ← call "get_config_vars"; itemAt d a) := cv_wrong (st "z") (tell [.ok (refV 2)]) sc0 (by decide +kernel)
/-- The name is given to get_config_vars. -/
theorem cv_wrong3 : ¬ConfigVarLaw (fun a => do let d ← call "get_config_vars" [a]; getOf d a []) := cv_wrong (st "a") (tell [.ok (refV 2)]) sc0 (by decide +kernel)
/-- A name that has no hash is None. -/
theorem cv_wrong4 : ¬ConfigVarLaw (fun a => calm "TypeError" .none (configVar a)) := cv_wrong (V.list []) (tell [.ok (refV 2)]) sc0 (by decide +kernel)
def PythonVersionLaw (p : M V) : Prop := ∀ w s, PythonVersionAt w s (p w s)
theorem pythonVersionLaw : PythonVersionLaw pythonVersion := fun _ _ => pythonVersion_iff.2 rfl
theorem pv_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (pythonVersion w s)) : ¬PythonVersionLaw p := fun L => law_wrong (fun _ _ _ => pythonVersion_iff) nsc w s dif (L w s)
/-- The whole version -/
theorem pv_wrong1 : ¬PythonVersionLaw (glob' "_PY_VERSION") := pv_wrong (tell []) sc0 (by decide +kernel)
/-- The version without its dot -/
theorem pv_wrong2 : ¬PythonVersionLaw (glob' "_PY_VERSION_SHORT_NO_DOT") := pv_wrong (tell []) sc0 (by decide +kernel)
/-- What sys says now -/
theorem pv_wrong3 : ¬PythonVersionLaw (shortVersion) := pv_wrong (tell []) (state [("sys.version_info", Dt.tupleV [.int 4, .int 0])]) (by decide +kernel)
def VersionAbiLaw (p : M V) : Prop := ∀ w s, VersionAbiAt w s (p w s)
theorem versionAbiLaw : VersionAbiLaw versionAbi := fun _ _ => versionAbi_iff.2 rfl
theorem va_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (versionAbi w s)) : ¬VersionAbiLaw p := fun L => law_wrong (fun _ _ _ => versionAbi_iff) nsc w s dif (L w s)
/-- Without the mark -/
theorem va_wrong1 : ¬VersionAbiLaw (do let _ ← versionAbi; glob' "_PY_VERSION_SHORT") := va_wrong (tell [okS "t"]) sc0 (by decide +kernel)
/-- Another variable -/
theorem va_wrong2 : ¬VersionAbiLaw (arg1 "get_config_var" "abi_thread" "abiflags" versionAbi) := va_wrong (tell []) sc0 (by decide +kernel)
/-- None as the mark is the empty text. -/
theorem va_wrong3 : ¬VersionAbiLaw (calm "TypeError" (st "3.15") versionAbi) := va_wrong (tell []) sc0 (by decide +kernel)

/-! ### _subst_vars, _extend_dict, _expand_vars, expand_makefile_vars -/
def SubstVarsLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V), ∀ w s, Usual w s → SubstVarsAt a b w s (p a b w s)
theorem substVarsLaw : SubstVarsLaw substVars := fun _ _ _ _ _ => substVars_iff.2 rfl
theorem su_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsc (p a b w s) ≠ look nsc (substVars a b w s)) (u : Usual w s := by usual) : ¬SubstVarsLaw p := fun L => law_wrong (fun _ _ _ => substVars_iff) nsc w s dif (L a b w s u)
/-- os.environ is not looked at. -/
theorem su_wrong1 : ¬SubstVarsLaw (fun a b => formatM a b) := su_wrong (st "{a}") (dictV []) (tell []) (envS [("a", "x")]) (by decide +kernel)
/-- The KeyError of os.environ goes out. -/
theorem su_wrong2 : ¬SubstVarsLaw (fun a b => tryX (formatM a b) ["KeyError"] fun _ => do let e ← glob "os.environ"; formatM a e) := su_wrong (st "{a}") (dictV []) (tell []) sc0 (by decide +kernel)
/-- The text is that of the second KeyError. -/
theorem su_wrong3 : ¬SubstVarsLaw (fun a b => tryX (formatM a b) ["KeyError"] fun _ => tryX (do let e ← glob "os.environ"; formatM a e) ["KeyError"] fun e => raise (builtinX "AttributeError" [] e.text)) := su_wrong (st "{a}{b}") (dictV [(st "a", st "1")]) (tell []) sc0 (by decide +kernel)
/-- Only the names that are missing come from os.environ. -/
theorem su_wrong4 : ¬SubstVarsLaw (fun a b => do let e ← glob "os.environ"; let m ← orDicts e b; substVars a m) := su_wrong (st "{a}{b}") (dictV [(st "a", st "1")]) (tell []) (envS [("a", "2"), ("b", "3")]) (by decide +kernel)
/-- A brace that is not closed stays. -/
theorem su_wrong5 : ¬SubstVarsLaw (fun a b => calm "ValueError" a (substVars a b)) := su_wrong (st "{a") (dictV []) (tell []) sc0 (by decide +kernel)
/-- A name that is missing stays as it is. -/
theorem su_wrong6 : ¬SubstVarsLaw (fun a b => calm "AttributeError" a (substVars a b)) := su_wrong (st "{a}") (dictV []) (tell []) sc0 (by decide +kernel)
/-- A name that begins with a digit is a place. -/
theorem su_wrong7 : ¬SubstVarsLaw (fun a b => if a = st "{1a}" then raise (placeX 1) else substVars a b) := su_wrong (st "{1a}") (dictV [(st "1a", st "x")]) (tell []) sc0 (by decide +kernel)
/-- A number as a name is a key. -/
theorem su_wrong8 : ¬SubstVarsLaw (fun a b => calm "IndexError" (st "x") (substVars a b)) := su_wrong (st "{0}") (dictV [(st "0", st "x")]) (tell []) sc0 (by decide +kernel)
/-- Every number is an IndexError. -/
theorem su_wrong9 : ¬SubstVarsLaw (fun a b => tryX (substVars a b) ["ValueError"] fun _ => raise (placeX 9223372036854775808)) := su_wrong (st "{9223372036854775808}") (dictV []) (tell []) sc0 (by decide +kernel)
/-- A mapping has to be a dict. -/
theorem su_wrong10 : ¬SubstVarsLaw (fun a b => onlyDict b (substVars a b)) := su_wrong (st "{a}") (.obj 5) (tell [.ok (dictV [(st "a", st "1")])]) sc0 (by decide +kernel)
/-- An instance of a subclass of str is refused. -/
theorem su_wrong11 : ¬SubstVarsLaw (fun a b => onlyKnown a (substVars a b)) := su_wrong (.obj 6) (dictV [(st "a", st "1")]) (tell []) (subS "{a}") (by decide +kernel)
def ExtendDictLaw (p : Nat → V → V → M V) : Prop := (∀ (n : Nat) (a : V) (b : V), ∀ w s, Usual w s → ExtendDictAt n a b w s (p n a b w s)) ∧ ∀ (a : V) (b : V), Settled fun n => p n a b
theorem extendDictLaw : ExtendDictLaw extendDict := ⟨fun _ _ _ _ _ _ => extendDict_iff.2 rfl, extendDict_settled⟩
theorem ex_wrong {p : Nat → V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsc (p 9 a b w s) ≠ look nsc (extendDict 9 a b w s)) (u : Usual w s := by usual) : ¬ExtendDictLaw p := fun L => law_wrong (fun _ _ _ => extendDict_iff) nsc w s dif (L.1 9 a b w s u)
/-- Values that are there are overwritten. -/
theorem ex_wrong1 : ¬ExtendDictLaw (fun n a b => do let _ ← updateAt a b; return .none) := ex_wrong (refV 2) (dictV [(st "a", .int 9)]) (tell []) sc0 (by decide +kernel)
/-- target itself is not changed. -/
theorem ex_wrong2 : ¬ExtendDictLaw (fun n a b => unsaved "object 2" (extendDict n a b)) := ex_wrong (refV 2) (dictV [(st "z", .int 9)]) (tell []) sc0 (by decide +kernel)
/-- The answer is target. -/
theorem ex_wrong3 : ¬ExtendDictLaw (fun n a b => do let _ ← extendDict n a b; return a) := ex_wrong (refV 2) (dictV [(st "z", .int 9)]) (tell []) sc0 (by decide +kernel)
/-- None as other is an empty dict. -/
theorem ex_wrong4 : ¬ExtendDictLaw (fun n a b => if b = .none then return .none else extendDict n a b) := ex_wrong (refV 2) .none (tell []) sc0 (by decide +kernel)
/-- target has to be a dict. -/
theorem ex_wrong5 : ¬ExtendDictLaw (fun n a b => onlyDict a (extendDict n a b)) := ex_wrong (.obj 5) (dictV [(st "z", .int 9)]) (tell [.ok (.obj 8), no_, okN]) sc0 (by decide +kernel)
/-- other has to be a dict. -/
theorem ex_wrong6 : ¬ExtendDictLaw (fun n a b => onlyDict b (extendDict n a b)) := ex_wrong (refV 2) (.obj 5) (tell [.ok (V.list [Dt.tupleV [st "z", .int 9]])]) sc0 (by decide +kernel)
/-- An object as target is not asked whether it has the key. -/
theorem ex_wrong7 : ¬ExtendDictLaw (fun n a b => without "in" (extendDict n a b)) := ex_wrong (.obj 5) (dictV [(st "z", .int 9)]) (tell [.ok (.obj 8), no_, okN]) sc0 (by decide +kernel)
/-- The pairs are all read before the first is put in. -/
theorem ex_wrong8 : ¬ExtendDictLaw (fun n a b => do let ks ← viewOf a; let it ← itemsV b; let l ← forA it (fun x l => return l ++ [x]) n []; let _ ← forA (V.list l) (fun x _ => extendOne a ks x) n V.none; return .none) :=
  ex_wrong (.obj 5) (.obj 6) (tell [.ok (.obj 8), .ok (.obj 9), .ok (.obj 9), .ok (Dt.tupleV [st "z", .int 9]), no_, okN, osX "StopIteration"]) sc0 (by decide +kernel)
def ExpandVarsLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V), ∀ w s, Usual w s → ExpandVarsAt a b w s (p a b w s)
theorem expandVarsLaw : ExpandVarsLaw expandVars := fun _ _ _ _ _ => expandVars_iff.2 rfl
theorem ev_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsc (p a b w s) ≠ look nsc (expandVars a b w s)) (u : Usual w s := by usual) : ¬ExpandVarsLaw p := fun L => law_wrong (fun _ _ _ => expandVars_iff) nsc w s dif (L a b w s u)
/-- The configuration is not put in. -/
theorem ev_wrong1 : ¬ExpandVarsLaw (fun a b => without "_extend_dict" (expandVars a b)) := ev_wrong (st "nt") (refV 1) (tell [.ok (refV 2), okN, okS "e", okS "s", okS "n"]) sc0 (by decide +kernel)
/-- It goes into a copy of vars. -/
theorem ev_wrong2 : ¬ExpandVarsLaw (fun a b => do let v ← copied (return b); expandVars a v) := ev_wrong (st "nt") (refV 1) (tell [.ok (refV 2), okN, okS "e", okS "s", okS "n"]) sc0 (by decide +kernel)
/-- None is given on. -/
theorem ev_wrong3 : ¬ExpandVarsLaw (fun a b => withArgs "_extend_dict" (fun l => [.none] ++ l.drop 1) (expandVars a b)) := ev_wrong (st "nt") .none (tell [.ok (refV 2), okN, okS "e", okS "s", okS "n"]) sc0 (by decide +kernel)
/-- No normpath -/
theorem ev_wrong4 : ¬ExpandVarsLaw (fun a b => without "os.path.normpath" (expandVars a b)) := ev_wrong (st "nt") (refV 1) (tell [.ok (refV 2), okN, okS "e", okS "s", okS "n"]) sc0 (by decide +kernel)
/-- expanduser on every system -/
theorem ev_wrong5 : ¬ExpandVarsLaw (fun a b => seen "os.name" (st "posix") (expandVars a b)) := ev_wrong (st "nt") (refV 1) (tell [.ok (refV 2), okN, okS "e", okS "s", okS "n"]) (state [("os.name", st "java")]) (by decide +kernel)
/-- platlibdir is not 'lib' on Windows. -/
theorem ev_wrong6 : ¬ExpandVarsLaw (fun a b => withArgs "_subst_vars" (fun l => l.take 1 ++ [b]) (expandVars a b)) := ev_wrong (st "nt") (refV 1) (tell [.ok (refV 2), okN, okS "e", okS "s", okS "n"]) (state [("os.name", st "nt")]) (by decide +kernel)
/-- A scheme that is not there has no paths. -/
theorem ev_wrong7 : ¬ExpandVarsLaw (fun a b => calm "KeyError" (dictV []) (expandVars a b)) := ev_wrong (st "zz") (refV 1) (tell [.ok (refV 2), okN, okS "e", okS "s", okS "n"]) sc0 (by decide +kernel)
/-- On Windows vars has to be a dict. -/
theorem ev_wrong8 : ¬ExpandVarsLaw (fun a b => onlyDict b (expandVars a b)) := ev_wrong (st "nt") (.obj 5) (tell [.ok (refV 2), okN, .ok (.obj 6), okS "e", okS "s", okS "n"]) (state [("os.name", st "nt")]) (by decide +kernel)
def ExpandMakeLaw (p : Nat → V → V → M V) : Prop := ∀ (a : V) (b : V), (∀ n w s, Usual w s → ExpandMakeAt n a b w s (p n a b w s)) ∧ Settled fun n => p n a b
theorem expandMakeLaw : ExpandMakeLaw expandMake := fun _ _ => ⟨fun _ _ _ _ => expandMake_iff.2 rfl, expandMake_settled _ _⟩
theorem em_wrong {p : Nat → V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsc (p 9 a b w s) ≠ look nsc (expandMake 9 a b w s)) (u : Usual w s := by usual) : ¬ExpandMakeLaw p := fun L => law_wrong (fun _ _ _ => expandMake_iff) nsc w s dif ((L a b).1 9 w s u)
/-- No warning -/
theorem em_wrong1 : ¬ExpandMakeLaw (fun n a b => without "warnings.warn" (expandMake n a b)) := em_wrong (st "$(a)${b}") (dictV [(st "a", st "1"), (st "b", st "$(a)")]) (tell []) sc0 (by decide +kernel)
/-- stacklevel 1 -/
theorem em_wrong2 : ¬ExpandMakeLaw (fun n a b => relog "warnings.warn" (fun c => { c with kw := [(cs "stacklevel", .int 1)] }) (expandMake n a b)) := em_wrong (st "$(a)${b}") (dictV [(st "a", st "1"), (st "b", st "$(a)")]) (tell []) sc0 (by decide +kernel)
/-- A value is not looked at again. -/
theorem em_wrong3 : ¬ExpandMakeLaw (fun n a b => turn (st "11") (st "1$(a)") (expandMake n a b)) := em_wrong (st "$(a)${b}") (dictV [(st "a", st "1"), (st "b", st "$(a)")]) (tell []) sc0 (by decide +kernel)
/-- ${b} stays. -/
theorem em_wrong4 : ¬ExpandMakeLaw (fun n a b => turn (st "11") (st "1${b}") (expandMake n a b)) := em_wrong (st "$(a)${b}") (dictV [(st "a", st "1"), (st "b", st "$(a)")]) (tell []) sc0 (by decide +kernel)
/-- A name that is not there is the empty text. -/
theorem em_wrong5 : ¬ExpandMakeLaw (fun n a b => calm "TypeError" (st "") (expandMake n a b)) := em_wrong (st "$(z)") (dictV []) (tell []) sc0 (by decide +kernel)
/-- Bytes are given back. -/
theorem em_wrong6 : ¬ExpandMakeLaw (fun n a b => calm "TypeError" a (expandMake n a b)) := em_wrong (bytesV (cs "x")) (dictV []) (tell []) sc0 (by decide +kernel)
/-- An instance of a subclass of str is refused. -/
theorem em_wrong7 : ¬ExpandMakeLaw (fun n a b => onlyKnown a (expandMake n a b)) := em_wrong (.obj 6) (dictV [(st "a", st "1")]) (tell []) (subS "$(a)x") (by decide +kernel)
/-- One without a variable is given back as a text of its own. -/
theorem em_wrong8 : ¬ExpandMakeLaw (fun n a b => turn a (st "x") (expandMake n a b)) := em_wrong (.obj 6) (dictV []) (tell []) (subS "x") (by decide +kernel)
/-- _get_implementation, _getuserbase and its joinuser, _safe_realpath, is_python_build, get_config_var, get_python_version, _get_python_version_abi -/
def SysBase : Prop := ImplementationLaw implementation ∧ UserBaseLaw userBase ∧ JoinUserLaw joinUser ∧ SafeRealLaw safeReal ∧ IsBuildLaw isBuild ∧ ConfigVarLaw configVar ∧ PythonVersionLaw pythonVersion ∧ VersionAbiLaw versionAbi
theorem sysBase : SysBase := ⟨implementationLaw, userBaseLaw, joinUserLaw, safeRealLaw, isBuildLaw, configVarLaw, pythonVersionLaw, versionAbiLaw⟩
/-- _subst_vars, _extend_dict, _expand_vars, expand_makefile_vars -/
def SysExpand : Prop := SubstVarsLaw substVars ∧ ExtendDictLaw extendDict ∧ ExpandVarsLaw expandVars ∧ ExpandMakeLaw expandMake
theorem sysExpand : SysExpand := ⟨substVarsLaw, extendDictLaw, expandVarsLaw, expandMakeLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
