import PyLean.TextLibs.Mu.Fds

/-! Lib/multiprocessing/util.py: wrong functions that the laws of Mu/Log.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The globals of the module -/
def gU (logger : V := .obj 3) (exiting : V := .bool false) (reg : V := cls "_finalizer_registry") : S :=
  have_ [("util._logger", logger), ("util._log_to_stderr", .bool false), ("util._exiting", exiting), ("util._finalizer_registry", reg), ("util._finalizer_counter", cls "_finalizer_counter"), ("util._afterfork_registry", cls "_afterfork_registry"), ("util._afterfork_counter", cls "_afterfork_counter")]
abbrev gNU : List String := ["util._logger", "util._log_to_stderr", "util._exiting", "util._finalizer_registry"]
theorem wu {α : Type} {At : α → World → S → R V → Prop} {f p : α → M V} (h : ∀ {a w s y}, At a w s y ↔ y = f a w s) (a : α) (w : World) (s : S) (d : look gNU (p a w s) ≠ look gNU (f a w s)) : ¬Obeys At p := not_obeys (f := f) (fun _ _ _ _ => h) gNU a w s d
/-- The arguments of an object that is called are others. -/
def said (g : List V → List V) (m : M V) : M V := altered (fun c => if c.fn = cs "()" ∧ target c = [] then { c with args := g c.args } else c) m
/-- The method n in the place of the method k -/
def nowMeth (l : List (String × String)) (m : M V) : M V := altered (fun c => if c.fn = cs "()" then (match l.find? fun x => cs x.1 = target c with | some x => { c with args := mth x.2 :: c.args.drop 1 } | none => c) else c) m
/-- The exceptions c give v. -/
def turned (c : String) (v : V) (m : M V) : M V := do match ← tryE m [c] with | .inl _ => return v | .inr r => return r

/-! ### The five log functions -/
def LogL (lv : Int) (p : V × List V → M V) : Prop := Obeys (LogAt lv) p
abbrev lvs : List Int := [5, 10, 20, 30, 25]
def lgA : V × List V := (st "a %s", [.int 7])
/-- Each function with the level of another one -/
theorem log_wrong1 : ∀ p ∈ [((5 : Int), (10 : Int)), (10, 20), (20, 25), (30, 25), (25, 30)], ¬LogL p.1 (logM p.2) := by
  intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact wu log_iff lgA (slW []) gU (by decide +kernel)
/-- `stacklevel=2` is left out: the line that is told is one of util.py. -/
theorem log_wrong2 : ∀ lv ∈ lvs, ¬LogL lv (fun a => noKw "log" (logM lv a)) := by
  intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact wu log_iff lgA (slW []) gU (by decide +kernel)
/-- The arguments of the message are dropped. -/
theorem log_wrong3 : ∀ lv ∈ lvs, ¬LogL lv (fun a => logM lv (a.1, [])) := by
  intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact wu log_iff lgA (slW []) gU (by decide +kernel)
/-- Without a logger there is an AttributeError. -/
theorem log_wrong4 : ∀ lv ∈ lvs, ¬LogL lv (fun a => do let _ ← methK (← gM "_logger") "log" (.int lv :: a.1 :: a.2) [(cs "stacklevel", .int 2)]; return .none) := by
  intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact wu log_iff lgA (slW []) (gU .none) (by decide +kernel)
/-- An exception of log() is swallowed. -/
theorem log_wrong5 : ∀ lv ∈ lvs, ¬LogL lv (fun a => passes "ValueError" (logM lv a)) := by
  intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact wu log_iff lgA (slW [] [("log", [oops "ValueError"])]) gU (by decide +kernel)

/-! ### get_logger -/
def GetLoggerL (p : Unit → M V) : Prop := Obeys GetLoggerAt p
def glW (unreg : A := .ok (mth "unregister")) (l : A := o 7) : World := slW [("_lock", o 8), ("unregister", unreg), ("_exithandlers", o 9)] [("logging.getLogger", [l])]
/-- The root logger is used. -/
theorem getLogger_wrong1 : ¬GetLoggerL (fun a => reArg "logging.getLogger" (fun _ => []) (getLogger a)) := wu getLogger_iff () glW (gU .none) (by decide +kernel)
/-- Messages go on to the handlers of the root logger. -/
theorem getLogger_wrong2 : ¬GetLoggerL (fun a => setAs "propagate" (.int 1) (getLogger a)) := wu getLogger_iff () glW (gU .none) (by decide +kernel)
/-- The lock is not taken; or not given back after an exception. -/
theorem getLogger_wrong3 : ¬GetLoggerL (fun _ => do let _ ← call "import" [st "logging"]; let _ ← makeLogger; gM "_logger") := wu getLogger_iff () glW (gU .none) (by decide +kernel)
theorem getLogger_wrong4 : ¬GetLoggerL (fun a => lacking (isFn "with end") (getLogger a)) := wu getLogger_iff () (glW (l := oops "ValueError")) (gU .none) (by decide +kernel)
/-- register() comes before unregister(), which then takes it away; or unregister() is left out. -/
theorem getLogger_wrong5 : ¬GetLoggerL (fun a => nowMeth [("unregister", "register"), ("register", "unregister")] (getLogger a)) := wu getLogger_iff () glW (gU .none) (by decide +kernel)
theorem getLogger_wrong6 : ¬GetLoggerL (fun a => skip "unregister" (getLogger a)) := wu getLogger_iff () glW (gU .none) (by decide +kernel)
/-- An atexit without unregister is no case. -/
theorem getLogger_wrong7 : ¬GetLoggerL (fun a => seenAs "unregister" (.ok (mth "unregister")) (getLogger a)) := wu getLogger_iff () (glW (oops "AttributeError")) (gU .none) (by decide +kernel)
/-- A new logger is asked for each time. -/
theorem getLogger_wrong8 : ¬GetLoggerL (fun a => do setG "_logger" .none; getLogger a) := wu getLogger_iff () glW gU (by decide +kernel)
/-- The logger is not given back. -/
theorem getLogger_wrong9 : ¬GetLoggerL (fun a => give0 (getLogger a)) := wu getLogger_iff () glW gU (by decide +kernel)

/-! ### log_to_stderr -/
def LogToStderrL (p : Option V → M V) : Prop := Obeys LogToStderrAt p
def lsW (setLevel : A := ok) : World := slW [] [("get_logger", [o 7]), ("logging.StreamHandler", [o 8]), ("logging.Formatter", [o 9]), ("setLevel", [setLevel])]
theorem logToStderr_wrong1 : ¬LogToStderrL (fun a => reArg "logging.Formatter" (fun _ => [st "%(message)s"]) (logToStderr a)) := wu logToStderr_iff none lsW gU (by decide +kernel)
/-- The level is DEBUG when it is left out; or it is not looked at. -/
theorem logToStderr_wrong2 : ¬LogToStderrL (fun a => logToStderr (some (dflt a (.int 10)))) := wu logToStderr_iff none lsW gU (by decide +kernel)
theorem logToStderr_wrong3 : ¬LogToStderrL (fun _ => logToStderr none) := wu logToStderr_iff (some (.int 10)) lsW gU (by decide +kernel)
/-- The level 0 is set too. -/
theorem logToStderr_wrong4 : ¬LogToStderrL (fun a => do let v ← logToStderr none; if dflt a .none = .none then return v else do let _ ← meth (.obj 7) "setLevel" [dflt a .none]; return v) := wu logToStderr_iff (some (.int 0)) lsW gU (by decide +kernel)
theorem logToStderr_wrong5 : ¬LogToStderrL (fun a => skip "addHandler" (logToStderr a)) := wu logToStderr_iff none lsW gU (by decide +kernel)
theorem logToStderr_wrong6 : ¬LogToStderrL (fun a => skip "setFormatter" (logToStderr a)) := wu logToStderr_iff none lsW gU (by decide +kernel)
/-- That stderr is used is not noted: a child would not know it. -/
theorem logToStderr_wrong7 : ¬LogToStderrL (fun a => do let v ← logToStderr a; setG "_log_to_stderr" (.bool false); return v) := wu logToStderr_iff none lsW gU (by decide +kernel)
/-- It is noted before a level that is refused. -/
theorem logToStderr_wrong8 : ¬LogToStderrL (fun a => do setG "_log_to_stderr" (.bool true); logToStderr a) := wu logToStderr_iff (some (st "x")) (lsW (oops "ValueError")) gU (by decide +kernel)
/-- The answer is that of get_logger(), not the global. -/
theorem logToStderr_wrong9 : ¬LogToStderrL (fun a => onAnswer (fun _ => .obj 7) (logToStderr a)) := wu logToStderr_iff none lsW gU (by decide +kernel)

/-! ### Abstract sockets -/
def SupportsL (p : Unit → M V) : Prop := Obeys SupportsAbstractAt p
def plW (t : A) : World := slW [("platform", t)]
theorem supportsAbstract_wrong1 : ¬SupportsL (fun _ => do return .bool (decide ((← readP sysV "platform") = st "linux"))) := wr supportsAbstract_iff () (plW (txt "android")) (by decide +kernel)
theorem supportsAbstract_wrong2 : ¬SupportsL (fun _ => do match ← readP sysV "platform" with | .str t => return .bool (decide (t.take 5 = cs "linux" ∨ t = cs "android")) | _ => return .bool false) := wr supportsAbstract_iff () (plW (txt "linux2")) (by decide +kernel)
theorem supportsAbstract_wrong3 : ¬SupportsL (fun a => onAnswer (fun _ => .bool true) (supportsAbstract a)) := wr supportsAbstract_iff () (plW (txt "darwin")) (by decide +kernel)
theorem supportsAbstract_wrong4 : ¬SupportsL (fun a => turned "AttributeError" (.bool false) (supportsAbstract a)) := wr supportsAbstract_iff () (plW (oops "AttributeError")) (by decide +kernel)
def IsAbstractL (p : V → M V) : Prop := Obeys IsAbstractAt p
/-- bytes are refused. -/
theorem isAbstract_wrong1 : ¬IsAbstractL (fun a => match a with | .str _ => isAbstract a | _ => raise (typeX (cs "address type of b'' unrecognized"))) := wr isAbstract_iff (bytesV [0, 97]) (slW []) (by decide +kernel)
/-- The zero may stand anywhere. -/
theorem isAbstract_wrong2 : ¬IsAbstractL (fun a => match a with | .str t => return .bool (decide ((0 : Nat) ∈ t)) | _ => isAbstract a) := wr isAbstract_iff (.str [97, 0]) (slW []) (by decide +kernel)
/-- An empty address is looked at: IndexError -/
theorem isAbstract_wrong3 : ¬IsAbstractL (fun a => if a = .str [] then raise (indexX "string") else isAbstract a) := wr isAbstract_iff (st "") (slW []) (by decide +kernel)
/-- None is an unknown kind. -/
theorem isAbstract_wrong4 : ¬IsAbstractL (fun a => zeroFirst a) := wr isAbstract_iff .none (slW []) (by decide +kernel)
/-- Another kind is no abstract address, without an error; or the error names the type. -/
theorem isAbstract_wrong5 : ¬IsAbstractL (fun a => turned "TypeError" (.bool false) (isAbstract a)) := wr isAbstract_iff (.int 5) (slW []) (by decide +kernel)
theorem isAbstract_wrong6 : ¬IsAbstractL (fun a => match a with | .int _ => raise (typeX (cs "address type of int unrecognized")) | _ => isAbstract a) := wr isAbstract_iff (.int 5) (slW []) (by decide +kernel)
/-- The character '0' is taken for the zero. -/
theorem isAbstract_wrong7 : ¬IsAbstractL (fun a => match a with | .str t => return .bool (decide (t.head? = some 48)) | _ => isAbstract a) := wr isAbstract_iff (.str [0]) (slW []) (by decide +kernel)

/-! ### The temporary directory -/
def RemoveTempL (p : V × V → M V) : Prop := Obeys RemoveTempAt p
def rtA : V × V := (.obj 1, st "/t")
def rtW (p : A := o 4) (rm : A := ok) : World := slW [("_config", o 2)] [(curP, [p]), ("", [rm])]
theorem removeTemp_wrong1 : ¬RemoveTempL (fun a => said (List.take 1) (removeTemp a)) := wr removeTemp_iff rtA rtW (by decide +kernel)
theorem removeTemp_wrong2 : ¬RemoveTempL (fun a => lacking (isFn "[]=") (removeTemp a)) := wr removeTemp_iff rtA rtW (by decide +kernel)
theorem removeTemp_wrong3 : ¬RemoveTempL (fun a => reArg "[]=" (fun l => l.take 2 ++ [a.2]) (removeTemp a)) := wr removeTemp_iff rtA rtW (by decide +kernel)
/-- There is no process at the end of the interpreter: AttributeError -/
theorem removeTemp_wrong4 : ¬RemoveTempL (fun a => do let _ ← callV a.1 [a.2]; let _ ← itemSet (← readP (← call curP) "_config") (st "tempdir") .none; return .none) := wr removeTemp_iff rtA (rtW (.ok .none)) (by decide +kernel)
theorem removeTemp_wrong5 : ¬RemoveTempL (fun a => passes "OSError" (removeTemp a)) := wr removeTemp_iff rtA (rtW (rm := oops "OSError")) (by decide +kernel)

def BaseDirL (p : Base → M V) : Prop := Obeys BaseDirAt p
def long (n : Nat) : A := .ok (.str (List.replicate n 100))
def bsW (b : A) (d : A := txt "/tmp") (n : A := txt "posix") : World := slW [("name", n)] [("gettempdir", [b]), ("_get_default_tempdir", [d])]
def nf : A := oops "FileNotFoundError" ["OSError"]
/-- No room is kept for the name of the socket; or one byte less. -/
theorem baseDir_wrong1 : ¬BaseDirL (fun a => baseDir { a with reserved := 0 }) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 80)) (by decide +kernel)
theorem baseDir_wrong2 : ¬BaseDirL (fun a => baseDir { a with reserved := a.reserved - 1 }) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 76)) (by decide +kernel)
/-- _SUN_PATH_MAX is always 108. -/
theorem baseDir_wrong3 : ¬BaseDirL (fun a => baseDir { a with max := 108 }) := wr baseDir_iff ⟨.obj 1, 32, 92⟩ (bsW (long 70)) (by decide +kernel)
/-- The list of directories is not given. -/
theorem baseDir_wrong4 : ¬BaseDirL (fun a => giving "_get_default_tempdir" (fun _ => []) (baseDir a)) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 80)) (by decide +kernel)
theorem baseDir_wrong5 : ¬BaseDirL (fun a => skip "warn" (baseDir a)) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 80)) (by decide +kernel)
/-- Windows has sockets with a path. -/
theorem baseDir_wrong6 : ¬BaseDirL (fun a => seenAs "name" (txt "posix") (baseDir a)) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 5) (n := txt "nt")) (by decide +kernel)
/-- When no directory is found the answer is None. -/
theorem baseDir_wrong7 : ¬BaseDirL (fun a => give0 (baseDir a)) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 80) nf) (by decide +kernel)
/-- Another OSError counts as no directory. -/
theorem baseDir_wrong8 : ¬BaseDirL (fun a => heard "_get_default_tempdir" nf (baseDir a)) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 80) (oops "PermissionError" ["OSError"])) (by decide +kernel)
/-- The assert is left out. -/
theorem baseDir_wrong9 : ¬BaseDirL (fun a => turned "AssertionError" (.str (List.replicate 90 100)) (baseDir a)) := wr baseDir_iff ⟨.obj 1, 32, 108⟩ (bsW (long 80) (long 90)) (by decide +kernel)

def GetTempDirL (p : Unit → M V) : Prop := Obeys GetTempDirAt p
def gtW (got : A := .ok .none) (mk : A := txt "/t") : World := slW [("_config", o 2)] [(curP, [o 4]), ("get", [got]), ("_get_base_temp_dir", [txt "/tmp"]), ("tempfile.mkdtemp", [mk])]
theorem getTempDir_wrong1 : ¬GetTempDirL (fun a => altered (fun c => if target c = cs "tempfile.mkdtemp" then { c with kw := (cs "prefix", st "tmp") :: c.kw.drop 1 } else c) (getTempDir a)) := wr getTempDir_iff () gtW (by decide +kernel)
theorem getTempDir_wrong2 : ¬GetTempDirL (fun a => altered (fun c => if target c = cs "tempfile.mkdtemp" then { c with kw := c.kw.take 1 } else c) (getTempDir a)) := wr getTempDir_iff () gtW (by decide +kernel)
/-- The directory is never removed; or at the usual priority, before the finalizers that use it. -/
theorem getTempDir_wrong3 : ¬GetTempDirL (fun a => skip "Finalize" (getTempDir a)) := wr getTempDir_iff () gtW (by decide +kernel)
theorem getTempDir_wrong4 : ¬GetTempDirL (fun a => altered (fun c => if target c = cs "Finalize" then { c with kw := c.kw.take 1 ++ [(cs "exitpriority", .int 0)] } else c) (getTempDir a)) := wr getTempDir_iff () gtW (by decide +kernel)
/-- The directory is not kept for the next call; or the one that is kept is not used. -/
theorem getTempDir_wrong5 : ¬GetTempDirL (fun a => lacking (isFn "[]=") (getTempDir a)) := wr getTempDir_iff () gtW (by decide +kernel)
theorem getTempDir_wrong6 : ¬GetTempDirL (fun a => heard "get" (.ok .none) (getTempDir a)) := wr getTempDir_iff () (gtW (txt "/old")) (by decide +kernel)
/-- `if not tempdir` in the place of `if tempdir is None` -/
theorem getTempDir_wrong7 : ¬GetTempDirL (fun a => do let v ← getTempDir a; if v = st "" then heard "get" (.ok .none) (getTempDir a) else return v) := wr getTempDir_iff () (gtW (txt "")) (by decide +kernel)
theorem getTempDir_wrong8 : ¬GetTempDirL (fun a => passes "OSError" (getTempDir a)) := wr getTempDir_iff () (gtW (mk := oops "OSError")) (by decide +kernel)

def HasTempL (p : Unit → M V) : Prop := Obeys HasTempAt p
def htW (b : A := txt "/tmp") (f : A := o 5) : World := slW [] [("_get_base_temp_dir", [b]), ("tempfile.NamedTemporaryFile", [f])]
/-- No base directory counts as one that can be written. -/
theorem hasTemp_wrong1 : ¬HasTempL (fun a => onAnswer (fun _ => .bool true) (hasTemp a)) := wr hasTemp_iff () (htW (.ok .none)) (by decide +kernel)
/-- An OSError of either call goes on. -/
theorem hasTemp_wrong2 : ¬HasTempL (fun _ => do let _ ← call "import" [st "tempfile"]; let p ← call "_get_base_temp_dir" [tempV]; if p = .none then return .bool false else hasTemp ()) := wr hasTemp_iff () (htW (oops "OSError")) (by decide +kernel)
theorem hasTemp_wrong3 : ¬HasTempL (fun _ => do let _ ← call "import" [st "tempfile"]; let p ← call "_get_base_temp_dir" [tempV]; let f ← call "tempfile.NamedTemporaryFile" [] [(cs "dir", p)]; within f fun _ => return V.bool true) := wr hasTemp_iff () (htW (f := oops "PermissionError" ["OSError"])) (by decide +kernel)
/-- Every exception means no. -/
theorem hasTemp_wrong4 : ¬HasTempL (fun a => turned "ValueError" (.bool false) (hasTemp a)) := wr hasTemp_iff () (htW (f := oops "ValueError")) (by decide +kernel)
/-- The file is made in the usual directory; or it is not closed. -/
theorem hasTemp_wrong5 : ¬HasTempL (fun a => noKw "tempfile.NamedTemporaryFile" (hasTemp a)) := wr hasTemp_iff () htW (by decide +kernel)
theorem hasTemp_wrong6 : ¬HasTempL (fun a => lacking (isFn "with end") (hasTemp a)) := wr hasTemp_iff () htW (by decide +kernel)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu
