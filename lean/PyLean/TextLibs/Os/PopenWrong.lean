import PyLean.TextLibs.Os.Popen
import PyLean.TextLibs.Os.EnvironWrong

/-! Wrong functions that the laws of Os/Popen.lean refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def pS : S := have_ [("os.PathLike", .obj 7), ("subprocess.PIPE", .int (-1)), ("os.name", st "posix"), ("self._stream", .obj 1), ("self._proc", .obj 2)]
def pNs : List String := ["self._stream", "self._proc"]
theorem popen_wrong {p} (m b w) (d : look pNs (p (st "ls") m b w pS) ≠ look pNs (popenA (st "ls") m b w pS)) : ¬PopenLaw p := fun L => off pNs (popen_iff.1 (L _ m b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) w pS)) d
/-- The default mode is w. -/
theorem popen_wrong1 : ¬PopenLaw (fun c m b => popenA c (some (dflt m (st "w"))) b) := popen_wrong none none (tell [o 8, o 9, o 10]) (by decide +kernel)
/-- The command is run without a shell. -/
theorem popen_wrong2 : ¬PopenLaw (fun c m b => altered (renamed "subprocess.Popen" fun c => { c with kw := (cs "shell", .bool false) :: c.kw.drop 1 }) (popenA c m b)) := popen_wrong none none (tell [o 8, o 9, o 10]) (by decide +kernel)
/-- The size of the buffer is dropped. -/
theorem popen_wrong3 : ¬PopenLaw (fun c m b => altered (renamed "subprocess.Popen" fun c => { c with kw := c.kw.dropLast }) (popenA c m b)) := popen_wrong none none (tell [o 8, o 9, o 10]) (by decide +kernel)
/-- Without a buffer it goes on. -/
theorem popen_wrong4 : ¬PopenLaw (fun c m b => popenA c m (if b = some (.int 0) then none else b)) := popen_wrong none (some (.int 0)) (tell [o 8, o 9, o 10]) (by decide +kernel)
/-- The other end of the pipe is given for w. -/
theorem popen_wrong5 : ¬PopenLaw (fun c m b => altered (renamed "getattr" fun c => { c with args := c.args.take 1 ++ [st "stdout"] }) (popenA c m b)) := popen_wrong (some (st "w")) none (tell [o 8, o 9, o 10]) (by decide +kernel)
/-- Only the class str itself is taken for a command (`type(cmd) is not str`). -/
theorem popen_wrong6 : ¬PopenLaw (fun c m b => if isStr c = true then popenA c m b else do let t ← typeStr c; raise (typeX (cs "invalid cmd type (" ++ (t ++ cs ", expected string)")))) := fun L =>
  off pNs (popen_iff.1 (L (.obj 3) none none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell [yes, o 9, o 10]) pS)) (by decide +kernel)
/-- The mode is put in a tuple of its own (`% (mode,)`). -/
theorem popen_wrong7 : ¬PopenLaw (fun c m b => tryX (popenA c m b) ["TypeError"] fun _ => raise (builtinX "ValueError" [] (cs "invalid mode ()"))) := popen_wrong (some (Dt.tupleV [])) none (tell []) (by decide +kernel)
/-- Only a tuple itself is taken apart by `%` (`(mode,) if type(mode) is not tuple else mode`), and a namedtuple is told by its repr. -/
theorem popen_wrong8 : ¬PopenLaw (fun c m b w s => popenA c m b w { s with attrs := fun n => if (cs "members of ").isPrefixOf n then none else s.attrs n }) := fun L =>
  off [] (popen_iff.1 (L (st "ls") (some (.obj 5)) none _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (tell [.ok (.bool false), .ok (.bool false), .ok (st "C(a=1, b=2)")]) (have_ [("members of 5", V.list [.int 1, .int 2])]))) (by decide +kernel)
theorem wrapInit_wrong {p : V → V → M V} (d : look pNs (p (.obj 5) (.obj 6) (tell []) pS) ≠ look pNs (wrapInit (.obj 5) (.obj 6) (tell []) pS)) : ¬WrapInitLaw p := fun L => by
  obtain ⟨s', e, l, h1, h2, _⟩ := L (.obj 5) (.obj 6) (tell []) pS
  apply d; rw [e]; unfold look; simp only [pNs, List.map_cons, List.map_nil, l, h1, h2]; rfl
/-- Stream and process are the wrong way round. -/
theorem wrapInit_wrong1 : ¬WrapInitLaw (fun a b => wrapInit b a) := wrapInit_wrong  (by decide +kernel)
/-- The process is not kept. -/
theorem wrapInit_wrong2 : ¬WrapInitLaw (fun a _ => do puts [(cs "self._stream", a)]; return .none) := wrapInit_wrong  (by decide +kernel)
/-- The stream is closed at once. -/
theorem wrapInit_wrong3 : ¬WrapInitLaw (fun a b => do let _ ← call "close" [a]; wrapInit a b) := wrapInit_wrong  (by decide +kernel)
theorem wrapClose_wrong {p} (w) (d : look pNs (p w pS) ≠ look pNs (wrapClose w pS)) : ¬WrapCloseLaw p := fun L => off pNs (wrapClose_iff.1 (L w pS)) d
/-- The code is the result as it is. -/
theorem wrapClose_wrong1 : ¬WrapCloseLaw (do let _ ← call "close" [← streamM]; let c ← call "wait" [← procM]; sameM c (.int 0) (return .none) (return c)) := wrapClose_wrong (tell [ok, .ok (.int 3)]) (by decide +kernel)
/-- The code 0 is the result 0. -/
theorem wrapClose_wrong2 : ¬WrapCloseLaw (do match ← wrapClose with | .none => return .int 0 | v => return v) := wrapClose_wrong (tell [ok, .ok (.int 0)]) (by decide +kernel)
/-- The process is waited for before the stream is closed, which can last for ever. -/
theorem wrapClose_wrong3 : ¬WrapCloseLaw (do let c ← call "wait" [← procM]; let _ ← call "close" [← streamM]; sameM c (.int 0) (return .none) (shifted c)) := wrapClose_wrong (tell [ok, .ok (.int 0)]) (by decide +kernel)
/-- An error of the stream is dropped. -/
theorem wrapClose_wrong4 : ¬WrapCloseLaw (do let _ ← tryX (call "close" [← streamM]) ["OSError"] (fun _ => return .none); let c ← call "wait" [← procM]; sameM c (.int 0) (return .none) (shifted c)) := wrapClose_wrong (tell [osE, .ok (.int 0)]) (by decide +kernel)
theorem wrapEnter_wrong {p} (d : look pNs (p (tell [o 8]) pS) ≠ look pNs (wrapEnter (tell [o 8]) pS)) : ¬WrapEnterLaw p := fun L => off pNs (L _ pS) d
/-- It gives the stream. -/
theorem wrapEnter_wrong1 : ¬WrapEnterLaw (streamM) := wrapEnter_wrong  (by decide +kernel)
/-- It gives nothing. -/
theorem wrapEnter_wrong2 : ¬WrapEnterLaw (return .none) := wrapEnter_wrong  (by decide +kernel)
/-- The stream is entered. -/
theorem wrapEnter_wrong3 : ¬WrapEnterLaw (do let _ ← call "__enter__" [← streamM]; return me) := wrapEnter_wrong  (by decide +kernel)
theorem wrapExit_wrong {p : List V → M V} (w) (d : look pNs (p [.none] w pS) ≠ look pNs (wrapExit w pS)) : ¬WrapExitLaw p := fun L => off pNs (show _ = wrapExit w pS from (on_iff (k := fun _ s => (.ok V.none, s)) fun _ _ => Iff.rfl).1 (L [.none] w pS)) d
/-- The answer of close is the result, so that an exit code hides an exception. -/
theorem wrapExit_wrong1 : ¬WrapExitLaw (fun _ => call "self.close") := wrapExit_wrong (tell [.ok (.int 256)]) (by decide +kernel)
/-- Only the stream is closed. -/
theorem wrapExit_wrong2 : ¬WrapExitLaw (fun _ => do let _ ← call "close" [← streamM]; return .none) := wrapExit_wrong (tell [ok]) (by decide +kernel)
/-- An error of close is dropped. -/
theorem wrapExit_wrong3 : ¬WrapExitLaw (fun _ => tryX wrapExit ["OSError"] fun _ => return .none) := wrapExit_wrong (tell [osE]) (by decide +kernel)
theorem wrapGetattr_wrong {p} (w) (d : look pNs (p (st "read") w pS) ≠ look pNs (wrapGetattr (st "read") w pS)) : ¬WrapGetattrLaw p := fun L => off pNs ((ofStream_iff (w := w) (k := fun f s => w.ask "getattr" [f, st "read"] s) fun _ => Iff.rfl).1 (L (st "read") w pS)) d
/-- The process is asked. -/
theorem wrapGetattr_wrong1 : ¬WrapGetattrLaw (fun n => do call "getattr" [← procM, n]) := wrapGetattr_wrong (tell [o 8]) (by decide +kernel)
/-- A name that is not there gives None. -/
theorem wrapGetattr_wrong2 : ¬WrapGetattrLaw (fun n => tryX (wrapGetattr n) ["AttributeError"] fun _ => return .none) := wrapGetattr_wrong (tell [AE]) (by decide +kernel)
/-- Another name is asked for. -/
theorem wrapGetattr_wrong3 : ¬WrapGetattrLaw (fun _ => wrapGetattr (st "name")) := wrapGetattr_wrong (tell [o 8]) (by decide +kernel)
theorem wrapIter_wrong {p} (w) (d : look pNs (p w pS) ≠ look pNs (wrapIter w pS)) : ¬WrapIterLaw p := fun L => off pNs ((ofStream_iff (w := w) (k := fun f s => w.ask "iter" [f] s) fun _ => Iff.rfl).1 (L w pS)) d
/-- It is its own iterator. -/
theorem wrapIter_wrong1 : ¬WrapIterLaw (return me) := wrapIter_wrong (tell [o 8]) (by decide +kernel)
/-- All lines are read at once. -/
theorem wrapIter_wrong2 : ¬WrapIterLaw (do call "readlines" [← streamM]) := wrapIter_wrong (tell [o 8]) (by decide +kernel)
/-- The stream itself is given. -/
theorem wrapIter_wrong3 : ¬WrapIterLaw (streamM) := wrapIter_wrong (tell [o 8]) (by decide +kernel)
theorem fdopen_wrong {p} (f m e w) (d : look pNs (p f m none e [] [] w pS) ≠ look pNs (fdopenA f m none e [] [] w pS)) : ¬FdopenLaw p := fun L => off pNs (fdopen_iff.1 (L f m none e [] [] _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) w pS)) d
/-- A path is taken too. -/
theorem fdopen_wrong1 : ¬FdopenLaw (fun f m b e a k => if isStr f = true then fdopenA (.int 0) m b e a k else fdopenA f m b e a k) := fdopen_wrong (st "f") none none (tell [tx "utf-8", o 8]) (by decide +kernel)
/-- The encoding goes on as it is. -/
theorem fdopen_wrong2 : ¬FdopenLaw (fun f m b e a k => call "io.open" ([f, dflt m (st "r"), dflt b (.int (-1)), dflt e .none] ++ a) k) := fdopen_wrong (.int 3) none none (tell [tx "utf-8", o 8]) (by decide +kernel)
/-- The encoding is asked for in binary mode too. -/
theorem fdopen_wrong3 : ¬FdopenLaw (fun f m b e a k => do let e ← call "io.text_encoding" [dflt e .none]; call "io.open" ([f, dflt m (st "r"), dflt b (.int (-1)), e] ++ a) k) := fdopen_wrong (.int 3) (some (st "rb")) none (tell [tx "utf-8", o 8]) (by decide +kernel)
/-- The buffer is dropped. -/
theorem fdopen_wrong4 : ¬FdopenLaw (fun f m b e a k => altered (renamed "io.open" fun c => { c with args := c.args.take 2 ++ c.args.drop 3 }) (fdopenA f m b e a k)) := fdopen_wrong (.int 3) none none (tell [tx "utf-8", o 8]) (by decide +kernel)
/-- Only int and bool themselves are taken for a number (`type(fd) not in (int, bool)`). -/
theorem fdopen_wrong5 : ¬FdopenLaw (fun f m b e a k => if isInt f = true then fdopenA f m b e a k else do let t ← typeStr f; raise (typeX (cs "invalid fd type (" ++ (t ++ cs ", expected integer)")))) := fdopen_wrong (.obj 3) none none (tell [yes, tx "utf-8", o 8]) (by decide +kernel)
theorem pathLikeFspath_wrong {p : V → M V} (d : look pNs (p (.obj 1) (tell []) pS) ≠ look pNs (pathLikeFspath (tell []) pS)) : ¬PathLikeFspathLaw p := fun L => off pNs (L (.obj 1) (tell []) pS) d
/-- The object is its own path. -/
theorem pathLikeFspath_wrong1 : ¬PathLikeFspathLaw (fun x => return x) := pathLikeFspath_wrong  (by decide +kernel)
/-- The error is a TypeError. -/
theorem pathLikeFspath_wrong2 : ¬PathLikeFspathLaw (fun _ => raise (typeX [])) := pathLikeFspath_wrong  (by decide +kernel)
/-- NotImplemented is given and not raised as an error. -/
theorem pathLikeFspath_wrong3 : ¬PathLikeFspathLaw (fun _ => return .meth (cs "NotImplemented")) := pathLikeFspath_wrong  (by decide +kernel)
/-- os.PathLike is the class 7 in pS. -/
theorem subclassHook_wrong {p} (c x w) (d : look pNs (p c x w pS) ≠ look pNs (subclassHook c x w pS)) : ¬SubclassHookLaw p := fun L => off pNs (subclassHook_iff.1 (L c x w pS)) d
def checked (x : V) : M V := call "_check_methods" [x, st "__fspath__"]
/-- Subclasses of PathLike ask in the same way (`issubclass(cls, PathLike)`). -/
theorem subclassHook_wrong1 : ¬SubclassHookLaw (fun c x => do if (← call "issubclass" [.obj c, ← nameM "PathLike"]).truth = true then checked x else return .meth (cs "NotImplemented")) := subclassHook_wrong 8 (.obj 4) (tell [yes]) (by decide +kernel)
/-- The answer for them is False. -/
theorem subclassHook_wrong2 : ¬SubclassHookLaw (fun c x => if c = 7 then subclassHook c x else return .bool false) := subclassHook_wrong 8 (.obj 4) (tell [yes]) (by decide +kernel)
/-- Another method is asked for. -/
theorem subclassHook_wrong3 : ¬SubclassHookLaw (fun c x => altered (renamed "_check_methods" fun c => { c with args := c.args.take 1 ++ [st "__str__"] }) (subclassHook c x)) := subclassHook_wrong 7 (.obj 4) (tell [yes]) (by decide +kernel)
/-- The other class is compared (`subclass is PathLike`). -/
theorem subclassHook_wrong4 : ¬SubclassHookLaw (fun _ x => do if x = (← nameM "PathLike") then checked x else return .meth (cs "NotImplemented")) := subclassHook_wrong 7 (.obj 4) (tell [yes]) (by decide +kernel)
/-- The name of the class is compared (`cls.__name__ == 'PathLike'`), which a subclass can have too. -/
theorem subclassHook_wrong5 : ¬SubclassHookLaw (fun c x => do if (← call "getattr" [.obj c, st "__name__"]) = st "PathLike" then checked x else return .meth (cs "NotImplemented")) := subclassHook_wrong 8 (.obj 4) (tell [tx "PathLike"]) (by decide +kernel)
theorem processCpuCount_wrong {p} (w) (d : look pNs (p w pS) ≠ look pNs (processCpuCount w pS)) : ¬ProcessCpuCountLaw p := fun L => off pNs ((on_iff (k := fun a s => w.ask "len" [a] s) fun _ _ => Iff.rfl).1 (L w pS)) d
/-- All CPUs of the machine are counted. -/
theorem processCpuCount_wrong1 : ¬ProcessCpuCountLaw (call "cpu_count") := processCpuCount_wrong (tell [o 8, .ok (.int 4)]) (by decide +kernel)
/-- Another process is asked. -/
theorem processCpuCount_wrong2 : ¬ProcessCpuCountLaw (altered (renamed "sched_getaffinity" fun c => { c with args := [.int 1] }) processCpuCount) := processCpuCount_wrong (tell [o 8, .ok (.int 4)]) (by decide +kernel)
/-- An error gives None. -/
theorem processCpuCount_wrong3 : ¬ProcessCpuCountLaw (tryX processCpuCount ["OSError"] fun _ => return .none) := processCpuCount_wrong (tell [osE]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
