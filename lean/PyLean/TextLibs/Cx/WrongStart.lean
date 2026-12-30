import PyLean.TextLibs.Cx.Start
import PyLean.TextLibs.Cx.WrongBase

/-! Lib/multiprocessing/context.py: wrong functions that the laws of Cx/Start.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def pfW (r : A := o 9) : World := slW [("Process", o 6)] [("_default_context.get_context", [o 5]), ("_Popen", [r]), ("_after_fork", [r])]
def plW (r : A := o 9) : World := slW [] [("_get_platform_default_context", [r])]
/-- actual is what _actual_context gives, each time that it is read. -/
def dcW (actual : A) : World := slW [("_actual_context", actual), ("_default_context", o 4), ("_name", txt "spawn")] [("get_context", [o 7])]
def anW (n : String) : World := slW [("_default_context", o 4)] [("get_start_method", [txt n])]
def hsW (have' : A := yes) (plat : String := "linux") (tmp : A := yes) : World := slW [("HAVE_SEND_HANDLE", have'), ("platform", txt plat)] [("import", [o 7]), ("_has_writeable_tempdir", [tmp])]
def gpW (r : A := o 9) : World := g3 r w0
def msW (p : A := o 9) : World := slW [("__name__", txt "Lock"), ("__qualname__", txt "A.Lock")] [("get_spawning_popen", [p]), ("type", [o 5])]
/-- The process is not given. -/
theorem procPopen_wrong1 : ¬Law (fun x => OfDefaultAt "_Popen" [x]) (fun _ => ofDefault "_Popen" []) := refutedBy (ofDefault_iff (n := "_Popen") (l := [_])) (.obj 3) pfW
/-- Nothing is given back. -/
theorem procPopen_wrong2 : ¬Law (fun x => OfDefaultAt "_Popen" [x]) (fun x => andV .none (ofDefault "_Popen" [x])) := refutedBy (ofDefault_iff (n := "_Popen") (l := [_])) (.obj 3) pfW
/-- The context itself is asked. -/
theorem procPopen_wrong3 : ¬Law (fun x => OfDefaultAt "_Popen" [x]) (fun x => do let v ← me (← fn "_default_context.get_context") "_Popen" [x]; return v) := refutedBy (ofDefault_iff (n := "_Popen") (l := [_])) (.obj 3) pfW
/-- An error is not reported. -/
theorem procPopen_wrong4 : ¬Law (fun x => OfDefaultAt "_Popen" [x]) (fun x => passL "OSError" (ofDefault "_Popen" [x])) := refutedBy (ofDefault_iff (n := "_Popen") (l := [_])) (.obj 3) (pfW ose)
/-- Nothing is done. -/
theorem procFork_wrong1 : ¬Law (fun _ : Unit => OfDefaultAt "_after_fork" []) (fun _ => return .none) := refutedBy (ofDefault_iff (n := "_after_fork") (l := [])) () pfW
/-- Nothing is given back. -/
theorem procFork_wrong2 : ¬Law (fun _ : Unit => OfDefaultAt "_after_fork" []) (fun _ => andV .none (ofDefault "_after_fork" [])) := refutedBy (ofDefault_iff (n := "_after_fork") (l := [])) () pfW
/-- _Popen() in its place -/
theorem procFork_wrong3 : ¬Law (fun _ : Unit => OfDefaultAt "_after_fork" []) (fun _ => ofDefault "_Popen" []) := refutedBy (ofDefault_iff (n := "_after_fork") (l := [])) () pfW
/-- An error is not reported. -/
theorem procFork_wrong4 : ¬Law (fun _ : Unit => OfDefaultAt "_after_fork" []) (fun _ => passL "OSError" (ofDefault "_after_fork" [])) := refutedBy (ofDefault_iff (n := "_after_fork") (l := [])) () (pfW ose)
/-- The context is dropped. -/
theorem defaultInit_wrong1 : ¬Law DefaultInitAt (fun a => defaultInit (a.1, none)) := refutedBy defaultInit_iff ((me1, some (.obj 3))) w0
/-- It is the actual one at once. -/
theorem defaultInit_wrong2 : ¬Law DefaultInitAt (fun a => setTo "_actual_context" (.obj 3) (defaultInit a)) := refutedBy defaultInit_iff ((me1, some (.obj 3))) w0
/-- _actual_context is not made. -/
theorem defaultInit_wrong3 : ¬Law DefaultInitAt (fun a => ns "_actual_context" (defaultInit a)) := refutedBy defaultInit_iff ((me1, some (.obj 3))) w0
/-- None is stored too, which hides the cached property. -/
theorem defaultInit_wrong4 : ¬Law DefaultInitAt (fun a => do let _ ← sets a.1 "_default_context" (dflt a.2 .none); let _ ← sets a.1 "_actual_context" .none; return .none) := refutedBy defaultInit_iff ((me1, none)) w0
/-- Always spawn -/
theorem platformCtx_wrong1 : ¬Law PlatformCtxAt (fun _ => return ctxOf (cs "spawn")) := refutedBy platformCtx_iff me1 plW
/-- Nothing is given back. -/
theorem platformCtx_wrong2 : ¬Law PlatformCtxAt (fun a => andV .none (platformCtx a)) := refutedBy platformCtx_iff me1 plW
/-- An error is not reported. -/
theorem platformCtx_wrong3 : ¬Law PlatformCtxAt (fun a => passL "OSError" (platformCtx a)) := refutedBy platformCtx_iff me1 (plW ose)
/-- The default is not kept. -/
theorem getDefault_wrong1 : ¬Law (GetDefaultAt false) (fun a => ns "_actual_context" (getDefault false a)) := refutedBy getDefault_iff ((me1, none)) (dcW ok)
/-- The default always -/
theorem getDefault_wrong2 : ¬Law (GetDefaultAt false) (fun a => do let c ← rd a.1 "_default_context"; return c) := refutedBy getDefault_iff ((me1, none)) (dcW (o 5))
/-- The method is left out. -/
theorem getDefault_wrong3 : ¬Law (GetDefaultAt false) (fun a => getDefault false (a.1, none)) := refutedBy getDefault_iff ((me1, some (st "fork"))) (dcW (o 5))
/-- A named method is kept as the actual one. -/
theorem getDefault_wrong4 : ¬Law (GetDefaultAt false) (fun a => do let c ← getDefault false a; let _ ← sets a.1 "_actual_context" c; return c) := refutedBy getDefault_iff ((me1, some (st "fork"))) (dcW (o 5))
/-- self for None, as BaseContext does -/
theorem getDefault_wrong5 : ¬Law (GetDefaultAt false) (getCtx false) := refutedBy getDefault_iff ((me1, none)) (dcW (o 5))
/-- It is set again without force. -/
theorem setDefault_wrong1 : ¬Law SetDefaultAt (fun a => setDefault (a.1, a.2.1, some (.bool true))) := refutedBy setDefault_iff ((me1, st "fork", none)) (dcW (o 5))
/-- force is dropped. -/
theorem setDefault_wrong2 : ¬Law SetDefaultAt (fun a => setDefault (a.1, a.2.1, none)) := refutedBy setDefault_iff ((me1, st "spawn", some (.bool true))) (dcW (o 5))
/-- None with force gives the default at once. -/
theorem setDefault_wrong3 : ¬Law SetDefaultAt (fun a => do let c ← me a.1 "get_context" [a.2.1]; let _ ← sets a.1 "_actual_context" c; return .none) := refutedBy setDefault_iff ((me1, .none, some (.bool true))) (dcW ok)
/-- A ValueError -/
theorem setDefault_wrong4 : ¬Law SetDefaultAt (fun a => do match ← tryL (setDefault a) ["RuntimeError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "context has already been set")) | .inr v => return v) := refutedBy setDefault_iff ((me1, st "fork", none)) (dcW (o 5))
/-- Nothing is stored. -/
theorem setDefault_wrong5 : ¬Law SetDefaultAt (fun a => ns "_actual_context" (setDefault a)) := refutedBy setDefault_iff ((me1, st "fork", none)) (dcW ok)
/-- None without force leaves it empty. -/
theorem setDefault_wrong6 : ¬Law SetDefaultAt (fun a => if a.2.1 = .none then do let _ ← sets a.1 "_actual_context" .none; return .none else setDefault a) := refutedBy setDefault_iff ((me1, .none, none)) (dcW ok)
/-- None is always allowed. -/
theorem startName_wrong1 : ¬Law StartNameAt (fun a => startName (a.1, some (.bool true))) := refutedBy startName_iff ((me1, none)) (dcW ok)
/-- allow_none is dropped, and the default is locked. -/
theorem startName_wrong2 : ¬Law StartNameAt (fun a => startName (a.1, none)) := refutedBy startName_iff ((me1, some (.bool true))) (dcW ok)
/-- The default is not kept. -/
theorem startName_wrong3 : ¬Law StartNameAt (fun a => ns "_actual_context" (startName a)) := refutedBy startName_iff ((me1, none)) (dcW ok)
/-- The context and not its name -/
theorem startName_wrong4 : ¬Law StartNameAt (fun a => do let _ ← startName a; let c ← rd a.1 "_actual_context"; return c) := refutedBy startName_iff ((me1, none)) (dcW (o 5))
/-- The default is not the first. -/
theorem allNames_wrong1 : ¬Law (AllNamesAt false) (fun a => do let _ ← allNames false a; let v ← lift (newOf ((startNames false).map .str)); return v) := refutedBy allNames_iff me1 (anW "spawn")
/-- The default is there twice. -/
theorem allNames_wrong2 : ¬Law (AllNamesAt false) (fun a => do let d ← me (← rd a "_default_context") "get_start_method"; let v ← lift (newOf (d :: (startNames false).map .str)); return v) := refutedBy allNames_iff me1 (anW "spawn")
/-- The names of Windows -/
theorem allNames_wrong3 : ¬Law (AllNamesAt false) (allNames true) := refutedBy allNames_iff me1 (anW "spawn")
/-- A tuple -/
theorem allNames_wrong4 : ¬Law (AllNamesAt false) (fun a => do let _ ← allNames false a; return V.list ((startNames false).map .str)) := refutedBy allNames_iff me1 (anW "fork")
/-- Only the default -/
theorem allNames_wrong5 : ¬Law (AllNamesAt false) (fun a => do let d ← me (← rd a "_default_context") "get_start_method"; let v ← lift (newOf [d]); return v) := refutedBy allNames_iff me1 (anW "fork")
/-- Another module -/
theorem forkPopen_wrong1 : ¬Law (PopenOfAt "popen_fork") (popenOf "popen_spawn_posix") := refutedBy popenOf_iff (.obj 3) mkW
/-- The process is not given. -/
theorem forkPopen_wrong2 : ¬Law (PopenOfAt "popen_fork") (fun _ => plainly "popen_fork" "Popen" [] []) := refutedBy popenOf_iff (.obj 3) mkW
/-- Nothing is given back. -/
theorem forkPopen_wrong3 : ¬Law (PopenOfAt "popen_fork") (fun x => andV .none (popenOf "popen_fork" x)) := refutedBy popenOf_iff (.obj 3) mkW
/-- An error is not reported. -/
theorem forkPopen_wrong4 : ¬Law (PopenOfAt "popen_fork") (fun x => passL "OSError" (popenOf "popen_fork" x)) := refutedBy popenOf_iff (.obj 3) (mkW ose)
/-- Another module -/
theorem spawnPopen_wrong1 : ¬Law (PopenOfAt "popen_spawn_posix") (popenOf "popen_fork") := refutedBy popenOf_iff (.obj 3) mkW
/-- The process is not given. -/
theorem spawnPopen_wrong2 : ¬Law (PopenOfAt "popen_spawn_posix") (fun _ => plainly "popen_spawn_posix" "Popen" [] []) := refutedBy popenOf_iff (.obj 3) mkW
/-- Nothing is given back. -/
theorem spawnPopen_wrong3 : ¬Law (PopenOfAt "popen_spawn_posix") (fun x => andV .none (popenOf "popen_spawn_posix" x)) := refutedBy popenOf_iff (.obj 3) mkW
/-- An error is not reported. -/
theorem spawnPopen_wrong4 : ¬Law (PopenOfAt "popen_spawn_posix") (fun x => passL "OSError" (popenOf "popen_spawn_posix" x)) := refutedBy popenOf_iff (.obj 3) (mkW ose)
/-- Another module -/
theorem serverPopen_wrong1 : ¬Law (PopenOfAt "popen_forkserver") (popenOf "popen_fork") := refutedBy popenOf_iff (.obj 3) mkW
/-- The process is not given. -/
theorem serverPopen_wrong2 : ¬Law (PopenOfAt "popen_forkserver") (fun _ => plainly "popen_forkserver" "Popen" [] []) := refutedBy popenOf_iff (.obj 3) mkW
/-- Nothing is given back. -/
theorem serverPopen_wrong3 : ¬Law (PopenOfAt "popen_forkserver") (fun x => andV .none (popenOf "popen_forkserver" x)) := refutedBy popenOf_iff (.obj 3) mkW
/-- An error is not reported. -/
theorem serverPopen_wrong4 : ¬Law (PopenOfAt "popen_forkserver") (fun x => passL "OSError" (popenOf "popen_forkserver" x)) := refutedBy popenOf_iff (.obj 3) (mkW ose)
/-- Another module -/
theorem winPopen_wrong1 : ¬Law (PopenOfAt "popen_spawn_win32") (popenOf "popen_spawn_posix") := refutedBy popenOf_iff (.obj 3) mkW
/-- The process is not given. -/
theorem winPopen_wrong2 : ¬Law (PopenOfAt "popen_spawn_win32") (fun _ => plainly "popen_spawn_win32" "Popen" [] []) := refutedBy popenOf_iff (.obj 3) mkW
/-- Nothing is given back. -/
theorem winPopen_wrong3 : ¬Law (PopenOfAt "popen_spawn_win32") (fun x => andV .none (popenOf "popen_spawn_win32" x)) := refutedBy popenOf_iff (.obj 3) mkW
/-- An error is not reported. -/
theorem winPopen_wrong4 : ¬Law (PopenOfAt "popen_spawn_win32") (fun x => passL "OSError" (popenOf "popen_spawn_win32" x)) := refutedBy popenOf_iff (.obj 3) (mkW ose)
/-- Nothing is checked, as in the base class. -/
theorem forkserverThere_wrong1 : ¬Law ForkserverThereAt (nothing) := no_lawG forkserverThere_iff ["context.reduction"] 40 me1 (hsW no) rS (by decide +kernel)
/-- False is given. -/
theorem forkserverThere_wrong2 : ¬Law ForkserverThereAt (fun a => do match ← tryL (forkserverThere a) ["ValueError"] with | .inl _ => return .bool false | .inr v => return v) := no_lawG forkserverThere_iff ["context.reduction"] 40 me1 (hsW no) rS (by decide +kernel)
/-- The wrong way round -/
theorem forkserverThere_wrong3 : ¬Law ForkserverThereAt (fun _ => do let r ← lift gR; if (← is (← rd r "HAVE_SEND_HANDLE")) = true then fail (builtinX "ValueError" [] (cs "forkserver start method not available")) else return .none) := no_lawG forkserverThere_iff ["context.reduction"] 40 me1 hsW rS (by decide +kernel)
/-- A missing global is no error. -/
theorem forkserverThere_wrong4 : ¬Law ForkserverThereAt (fun a => passL "NameError" (forkserverThere a)) := no_lawG forkserverThere_iff ["context.reduction"] 40 me1 hsW s0 (by decide +kernel)
/-- fork, as before 3.14 -/
theorem platformDefault_wrong1 : ¬Law PlatformDefaultAt (fun _ => return ctxOf (cs "fork")) := no_lawG platformDefault_iff ["context.reduction"] 40 () hsW rS (by decide +kernel)
/-- forkserver on macOS too -/
theorem platformDefault_wrong2 : ¬Law PlatformDefaultAt (fun a => seeA "platform" (txt "linux") (platformDefault a)) := no_lawG platformDefault_iff ["context.reduction"] 40 () (hsW (plat := "darwin")) rS (by decide +kernel)
/-- The temporary directory is not looked at (gh-155717). -/
theorem platformDefault_wrong3 : ¬Law PlatformDefaultAt (fun a => hear "_has_writeable_tempdir" yes (platformDefault a)) := no_lawG platformDefault_iff ["context.reduction"] 40 () (hsW (tmp := no)) rS (by decide +kernel)
/-- HAVE_SEND_HANDLE is not looked at. -/
theorem platformDefault_wrong4 : ¬Law PlatformDefaultAt (fun a => seeA "HAVE_SEND_HANDLE" yes (platformDefault a)) := no_lawG platformDefault_iff ["context.reduction"] 40 () (hsW no) rS (by decide +kernel)
/-- Always spawn -/
theorem platformDefault_wrong5 : ¬Law PlatformDefaultAt (windowsDefault) := no_lawG platformDefault_iff ["context.reduction"] 40 () hsW rS (by decide +kernel)
/-- That of the other systems -/
theorem windowsDefault_wrong1 : ¬Law WindowsDefaultAt (platformDefault) := no_lawG windowsDefault_iff ["context.reduction"] 40 () hsW rS (by decide +kernel)
/-- fork -/
theorem windowsDefault_wrong2 : ¬Law WindowsDefaultAt (fun _ => return ctxOf (cs "fork")) := no_lawG windowsDefault_iff ["context.reduction"] 40 () hsW rS (by decide +kernel)
/-- The name and not the context -/
theorem windowsDefault_wrong3 : ¬Law WindowsDefaultAt (fun _ => return st "spawn") := no_lawG windowsDefault_iff ["context.reduction"] 40 () hsW rS (by decide +kernel)
/-- The names of Windows -/
theorem forceStart_wrong1 : ¬Law (ForceStartAt false) (forceStart true) := refutedBy forceStart_iff (st "forkserver") w0
/-- It is asked whether it is there. -/
theorem forceStart_wrong2 : ¬Law (ForceStartAt false) (fun m => do let _ ← me (ctxOf (cs "forkserver")) "_check_available"; forceStart false m) := refutedBy forceStart_iff (st "forkserver") w0
/-- A ValueError -/
theorem forceStart_wrong3 : ¬Law (ForceStartAt false) (fun m => do match ← tryL (forceStart false m) ["KeyError"] with | .inl _ => fail (builtinX "ValueError" [] (cs "cannot find context for 'x'")) | .inr v => return v) := refutedBy forceStart_iff (st "x") w0
/-- Another attribute -/
theorem forceStart_wrong4 : ¬Law (ForceStartAt false) (fun m => do let _ ← sets (cls "_default_context") "_default_context" (ctxOf (cs "forkserver")); if m = .none then return .none else return .none) := refutedBy forceStart_iff (st "forkserver") w0
/-- The name and not the context is stored. -/
theorem forceStart_wrong5 : ¬Law (ForceStartAt false) (fun m => setTo "_actual_context" (st "forkserver") (forceStart false m)) := refutedBy forceStart_iff (st "forkserver") w0
/-- The text of the KeyError is asked for at once, so that a long int is a ValueError and a function is asked for its repr(). -/
def forceAsk (m : V) : L V := do
  match ← lift (ctxAt false m) with
  | none => do let t ← lift (repA m); fail (builtinX "KeyError" ["LookupError"] t)
  | some c => do let _ ← sets (cls "_default_context") "_actual_context" c; return .none
theorem forceStart_wrong6 : ¬Law (ForceStartAt false) forceAsk := refutedBy forceStart_iff (.int (10 ^ 5000)) w0
theorem forceStart_wrong7 : ¬Law (ForceStartAt false) forceAsk := refutedBy forceStart_iff (V.list [.int (10 ^ 5000)]) w0
theorem forceStart_wrong8 : ¬Law (ForceStartAt false) forceAsk := refutedBy forceStart_iff (cls "a_function") w0
/-- The first member stands for the tuple: `KeyError(*method)`. -/
theorem forceStart_wrong9 : ¬Law (ForceStartAt false) (fun m => forceStart false (match m with | .cons a .nil => a | m => m)) := refutedBy forceStart_iff (V.list [st "x"]) w0
/-- Without a default -/
theorem getPopen_wrong1 : ¬Law GetPopenAt (fun _ => fn "getattr" [cls "_tls", st "spawning_popen"]) := refutedBy getPopen_iff () gpW
/-- Always None -/
theorem getPopen_wrong2 : ¬Law GetPopenAt (fun a => andV .none (getPopen a)) := refutedBy getPopen_iff () gpW
/-- An error is not reported. -/
theorem getPopen_wrong3 : ¬Law GetPopenAt (fun a => passL "OSError" (getPopen a)) := refutedBy getPopen_iff () (gpW ose)
/-- None is stored. -/
theorem setPopen_wrong1 : ¬Law SetPopenAt (fun _ => setPopen .none) := refutedBy setPopen_iff (.obj 3) w0
/-- Nothing is stored. -/
theorem setPopen_wrong2 : ¬Law SetPopenAt (fun _ => return .none) := refutedBy setPopen_iff (.obj 3) w0
/-- For all threads -/
theorem setPopen_wrong3 : ¬Law SetPopenAt (fun p => do let _ ← sets (cls "context") "spawning_popen" p; return .none) := refutedBy setPopen_iff (.obj 3) w0
/-- The value is given back. -/
theorem setPopen_wrong4 : ¬Law SetPopenAt (fun p => andV p (setPopen p)) := refutedBy setPopen_iff (.obj 3) w0
/-- Nothing is checked. -/
theorem mustSpawn_wrong1 : ¬Law MustSpawnAt (fun _ => return .none) := refutedBy mustSpawn_iff (.obj 3) (msW ok)
/-- The wrong way round -/
theorem mustSpawn_wrong2 : ¬Law MustSpawnAt (fun x => hear "get_spawning_popen" ok (mustSpawn x)) := refutedBy mustSpawn_iff (.obj 3) msW
/-- Another name of the class -/
theorem mustSpawn_wrong3 : ¬Law MustSpawnAt (fun x => asA "__name__" "__qualname__" (mustSpawn x)) := refutedBy mustSpawn_iff (.obj 3) (msW ok)
/-- A TypeError -/
theorem mustSpawn_wrong4 : ¬Law MustSpawnAt (fun x => do match ← tryL (mustSpawn x) ["RuntimeError"] with | .inl _ => fail (typeX (cs "Lock objects should only be shared between processes through inheritance")) | .inr v => return v) := refutedBy mustSpawn_iff (.obj 3) (msW ok)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx
