import PyLean.TextLibs.Os.Exec
import PyLean.TextLibs.Os.DirsWrong

/-! The laws of the functions exec*, spawn* and get_exec_path for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Those that only pass on -/
theorem execl_wrong {p} (w) (d : look [] (p (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (execl (st "f") [st "x", st "y", .obj 5] w dot)) : ¬ExeclLaw p := fun L => off [] (passes_iff.1 (L _ _ w dot)) d
/-- It passes on to execvp. -/
theorem execl_wrong1 : ¬ExeclLaw (fun f l => altered (renamed "execv" fun c => { c with fn := cs "execvp" }) (execl f l)) := execl_wrong (tell [o 7]) (by decide +kernel)
/-- The last argument is taken for an environment. -/
theorem execl_wrong2 : ¬ExeclLaw (fun f l => altered (renamed "execv" fun c => { c with args := c.args.take 1 ++ [V.list [st "x", st "y"]] }) (execl f l)) := execl_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem execl_wrong3 : ¬ExeclLaw (fun f l => tryX (execl f l) ["OSError"] fun _ => return .none) := execl_wrong (tell [osE]) (by decide +kernel)
/-- What the other one gives is the result. -/
theorem execl_wrong4 : ¬ExeclLaw (fun f l w s => match execl f l w s with | (.ok _, s) => (.ok (.obj 7), s) | r => r) := execl_wrong (tell [o 7]) (by decide +kernel)
theorem execle_wrong {p} (w) (d : look [] (p (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (execle (st "f") [st "x", st "y", .obj 5] w dot)) : ¬ExecleLaw p := fun L => off [] ((lastApart_iff fun _ _ => passes_iff).1 (L _ _ w dot)) d
/-- It passes on to execvpe. -/
theorem execle_wrong1 : ¬ExecleLaw (fun f l => altered (renamed "execve" fun c => { c with fn := cs "execvpe" }) (execle f l)) := execle_wrong (tell [o 7]) (by decide +kernel)
/-- The environment stays one of the arguments. -/
theorem execle_wrong2 : ¬ExecleLaw (fun f l => altered (renamed "execve" fun c => { c with args := c.args.take 1 ++ [V.list [st "x", st "y", .obj 5], .obj 5] }) (execle f l)) := execle_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem execle_wrong3 : ¬ExecleLaw (fun f l => tryX (execle f l) ["OSError"] fun _ => return .none) := execle_wrong (tell [osE]) (by decide +kernel)
/-- What the other one gives is the result. -/
theorem execle_wrong4 : ¬ExecleLaw (fun f l w s => match execle f l w s with | (.ok _, s) => (.ok (.obj 7), s) | r => r) := execle_wrong (tell [o 7]) (by decide +kernel)
theorem execlp_wrong {p} (w) (d : look [] (p (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (execlp (st "f") [st "x", st "y", .obj 5] w dot)) : ¬ExeclpLaw p := fun L => off [] (passes_iff.1 (L _ _ w dot)) d
/-- It passes on to execv. -/
theorem execlp_wrong1 : ¬ExeclpLaw (fun f l => altered (renamed "execvp" fun c => { c with fn := cs "execv" }) (execlp f l)) := execlp_wrong (tell [o 7]) (by decide +kernel)
/-- The last argument is taken for an environment. -/
theorem execlp_wrong2 : ¬ExeclpLaw (fun f l => altered (renamed "execvp" fun c => { c with args := c.args.take 1 ++ [V.list [st "x", st "y"]] }) (execlp f l)) := execlp_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem execlp_wrong3 : ¬ExeclpLaw (fun f l => tryX (execlp f l) ["OSError"] fun _ => return .none) := execlp_wrong (tell [osE]) (by decide +kernel)
/-- What the other one gives is the result. -/
theorem execlp_wrong4 : ¬ExeclpLaw (fun f l w s => match execlp f l w s with | (.ok _, s) => (.ok (.obj 7), s) | r => r) := execlp_wrong (tell [o 7]) (by decide +kernel)
theorem execlpe_wrong {p} (w) (d : look [] (p (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (execlpe (st "f") [st "x", st "y", .obj 5] w dot)) : ¬ExeclpeLaw p := fun L => off [] ((lastApart_iff fun _ _ => passes_iff).1 (L _ _ w dot)) d
/-- It passes on to execve. -/
theorem execlpe_wrong1 : ¬ExeclpeLaw (fun f l => altered (renamed "execvpe" fun c => { c with fn := cs "execve" }) (execlpe f l)) := execlpe_wrong (tell [o 7]) (by decide +kernel)
/-- The environment stays one of the arguments. -/
theorem execlpe_wrong2 : ¬ExeclpeLaw (fun f l => altered (renamed "execvpe" fun c => { c with args := c.args.take 1 ++ [V.list [st "x", st "y", .obj 5], .obj 5] }) (execlpe f l)) := execlpe_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem execlpe_wrong3 : ¬ExeclpeLaw (fun f l => tryX (execlpe f l) ["OSError"] fun _ => return .none) := execlpe_wrong (tell [osE]) (by decide +kernel)
/-- What the other one gives is the result. -/
theorem execlpe_wrong4 : ¬ExeclpeLaw (fun f l w s => match execlpe f l w s with | (.ok _, s) => (.ok (.obj 7), s) | r => r) := execlpe_wrong (tell [o 7]) (by decide +kernel)
theorem execvp_wrong {p} (w) (d : look [] (p (st "f") (V.list [st "x", st "y"]) w dot) ≠ look [] (execvp (st "f") (V.list [st "x", st "y"]) w dot)) : ¬ExecvpLaw p := fun L => off [] (passes_iff.1 (L _ _ w dot)) d
/-- The environment is empty. -/
theorem execvp_wrong1 : ¬ExecvpLaw (fun f a => altered (renamed "_execvpe" fun c => { c with args := c.args ++ [.dict .nil] }) (execvp f a)) := execvp_wrong (tell [o 7]) (by decide +kernel)
/-- File and arguments are the wrong way round. -/
theorem execvp_wrong2 : ¬ExecvpLaw (fun f a => altered (renamed "_execvpe" fun c => { c with args := c.args.reverse }) (execvp f a)) := execvp_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem execvp_wrong3 : ¬ExecvpLaw (fun f a => tryX (execvp f a) ["OSError"] fun _ => return .none) := execvp_wrong (tell [osE]) (by decide +kernel)
/-- What the other one gives is the result. -/
theorem execvp_wrong4 : ¬ExecvpLaw (fun f a w s => match execvp f a w s with | (.ok _, s) => (.ok (.obj 7), s) | r => r) := execvp_wrong (tell [o 7]) (by decide +kernel)
theorem execvpe_wrong {p} (w) (d : look [] (p (st "f") (V.list [st "x", st "y"]) (.obj 5) w dot) ≠ look [] (execvpe (st "f") (V.list [st "x", st "y"]) (.obj 5) w dot)) : ¬ExecvpeLaw p := fun L => off [] (passes_iff.1 (L _ _ _ w dot)) d
/-- The environment is dropped. -/
theorem execvpe_wrong1 : ¬ExecvpeLaw (fun f a e => altered (renamed "_execvpe" fun c => { c with args := c.args.dropLast }) (execvpe f a e)) := execvpe_wrong (tell [o 7]) (by decide +kernel)
/-- File and arguments are the wrong way round. -/
theorem execvpe_wrong2 : ¬ExecvpeLaw (fun f a e => altered (renamed "_execvpe" fun c => { c with args := (c.args.take 2).reverse ++ c.args.drop 2 }) (execvpe f a e)) := execvpe_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem execvpe_wrong3 : ¬ExecvpeLaw (fun f a e => tryX (execvpe f a e) ["OSError"] fun _ => return .none) := execvpe_wrong (tell [osE]) (by decide +kernel)
/-- What the other one gives is the result. -/
theorem execvpe_wrong4 : ¬ExecvpeLaw (fun f a e w s => match execvpe f a e w s with | (.ok _, s) => (.ok (.obj 7), s) | r => r) := execvpe_wrong (tell [o 7]) (by decide +kernel)
theorem spawnv_wrong {p} (w) (d : look [] (p (.int 0) (st "f") (V.list [st "x", st "y"]) w dot) ≠ look [] (spawnv (.int 0) (st "f") (V.list [st "x", st "y"]) w dot)) : ¬SpawnvLaw p := fun L => off [] (Iff.rfl.1 (L _ _ _ w dot)) d
/-- It is done with execvp. -/
theorem spawnv_wrong1 : ¬SpawnvLaw (fun m f a => altered (renamed "_spawnvef" fun c => { c with args := c.args.dropLast ++ [.meth (cs "execvp")] }) (spawnv m f a)) := spawnv_wrong (tell [o 7]) (by decide +kernel)
/-- The mode is always 1. -/
theorem spawnv_wrong2 : ¬SpawnvLaw (fun m f a => altered (renamed "_spawnvef" fun c => { c with args := .int 1 :: c.args.drop 1 }) (spawnv m f a)) := spawnv_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnv_wrong3 : ¬SpawnvLaw (fun m f a => tryX (spawnv m f a) ["OSError"] fun _ => return .none) := spawnv_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnv_wrong4 : ¬SpawnvLaw (fun m f a => do let _ ← spawnv m f a; return .none) := spawnv_wrong (tell [o 7]) (by decide +kernel)
theorem spawnve_wrong {p} (w) (d : look [] (p (.int 0) (st "f") (V.list [st "x", st "y"]) (.obj 5) w dot) ≠ look [] (spawnve (.int 0) (st "f") (V.list [st "x", st "y"]) (.obj 5) w dot)) : ¬SpawnveLaw p := fun L => off [] (Iff.rfl.1 (L _ _ _ _ w dot)) d
/-- It is done with execvpe. -/
theorem spawnve_wrong1 : ¬SpawnveLaw (fun m f a e => altered (renamed "_spawnvef" fun c => { c with args := c.args.dropLast ++ [.meth (cs "execvpe")] }) (spawnve m f a e)) := spawnve_wrong (tell [o 7]) (by decide +kernel)
/-- The mode is always 1. -/
theorem spawnve_wrong2 : ¬SpawnveLaw (fun m f a e => altered (renamed "_spawnvef" fun c => { c with args := .int 1 :: c.args.drop 1 }) (spawnve m f a e)) := spawnve_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnve_wrong3 : ¬SpawnveLaw (fun m f a e => tryX (spawnve m f a e) ["OSError"] fun _ => return .none) := spawnve_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnve_wrong4 : ¬SpawnveLaw (fun m f a e => do let _ ← spawnve m f a e; return .none) := spawnve_wrong (tell [o 7]) (by decide +kernel)
theorem spawnvp_wrong {p} (w) (d : look [] (p (.int 0) (st "f") (V.list [st "x", st "y"]) w dot) ≠ look [] (spawnvp (.int 0) (st "f") (V.list [st "x", st "y"]) w dot)) : ¬SpawnvpLaw p := fun L => off [] (Iff.rfl.1 (L _ _ _ w dot)) d
/-- It is done with execv. -/
theorem spawnvp_wrong1 : ¬SpawnvpLaw (fun m f a => altered (renamed "_spawnvef" fun c => { c with args := c.args.dropLast ++ [.meth (cs "execv")] }) (spawnvp m f a)) := spawnvp_wrong (tell [o 7]) (by decide +kernel)
/-- The mode is always 1. -/
theorem spawnvp_wrong2 : ¬SpawnvpLaw (fun m f a => altered (renamed "_spawnvef" fun c => { c with args := .int 1 :: c.args.drop 1 }) (spawnvp m f a)) := spawnvp_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnvp_wrong3 : ¬SpawnvpLaw (fun m f a => tryX (spawnvp m f a) ["OSError"] fun _ => return .none) := spawnvp_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnvp_wrong4 : ¬SpawnvpLaw (fun m f a => do let _ ← spawnvp m f a; return .none) := spawnvp_wrong (tell [o 7]) (by decide +kernel)
theorem spawnvpe_wrong {p} (w) (d : look [] (p (.int 0) (st "f") (V.list [st "x", st "y"]) (.obj 5) w dot) ≠ look [] (spawnvpe (.int 0) (st "f") (V.list [st "x", st "y"]) (.obj 5) w dot)) : ¬SpawnvpeLaw p := fun L => off [] (Iff.rfl.1 (L _ _ _ _ w dot)) d
/-- It is done with execve. -/
theorem spawnvpe_wrong1 : ¬SpawnvpeLaw (fun m f a e => altered (renamed "_spawnvef" fun c => { c with args := c.args.dropLast ++ [.meth (cs "execve")] }) (spawnvpe m f a e)) := spawnvpe_wrong (tell [o 7]) (by decide +kernel)
/-- The mode is always 1. -/
theorem spawnvpe_wrong2 : ¬SpawnvpeLaw (fun m f a e => altered (renamed "_spawnvef" fun c => { c with args := .int 1 :: c.args.drop 1 }) (spawnvpe m f a e)) := spawnvpe_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnvpe_wrong3 : ¬SpawnvpeLaw (fun m f a e => tryX (spawnvpe m f a e) ["OSError"] fun _ => return .none) := spawnvpe_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnvpe_wrong4 : ¬SpawnvpeLaw (fun m f a e => do let _ ← spawnvpe m f a e; return .none) := spawnvpe_wrong (tell [o 7]) (by decide +kernel)
theorem spawnl_wrong {p} (w) (d : look [] (p (.int 0) (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (spawnl (.int 0) (st "f") [st "x", st "y", .obj 5] w dot)) : ¬SpawnlLaw p := fun L => off [] (Iff.rfl.1 (L _ _ _ w dot)) d
/-- It passes on to spawnvp. -/
theorem spawnl_wrong1 : ¬SpawnlLaw (fun m f l => altered (renamed "spawnv" fun c => { c with fn := cs "spawnvp" }) (spawnl m f l)) := spawnl_wrong (tell [o 7]) (by decide +kernel)
/-- The last argument is taken for an environment. -/
theorem spawnl_wrong2 : ¬SpawnlLaw (fun m f l => altered (renamed "spawnv" fun c => { c with args := c.args.take 2 ++ [V.list [st "x", st "y"]] }) (spawnl m f l)) := spawnl_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnl_wrong3 : ¬SpawnlLaw (fun m f l => tryX (spawnl m f l) ["OSError"] fun _ => return .none) := spawnl_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnl_wrong4 : ¬SpawnlLaw (fun m f l => do let _ ← spawnl m f l; return .none) := spawnl_wrong (tell [o 7]) (by decide +kernel)
theorem spawnle_wrong {p} (w) (d : look [] (p (.int 0) (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (spawnle (.int 0) (st "f") [st "x", st "y", .obj 5] w dot)) : ¬SpawnleLaw p := fun L => off [] ((lastApart_iff fun _ _ => Iff.rfl).1 (L _ _ _ w dot)) d
/-- It passes on to spawnvpe. -/
theorem spawnle_wrong1 : ¬SpawnleLaw (fun m f l => altered (renamed "spawnve" fun c => { c with fn := cs "spawnvpe" }) (spawnle m f l)) := spawnle_wrong (tell [o 7]) (by decide +kernel)
/-- The environment stays one of the arguments. -/
theorem spawnle_wrong2 : ¬SpawnleLaw (fun m f l => altered (renamed "spawnve" fun c => { c with args := c.args.take 2 ++ [V.list [st "x", st "y", .obj 5], .obj 5] }) (spawnle m f l)) := spawnle_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnle_wrong3 : ¬SpawnleLaw (fun m f l => tryX (spawnle m f l) ["OSError"] fun _ => return .none) := spawnle_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnle_wrong4 : ¬SpawnleLaw (fun m f l => do let _ ← spawnle m f l; return .none) := spawnle_wrong (tell [o 7]) (by decide +kernel)
theorem spawnlp_wrong {p} (w) (d : look [] (p (.int 0) (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (spawnlp (.int 0) (st "f") [st "x", st "y", .obj 5] w dot)) : ¬SpawnlpLaw p := fun L => off [] (Iff.rfl.1 (L _ _ _ w dot)) d
/-- It passes on to spawnv. -/
theorem spawnlp_wrong1 : ¬SpawnlpLaw (fun m f l => altered (renamed "spawnvp" fun c => { c with fn := cs "spawnv" }) (spawnlp m f l)) := spawnlp_wrong (tell [o 7]) (by decide +kernel)
/-- The last argument is taken for an environment. -/
theorem spawnlp_wrong2 : ¬SpawnlpLaw (fun m f l => altered (renamed "spawnvp" fun c => { c with args := c.args.take 2 ++ [V.list [st "x", st "y"]] }) (spawnlp m f l)) := spawnlp_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnlp_wrong3 : ¬SpawnlpLaw (fun m f l => tryX (spawnlp m f l) ["OSError"] fun _ => return .none) := spawnlp_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnlp_wrong4 : ¬SpawnlpLaw (fun m f l => do let _ ← spawnlp m f l; return .none) := spawnlp_wrong (tell [o 7]) (by decide +kernel)
theorem spawnlpe_wrong {p} (w) (d : look [] (p (.int 0) (st "f") [st "x", st "y", .obj 5] w dot) ≠ look [] (spawnlpe (.int 0) (st "f") [st "x", st "y", .obj 5] w dot)) : ¬SpawnlpeLaw p := fun L => off [] ((lastApart_iff fun _ _ => Iff.rfl).1 (L _ _ _ w dot)) d
/-- It passes on to spawnve. -/
theorem spawnlpe_wrong1 : ¬SpawnlpeLaw (fun m f l => altered (renamed "spawnvpe" fun c => { c with fn := cs "spawnve" }) (spawnlpe m f l)) := spawnlpe_wrong (tell [o 7]) (by decide +kernel)
/-- The environment stays one of the arguments. -/
theorem spawnlpe_wrong2 : ¬SpawnlpeLaw (fun m f l => altered (renamed "spawnvpe" fun c => { c with args := c.args.take 2 ++ [V.list [st "x", st "y", .obj 5], .obj 5] }) (spawnlpe m f l)) := spawnlpe_wrong (tell [o 7]) (by decide +kernel)
/-- An OSError counts for nothing. -/
theorem spawnlpe_wrong3 : ¬SpawnlpeLaw (fun m f l => tryX (spawnlpe m f l) ["OSError"] fun _ => return .none) := spawnlpe_wrong (tell [osE]) (by decide +kernel)
/-- The result is dropped. -/
theorem spawnlpe_wrong4 : ¬SpawnlpeLaw (fun m f l => do let _ ← spawnlpe m f l; return .none) := spawnlpe_wrong (tell [o 7]) (by decide +kernel)

/-! ### _execvpe, get_exec_path, _spawnvef -/
def ExecvpeBaseLaw (p : V → V → Option V → M V) : Prop := ∀ file args env e, Arg env .none e → ∀ w s, ExecvpeBaseAt file args e w s (p file args env w s)
theorem execvpeBase_here : ExecvpeBaseLaw execvpeBaseA := fun _ _ _ _ h _ _ => by rw [arg_iff.1 h]; exact execvpeBase_iff.2 rfl
def GetExecPathLaw (p : Option V → M V) : Prop := ∀ env e, Arg env .none e → ∀ w s, GetExecPathAt e w s (p env w s)
theorem getExecPath_here : GetExecPathLaw getExecPathA := fun _ _ h _ _ => by rw [arg_iff.1 h]; exact getExecPath_iff.2 rfl
def SpawnvefLaw (p : Nat → V → V → V → V → V → M V) : Prop := (∀ n mode file args env func w s, SpawnvefAt n mode file args env func w s (p n mode file args env func w s)) ∧ ∀ mode file args env func, Settled fun n => p n mode file args env func
theorem spawnvef_here : SpawnvefLaw spawnvef := ⟨fun _ _ _ _ _ _ _ _ => spawnvef_iff.2 rfl, fun _ _ _ _ _ => settled fun n => spawnvef_le n _ _ _ _ _⟩
def RunHere : Prop := ExecvpeBaseLaw execvpeBaseA ∧ GetExecPathLaw getExecPathA ∧ SpawnvefLaw spawnvef
theorem runHere : RunHere := ⟨execvpeBase_here, getExecPath_here, spawnvef_here⟩

def osS : S := have_ [("os.environ", .obj 50), ("os.name", st "posix"), ("os.supports_bytes_environ", .bool true), ("os.defpath", st "/bin:/usr/bin"), ("os.pathsep", st ":"), ("os.P_NOWAIT", .int 1)]
theorem execvpeBase_wrong {p} (e w) (d : look [] (p (st "f") (V.list [st "f"]) e w osS) ≠ look [] (execvpeBaseA (st "f") (V.list [st "f"]) e w osS)) : ¬ExecvpeBaseLaw p := fun L => off [] (execvpeBase_iff.1 (L _ _ e _ (arg_iff.2 rfl) w osS)) d
/-- The name is found in /a and /b, where execv gives x and y. -/
def twoW (x y : A) : World := tell [tx "", vl [st "/a", st "/b"], tx "f", tx "/a", tx "/a/f", x, tx "/b", tx "/b/f", y]
/-- The loop with one thing done in another way: stop, a file that is there but cannot be run ends it; late, the last error is raised; back, a return ends it -/
def tryOdd (stop late back : Bool) (func : String) (rest : List V) (file : V) : List V → Option X → Option X → M V
  | [], last, saved => match (if late = true then last else saved.or last) with | some e => raise e | none => raise unbound
  | d :: l, last, saved => do
    let p ← call "path.join" [← call "fsencode" [d], file]
    fun w s => Else (call func (p :: rest) [] w s) (if stop = true then ["FileNotFoundError", "NotADirectoryError"] else ["OSError"]) (fun e s => tryOdd stop late back func rest file l (some e) (if absent e = true then saved else saved.or (some e)) w s) fun _ s => if back = true then (.ok .none, s) else tryOdd stop late back func rest file l last saved w s
def baseOdd (stop late back : Bool) (file args : V) (_ : Option V) : M V := do
  let env ← nameM "environ"
  let _ ← call "path.dirname" [file]
  let l ← call "get_exec_path" [env]
  let file ← call "fsencode" [file]
  tryOdd stop late back "execv" [args] file (← listM l) none none
/-- fsencode is called in the loop itself, so that its StopIteration goes on. -/
theorem execvpeBase_wrong7 : ¬ExecvpeBaseLaw (baseOdd false false false) := execvpeBase_wrong none (tell [tx "", vl [st "/a"], tx "f", .error (builtinX "StopIteration" [] [])]) (by decide +kernel)
/-- With no directory and no error the result is None. -/
theorem execvpeBase_wrong8 : ¬ExecvpeBaseLaw (fun f a e => tryX (execvpeBaseA f a e) ["UnboundLocalError"] fun _ => return .none) := execvpeBase_wrong none (tell [tx "", .ok .nil, tx "f"]) (by decide +kernel)
/-- A file that cannot be run ends the search. -/
theorem execvpeBase_wrong1 : ¬ExecvpeBaseLaw (baseOdd true false false) := execvpeBase_wrong none (twoW osE (osE "FileNotFoundError")) (by decide +kernel)
/-- The last error is the one that is raised. -/
theorem execvpeBase_wrong2 : ¬ExecvpeBaseLaw (baseOdd false true false) := execvpeBase_wrong none (twoW osE (osE "FileNotFoundError")) (by decide +kernel)
/-- A call that comes back ends the search. -/
theorem execvpeBase_wrong3 : ¬ExecvpeBaseLaw (baseOdd false false true) := execvpeBase_wrong none (twoW ok osE) (by decide +kernel)
/-- Without an environment os.environ goes to execve. -/
theorem execvpeBase_wrong4 : ¬ExecvpeBaseLaw (fun f a e => execvpeBaseA f a (some (dflt e (.obj 50)))) := execvpeBase_wrong none (tell [tx "/d", osE]) (by decide +kernel)
/-- A name with a directory is searched for too. -/
theorem execvpeBase_wrong5 : ¬ExecvpeBaseLaw (fun f a e w => execvpeBaseA f a e { w with run := fun c s => if c.fn = cs "path.dirname" then (.ok .nil, s.attrs) else w.run c s }) := execvpeBase_wrong none (tell [tx "/d", osE]) (by decide +kernel)
/-- The environment is dropped for a name without a directory. -/
theorem execvpeBase_wrong6 : ¬ExecvpeBaseLaw (fun f a e => altered (renamed "execve" fun c => { c with fn := cs "execv", args := c.args.take 2 }) (execvpeBaseA f a e)) := execvpeBase_wrong (some (.obj 9)) (twoW osE osE) (by decide +kernel)

theorem getExecPath_wrong {p} (e w) (d : look [] (p e w osS) ≠ look [] (getExecPathA e w osS)) : ¬GetExecPathLaw p := fun L => off [] (getExecPath_iff.1 (L e _ (arg_iff.2 rfl) w osS)) d
def TE : A := .error (typeX [])
/-- The answers up to those for PATH -/
def pathW (l : List A) : World := tell (o 1 :: ok :: ok :: l)
/-- All warnings are ignored. -/
theorem getExecPath_wrong1 : ¬GetExecPathLaw (fun e => altered (renamed "warnings.simplefilter" fun c => { c with args := [st "ignore"] }) (getExecPathA e)) := getExecPath_wrong none (pathW [tx "/a", KE, ok, vl [st "/a"]]) (by decide +kernel)
/-- PATH and b'PATH' together are no error. -/
theorem getExecPath_wrong2 : ¬GetExecPathLaw (fun e => tryX (getExecPathA e) ["ValueError"] fun _ => return V.list [st "/a"]) := getExecPath_wrong none (pathW [tx "/a", o 2, ok]) (by decide +kernel)
/-- b'PATH' is not decoded. -/
theorem getExecPath_wrong3 : ¬GetExecPathLaw (fun e w => getExecPathA e { w with run := fun c s => if c.fn = cs "isinstance" then (.ok (.bool false), s.attrs) else w.run c s }) := getExecPath_wrong none (pathW [ok, o 2, yes, tx "/a", ok, vl [st "/a"]]) (by decide +kernel)
/-- Without a PATH there is no directory. -/
theorem getExecPath_wrong4 : ¬GetExecPathLaw (fun e w s => getExecPathA e w { s with attrs := fun n => if n = cs "os.defpath" then some (st "") else s.attrs n }) := getExecPath_wrong none (pathW [ok, KE, ok, vl [st "/bin"]]) (by decide +kernel)
/-- A TypeError for the text goes on. -/
theorem getExecPath_wrong5 : ¬GetExecPathLaw (fun e => do
    let env ← orName (dflt e .none) "environ"
    let a ← withM (← call "warnings.catch_warnings") fun _ => do
      let _ ← call "warnings.simplefilter" [st "ignore", .meth (cs "BytesWarning")]
      let a ← call "get" [env, st "PATH"]
      ifM (← nameM "supports_bytes_environ") (fromBytes env a) (pure a)
    call "split" [← orName a "defpath", ← nameM "pathsep"]) := getExecPath_wrong none (pathW [TE, KE, ok, vl [st "/bin"]]) (by decide +kernel)
/-- None is taken as an empty environment, without os.environ. -/
theorem getExecPath_wrong6 : ¬GetExecPathLaw (fun e => getExecPathA (some (match dflt e .none with | .none => .dict .nil | v => v))) := getExecPath_wrong none (pathW [ok, KE, ok, vl [st "/bin"]]) (by decide +kernel)

theorem spawnvef_wrong {p} (m e w) (d : look [] (p 5 m (st "f") (V.list [st "f"]) e (.obj 3) w osS) ≠ look [] (spawnvef 5 m (st "f") (V.list [st "f"]) e (.obj 3) w osS)) : ¬SpawnvefLaw p := fun L => off [] (spawnvef_iff.1 (L.1 5 m _ _ e _ w osS)) d
/-- The child is waited for in any case. -/
theorem spawnvef_wrong1 : ¬SpawnvefLaw (fun n m f a e g w s => spawnvef n m f a e g w { s with attrs := fun n => if n = cs "os.P_NOWAIT" then some (.int 99) else s.attrs n }) := spawnvef_wrong (.int 1) .none (tell [.ok (.int 40), duo (.int 40) (.int 0), no, .ok (.int 0)]) (by decide +kernel)
/-- A child that could not begin ends with 1. -/
theorem spawnvef_wrong2 : ¬SpawnvefLaw (fun n m f a e g => altered (renamed "_exit" fun c => { c with args := [.int 1] }) (spawnvef n m f a e g)) := spawnvef_wrong (.int 0) .none (tell [.ok (.int 0), osE, ok]) (by decide +kernel)
/-- A child that is only stopped counts as one that has ended. -/
theorem spawnvef_wrong3 : ¬SpawnvefLaw (fun n m f a e g w => spawnvef n m f a e g { w with run := fun c s => if c.fn = cs "WIFSTOPPED" then (.ok (.bool false), s.attrs) else w.run c s }) := spawnvef_wrong (.int 0) .none (tell [.ok (.int 40), duo (.int 40) (.int 4991), yes, duo (.int 40) (.int 0), no, .ok (.int 0)]) (by decide +kernel)
/-- The environment is dropped. -/
theorem spawnvef_wrong4 : ¬SpawnvefLaw (fun n m f a _ g => spawnvef n m f a .none g) := spawnvef_wrong (.int 0) (.obj 9) (tell [.ok (.int 0), osE, ok]) (by decide +kernel)
/-- Only an Exception leads to _exit, and a KeyboardInterrupt goes on in the child. -/
theorem spawnvef_wrong5 : ¬SpawnvefLaw (fun n m f a e g => match a.members with
    | some (b :: _) => ifM b (do
      let pid ← call "fork"
      ifM pid (do sameM m (← nameM "P_NOWAIT") (pure pid) (waitFor n pid)) (do let _ ← tryX (call "call" (if e = .none then [g, f, a] else [g, f, a, e])) ["Exception"] fun _ => call "_exit" [.int 127]; return .none)) (raise argvEmpty)
    | _ => spawnvef n m f a e g) := spawnvef_wrong (.int 0) .none (tell [.ok (.int 0), .error KI, ok]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
