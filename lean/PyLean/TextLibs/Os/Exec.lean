import PyLean.TextLibs.Os.Dirs

/-! Lib/os.py: the functions exec* and spawn*, and get_exec_path (:587-710, 918-1040), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Those that only pass on -/
/-- The function called f gets the arguments a; the result is None. -/
def passes (f : String) (a : List V) : M V := do let _ ← call f a; return .none
def Passes (f : String) (a : List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask f a s) y fun _ s => y = (.ok .none, s)
theorem passes_iff {f a w s y} : Passes f a w s y ↔ y = passes f a w s := by unfold passes; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
/-- `env = args[-1]`, and `args[:-1]` -/
def lastApart (l : List V) (k : List V → V → M V) : M V := match l.getLast? with | none => raise (indexX "tuple") | some e => k l.dropLast e
def LastApart (l : List V) (s : S) (y : R V) (K : List V → V → Prop) : Prop := (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")), s)) ∧ ∀ i e, l = i ++ [e] → K i e
theorem lastApart_iff {l w s y K} {k : List V → V → M V} (h : ∀ i e, K i e ↔ y = k i e w s) : LastApart l s y K ↔ y = lastApart l k w s := by
  unfold LastApart lastApart
  rcases List.eq_nil_or_concat l with rfl | ⟨i, e, rfl⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ _ q => by simp at q⟩⟩
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    exact ⟨fun l => (h _ _).1 (l.2 _ _ rfl), fun l => ⟨fun q => by simp at q, fun i' e' q => by obtain ⟨rfl, q2⟩ := List.append_inj' q rfl; cases q2; exact (h _ _).2 l⟩⟩
/-- `execl(file, *args)` (:587-592) -/
def execl (f : V) (l : List V) : M V := passes "execv" [f, V.list l]
def execle (f : V) (l : List V) : M V := lastApart l fun i e => passes "execve" [f, V.list i, e]
def execlp (f : V) (l : List V) : M V := passes "execvp" [f, V.list l]
def execlpe (f : V) (l : List V) : M V := lastApart l fun i e => passes "execvpe" [f, V.list i, e]
def execvp (f a : V) : M V := passes "_execvpe" [f, a]
def execvpe (f a e : V) : M V := passes "_execvpe" [f, a, e]
def spawnv (m f a : V) : M V := call "_spawnvef" [m, f, a, .none, .meth (cs "execv")]
def spawnve (m f a e : V) : M V := call "_spawnvef" [m, f, a, e, .meth (cs "execve")]
def spawnvp (m f a : V) : M V := call "_spawnvef" [m, f, a, .none, .meth (cs "execvp")]
def spawnvpe (m f a e : V) : M V := call "_spawnvef" [m, f, a, e, .meth (cs "execvpe")]
def spawnl (m f : V) (l : List V) : M V := call "spawnv" [m, f, V.list l]
def spawnle (m f : V) (l : List V) : M V := lastApart l fun i e => call "spawnve" [m, f, V.list i, e]
def spawnlp (m f : V) (l : List V) : M V := call "spawnvp" [m, f, V.list l]
def spawnlpe (m f : V) (l : List V) : M V := lastApart l fun i e => call "spawnvpe" [m, f, V.list i, e]

def ExeclLaw (p : V → List V → M V) : Prop := ∀ f l w s, Passes "execv" [f, V.list l] w s (p f l w s)
def ExecleLaw (p : V → List V → M V) : Prop := ∀ f l w s, LastApart l s (p f l w s) fun i e => Passes "execve" [f, V.list i, e] w s (p f l w s)
def ExeclpLaw (p : V → List V → M V) : Prop := ∀ f l w s, Passes "execvp" [f, V.list l] w s (p f l w s)
def ExeclpeLaw (p : V → List V → M V) : Prop := ∀ f l w s, LastApart l s (p f l w s) fun i e => Passes "execvpe" [f, V.list i, e] w s (p f l w s)
def ExecvpLaw (p : V → V → M V) : Prop := ∀ f a w s, Passes "_execvpe" [f, a] w s (p f a w s)
def ExecvpeLaw (p : V → V → V → M V) : Prop := ∀ f a e w s, Passes "_execvpe" [f, a, e] w s (p f a e w s)
def SpawnvLaw (p : V → V → V → M V) : Prop := ∀ m f a w s, p m f a w s = w.ask "_spawnvef" [m, f, a, .none, .meth (cs "execv")] s
def SpawnveLaw (p : V → V → V → V → M V) : Prop := ∀ m f a e w s, p m f a e w s = w.ask "_spawnvef" [m, f, a, e, .meth (cs "execve")] s
def SpawnvpLaw (p : V → V → V → M V) : Prop := ∀ m f a w s, p m f a w s = w.ask "_spawnvef" [m, f, a, .none, .meth (cs "execvp")] s
def SpawnvpeLaw (p : V → V → V → V → M V) : Prop := ∀ m f a e w s, p m f a e w s = w.ask "_spawnvef" [m, f, a, e, .meth (cs "execvpe")] s
def SpawnlLaw (p : V → V → List V → M V) : Prop := ∀ m f l w s, p m f l w s = w.ask "spawnv" [m, f, V.list l] s
def SpawnleLaw (p : V → V → List V → M V) : Prop := ∀ m f l w s, LastApart l s (p m f l w s) fun i e => p m f l w s = w.ask "spawnve" [m, f, V.list i, e] s
def SpawnlpLaw (p : V → V → List V → M V) : Prop := ∀ m f l w s, p m f l w s = w.ask "spawnvp" [m, f, V.list l] s
def SpawnlpeLaw (p : V → V → List V → M V) : Prop := ∀ m f l w s, LastApart l s (p m f l w s) fun i e => p m f l w s = w.ask "spawnvpe" [m, f, V.list i, e] s
def PassHere : Prop := ExeclLaw execl ∧ ExecleLaw execle ∧ ExeclpLaw execlp ∧ ExeclpeLaw execlpe ∧ ExecvpLaw execvp ∧ ExecvpeLaw execvpe ∧ SpawnvLaw spawnv ∧ SpawnveLaw spawnve ∧ SpawnvpLaw spawnvp ∧ SpawnvpeLaw spawnvpe ∧ SpawnlLaw spawnl ∧ SpawnleLaw spawnle ∧ SpawnlpLaw spawnlp ∧ SpawnlpeLaw spawnlpe
theorem passHere : PassHere := ⟨fun _ _ _ _ => passes_iff.2 rfl, fun _ _ _ _ => (lastApart_iff fun _ _ => passes_iff).2 rfl, fun _ _ _ _ => passes_iff.2 rfl, fun _ _ _ _ => (lastApart_iff fun _ _ => passes_iff).2 rfl, fun _ _ _ _ => passes_iff.2 rfl, fun _ _ _ _ _ => passes_iff.2 rfl,
  fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => (lastApart_iff fun _ _ => Iff.rfl).2 rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => (lastApart_iff fun _ _ => Iff.rfl).2 rfl⟩

/-- `if a is None: a = n`, for a global name n -/
def orName (a : V) (n : String) : M V := if a = .none then nameM n else pure a
theorem orName_iff {a : V} {n : String} {w s x} : ((a = .none → OfName s n x fun v => x = (.ok v, s)) ∧ (¬a = .none → x = (.ok a, s))) ↔ x = orName a n w s := by
  unfold orName; rw [ite_run]; exact if_iff ((ofName_iff (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (by rcases nameM n w s with ⟨_ | _, _⟩ <;> rfl)) Iff.rfl

/-! ### _execvpe (:637-666) -/
def unbound : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'last_exc' where it is not associated with a value")
/-- The two errors that say only that a file is not there -/
def absent (e : X) : Bool := ["FileNotFoundError", "NotADirectoryError"].any e.is
/-- What follows the loop; last and saved are last_exc and saved_exc. -/
def allTried (last saved : Option X) : M V := match saved.or last with | some e => raise e | none => raise unbound
/-- `for dir in path_list:` and what follows. path_list is a map unless this is Windows: a StopIteration of fsencode is for the loop the end of it. -/
def tryAll (enc : Bool) (func : String) (rest : List V) (file : V) : List V → Option X → Option X → M V
  | [], last, saved => allTried last saved
  | d :: l, last, saved => fun w s => Else ((if enc = true then call "fsencode" [d] else pure d : M V) w s) ["StopIteration"] (fun _ s => allTried last saved w s) fun d s => Then (call "path.join" [d, file] [] w s) fun p s =>
    Else (call func (p :: rest) [] w s) ["FileNotFoundError", "NotADirectoryError", "OSError"] (fun e s => tryAll enc func rest file l (some e) (if absent e = true then saved else saved.or (some e)) w s) fun _ s => tryAll enc func rest file l last saved w s
def execvpeBase (file args env : V) : M V := do
  let func := if env = .none then "execv" else "execve"
  let rest := if env = .none then [args] else [args, env]
  let env ← orName env "environ"
  ifM (← call "path.dirname" [file]) (passes func (file :: rest)) do
    let l ← call "get_exec_path" [env]
    if (← nameM "name") = st "nt" then do tryAll false func rest file (← listM l) none none
    else do
      let file ← call "fsencode" [file]
      tryAll true func rest file (← listM l) none none
def execvpeBaseA (file args : V) (env : Option V) : M V := execvpeBase file args (dflt env .none)
/-- The first OSError is raised that says more than that there is no such file or directory; without one the last error; and with no error at all, that last_exc has no value. -/
def AllTried (last saved : Option X) (s : S) (y : R V) : Prop := (∀ e, saved = some e → y = (.error e, s)) ∧ (saved = none → (∀ e, last = some e → y = (.error e, s)) ∧
  (last = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'last_exc' where it is not associated with a value")), s)))
theorem allTried_iff {last saved w s y} : AllTried last saved s y ↔ y = allTried last saved w s := by
  unfold AllTried allTried
  cases saved with
  | some e => exact ⟨fun h => h.1 e rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun q => by cases q⟩⟩
  | none => cases last with
    | some e => exact ⟨fun h => (h.2 rfl).1 e rfl, fun h => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ q => (by cases q; exact h), fun q => by cases q⟩⟩⟩
    | none => exact ⟨fun h => (h.2 rfl).2 rfl, fun h => ⟨fun _ q => (by cases q), fun _ => ⟨fun _ q => (by cases q), fun _ => h⟩⟩⟩
/-- The directories in their order: each one, encoded unless this is Windows, is joined with the name, and func gets this. That func comes back changes nothing, and the next one follows.
Behind the last one, and at once when fsencode raises a StopIteration, stands AllTried. -/
def TryAll (enc : Bool) (func : String) (rest : List V) (file : V) (w : World) (y : R V) : List V → Option X → Option X → S → Prop
  | [], last, saved, s => AllTried last saved s y
  | d :: l, last, saved, s => Tried (fun x => (enc = true → x = w.ask "fsencode" [d] s) ∧ (¬enc = true → x = (.ok d, s))) ["StopIteration"] y (fun _ s => AllTried last saved s y) fun d s => On (w.ask "path.join" [d, file] s) y fun p s =>
    Or (w.ask func (p :: rest) s) ["FileNotFoundError", "NotADirectoryError", "OSError"] y
      (fun e s => (absent e = true ∨ saved ≠ none → TryAll enc func rest file w y l (some e) saved s) ∧ (¬(absent e = true ∨ saved ≠ none) → TryAll enc func rest file w y l (some e) (some e) s))
      fun _ s => TryAll enc func rest file w y l last saved s
theorem tryAll_iff {enc func rest file w y} : ∀ l last saved s, TryAll enc func rest file w y l last saved s ↔ y = tryAll enc func rest file l last saved w s
  | [], last, saved, s => allTried_iff
  | d :: l, last, saved, s => by
    unfold TryAll tryAll; simp only [ask_run]
    refine tried_iff (fun x => ?_) (fun _ _ => allTried_iff) fun d s => on_iff fun p s => or_iff (fun e s => ?_) fun _ s => tryAll_iff l last saved s
    · rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
    · by_cases c : absent e = true
      · simp only [c, true_or, not_true, if_true, forall_const, false_implies, and_true]; exact tryAll_iff _ _ _ _
      · cases saved with
        | none => simp only [c, ne_eq, not_true, or_false, not_false_eq_true, if_false, forall_const, false_implies, true_and, Bool.false_eq_true, Option.none_or]; exact tryAll_iff _ _ _ _
        | some x => simp only [ne_eq, reduceCtorEq, not_false_eq_true, or_true, forall_const, not_true, false_implies, and_true, c, if_false, Option.some_or, Bool.false_eq_true]; exact tryAll_iff _ _ _ _
/-- With an environment execve gets it behind the arguments, without one it is execv, and the path is that of os.environ. A name with a directory goes to it as it is. -/
def ExecvpeBaseAt (file args env : V) (w : World) (s : S) (y : R V) : Prop := ∀ func rest, (env = .none → func = "execv" ∧ rest = [args]) → (¬env = .none → func = "execve" ∧ rest = [args, env]) →
  Step (fun x => (env = .none → OfName s "environ" x fun v => x = (.ok v, s)) ∧ (¬env = .none → x = (.ok env, s))) y fun env s => On (w.ask "path.dirname" [file] s) y fun d s =>
    IsTrue d w s y (fun s => Passes func (file :: rest) w s y) fun s => On (w.ask "get_exec_path" [env] s) y fun l s => OfName s "name" y fun n =>
      (n = .str (cs "nt") → IsList l s y fun l => TryAll false func rest file w y l none none s) ∧ (¬n = .str (cs "nt") → On (w.ask "fsencode" [file] s) y fun file s => IsList l s y fun l => TryAll true func rest file w y l none none s)
theorem execvpeBase_iff {f a e w s y} : ExecvpeBaseAt f a e w s y ↔ y = execvpeBase f a e w s := by
  have main : ∀ func rest, (Step (fun x => (e = .none → OfName s "environ" x fun v => x = (.ok v, s)) ∧ (¬e = .none → x = (.ok e, s))) y fun env s => On (w.ask "path.dirname" [f] s) y fun d s =>
      IsTrue d w s y (fun s => Passes func (f :: rest) w s y) fun s => On (w.ask "get_exec_path" [env] s) y fun l s => OfName s "name" y fun n =>
      (n = .str (cs "nt") → IsList l s y fun l => TryAll false func rest f w y l none none s) ∧ (¬n = .str (cs "nt") → On (w.ask "fsencode" [f] s) y fun f s => IsList l s y fun l => TryAll true func rest f w y l none none s)) ↔
      y = (do
        let env ← orName e "environ"
        ifM (← call "path.dirname" [f]) (passes func (f :: rest)) do
          let l ← call "get_exec_path" [env]
          if (← nameM "name") = st "nt" then do tryAll false func rest f (← listM l) none none
          else do
            let f ← call "fsencode" [f]
            tryAll true func rest f (← listM l) none none : M V) w s := by
    intro func rest
    simp only [bind_run, ask_run]
    refine step_iff (fun x => orName_iff) fun env s => on_iff fun d s => ifM_iff (fun _ => passes_iff) fun s => ?_
    simp only [bind_run, ask_run, ite_run]
    exact on_iff fun l s => ofName_iff fun n => if_iff (isList_iff fun _ => tryAll_iff _ _ _ _) (on_iff fun _ _ => isList_iff fun _ => tryAll_iff _ _ _ _)
  unfold ExecvpeBaseAt execvpeBase
  by_cases c : e = .none
  · subst c
    exact ⟨fun h => (main _ _).1 (h _ _ (fun _ => ⟨rfl, rfl⟩) fun q => absurd rfl q), fun h _ _ h1 _ => by obtain ⟨rfl, rfl⟩ := h1 rfl; exact (main _ _).2 h⟩
  · simp only [if_neg c]
    exact ⟨fun h => (main _ _).1 (h _ _ (fun q => absurd q c) fun _ => ⟨rfl, rfl⟩), fun h _ _ _ h1 => by obtain ⟨rfl, rfl⟩ := h1 c; exact (main _ _).2 h⟩

/-! ### get_exec_path (:669-710) -/
/-- `if path_list is not None and isinstance(path_list, bytes): path_list = fsdecode(path_list)` -/
def decoded (a : V) : M V := if isObj a = true then do
    let b ← call "isinstance" [a, .meth (cs "bytes")]
    if b.truth = true then call "fsdecode" [a] else return a
  else return a
/-- The part of the try statement with b'PATH', and what follows -/
def fromBytes (env a : V) : M V := fun w s => Else (call "getitem" [env, bytesV (cs "PATH")] [] w s) ["KeyError", "TypeError"] (fun _ s => decoded a w s) fun b s => if a = .none then decoded b w s else (.error (builtinX "ValueError" [] (cs "env cannot contain 'PATH' and b'PATH' keys")), s)
/-- What is found under PATH, or None -/
def execPathIn (env : V) : M V := do
  let _ ← call "warnings.simplefilter" [st "ignore", .meth (cs "BytesWarning")]
  let a ← tryX (call "get" [env, st "PATH"]) ["TypeError"] fun _ => return .none
  ifM (← nameM "supports_bytes_environ") (fromBytes env a) (return a)
def getExecPath (env : V) : M V := do
  let env ← orName env "environ"
  let c ← call "warnings.catch_warnings"
  let a ← withM c fun _ => execPathIn env
  let a ← orName a "defpath"
  call "split" [a, ← nameM "pathsep"]
def getExecPathA (env : Option V) : M V := getExecPath (dflt env .none)
/-- Bytes are decoded, all else stays. -/
def DecodedAt (a : V) (w : World) (s : S) (y : R V) : Prop := (isObj a = true → On (w.ask "isinstance" [a, .meth (cs "bytes")] s) y fun b s => (b.truth = true → y = w.ask "fsdecode" [a] s) ∧ (¬b.truth = true → y = (.ok a, s))) ∧ (¬isObj a = true → y = (.ok a, s))
theorem decoded_iff {a w s y} : DecodedAt a w s y ↔ y = decoded a w s := by
  unfold decoded DecodedAt; simp only [bind_run, ask_run, ite_run]; exact if_iff (on_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl
/-- a is what the text PATH gives, or None after a TypeError. Where the environment has bytes, those under b'PATH' take its place when it is None, and are a ValueError when it is not; a KeyError and a TypeError say that there are none. -/
def ExecPathAfter (env a : V) (w : World) (s : S) (y : R V) : Prop := OfName s "supports_bytes_environ" y fun b => IsTrue b w s y (fun s => Or (w.ask "getitem" [env, bytesV (cs "PATH")] s) ["KeyError", "TypeError"] y (fun _ s => DecodedAt a w s y)
  fun b s => (a = .none → DecodedAt b w s y) ∧ (¬a = .none → y = (.error (builtinX "ValueError" [] (cs "env cannot contain 'PATH' and b'PATH' keys")), s))) fun s => y = (.ok a, s)
theorem execPathAfter_iff {e a w s y} : ExecPathAfter e a w s y ↔ y = Then (nameM "supports_bytes_environ" w s) fun b s => ifM b (fromBytes e a) (return a) w s :=
  ofName_iff (k := fun b s => ifM b (fromBytes e a) (return a) w s) fun _ => ifM_iff (fun _ => or_iff (fun _ _ => decoded_iff) fun _ _ => if_iff decoded_iff Iff.rfl) fun _ => Iff.rfl
def ExecPathIn (env : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings.simplefilter" [.str (cs "ignore"), .meth (cs "BytesWarning")] s) y fun _ s =>
  Or (w.ask "get" [env, .str (cs "PATH")] s) ["TypeError"] y (fun _ s => ExecPathAfter env .none w s y) fun a s => ExecPathAfter env a w s y
theorem execPathIn_iff {e w s y} : ExecPathIn e w s y ↔ y = execPathIn e w s := by
  unfold execPathIn; simp only [bind_run, ask_run, try_then]
  exact on_iff fun _ s => or_iff (fun _ s => execPathAfter_iff) fun a s => execPathAfter_iff
/-- The environment is os.environ when it is None. While its PATH is asked, a BytesWarning is ignored. The text, os.defpath for None, is split at os.pathsep. -/
def GetExecPathAt (env : V) (w : World) (s : S) (y : R V) : Prop := Step (fun x => (env = .none → OfName s "environ" x fun v => x = (.ok v, s)) ∧ (¬env = .none → x = (.ok env, s))) y fun env s => On (w.ask "warnings.catch_warnings" [] s) y fun c s =>
  Step (Within c (fun _ s x => ExecPathIn env w s x) w s) y fun a s => Step (fun x => (a = .none → OfName s "defpath" x fun v => x = (.ok v, s)) ∧ (¬a = .none → x = (.ok a, s))) y fun a s => OfName s "pathsep" y fun p => y = w.ask "split" [a, p] s
theorem getExecPath_iff {e w s y} : GetExecPathAt e w s y ↔ y = getExecPath e w s := by
  unfold getExecPath; simp only [bind_run, ask_run]
  exact step_iff (fun x => orName_iff) fun e s => on_iff fun c s => step_iff (fun x => within_iff fun _ _ _ => execPathIn_iff) fun a s => step_iff (fun x => orName_iff) fun a s => ofName_iff fun _ => Iff.rfl

/-! ### _spawnvef (:918-943) -/
/-- `while 1:` with waitpid: a child that is only stopped is waited for again. -/
def waitFor : Nat → V → M V
  | 0, _ => raise fuelX
  | n + 1, pid => do
    let (_, sts) ← pair (← call "waitpid" [pid, .int 0])
    ifM (← call "WIFSTOPPED" [sts]) (waitFor n pid) (call "waitstatus_to_exitcode" [sts])
def WaitFor : Nat → V → World → S → R V → Prop
  | 0, _, _, s, y => y = (.error fuelX, s)
  | n + 1, pid, w, s, y => On (w.ask "waitpid" [pid, .int 0] s) y fun p s => IsPair p s y fun _ sts => On (w.ask "WIFSTOPPED" [sts] s) y fun b s => IsTrue b w s y (fun s => WaitFor n pid w s y) fun s => y = w.ask "waitstatus_to_exitcode" [sts] s
theorem waitFor_iff {n p w s y} : WaitFor n p w s y ↔ y = waitFor n p w s := by
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih =>
    unfold waitFor WaitFor; simp only [bind_run, ask_run]
    exact on_iff fun _ _ => isPair_iff (k := fun x s => Then (w.ask "WIFSTOPPED" [x.2] s) fun b s => ifM b (waitFor n p) (call "waitstatus_to_exitcode" [x.2]) w s) fun _ _ => on_iff fun _ _ => ifM_iff (fun _ => ih) fun _ => Iff.rfl
theorem waitFor_le (n p) : Le (waitFor n p) (waitFor (n + 1) p) := by
  induction n with
  | zero => exact le_none _
  | succ n ih => unfold waitFor; exact le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifM ih (le_refl _)
def child (file args env func : V) : M V := do
  let _ ← tryX (if env = .none then call "call" [func, file, args] else call "call" [func, file, args, env]) ["BaseException"] fun _ => call "_exit" [.int 127]
  return .none
def argvEmpty : X := builtinX "ValueError" [] (cs "argv first element cannot be empty")
def spawnvef (n : Nat) (mode file args env func : V) : M V := match args.members with
  | none => raise (typeX (cs "argv must be a tuple or a list"))
  | some [] => raise argvEmpty
  | some (a :: _) => ifM a (do
      let pid ← call "fork"
      ifM pid (do sameM mode (← nameM "P_NOWAIT") (return pid) (waitFor n pid)) (child file args env func)) (raise argvEmpty)
/-- func gets the file and the arguments, and the environment unless it is None; after any exception _exit gets 127. When one of them comes back, the result is None. -/
def ChildAt (file args env func : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x => (env = .none → x = w.ask "call" [func, file, args] s) ∧ (¬env = .none → x = w.ask "call" [func, file, args, env] s)) ["BaseException"] y (fun _ s => Passes "_exit" [.int 127] w s y) fun _ s => y = (.ok .none, s)
theorem child_iff {f a e g w s y} : ChildAt f a e g w s y ↔ y = child f a e g w s := by
  unfold child; simp only [bind_run, try_then, ite_run]
  exact tried_iff (fun _ => if_iff Iff.rfl Iff.rfl) (fun _ _ => passes_iff) fun _ _ => Iff.rfl
/-- What is no list or tuple is a TypeError, and an empty one or one whose first member is not true a ValueError, before the fork. In the parent the pid is the result at once for P_NOWAIT, else the exit code when the child has ended. -/
def SpawnvefAt (n : Nat) (mode file args env func : V) (w : World) (s : S) (y : R V) : Prop := (args.members = none → y = (.error (typeX (cs "argv must be a tuple or a list")), s)) ∧ ∀ l, args.members = some l → (l = [] → y = (.error argvEmpty, s)) ∧ ∀ a r, l = a :: r →
  IsTrue a w s y (fun s => On (w.ask "fork" [] s) y fun pid s => IsTrue pid w s y (fun s => OfName s "P_NOWAIT" y fun m => Same mode m w s y (fun s => y = (.ok pid, s)) fun s => WaitFor n pid w s y) fun s => ChildAt file args env func w s y) fun s => y = (.error argvEmpty, s)
theorem spawnvef_iff {n m f a e g w s y} : SpawnvefAt n m f a e g w s y ↔ y = spawnvef n m f a e g w s := by
  unfold SpawnvefAt spawnvef
  rcases a.members with _ | _ | ⟨x, r⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ q => by cases q⟩⟩
  · exact ⟨fun h => (h.2 _ rfl).1 rfl, fun h => ⟨fun q => (by cases q), fun _ q => by cases q; exact ⟨fun _ => h, fun _ _ q => by cases q⟩⟩⟩
  · have k : (IsTrue x w s y (fun s => On (w.ask "fork" [] s) y fun pid s => IsTrue pid w s y (fun s => OfName s "P_NOWAIT" y fun z => Same m z w s y (fun s => y = (.ok pid, s)) fun s => WaitFor n pid w s y) fun s => ChildAt f a e g w s y) fun s => y = (.error argvEmpty, s)) ↔
        y = ifM x (do let pid ← call "fork"; ifM pid (do sameM m (← nameM "P_NOWAIT") (return pid) (waitFor n pid)) (child f a e g)) (raise argvEmpty) w s := by
      refine ifM_iff (fun s => ?_) fun _ => Iff.rfl
      simp only [bind_run, ask_run]
      refine on_iff fun pid s => ifM_iff (fun s => ?_) fun _ => child_iff
      simp only [bind_run]
      exact ofName_iff fun z => sameM_iff (x := pure pid) (fun _ => Iff.rfl) fun _ => waitFor_iff
    exact ⟨fun h => k.1 ((h.2 _ rfl).2 _ _ rfl), fun h => ⟨fun q => (by cases q), fun _ q => by cases q; exact ⟨fun q => (by cases q), fun _ _ q => by cases q; exact k.2 h⟩⟩⟩
theorem spawnvef_le (n m f a e g) : Le (spawnvef n m f a e g) (spawnvef (n + 1) m f a e g) := by
  unfold spawnvef; split
  · exact le_refl _
  · exact le_refl _
  · exact le_ifM (le_bind (le_refl _) fun _ => le_ifM (le_bind (le_refl _) fun _ => le_same (le_refl _) (waitFor_le _ _)) (le_refl _)) (le_refl _)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
