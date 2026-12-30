import PyLean.TextLibs.Ha.Malloc

/-! Lib/multiprocessing/heap.py: Arena, its pickling, and BufferWrapper, over the outside: tempfile, os, util, mmap, reduction and the heap of BufferWrapper -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- `v == -1`: an object is asked, a number is compared by its value, and any other value is not equal. -/
def noFd (v : V) : M V := if isObj v = true then call "==" [v, .int (-1)] else return .bool (match numOf v with | some i => decide (i = -1) | none => match fltOf v with | some x => decide (F64.eq x (F64.ofInt (-1)) = true) | none => false)
def NoFd {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "==" [v, .int (-1)] s) y K) ∧ (¬isObj v = true → ∀ b : Bool, (b = true ↔ (∃ i, numOf v = some i ∧ i = -1) ∨ (numOf v = none ∧ ∃ x, fltOf v = some x ∧ F64.eq x (F64.ofInt (-1)) = true)) → K (.bool b) s)
theorem noFd_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NoFd v w s y K ↔ y = Then (noFd v w s) k := by
  unfold NoFd noFd; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  refine Iff.trans ⟨fun g => g _ ?_, fun g b e => ?_⟩ (h _ _)
  · cases numOf v <;> cases fltOf v <;> simp
  · refine cast (congrArg (fun b => K (.bool b) s) (Bool.eq_iff_iff.2 (Iff.trans ?_ e.symm))) g
    cases numOf v <;> cases fltOf v <;> simp

/-- The last line of Arena.__init__ (:89) -/
def arenaMap (o : V) : L V := do let f ← rd o "fd"; let z ← rd o "size"; let m ← fn "mmap.mmap" [f, z] []; let _ ← sets o "buffer" m; return V.none
def ArenaMapAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "fd" w s y fun f s => ReadP o "size" w s y fun z s => On (w.ask "mmap.mmap" [f, z] s []) y fun m s => Put o "buffer" m w s y fun s => y = (.ok V.none, s)
theorem arenaMap_iff {o w s y} : ArenaMapAt o w s y ↔ Gives (arenaMap o) w s y := by unfold ArenaMapAt arenaMap; cz

/-- Arena.__init__ (:77-89); a is self, size and fd. -/
def arenaInit (a : V × V × Option V) : L V := do let fd := dflt a.2.2 (.int (-1)); let _ ← sets a.1 "size" a.2.1; let _ ← sets a.1 "fd" fd; let b ← lift (noFd fd); do if (← is b) = true then do let p ← fn "os.getpid" [] []; let i ← lift (intL p); let d ← me a.1 "_choose_dir" [a.2.1] []; let r ← fn "tempfile.mkstemp" [] [(cs "prefix", .str (cs "pym-" ++ (Bd.num i ++ cs "-"))), (cs "dir", d)]; let p ← unpackL 2 r; let _ ← sets a.1 "fd" (p.getD 0 .none); let _ ← fn "os.unlink" [p.getD 1 .none] []; let f ← rd a.1 "fd"; let _ ← fn "util.Finalize" [a.1, cls "os.close", V.list [f]] []; let f ← rd a.1 "fd"; let _ ← fn "os.ftruncate" [f, a.2.1] []; arenaMap a.1 else arenaMap a.1
def ArenaInitAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ fd, Arg a.2.2 (.int (-1)) fd → Put a.1 "size" a.2.1 w s y fun s => Put a.1 "fd" fd w s y fun s => NoFd fd w s y fun b s => Truth b w s y fun b0 s => (b0 = true → On (w.ask "os.getpid" [] s []) y fun p s => IntIs p s y fun i s => MethK a.1 "_choose_dir" [a.2.1] [] w s y fun d s => On (w.ask "tempfile.mkstemp" [] s [(cs "prefix", .str (cs "pym-" ++ (Bd.num i ++ cs "-"))), (cs "dir", d)]) y fun r s => Unpacks 2 r w s y fun p s => Put a.1 "fd" (p.getD 0 .none) w s y fun s => On (w.ask "os.unlink" [p.getD 1 .none] s []) y fun _ s => ReadP a.1 "fd" w s y fun f s => On (w.ask "util.Finalize" [a.1, cls "os.close", V.list [f]] s []) y fun _ s => ReadP a.1 "fd" w s y fun f s => On (w.ask "os.ftruncate" [f, a.2.1] s []) y fun _ s => ArenaMapAt a.1 w s y) ∧ (¬b0 = true → ArenaMapAt a.1 w s y)
theorem arenaInit_iff {a w s y} : ArenaInitAt a w s y ↔ Gives (arenaInit a) w s y := by unfold ArenaInitAt arenaInit; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | with_reducible refine step_iff (fun _ h => noFd_iff h) fun _ _ => ?_ | exact arenaMap_iff | refine behind_iff (fun _ => arenaMap_iff) fun _ _ => ?_)

/-- One turn of the loop of _choose_dir (:94-97): the answer when there are no more candidates, or when this one has enough free space; else the next turn -/
def DirTurn (z : V) (w : World) (q : Src) (s : S) (y : R (Src ⊕ V)) : Prop := Member q w s y (fun s => On (w.ask "util.get_temp_dir" [] s) y fun d s => y = (.ok (.inr d), s)) fun d q s => On (w.ask "os.statvfs" [d] s) y fun v s =>
  ReadP v "f_bavail" w s y fun a s => ReadP v "f_frsize" w s y fun f s => IntIs a s y fun i s => IntIs f s y fun j s => Reached (i * j) z w s y fun b s => (b = true → y = (.ok (.inr d), s)) ∧ (¬b = true → y = (.ok (.inl q), s))
def dirTurn (z : V) (q : Src) : L (Src ⊕ V) := do match ← lift (nextM q) with
  | none => do let d ← fn "util.get_temp_dir"; return .inr d
  | some (d, q) => do let v ← fn "os.statvfs" [d]; let a ← rd v "f_bavail"; let f ← rd v "f_frsize"; let i ← lift (intL a); let j ← lift (intL f); let b ← lift (reached (i * j) z); if b = true then return .inr d else return .inl q
theorem dirTurn_iff {z w} (q s y) : DirTurn z w q s y ↔ Gives (dirTurn z q) w s y :=
  step_iff (K := fun o s => match o with
    | none => On (w.ask "util.get_temp_dir" [] s) y fun d s => y = (.ok (.inr d), s)
    | some (d, q) => On (w.ask "os.statvfs" [d] s) y fun v s => ReadP v "f_bavail" w s y fun a s => ReadP v "f_frsize" w s y fun f s => IntIs a s y fun i s => IntIs f s y fun j s => Reached (i * j) z w s y fun b s => (b = true → y = (.ok (.inr d), s)) ∧ (¬b = true → y = (.ok (.inl q), s)))
    (fun _ h => member_iff (fun s => h none s) fun x q s => h (some (x, q)) s) fun o s => by
    rcases o with _ | ⟨d, q⟩
    · dsimp only; cz
    · dsimp only; simp only [reached, Reached]; repeat' first | with_reducible refine step_iff (fun _ h => right_iff h) fun _ _ => ?_ | cz1
/-- Arena._choose_dir (:91-98); a is self and size. -/
def chooseDir (a : V × V) : L V := do let l ← rd a.1 "_dir_candidates"; let q ← lift (srcM l); loop (dirTurn a.2) q
def ChooseDirAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_dir_candidates" w s y fun l s => Source l w s y fun q s => Runs (DirTurn a.2 w) q s y
theorem chooseDir_iff {a w s y} : ChooseDirAt a w s y ↔ Gives (chooseDir a) w s y := by
  unfold ChooseDirAt chooseDir; refine step_iff (fun _ h => readP_iff h) fun l s => step_iff (fun _ h => source_iff h) fun q s => gives_loop dirTurn_iff

/-- reduce_arena (:100-104) -/
def reduceArena (a : V) : L V := do let f ← rd a "fd"; let b ← lift (noFd f); do if (← is b) = true then fail (builtinX "ValueError" [] (cs "Arena is unpicklable because forking was enabled when it was created")) else do let z ← rd a "size"; let f ← rd a "fd"; let d ← fn "reduction.DupFd" [f] []; return (V.list [cls "rebuild_arena", V.list [z, d]])
def ReduceArenaAt (a : V) (w : World) (s : S) (y : R V) : Prop := ReadP a "fd" w s y fun f s => NoFd f w s y fun b s => Truth b w s y fun b1 s => (b1 = true → y = (.error (builtinX "ValueError" [] (cs "Arena is unpicklable because forking was enabled when it was created")), s)) ∧ (¬b1 = true → ReadP a "size" w s y fun z s => ReadP a "fd" w s y fun f s => On (w.ask "reduction.DupFd" [f] s []) y fun d s => y = (.ok (V.list [cls "rebuild_arena", V.list [z, d]]), s))
theorem reduceArena_iff {a w s y} : ReduceArenaAt a w s y ↔ Gives (reduceArena a) w s y := by unfold ReduceArenaAt reduceArena; repeat' (first | cz1 | with_reducible refine step_iff (fun _ h => noFd_iff h) fun _ _ => ?_)

/-- rebuild_arena (:106-107); a is size and dupfd. -/
def rebuildArena (a : V × V) : L V := do let f ← me a.2 "detach" [] []; let r ← fn "Arena" [a.1, f] []; return r
def RebuildArenaAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.2 "detach" [] [] w s y fun f s => On (w.ask "Arena" [a.1, f] s []) y fun r s => y = (.ok r, s)
theorem rebuildArena_iff {a w s y} : RebuildArenaAt a w s y ↔ Gives (rebuildArena a) w s y := by unfold RebuildArenaAt rebuildArena; cz

/-- BufferWrapper.__init__ (:326-329); a is self and size. -/
def wrapInit (a : V × V) : L V := do let h ← rd (cls "BufferWrapper") "_heap"; let b ← me h "malloc" [a.2] []; let _ ← sets a.1 "_state" (V.list [b, a.2]); let h ← rd (cls "BufferWrapper") "_heap"; let f ← rd h "free"; let _ ← fn "util.Finalize" [a.1, f] [(cs "args", V.list [b])]; return V.none
def WrapInitAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "BufferWrapper") "_heap" w s y fun h s => MethK h "malloc" [a.2] [] w s y fun b s => Put a.1 "_state" (V.list [b, a.2]) w s y fun s => ReadP (cls "BufferWrapper") "_heap" w s y fun h s => ReadP h "free" w s y fun f s => On (w.ask "util.Finalize" [a.1, f] s [(cs "args", V.list [b])]) y fun _ s => y = (.ok V.none, s)
theorem wrapInit_iff {a w s y} : WrapInitAt a w s y ↔ Gives (wrapInit a) w s y := by unfold WrapInitAt wrapInit; cz

/-- BufferWrapper.create_memoryview (:331-333) -/
def wrapView (o : V) : L V := do let t ← rd o "_state"; let p ← unpackL 2 t; let q ← unpackL 3 (p.getD 0 .none); let b ← rd (q.getD 0 .none) "buffer"; let m ← fn "memoryview" [b] []; let e ← lift (plusM "+" (q.getD 1 .none) (p.getD 1 .none)); let r ← fn "[]" [m, V.list [cls "slice", q.getD 1 .none, e, .none]] []; return r
def WrapViewAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_state" w s y fun t s => Unpacks 2 t w s y fun p s => Unpacks 3 (p.getD 0 .none) w s y fun q s => ReadP (q.getD 0 .none) "buffer" w s y fun b s => On (w.ask "memoryview" [b] s []) y fun m s => PlusAt "+" (q.getD 1 .none) (p.getD 1 .none) w s y fun e s => On (w.ask "[]" [m, V.list [cls "slice", q.getD 1 .none, e, .none]] s []) y fun r s => y = (.ok r, s)
theorem wrapView_iff {o w s y} : WrapViewAt o w s y ↔ Gives (wrapView o) w s y := by unfold WrapViewAt wrapView; cz

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
