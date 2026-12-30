import PyLean.TextLibs.Mu.Fin

/-! Lib/multiprocessing/util.py: the types that know of a fork, the descriptors, the standard streams and the tests' cleaning, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### ForkAwareThreadLock and ForkAwareLocal (:499-519) -/
def lockInit (o : V) : M V := do
  let l ← call "threading.Lock"; let _ ← setV o "_lock" l
  let a ← readP (← readP o "_lock") "acquire"; let _ ← setV o "acquire" a
  let r ← readP (← readP o "_lock") "release"; let _ ← setV o "release" r
  let _ ← call "register_after_fork" [o, cls "_at_fork_reinit"]; return .none
def LockInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "threading.Lock" [] s) y fun l s => Put o "_lock" l w s y fun s => ReadP o "_lock" w s y fun l s => ReadP l "acquire" w s y fun a s => Put o "acquire" a w s y fun s =>
  ReadP o "_lock" w s y fun l s => ReadP l "release" w s y fun r s => Put o "release" r w s y fun s => On (w.ask "register_after_fork" [o, .meth (cs "_at_fork_reinit")] s) y fun _ s => y = (.ok .none, s)
theorem lockInit_iff {o w s y} : LockInitAt o w s y ↔ y = lockInit o w s := by unfold LockInitAt lockInit; mu
def lockReinit (o : V) : M V := do let _ ← meth (← readP o "_lock") "_at_fork_reinit"; return .none
def LockReinitAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => Meth l "_at_fork_reinit" [] w s y fun _ s => y = (.ok .none, s)
theorem lockReinit_iff {o w s y} : LockReinitAt o w s y ↔ y = lockReinit o w s := by unfold LockReinitAt lockReinit; mu
def lockEnter (o : V) : M V := do meth (← readP o "_lock") "__enter__"
def LockEnterAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => Meth l "__enter__" [] w s y fun v s => y = (.ok v, s)
theorem lockEnter_iff {o w s y} : LockEnterAt o w s y ↔ y = lockEnter o w s := by unfold LockEnterAt lockEnter; mu
def lockExit (a : V × List V) : M V := do meth (← readP a.1 "_lock") "__exit__" a.2
def LockExitAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_lock" w s y fun l s => Meth l "__exit__" a.2 w s y fun v s => y = (.ok v, s)
theorem lockExit_iff {a w s y} : LockExitAt a w s y ↔ y = lockExit a w s := by unfold LockExitAt lockExit; mu
/-- The function that is given is the inner one, whose calls are localClear. -/
def localInit (o : V) : M V := do let _ ← call "register_after_fork" [o, cls "<lambda>"]; return .none
def LocalInitAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "register_after_fork" [o, .meth (cs "<lambda>")] s) y fun _ s => y = (.ok .none, s)
theorem localInit_iff {o w s y} : LocalInitAt o w s y ↔ y = localInit o w s := by unfold LocalInitAt localInit; mu
/-- `lambda obj : obj.__dict__.clear()` -/
def localClear (o : V) : M V := do meth (← readP o "__dict__") "clear"
def LocalClearAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dict__" w s y fun d s => Meth d "clear" [] w s y fun v s => y = (.ok v, s)
theorem localClear_iff {o w s y} : LocalClearAt o w s y ↔ y = localClear o w s := by unfold LocalClearAt localClear; mu
def localReduce (o : V) : M V := do return V.list [← call "type" [o], V.list []]
def LocalReduceAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => y = (.ok (V.list [t, V.list []]), s)
theorem localReduce_iff {o w s y} : LocalReduceAt o w s y ↔ y = localReduce o w s := by unfold LocalReduceAt localReduce; mu

/-! ### close_all_fds_except (:530-535) -/
/-- Numbers by their size; equal ones, as 1 and True, stay in their order. -/
def insN (a : V) : List V → List V | [] => [a] | x :: l => if (numOf a).getD 0 ≤ (numOf x).getD 0 then a :: x :: l else x :: insN a l
def sortN : List V → List V | [] => [] | a :: l => insN a (sortN l)
def InSize (l r : List V) : Prop := r.Pairwise (fun a b => (numOf a).getD 0 ≤ (numOf b).getD 0) ∧ ∀ i : Int, r.filter (fun a => (numOf a).getD 0 = i) = l.filter (fun a => (numOf a).getD 0 = i)
theorem mem_size {l r : List V} (h : ∀ i : Int, r.filter (fun a => (numOf a).getD 0 = i) = l.filter (fun a => (numOf a).getD 0 = i)) {x : V} (m : x ∈ r) : x ∈ l := by
  have : x ∈ r.filter (fun a => (numOf a).getD 0 = (numOf x).getD 0) := List.mem_filter.2 ⟨m, by simp⟩
  rw [h] at this; exact (List.mem_filter.1 this).1
theorem size_unique : ∀ {r q : List V}, r.Pairwise (fun a b => (numOf a).getD 0 ≤ (numOf b).getD 0) → q.Pairwise (fun a b => (numOf a).getD 0 ≤ (numOf b).getD 0) → (∀ i : Int, r.filter (fun a => (numOf a).getD 0 = i) = q.filter (fun a => (numOf a).getD 0 = i)) → r = q
  | [], [], _, _, _ => rfl
  | [], b :: q, _, _, h => by have := mem_size (fun i => (h i).symm) (List.mem_cons_self (a := b) (l := q)); cases this
  | a :: r, [], _, _, h => by have := mem_size h (List.mem_cons_self (a := a) (l := r)); cases this
  | a :: r, b :: q, g1, g2, h => by
    have p1 := List.pairwise_cons.1 g1; have p2 := List.pairwise_cons.1 g2
    have e1 : (numOf b).getD 0 ≤ (numOf a).getD 0 := by rcases List.mem_cons.1 (mem_size h (List.mem_cons_self (a := a) (l := r))) with m | m; (rw [m]; exact Int.le_refl _); exact p2.1 _ m
    have e2 : (numOf a).getD 0 ≤ (numOf b).getD 0 := by rcases List.mem_cons.1 (mem_size (fun i => (h i).symm) (List.mem_cons_self (a := b) (l := q))) with m | m; (rw [m]; exact Int.le_refl _); exact p1.1 _ m
    have e : (numOf a).getD 0 = (numOf b).getD 0 := Int.le_antisymm e2 e1
    have f := h ((numOf a).getD 0)
    rw [List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp [e])] at f
    have ab : a = b := (List.cons.inj f).1
    subst ab
    refine congrArg (a :: ·) (size_unique p1.2 p2.2 fun i => ?_)
    have g := h i; by_cases c : (numOf a).getD 0 = i
    · rw [List.filter_cons_of_pos (by simp [c]), List.filter_cons_of_pos (by simp [c])] at g; exact (List.cons.inj g).2
    · rw [List.filter_cons_of_neg (by simp [c]), List.filter_cons_of_neg (by simp [c])] at g; exact g
theorem insN_in {a : V} : ∀ {l : List V}, l.Pairwise (fun a b => (numOf a).getD 0 ≤ (numOf b).getD 0) → InSize (a :: l) (insN a l) ∧ ∀ x ∈ insN a l, x = a ∨ x ∈ l
  | [], _ => ⟨⟨List.pairwise_singleton .., fun _ => rfl⟩, fun x m => .inl (List.mem_singleton.1 m)⟩
  | b :: l, g => by
    have p := List.pairwise_cons.1 g; unfold insN; split
    · rename_i c; exact ⟨⟨List.pairwise_cons.2 ⟨fun x m => by rcases List.mem_cons.1 m with m | m; (rw [m]; exact c); exact Int.le_trans c (p.1 x m), g⟩, fun _ => rfl⟩, fun x m => List.mem_cons.1 m⟩
    · rename_i c; have ih := insN_in (a := a) p.2
      refine ⟨⟨List.pairwise_cons.2 ⟨fun x m => by rcases ih.2 x m with m | m; (rw [m]; omega); exact p.1 x m, ih.1.1⟩, fun i => ?_⟩, fun x m => ?_⟩
      · rw [List.filter_cons, ih.1.2 i, List.filter_cons, List.filter_cons, List.filter_cons]
        by_cases u : (numOf a).getD 0 = i <;> by_cases v : (numOf b).getD 0 = i <;> simp [u, v]; omega
      · rcases List.mem_cons.1 m with m | m; exact .inr (m ▸ List.mem_cons_self ..); exact (ih.2 x m).imp id (List.mem_cons_of_mem _)
theorem sortN_in : ∀ {l : List V}, InSize l (sortN l)
  | [] => ⟨.nil, fun _ => rfl⟩
  | a :: l => by have ih := sortN_in (l := l); have g := (insN_in (a := a) ih.1).1; exact ⟨g.1, fun i => by unfold sortN; rw [g.2 i, List.filter_cons, List.filter_cons, ih.2 i]⟩
theorem inSize_iff {l r : List V} : InSize l r ↔ r = sortN l := ⟨fun h => size_unique h.1 sortN_in.1 fun i => (h.2 i).trans (sortN_in.2 i).symm, fun h => h ▸ sortN_in⟩
/-- `l.sort()`: numbers here; a list with another member is given to the method, which compares the members. -/
def sortV (l : List V) : M (List V) := if (∀ v ∈ l, (numOf v).isSome = true) then return sortN l else do iterM (← call "list.sort" [V.list l])
def SortV {β : Type} (l : List V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := ((∀ v ∈ l, (numOf v).isSome = true) → ∀ r, InSize l r → K r s) ∧ (¬(∀ v ∈ l, (numOf v).isSome = true) → On (w.ask "list.sort" [V.list l] s) y fun v s => Iter v w s y K)
theorem sortV_iff {β : Type} {l w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SortV l w s y K ↔ y = Then (sortV l w s) k := by
  unfold SortV sortV; rw [ite_run, then_ite]; exact if_iff ((one_iff fun _ => inSize_iff).trans (h _ _)) (by rw [bind_run, then_then]; exact on_iff fun _ _ => iter_iff h)
/-- `fds[-1] == MAXFD`; the list is not empty. -/
def lastIs (l : List V) (m : Int) : M Bool := match l.getLast? with | none => raise (indexX "list") | some v => if isObj v = true then do truthM (← eqM v (.int m)) else return eqC v (.int m)
def LastIs {β : Type} (l : List V) (m : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (l = [] → y = (.error (indexX "list"), s)) ∧ ∀ i v, l = i ++ [v] → (isObj v = true → Compared v (.int m) w s y fun e s => Truth e w s y K) ∧ (¬isObj v = true → (EqC v (.int m) → K true s) ∧ (¬EqC v (.int m) → K false s))
theorem lastIs_iff {β : Type} {l m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LastIs l m w s y K ↔ y = Then (lastIs l m w s) k := by
  unfold LastIs lastIs
  rcases List.eq_nil_or_concat l with rfl | ⟨i, v, rfl⟩
  · exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun i v e => by simp at e⟩⟩
  · rw [List.concat_eq_append]
    refine Iff.trans ⟨fun g => g.2 i v rfl, fun g => ⟨fun e => (by simp at e), fun j u e => by obtain ⟨_, e⟩ := List.append_inj' e rfl; cases e; exact g⟩⟩ ?_
    rw [List.getLast?_append]; simp only [List.getLast?_singleton, Option.some_or]
    simp only [ite_run, then_ite, bind_run, then_then, pure_run, then_ok]
    refine if_iff (compared_iff' fun _ _ => truth_iff h) ?_
    rw [eqC_iff]; cases eqC v (.int m)
    · exact ⟨fun g => (h _ _).1 (g.2 (by decide)), fun g => ⟨fun q => (by cases q), fun _ => (h _ _).2 g⟩⟩
    · exact ⟨fun g => (h _ _).1 (g.1 rfl), fun g => ⟨fun _ => (h _ _).2 g, fun q => absurd rfl q⟩⟩
/-- `os.closerange(fds[i]+1, fds[i+1])` for each two neighbours -/
def rangesM : List V → M V | a :: b :: l => do let x ← plusM "+" a (.int 1); let _ ← call "os.closerange" [x, b]; rangesM (b :: l) | _ => return .none
def RangesAt (w : World) (y : R V) : List V → S → Prop | a :: b :: l, s => PlusAt "+" a (.int 1) w s y fun x s => On (w.ask "os.closerange" [x, b] s) y fun _ s => RangesAt w y (b :: l) s | _, s => y = (.ok .none, s)
theorem ranges_iff {w y} : ∀ {l s}, RangesAt w y l s ↔ y = rangesM l w s
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | _ :: _ :: _, _ => by unfold RangesAt rangesM; simp only [bind_run]; exact plusAt_iff fun _ _ => on_iff fun _ _ => ranges_iff
/-- a is fds and MAXFD. -/
def closeAll (a : V × Int) : M V := do
  let l ← iterZ a.1; let l ← sortV (l ++ [.int (-1), .int a.2])
  if (← lastIs l a.2) = true then rangesM l else raise (builtinX "AssertionError" [] (cs "fd too large"))
def CloseAllAt (a : V × Int) (w : World) (s : S) (y : R V) : Prop := IterZ a.1 w s y fun l s => SortV (l ++ [.int (-1), .int a.2]) w s y fun l s => LastIs l a.2 w s y fun b s => (b = true → RangesAt w y l s) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] (cs "fd too large")), s))
theorem closeAll_iff {a w s y} : CloseAllAt a w s y ↔ y = closeAll a w s := by unfold CloseAllAt closeAll; simp only [bind_run, ite_run]; exact iterZ_iff fun _ _ => sortV_iff fun _ _ => lastIs_iff fun _ _ => if_iff ranges_iff Iff.rfl

/-! ### _close_stdin (:540-557) and _flush_std_streams (:563-571) -/
/-- `sys.stdin = open(fd, encoding="utf-8", closefd=False)`; after any exception the descriptor is closed and the exception goes on. -/
def newStdin (fd : V) : M V := do
  match ← tryE (do let f ← call "open" [fd] [(cs "encoding", st "utf-8"), (cs "closefd", .bool false)]; setV sysV "stdin" f) ["BaseException"] with
  | .inl e => do let _ ← call "os.close" [fd]; raise e
  | .inr _ => return .none
def NewStdin (fd : V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => On (w.ask "open" [fd] s [(cs "encoding", .str (cs "utf-8")), (cs "closefd", .bool false)]) r fun f s => On (w.ask "setattr" [.meth (cs "sys"), .str (cs "stdin"), f] s) r fun v s => r = (.ok v, s)) ["BaseException"] y
  (fun e s => On (w.ask "os.close" [fd] s) y fun _ s => y = (.error e, s)) fun _ s => y = (.ok .none, s)
theorem newStdin_iff {fd w s y} : NewStdin fd w s y ↔ y = newStdin fd w s := by
  unfold NewStdin newStdin; rw [bind_run, tryE_run]
  exact attempt_iff (fun r => by rw [bind_run]; exact on_iff fun _ _ => (on_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]; exact Iff.rfl)) (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def openNull : M V := do let n ← readP osV "devnull"; let f ← readP osV "O_RDONLY"; newStdin (← call "os.open" [n, f])
def OpenNull (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "os")) "devnull" w s y fun n s => ReadP (.meth (cs "os")) "O_RDONLY" w s y fun f s => On (w.ask "os.open" [n, f] s) y fun fd s => NewStdin fd w s y
theorem openNull_iff {w s y} : OpenNull w s y ↔ y = openNull w s := by unfold OpenNull openNull; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => newStdin_iff
/-- `sys.<n>.<m>()` -/
def stream (n m : String) : M V := do meth (← readP sysV n) m
theorem stream_iff {n m w s y} : (ReadP (.meth (cs "sys")) n w s y fun f s => Meth f m [] w s y fun v s => y = (.ok v, s)) ↔ y = stream n m w s := by unfold stream; mu
def closeStdin (_ : Unit) : M V := do
  if (← readP sysV "stdin") = .none then return .none else do
    match ← tryE (stream "stdin" "close") ["OSError", "ValueError"] with
    | .inl _ => do match ← tryE openNull ["OSError", "ValueError"] with | .inl _ => return .none | .inr _ => return .none
    | .inr _ => do match ← tryE openNull ["OSError", "ValueError"] with | .inl _ => return .none | .inr _ => return .none
def CloseStdinAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "stdin" w s y fun i s => (i = .none → y = (.ok .none, s)) ∧ (¬i = .none →
  let Rest : S → Prop := fun s => Attempt (OpenNull w s) ["OSError", "ValueError"] y (fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)
  Attempt (fun r => ReadP (.meth (cs "sys")) "stdin" w s r fun f s => Meth f "close" [] w s r fun v s => r = (.ok v, s)) ["OSError", "ValueError"] y (fun _ s => Rest s) fun _ s => Rest s)
theorem closeStdin_iff {a w s y} : CloseStdinAt a w s y ↔ y = closeStdin a w s := by
  unfold CloseStdinAt closeStdin; simp only [bind_run, ite_run, tryE_run]
  exact readP_iff fun _ _ => if_iff Iff.rfl (attempt_iff (fun _ => stream_iff) (fun _ _ => (attempt_iff (fun _ => openNull_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)) fun _ _ => (attempt_iff (fun _ => openNull_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl))
def flushErr : M V := do match ← tryE (stream "stderr" "flush") ["AttributeError", "ValueError"] with | .inl _ => return .none | .inr _ => return .none
def FlushErr (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => ReadP (.meth (cs "sys")) "stderr" w s r fun f s => Meth f "flush" [] w s r fun v s => r = (.ok v, s)) ["AttributeError", "ValueError"] y (fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)
theorem flushErr_iff {w s y} : FlushErr w s y ↔ y = flushErr w s := by unfold FlushErr flushErr; rw [bind_run, tryE_run]; exact attempt_iff (fun _ => stream_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def flushStd (_ : Unit) : M V := do match ← tryE (stream "stdout" "flush") ["AttributeError", "ValueError"] with | .inl _ => flushErr | .inr _ => flushErr
def FlushStdAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => ReadP (.meth (cs "sys")) "stdout" w s r fun f s => Meth f "flush" [] w s r fun v s => r = (.ok v, s)) ["AttributeError", "ValueError"] y (fun _ s => FlushErr w s y) fun _ s => FlushErr w s y
theorem flushStd_iff {a w s y} : FlushStdAt a w s y ↔ y = flushStd a w s := by unfold FlushStdAt flushStd; rw [bind_run, tryE_run]; exact attempt_iff (fun _ => stream_iff) (fun _ _ => flushErr_iff) fun _ _ => flushErr_iff

/-! ### spawnv_passfds, close_fds, _cleanup_tests (:577-619) -/
/-- `int(v)`: a number is itself, any other value is given to int(). -/
def toInt (v : V) : M V := match numOf v with | some i => return .int i | none => do match ← call "int" [v] with | .int i => return .int i | _ => raise badShape
def ToInt {β : Type} (w : World) (y : R β) (v : V) (s : S) (K : V → S → Prop) : Prop := (∀ i, numOf v = some i → K (.int i) s) ∧ (numOf v = none → On (w.ask "int" [v] s) y fun r s => (∀ i, r = .int i → K r s) ∧ ((∀ i, r ≠ .int i) → y = (.error badShape, s)))
theorem toInt_iff {β : Type} {w} {y : R β} (v s) (K : V → S → Prop) (k : V → S → R β) (h : ∀ v s, K v s ↔ y = k v s) : ToInt w y v s K ↔ y = Then (toInt v w s) k := by
  unfold ToInt toInt; cases numOf v with
  | some i => exact ⟨fun g => (h _ _).1 (g.1 i rfl), fun g => ⟨fun _ e => (by cases e; exact (h _ _).2 g), fun e => by cases e⟩⟩
  | none =>
    refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ ?_
    dsimp only; rw [bind_run, then_then]; refine on_iff fun r s => ?_
    cases r with
    | int i => exact ⟨fun g => (h _ _).1 (g.1 i rfl), fun g => ⟨fun _ _ => (h _ _).2 g, fun n => absurd rfl (n i)⟩⟩
    | _ => exact ⟨fun g => g.2 (by simp), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
/-- `map(int, l)`, gone through to its end; a StopIteration of int() is taken for the end. -/
def intsM : List V → M (List V) | [] => return [] | v :: l => do match ← tryE (toInt v) ["StopIteration"] with | .inl _ => return [] | .inr x => do let r ← intsM l; return x :: r
def IntsAt {β : Type} (w : World) (y : R β) : List V → S → (List V → S → Prop) → Prop
  | [], s, K => K [] s
  | v :: l, s, K => Attempt (fun r => ToInt w r v s fun x s => r = (.ok x, s)) ["StopIteration"] y (fun _ s => K [] s) fun x s => IntsAt w y l s fun r s => K (x :: r) s
theorem ints_iff {β : Type} {w} {y : R β} : ∀ {l s K} {k : List V → S → R β}, (∀ v s, K v s ↔ y = k v s) → (IntsAt w y l s K ↔ y = Then (intsM l w s) k)
  | [], _, _, _, h => h _ _
  | v :: l, _, _, _, h => by
    unfold IntsAt intsM; rw [bind_run, tryE_run, then_else]
    exact attempt_iff (fun r => (toInt_iff _ _ _ (fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => h _ _) fun _ _ => by
      simp only [bind_run, then_then, pure_run, then_ok]; exact ints_iff fun _ _ => h _ _
/-- a is path, args and passfds. -/
def spawnv (a : V × V × V) : M V := do
  let _ ← call "import" [st "_posixsubprocess"]
  let l ← intsM (← iterZ a.2.2); let (r, x) ← unpackTwo (← call "os.pipe")
  finalM (do
    let p ← newM 0 (V.list [a.1])
    call "_posixsubprocess.fork_exec" [a.2.1, p, .bool true, V.list (sortN l), .none, .none, .int (-1), .int (-1), .int (-1), .int (-1), .int (-1), .int (-1), r, x, .bool false, .bool false, .int (-1), .none, .none, .none, .int (-1), .none])
    (do let _ ← call "os.close" [r]; call "os.close" [x])
def SpawnvAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "_posixsubprocess")] s) y fun _ s => IterZ a.2.2 w s y fun l s => IntsAt w y l s fun l s => ∀ fds, InSize l fds → On (w.ask "os.pipe" [] s) y fun p s => UnpackTwo p w s y fun r x s =>
  Final (fun q => q = w.ask "_posixsubprocess.fork_exec" [a.2.1, newV s 0 (V.list [a.1]), .bool true, V.list fds, .none, .none, .int (-1), .int (-1), .int (-1), .int (-1), .int (-1), .int (-1), r, x, .bool false, .bool false, .int (-1), .none, .none, .none, .int (-1), .none] s) y
    fun s K => On (w.ask "os.close" [r] s) y fun _ s => On (w.ask "os.close" [x] s) y fun _ s => K s
theorem spawnv_iff {a w s y} : SpawnvAt a w s y ↔ y = spawnv a w s := by
  unfold SpawnvAt spawnv; simp only [bind_run]
  exact on_iff fun _ _ => iterZ_iff fun _ _ => ints_iff fun _ _ => (one_iff fun _ => inSize_iff).trans (on_iff fun _ _ => unpackTwo_iff fun _ _ _ =>
    final_iff (fun _ => Iff.rfl) fun _ _ => by rw [bind_run, then_then]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
def closeOne (v : V) : M Unit := do let _ ← call "os.close" [v]; return ()
def closeFds (l : List V) : M V := do Ut.eachM closeOne l; return .none
def CloseFdsAt (l : List V) (w : World) (s : S) (y : R V) : Prop := Ut.Each (fun v s K => On (w.ask "os.close" [v] s) y fun _ s => K s) l s fun s => y = (.ok .none, s)
theorem closeFds_iff {l w s y} : CloseFdsAt l w s y ↔ y = closeFds l w s := by
  unfold CloseFdsAt closeFds; rw [bind_run]; exact Ut.each_iff (f := closeOne) (fun _ _ _ _ h => by unfold closeOne; rw [bind_run, then_then]; exact on_iff fun _ _ => h _) fun _ => Iff.rfl
def cleanTests (_ : Unit) : M V := do
  let _ ← call "import" [st "test", V.list [st "support"]]; let _ ← call "process._cleanup"
  let _ ← call "import" [st "multiprocessing", V.list [st "forkserver"]]; let _ ← meth (← readP (cls "forkserver") "_forkserver") "_stop"
  let _ ← call "import" [st "multiprocessing", V.list [st "resource_tracker"]]; let _ ← meth (← readP (cls "resource_tracker") "_resource_tracker") "_stop"
  let _ ← call "_run_finalizers"; let _ ← call "support.gc_collect"; let _ ← call "support.reap_children"; return .none
def CleanTestsAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "test"), V.list [.str (cs "support")]] s) y fun _ s => On (w.ask "process._cleanup" [] s) y fun _ s =>
  On (w.ask "import" [.str (cs "multiprocessing"), V.list [.str (cs "forkserver")]] s) y fun _ s => ReadP (.meth (cs "forkserver")) "_forkserver" w s y fun f s => Meth f "_stop" [] w s y fun _ s =>
  On (w.ask "import" [.str (cs "multiprocessing"), V.list [.str (cs "resource_tracker")]] s) y fun _ s => ReadP (.meth (cs "resource_tracker")) "_resource_tracker" w s y fun f s => Meth f "_stop" [] w s y fun _ s =>
  On (w.ask "_run_finalizers" [] s) y fun _ s => On (w.ask "support.gc_collect" [] s) y fun _ s => On (w.ask "support.reap_children" [] s) y fun _ s => y = (.ok .none, s)
theorem cleanTests_iff {a w s y} : CleanTestsAt a w s y ↔ y = cleanTests a w s := by unfold CleanTestsAt cleanTests; mu

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu
