import PyLean.TextLibs.Dbm.Sqlite

/-! Lib/compileall.py, CPython 3.15.2, but for main(): the mirrors with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### `t.split("/")` -/
def cmaParts : T → List T
  | [] => [[]]
  | c :: r => if c = 47 then [] :: cmaParts r else match cmaParts r with | h :: l => (c :: h) :: l | [] => [[c]]
/-- The parts with a slash between them -/
def cmaGlue : List T → T
  | [] => []
  | [p] => p
  | p :: q :: l => p ++ 47 :: cmaGlue (q :: l)
def CmaParts (t : T) (l : List T) : Prop := l ≠ [] ∧ cmaGlue l = t ∧ ∀ p ∈ l, ¬(47 : Nat) ∈ p
theorem cmaParts_good (t : T) : CmaParts t (cmaParts t) := by
  induction t with
  | nil => exact ⟨by simp [cmaParts], rfl, by simp [cmaParts]⟩
  | cons c r ih =>
    obtain ⟨n, g, m⟩ := ih
    unfold cmaParts
    split
    · rename_i e; subst e
      cases h : cmaParts r with
      | nil => exact absurd h n
      | cons q l => rw [h] at g m; exact ⟨by simp, by simp only [cmaGlue, List.nil_append, g], fun p k => by rcases List.mem_cons.1 k with e | e; (subst e; simp); exact m p e⟩
    · rename_i e
      cases h : cmaParts r with
      | nil => exact absurd h n
      | cons q l =>
        rw [h] at g m
        refine ⟨by simp, ?_, fun p k => ?_⟩
        · cases l with
          | nil => simp only [cmaGlue] at g ⊢; rw [g]
          | cons a l => simp only [cmaGlue, List.cons_append] at g ⊢; rw [g]
        · rcases List.mem_cons.1 k with e' | e'
          · subst e'; simp only [List.mem_cons, not_or]; exact ⟨fun x => e x.symm, m q (by simp)⟩
          · exact m p (List.mem_cons_of_mem _ e')
theorem cmaParts_one {p : T} (h : ¬(47 : Nat) ∈ p) : cmaParts p = [p] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    unfold cmaParts; rw [if_neg fun e => h.1 e.symm, ih h.2]
theorem cmaParts_more {p r : T} (h : ¬(47 : Nat) ∈ p) : cmaParts (p ++ 47 :: r) = p :: cmaParts r := by
  induction p with
  | nil => simp [cmaParts]
  | cons c p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append]; conv => lhs; unfold cmaParts
    rw [if_neg fun e => h.1 e.symm, ih h.2]
theorem cmaParts_glue : ∀ l : List T, l ≠ [] → (∀ p ∈ l, ¬(47 : Nat) ∈ p) → cmaParts (cmaGlue l) = l
  | [], n, _ => absurd rfl n
  | [p], _, h => cmaParts_one (h p (by simp))
  | p :: q :: l, _, h => by
    unfold cmaGlue; rw [cmaParts_more (h p (by simp)), cmaParts_glue (q :: l) (by simp) fun x m => h x (List.mem_cons_of_mem _ m)]
theorem cmaParts_iff {t l} : CmaParts t l ↔ l = cmaParts t := ⟨fun ⟨n, g, m⟩ => by rw [← g, cmaParts_glue l n m], fun e => e ▸ cmaParts_good t⟩

/-- One text is printed. `print(v, ...)` -/
def cmaSay (t : T) (k : Names) : L V := do let _ ← fn "print" [.str t] k; return V.none
def CmaSay (t : T) (k : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "print" [.str t] s k) y fun _ s => y = (.ok (V.none), s)
theorem cmaSay_iff {t k w s y} : CmaSay t k w s y ↔ Gives (cmaSay t k) w s y := by
  unfold CmaSay cmaSay; exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- `print((pre + '{!r}' + suf).format(v))` -/
def cmaShown (pre suf : String) (v : V) (k : Names) : L V := do let r ← lift (repA v); cmaSay (cs pre ++ (r ++ cs suf)) k
def CmaShown (pre suf : String) (v : V) (k : Names) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole v s fun r s => CmaSay (cs pre ++ (r ++ cs suf)) k w s y
theorem cmaShown_iff {pre suf v k w s y} : CmaShown pre suf v k w s y ↔ Gives (cmaShown pre suf v k) w s y := by
  unfold CmaShown cmaShown; exact step_iff (fun _ h => repW_iff h) fun _ _ => cmaSay_iff
/-- `quiet < 2` -/
def cmaBelow2 (q : V) : L Bool := do let b ← lift (ltZ q (.int 2)); lift (truthM b) >>= fun b => return b
def CmaBelow2 (q : V) (w : World) (s : S) (y : R Bool) : Prop := LtZ q (.int 2) w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem cmaBelow2_iff {q w s y} : CmaBelow2 q w s y ↔ Gives (cmaBelow2 q) w s y := by
  unfold CmaBelow2 cmaBelow2; exact step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
abbrev CmaPairs := List (V × V)
/-- `if isinstance(d, os.PathLike): d = os.fspath(d)` -/
def cmaFs (d : V) : L V := do if isObj d = true then do let b ← askF "isinstance" [d, cls "os.PathLike"] []; if b = true then fn "os.fspath" [d] [] >>= fun r => return r else return d else return d
def CmaFs (d : V) (w : World) (s : S) (y : R V) : Prop := (isObj d = true → Behind (AskF "isinstance" [d, cls "os.PathLike"] [] w s) y fun b s => (b = true → On (w.ask "os.fspath" [d] s []) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (d), s))) ∧ (¬(isObj d = true) → y = (.ok (d), s))
theorem cmaFs_iff {d w s y} : CmaFs d w s y ↔ Gives (cmaFs d) w s y := by
  unfold CmaFs cmaFs; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- (:26-27) -/
def cmaDir (quiet d : V) : L V := do let b ← cmaBelow2 quiet; if b = true then cmaFs d else return d
def CmaDir (quiet d : V) (w : World) (s : S) (y : R V) : Prop := Behind (CmaBelow2 quiet w s) y fun b s => (b = true → CmaFs d w s y) ∧ (¬b = true → y = (.ok (d), s))
theorem cmaDir_iff {quiet d w s y} : CmaDir quiet d w s y ↔ Gives (cmaDir quiet d) w s y := by
  unfold CmaDir cmaDir; exact behind_iff (fun _ => cmaBelow2_iff) fun _ _ => gives_if (cmaFs_iff) (gives_pure)
/-- (:30-36); the empty list is V.nil. -/
def cmaNames (quiet d : V) : L V := do match ← tryL (α := V) (fn "os.listdir" [d] [] >>= fun l => return l) ["OSError"] with | .inl e => (do let b ← cmaBelow2 quiet; if b = true then do let _ ← cmaShown "Can't list " "" d (handling e); return .nil else return .nil) | .inr l => (do let _ ← me l "sort" [] []; return l)
def CmaNames (quiet d : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.listdir" [d] s []) z' fun l s => z' = (.ok (l), s)) ["OSError"] y (fun e s => Behind (CmaBelow2 quiet w s) y fun b s => (b = true → Behind (CmaShown "Can't list " "" d (handling e) w s) y fun _ s => y = (.ok (.nil), s)) ∧ (¬b = true → y = (.ok (.nil), s))) (fun l s => MethK l "sort" [] [] w s y fun _ s => y = (.ok (l), s))
theorem cmaNames_iff {quiet d w s y} : CmaNames quiet d w s y ↔ Gives (cmaNames quiet d) w s y := by
  unfold CmaNames cmaNames; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => behind_iff (fun _ => cmaBelow2_iff) fun _ _ => gives_if (behind_iff (fun _ => cmaShown_iff) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
structure CmaWalkBy where
  dir : V
  maxlevels : V
  quiet : Option V
/-- `n != t` -/
def cmaNot (n : V) (t : String) : L Bool := do if isObj n = true then do let b ← lift (Ut.neM n (st t)); lift (truthM b) >>= fun b => return b else do let b ← lift (eqZ n (st t)); let b ← lift (truthM b); return !b
def CmaNot (n : V) (t : String) (w : World) (s : S) (y : R Bool) : Prop := (isObj n = true → NotSame n (st t) w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (¬(isObj n = true) → EqZ w y n (st t) s fun b s => Truth b w s y fun b s => y = (.ok (!b), s))
theorem cmaNot_iff {n t w s y} : CmaNot n t w s y ↔ Gives (cmaNot n t) w s y := by
  unfold CmaNot cmaNot; exact gives_if (step_iff (fun _ h => notSame_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- (:43-44) -/
def cmaDeeper (levels name full : V) : L Bool := do let b ← lift (gtZ levels (.int 0)); let b ← lift (truthM b); if b = true then do let b ← cmaNot name "."; if b = true then do let b ← cmaNot name ".."; if b = true then do let b ← askF "os.path.isdir" [full] []; if b = true then do let b ← askF "os.path.islink" [full] []; return !b else return false else return false else return false else return false
def CmaDeeper (levels name full : V) (w : World) (s : S) (y : R Bool) : Prop := GtZ levels (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → Behind (CmaNot name "." w s) y fun b s => (b = true → Behind (CmaNot name ".." w s) y fun b s => (b = true → Behind (AskF "os.path.isdir" [full] [] w s) y fun b s => (b = true → Behind (AskF "os.path.islink" [full] [] w s) y fun b s => y = (.ok (!b), s)) ∧ (¬b = true → y = (.ok (false), s))) ∧ (¬b = true → y = (.ok (false), s))) ∧ (¬b = true → y = (.ok (false), s))) ∧ (¬b = true → y = (.ok (false), s))
theorem cmaDeeper_iff {levels name full w s y} : CmaDeeper levels name full w s y ↔ Gives (cmaDeeper levels name full) w s y := by
  unfold CmaDeeper cmaDeeper; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => cmaNot_iff) fun _ _ => gives_if (behind_iff (fun _ => cmaNot_iff) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)) (gives_pure)) (gives_pure)) (gives_pure)
/-- One name of the directory (:38-46) -/
def cmaOne (d levels quiet name : V) : L Unit := do let b ← lift (eqZ name (st "__pycache__")); let b ← lift (truthM b); if b = true then return () else do let f ← fn "os.path.join" [d, name] []; let b ← askF "os.path.isdir" [f] []; if b = true then do let b ← cmaDeeper levels name f; if b = true then do let n ← lift (subM levels (.int 1)); let g ← fn "_walk_dir" [f] [(cs "maxlevels", n), (cs "quiet", quiet)]; let _ ← fn "yield from" [g] []; return () else return () else do let _ ← fn "yield" [f] []; return ()
def CmaOne (d levels quiet name : V) (w : World) (s : S) (y : R Unit) : Prop := EqZ w y name (st "__pycache__") s fun b s => Truth b w s y fun b s => (b = true → y = (.ok (()), s)) ∧ (¬b = true → On (w.ask "os.path.join" [d, name] s []) y fun f s => Behind (AskF "os.path.isdir" [f] [] w s) y fun b s => (b = true → Behind (CmaDeeper levels name f w s) y fun b s => (b = true → SubAt levels (.int 1) w s y fun n s => On (w.ask "_walk_dir" [f] s [(cs "maxlevels", n), (cs "quiet", quiet)]) y fun g s => On (w.ask "yield from" [g] s []) y fun _ s => y = (.ok (()), s)) ∧ (¬b = true → y = (.ok (()), s))) ∧ (¬b = true → On (w.ask "yield" [f] s []) y fun _ s => y = (.ok (()), s)))
theorem cmaOne_iff {d levels quiet name w s y} : CmaOne d levels quiet name w s y ↔ Gives (cmaOne d levels quiet name) w s y := by
  unfold CmaOne cmaOne; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (behind_iff (fun _ => cmaDeeper_iff) fun _ _ => gives_if (step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- (:30-46) -/
def cmaLists (d levels quiet : V) : L V := do let l ← cmaNames quiet d; if l = .nil then return V.none else do let _ ← forL l () fun _ n => (do let _ ← cmaOne d levels quiet n; return () : L Unit); return V.none
def CmaLists (d levels quiet : V) (w : World) (s : S) (y : R V) : Prop := Behind (CmaNames quiet d w s) y fun l s => (l = .nil → y = (.ok (V.none), s)) ∧ (¬l = .nil → For l () (fun _ n s z' => Behind (CmaOne d levels quiet n w s) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (V.none), s))
theorem cmaLists_iff {d levels quiet w s y} : CmaLists d levels quiet w s y ↔ Gives (cmaLists d levels quiet) w s y := by
  unfold CmaLists cmaLists; exact behind_iff (fun _ => cmaNames_iff) fun _ _ => gives_if (gives_pure) (for_iff (fun _ _ _ _ => behind_iff (fun _ => cmaOne_iff) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- The body of _walk_dir(dir, maxlevels, quiet=0) (:25-46) -/
def cmaTurns (a : CmaWalkBy) : L V := do let q := dflt a.quiet (.int 0); let d ← cmaDir q a.dir; let b ← lift (truthM q); if b = true then cmaLists d a.maxlevels q else do let _ ← cmaShown "Listing " "..." d []; cmaLists d a.maxlevels q
def CmaTurns (a : CmaWalkBy) (w : World) (s : S) (y : R V) : Prop := ∀ q, Arg a.quiet (.int 0) q → Behind (CmaDir q a.dir w s) y fun d s => Truth q w s y fun b s => (b = true → CmaLists d a.maxlevels q w s y) ∧ (¬b = true → Behind (CmaShown "Listing " "..." d [] w s) y fun _ s => CmaLists d a.maxlevels q w s y)
theorem cmaTurns_iff {a w s y} : CmaTurns a w s y ↔ Gives (cmaTurns a) w s y := by
  unfold CmaTurns cmaTurns; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => cmaDir_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (cmaLists_iff) (behind_iff (fun _ => cmaShown_iff) fun _ _ => cmaLists_iff))
/-- _walk_dir(dir, maxlevels, quiet=0) (:25-46), run to its end: a StopIteration does not come out of a generator. -/
def cmaWalk (a : CmaWalkBy) : L V := do match ← tryL (α := V) (cmaTurns a >>= fun v => return v) ["StopIteration"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))) | .inr v => (return v)
def CmaWalk (a : CmaWalkBy) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Behind (CmaTurns a w s) z' fun v s => z' = (.ok (v), s)) ["StopIteration"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) (fun v s => y = (.ok (v), s))
theorem cmaWalk_iff {a w s y} : CmaWalk a w s y ↔ Gives (cmaWalk a) w s y := by
  unfold CmaWalk cmaWalk; exact caught_iff (fun _ => behind_iff (fun _ => cmaTurns_iff) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => gives_pure)

/-- The arguments that compile_dir() and compile_file() share; one that is none was left out. -/
structure CmaBy where
  name : V
  maxlevels : Option V
  ddir : Option V
  force : Option V
  rx : Option V
  quiet : Option V
  legacy : Option V
  optimize : Option V
  workers : Option V
  mode : Option V
  stripdir : Option V
  prependdir : Option V
  limit : Option V
  dupes : Option V
/-- What goes on to compile_file() -/
structure CmaTo where
  ddir : V
  force : V
  rx : V
  quiet : V
  legacy : V
  optimize : V
  mode : V
  stripdir : V
  prependdir : V
  limit : V
  dupes : V
def cmaTail (t : CmaTo) : Names := [(cs "stripdir", t.stripdir), (cs "prependdir", t.prependdir), (cs "limit_sl_dest", t.limit), (cs "hardlink_dupes", t.dupes)]
def cmaClash : X := valueX (cs "Destination dir (ddir) cannot be used in combination with stripdir or prependdir")
/-- (:86-94): workers, and ProcessPoolExecutor or None -/
def cmaPool (workers : V) : L (V × V) := do let b ← lift (neNum workers 1); let b ← lift (truthM b); if b = true then do let c ← fn "import" [st "concurrent.futures.process", st "_check_system_limits"] []; match ← tryL (α := V) (do let _ ← app c [] []; return V.none) ["NotImplementedError"] with | .inl e => (return (V.int 1, V.none)) | .inr _v => (do let p ← fn "import" [st "concurrent.futures", st "ProcessPoolExecutor"] []; return (workers, p)) else return (workers, V.none)
def CmaPool (workers : V) (w : World) (s : S) (y : R (V × V)) : Prop := NeNum workers 1 w s y fun b s => Truth b w s y fun b s => (b = true → On (w.ask "import" [st "concurrent.futures.process", st "_check_system_limits"] s []) y fun c s => Caught (fun z' : R V => Called c [] [] w s z' fun _ s => z' = (.ok (V.none), s)) ["NotImplementedError"] y (fun e s => y = (.ok ((V.int 1, V.none)), s)) (fun _v s => On (w.ask "import" [st "concurrent.futures", st "ProcessPoolExecutor"] s []) y fun p s => y = (.ok ((workers, p)), s))) ∧ (¬b = true → y = (.ok ((workers, V.none)), s))
theorem cmaPool_iff {workers w s y} : CmaPool workers w s y ↔ Gives (cmaPool workers) w s y := by
  unfold CmaPool cmaPool; exact step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => caught_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (gives_pure)
/-- (:101-104) -/
def cmaContext (m : V) (fork : Bool) : L V := do if fork = true then me m "get_context" [st "forkserver"] [] >>= fun c => return c else return V.none
def CmaContext (m : V) (fork : Bool) (w : World) (s : S) (y : R V) : Prop := (fork = true → MethK m "get_context" [st "forkserver"] [] w s y fun c s => y = (.ok (c), s)) ∧ (¬fork = true → y = (.ok (V.none), s))
theorem cmaContext_iff {m fork w s y} : CmaContext m fork w s y ↔ Gives (cmaContext m fork) w s y := by
  unfold CmaContext cmaContext; exact gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- (:100-121) -/
def cmaMany (t : CmaTo) (workers pool files : V) : L V := do let m ← fn "import" [st "multiprocessing"] []; let sv ← me m "get_start_method" [] []; let b ← lift (eqZ sv (st "fork")); let b ← lift (truthM b); let c ← cmaContext m b; let b ← lift (truthM workers); let q ← app pool [] [(cs "max_workers", if b = true then workers else V.none), (cs "mp_context", c)]; Cs.withV q (fun g => (do let h ← rd g "map"; let f ← fn "partial" [cls "compile_file"] ([(cs "ddir", t.ddir), (cs "force", t.force), (cs "rx", t.rx), (cs "quiet", t.quiet), (cs "legacy", t.legacy), (cs "optimize", t.optimize), (cs "invalidation_mode", t.mode)] ++ cmaTail t); let r ← app h [f, files] [(cs "chunksize", .int 4)]; fn "min" [r] [(cs "default", .bool true)] >>= fun v => return v : L V)) >>= fun v => return v
def CmaMany (t : CmaTo) (workers pool files : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "multiprocessing"] s []) y fun m s => MethK m "get_start_method" [] [] w s y fun sv s => EqZ w y sv (st "fork") s fun b s => Truth b w s y fun b s => Behind (CmaContext m b w s) y fun c s => Truth workers w s y fun b s => Called pool [] [(cs "max_workers", if b = true then workers else V.none), (cs "mp_context", c)] w s y fun q s => Behind (fun z => Cs.WithV q (fun g s z' => ReadP g "map" w s z' fun h s => On (w.ask "partial" [cls "compile_file"] s ([(cs "ddir", t.ddir), (cs "force", t.force), (cs "rx", t.rx), (cs "quiet", t.quiet), (cs "legacy", t.legacy), (cs "optimize", t.optimize), (cs "invalidation_mode", t.mode)] ++ cmaTail t)) z' fun f s => Called h [f, files] [(cs "chunksize", .int 4)] w s z' fun r s => On (w.ask "min" [r] s [(cs "default", .bool true)]) z' fun v s => z' = (.ok (v), s)) w s z) y fun v s => y = (.ok (v), s)
theorem cmaMany_iff {t workers pool files w s y} : CmaMany t workers pool files w s y ↔ Gives (cmaMany t workers pool files) w s y := by
  unfold CmaMany cmaMany; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => cmaContext_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- (:123-130) -/
def cmaEach (t : CmaTo) (files : V) : L V := (forL files (V.bool true) fun v f => (do let r ← fn "compile_file" [f, t.ddir, t.force, t.rx, t.quiet, t.legacy, t.optimize, t.mode] (cmaTail t); let b ← lift (truthM r); return (if b = true then v else .bool false))) >>= fun v => return v
def CmaEach (t : CmaTo) (files : V) (w : World) (s : S) (y : R V) : Prop := For files (V.bool true) (fun v f s z' => On (w.ask "compile_file" [f, t.ddir, t.force, t.rx, t.quiet, t.legacy, t.optimize, t.mode] s (cmaTail t)) z' fun r s => Truth r w s z' fun b s => z' = (.ok ((if b = true then v else .bool false)), s)) w s y fun v s => y = (.ok (v), s)
theorem cmaEach_iff {t files w s y} : CmaEach t files w s y ↔ Gives (cmaEach t files) w s y := by
  unfold CmaEach cmaEach; exact for_iff (fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure
/-- (:95-96) -/
def cmaLevels (v : V) : L V := do if v = .none then fn "sys.getrecursionlimit" [] [] >>= fun r => return r else return v
def CmaLevels (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → On (w.ask "sys.getrecursionlimit" [] s []) y fun r s => y = (.ok (r), s)) ∧ (¬v = .none → y = (.ok (v), s))
theorem cmaLevels_iff {v w s y} : CmaLevels v w s y ↔ Gives (cmaLevels v) w s y := by
  unfold CmaLevels cmaLevels; exact gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)
/-- (:84-130) -/
def cmaRun (name levels workers : V) (t : CmaTo) : L V := do let b ← lift (ltZ workers (.int 0)); let b ← lift (truthM b); if b = true then fail (valueX (cs "workers must be greater or equal to 0")) else do let p ← cmaPool workers; let l ← cmaLevels levels; let f ← fn "_walk_dir" [name] [(cs "quiet", t.quiet), (cs "maxlevels", l)]; let b ← lift (neNum p.1 1); let b ← lift (truthM b); if b = true ∧ ¬p.2 = .none then cmaMany t p.1 p.2 f else cmaEach t f
def CmaRun (name levels workers : V) (t : CmaTo) (w : World) (s : S) (y : R V) : Prop := LtZ workers (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.error (valueX (cs "workers must be greater or equal to 0")), s)) ∧ (¬b = true → Behind (CmaPool workers w s) y fun p s => Behind (CmaLevels levels w s) y fun l s => On (w.ask "_walk_dir" [name] s [(cs "quiet", t.quiet), (cs "maxlevels", l)]) y fun f s => NeNum p.1 1 w s y fun b s => Truth b w s y fun b s => (b = true ∧ ¬p.2 = .none → CmaMany t p.1 p.2 f w s y) ∧ (¬(b = true ∧ ¬p.2 = .none) → CmaEach t f w s y))
theorem cmaRun_iff {name levels workers t w s y} : CmaRun name levels workers t w s y ↔ Gives (cmaRun name levels workers t) w s y := by
  unfold CmaRun cmaRun; exact step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (behind_iff (fun _ => cmaPool_iff) fun _ _ => behind_iff (fun _ => cmaLevels_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (cmaMany_iff) (cmaEach_iff))
/-- compile_dir(dir, ...) (:48-130) -/
def cmaDirs (a : CmaBy) : L V := do let d := dflt a.ddir .none; let m := dflt a.maxlevels .none; let f := dflt a.force (.bool false); let x := dflt a.rx .none; let q := dflt a.quiet (.int 0); let g := dflt a.legacy (.bool false); let o := dflt a.optimize (.int (-1)); let n := dflt a.workers (.int 1); let i := dflt a.mode .none; let sv := dflt a.stripdir .none; let p := dflt a.prependdir .none; let l := dflt a.limit .none; let h := dflt a.dupes (.bool false); if d = .none then cmaRun a.name m n ⟨.none, f, x, q, g, o, i, sv, p, l, h⟩ else do if sv = .none ∧ p = .none then cmaRun a.name m n ⟨.none, f, x, q, g, o, i, a.name, d, l, h⟩ else fail cmaClash
def CmaDirs (a : CmaBy) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.ddir .none d → ∀ m, Arg a.maxlevels .none m → ∀ f, Arg a.force (.bool false) f → ∀ x, Arg a.rx .none x → ∀ q, Arg a.quiet (.int 0) q → ∀ g, Arg a.legacy (.bool false) g → ∀ o, Arg a.optimize (.int (-1)) o → ∀ n, Arg a.workers (.int 1) n → ∀ i, Arg a.mode .none i → ∀ sv, Arg a.stripdir .none sv → ∀ p, Arg a.prependdir .none p → ∀ l, Arg a.limit .none l → ∀ h, Arg a.dupes (.bool false) h → (d = .none → CmaRun a.name m n ⟨.none, f, x, q, g, o, i, sv, p, l, h⟩ w s y) ∧ (¬d = .none → (sv = .none ∧ p = .none → CmaRun a.name m n ⟨.none, f, x, q, g, o, i, a.name, d, l, h⟩ w s y) ∧ (¬(sv = .none ∧ p = .none) → y = (.error cmaClash, s)))
theorem cmaDirs_iff {a w s y} : CmaDirs a w s y ↔ Gives (cmaDirs a) w s y := by
  unfold CmaDirs cmaDirs; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (gives_if (cmaRun_iff) (gives_if (cmaRun_iff) (gives_raise)))))))))))))))

/-- `v.split("/")` for a str; bytes refuse the str. -/
def cmaPartsOf (v : V) : L (List T) := optL (strOf v) (fun t => (do let l := cmaParts t; return l)) (do if (rawIn v).isSome = true then fail (typeX (cs "a bytes-like object is required, not 'str'")) else fail badShape)
def CmaPartsOf (v : V) (_ : World) (s : S) (y : R (List T)) : Prop := (∀ t, (strOf v) = some t → ∀ l, CmaParts t l → y = (.ok (l), s)) ∧ ((strOf v) = none → ((rawIn v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬((rawIn v).isSome = true) → y = (.error badShape, s)))
theorem cmaPartsOf_iff {v w s y} : CmaPartsOf v w s y ↔ Gives (cmaPartsOf v) w s y := by
  unfold CmaPartsOf cmaPartsOf; exact optL_iff (fun _ => (one_iff fun _ => cmaParts_iff).trans (gives_pure)) (gives_if (gives_raise) (gives_raise))
/-- (:181-190): dfile -/
def cmaStrip (full strip quiet d : V) : L V := do if strip = .none then return d else do let a ← cmaPartsOf full; let b ← cmaPartsOf strip; if b = a.take b.length then fn "os.path.join" ((a.drop b.length).map V.str) [] >>= fun r => return r else do let c ← cmaBelow2 quiet; if c = true then do let x ← lift (repA strip); let yv ← lift (repA full); let _ ← cmaSay (cs "The stripdir path " ++ (x ++ (cs " is not a valid prefix for source path " ++ (yv ++ cs "; ignoring")))) []; return d else return d
def CmaStrip (full strip quiet d : V) (w : World) (s : S) (y : R V) : Prop := (strip = .none → y = (.ok (d), s)) ∧ (¬strip = .none → Behind (CmaPartsOf full w s) y fun a s => Behind (CmaPartsOf strip w s) y fun b s => (b = a.take b.length → On (w.ask "os.path.join" ((a.drop b.length).map V.str) s []) y fun r s => y = (.ok (r), s)) ∧ (¬(b = a.take b.length) → Behind (CmaBelow2 quiet w s) y fun c s => (c = true → RepW w y .whole strip s fun x s => RepW w y .whole full s fun yv s => Behind (CmaSay (cs "The stripdir path " ++ (x ++ (cs " is not a valid prefix for source path " ++ (yv ++ cs "; ignoring")))) [] w s) y fun _ s => y = (.ok (d), s)) ∧ (¬c = true → y = (.ok (d), s))))
theorem cmaStrip_iff {full strip quiet d w s y} : CmaStrip full strip quiet d w s y ↔ Gives (cmaStrip full strip quiet d) w s y := by
  unfold CmaStrip cmaStrip; exact gives_if (gives_pure) (behind_iff (fun _ => cmaPartsOf_iff) fun _ _ => behind_iff (fun _ => cmaPartsOf_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => cmaBelow2_iff) fun _ _ => gives_if (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => behind_iff (fun _ => cmaSay_iff) fun _ _ => gives_pure) (gives_pure)))
/-- (:178-179) -/
def cmaFirst (name d : V) : L V := do if d = .none then return V.none else fn "os.path.join" [d, name] [] >>= fun r => return r
def CmaFirst (name d : V) (w : World) (s : S) (y : R V) : Prop := (d = .none → y = (.ok (V.none), s)) ∧ (¬d = .none → On (w.ask "os.path.join" [d, name] s []) y fun r s => y = (.ok (r), s))
theorem cmaFirst_iff {name d w s y} : CmaFirst name d w s y ↔ Gives (cmaFirst name d) w s y := by
  unfold CmaFirst cmaFirst; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- (:176-196): dfile -/
def cmaInside (full name d strip pre quiet : V) : L V := do let d ← cmaFirst name d; let d ← cmaStrip full strip quiet d; if pre = .none then return d else fn "os.path.join" [pre, if d = .none then full else d] [] >>= fun r => return r
def CmaInside (full name d strip pre quiet : V) (w : World) (s : S) (y : R V) : Prop := Behind (CmaFirst name d w s) y fun d s => Behind (CmaStrip full strip quiet d w s) y fun d s => (pre = .none → y = (.ok (d), s)) ∧ (¬pre = .none → On (w.ask "os.path.join" [pre, if d = .none then full else d] s []) y fun r s => y = (.ok (r), s))
theorem cmaInside_iff {full name d strip pre quiet w s y} : CmaInside full name d strip pre quiet w s y ↔ Gives (cmaInside full name d strip pre quiet) w s y := by
  unfold CmaInside cmaInside; exact behind_iff (fun _ => cmaFirst_iff) fun _ _ => behind_iff (fun _ => cmaStrip_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- `isinstance(v, int)` -/
def cmaWhole (v : V) : L Bool := do if isObj v = true then askF "isinstance" [v, cls "int"] [] >>= fun b => return b else return (numOf v).isSome
def CmaWhole (v : V) (w : World) (s : S) (y : R Bool) : Prop := (isObj v = true → Behind (AskF "isinstance" [v, cls "int"] [] w s) y fun b s => y = (.ok (b), s)) ∧ (¬(isObj v = true) → y = (.ok ((numOf v).isSome), s))
theorem cmaWhole_iff {v w s y} : CmaWhole v w s y ↔ Gives (cmaWhole v) w s y := by
  unfold CmaWhole cmaWhole; exact gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_pure) (gives_pure)
/-- (:198-203): sorted(set(...)) -/
def cmaSorted (o : V) : L V := do let b ← cmaWhole o; if b = true then do let l ← lift (newOf [o]); let q ← fn "set" [l] []; fn "sorted" [q] [] >>= fun r => return r else do let q ← fn "set" [o] []; fn "sorted" [q] [] >>= fun r => return r
def CmaSorted (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (CmaWhole o w s) y fun b s => (b = true → NewOf [o] s y fun l s => On (w.ask "set" [l] s []) y fun q s => On (w.ask "sorted" [q] s []) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → On (w.ask "set" [o] s []) y fun q s => On (w.ask "sorted" [q] s []) y fun r s => y = (.ok (r), s))
theorem cmaSorted_iff {o w s y} : CmaSorted o w s y ↔ Gives (cmaSorted o) w s y := by
  unfold CmaSorted cmaSorted; exact behind_iff (fun _ => cmaWhole_iff) fun _ _ => gives_if (step_iff (fun _ h => newOf_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- (:209-212) -/
def cmaHit (full rx : V) : L Bool := do if rx = .none then return false else askB rx "search" [full] [] >>= fun b => return b
def CmaHit (full rx : V) (w : World) (s : S) (y : R Bool) : Prop := (rx = .none → y = (.ok (false), s)) ∧ (¬rx = .none → Behind (AskB rx "search" [full] [] w s) y fun b s => y = (.ok (b), s))
theorem cmaHit_iff {full rx w s y} : CmaHit full rx w s y ↔ Gives (cmaHit full rx) w s y := by
  unfold CmaHit cmaHit; exact gives_if (gives_pure) (behind_iff (fun _ => askB_iff) fun _ _ => gives_pure)
/-- Is the file left out (:209-216)? -/
def cmaSkip (full rx limit : V) : L Bool := do let b ← cmaHit full rx; if b = true then return true else do if limit = .none then return false else do let b ← askF "os.path.islink" [full] []; if b = true then do let p ← fn "Path" [limit] []; let p ← me p "resolve" [] []; let q ← fn "Path" [full] []; let q ← me q "resolve" [] []; let q ← rd q "parents"; let b ← lift (inM p q); return !b else return false
def CmaSkip (full rx limit : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (CmaHit full rx w s) y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → (limit = .none → y = (.ok (false), s)) ∧ (¬limit = .none → Behind (AskF "os.path.islink" [full] [] w s) y fun b s => (b = true → On (w.ask "Path" [limit] s []) y fun p s => MethK p "resolve" [] [] w s y fun p s => On (w.ask "Path" [full] s []) y fun q s => MethK q "resolve" [] [] w s y fun q s => ReadP q "parents" w s y fun q s => InAt p q w s y fun b s => y = (.ok (!b), s)) ∧ (¬b = true → y = (.ok (false), s))))
theorem cmaSkip_iff {full rx limit w s y} : CmaSkip full rx limit w s y ↔ Gives (cmaSkip full rx limit) w s y := by
  unfold CmaSkip cmaSkip; exact behind_iff (fun _ => cmaHit_iff) fun _ _ => gives_if (gives_pure) (gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_pure) (gives_pure)))
/-- The name of the pyc for the level o (:222-232) -/
def cmaCfile (full legacy o : V) : L V := do let b ← lift (truthM legacy); if b = true then lift (plusM "+" full (st "c")) >>= fun r => return r else do let b ← lift (geM o (.int 0)); let b ← lift (truthM b); if b = true then do let b ← lift (geM o (.int 1)); let b ← lift (truthM b); fn "importlib.util.cache_from_source" [full] [(cs "optimization", if b = true then o else st "")] >>= fun r => return r else fn "importlib.util.cache_from_source" [full] [] >>= fun r => return r
def CmaCfile (full legacy o : V) (w : World) (s : S) (y : R V) : Prop := Truth legacy w s y fun b s => (b = true → PlusAt "+" full (st "c") w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → GeM o (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → GeM o (.int 1) w s y fun b s => Truth b w s y fun b s => On (w.ask "importlib.util.cache_from_source" [full] s [(cs "optimization", if b = true then o else st "")]) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → On (w.ask "importlib.util.cache_from_source" [full] s []) y fun r s => y = (.ok (r), s)))
theorem cmaCfile_iff {full legacy o w s y} : CmaCfile full legacy o w s y ↔ Gives (cmaCfile full legacy o) w s y := by
  unfold CmaCfile cmaCfile; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- One pyc is read (:241-247); .inr: is each of them as it should be? -/
def cmaFresh (want : V) (l : CmaPairs) : L (CmaPairs ⊕ Bool) := optL l.head? (fun p => (do let f ← fn "io.open" [p.2, st "rb"] []; let a ← Cs.withV f (fun g => (me g "read" [.int 12] [] >>= fun a => return a : L V)); let b ← lift (neAny want a); let b ← lift (truthM b); if b = true then return .inr false else return .inl l.tail)) (return .inr true)
def CmaFresh (want : V) (w : World) (l : CmaPairs) (s : S) (y : R (CmaPairs ⊕ Bool)) : Prop := (∀ p, l.head? = some p → On (w.ask "io.open" [p.2, st "rb"] s []) y fun f s => Behind (fun z => Cs.WithV f (fun g s z' => MethK g "read" [.int 12] [] w s z' fun a s => z' = (.ok (a), s)) w s z) y fun a s => NeAny want a w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.inr false), s)) ∧ (¬b = true → y = (.ok (.inl l.tail), s))) ∧ (l.head? = none → y = (.ok (.inr true), s))
theorem cmaFresh_iff {want w l s y} : CmaFresh want w l s y ↔ Gives (cmaFresh want l) w s y := by
  unfold CmaFresh cmaFresh; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => Cs.withV_iff fun _ _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) fun _ _ => step_iff (fun _ h => neAny_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)) (gives_pure)
/-- (:237-249): True when nothing is to be done -/
def cmaUpToDate (full : V) (l : CmaPairs) : L V := do match ← tryL (α := V) (do let q ← fn "os.stat" [full] []; let q ← rd q "st_mtime"; let n ← fn "int" [q] []; let n ← lift (intL n); let m ← rd (cls "importlib.util") "MAGIC_NUMBER"; let wv ← fn "struct.pack" [st "<4sLL", m, .int 0, .int (n % 4294967296)] []; let b ← loop (cmaFresh wv) l; return (.bool b : V)) ["OSError"] with | .inl _e => (return V.bool false) | .inr v => (return v)
def CmaUpToDate (full : V) (l : CmaPairs) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => On (w.ask "os.stat" [full] s []) z' fun q s => ReadP q "st_mtime" w s z' fun q s => On (w.ask "int" [q] s []) z' fun n s => IntIs n s z' fun n s => ReadP (cls "importlib.util") "MAGIC_NUMBER" w s z' fun m s => On (w.ask "struct.pack" [st "<4sLL", m, .int 0, .int (n % 4294967296)] s []) z' fun wv s => Behind (Runs (CmaFresh wv w) l s) z' fun b s => z' = (.ok ((.bool b : V)), s)) ["OSError"] y (fun _e s => y = (.ok (V.bool false), s)) (fun v s => y = (.ok (v), s))
theorem cmaUpToDate_iff {full l w s y} : CmaUpToDate full l w s y ↔ Gives (cmaUpToDate full l) w s y := by
  unfold CmaUpToDate cmaUpToDate; exact caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := CmaFresh _ w) (step := cmaFresh _) fun _ _ _ => cmaFresh_iff) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
structure CmaAt where
  rest : CmaPairs
  prev : Option V
  ok : Option V
/-- (:258-262) -/
def cmaLink (c : V) (prev : Option V) (dupes : V) : L Unit := optL prev (fun p => (do let b ← lift (truthM dupes); if b = true then do let b ← askF "filecmp.cmp" [c, p] [(cs "shallow", .bool false)]; if b = true then do let _ ← fn "os.unlink" [c] []; let _ ← fn "os.link" [p, c] []; return () else return () else return ())) (return ())
def CmaLink (c : V) (prev : Option V) (dupes : V) (w : World) (s : S) (y : R Unit) : Prop := (∀ p, prev = some p → Truth dupes w s y fun b s => (b = true → Behind (AskF "filecmp.cmp" [c, p] [(cs "shallow", .bool false)] w s) y fun b s => (b = true → On (w.ask "os.unlink" [c] s []) y fun _ s => On (w.ask "os.link" [p, c] s []) y fun _ s => y = (.ok (()), s)) ∧ (¬b = true → y = (.ok (()), s))) ∧ (¬b = true → y = (.ok (()), s))) ∧ (prev = none → y = (.ok (()), s))
theorem cmaLink_iff {c prev dupes w s y} : CmaLink c prev dupes w s y ↔ Gives (cmaLink c prev dupes) w s y := by
  unfold CmaLink cmaLink; exact optL_iff (fun _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)) (gives_pure)
/-- One level is compiled (:253-262); nil stands for a name that is not set. -/
def cmaBuild (full dfile mode dupes : V) (a : CmaAt) : L (CmaAt ⊕ V) := optL a.rest.head? (fun p => (do let r ← fn "py_compile.compile" [full, p.2, dfile, .bool true] [(cs "optimize", p.1), (cs "invalidation_mode", mode)]; let _ ← cmaLink p.2 a.prev dupes; return .inl ⟨a.rest.tail, some p.2, some r⟩)) (return .inr (a.ok.getD .nil))
def CmaBuild (full dfile mode dupes : V) (w : World) (a : CmaAt) (s : S) (y : R (CmaAt ⊕ V)) : Prop := (∀ p, a.rest.head? = some p → On (w.ask "py_compile.compile" [full, p.2, dfile, .bool true] s [(cs "optimize", p.1), (cs "invalidation_mode", mode)]) y fun r s => Behind (CmaLink p.2 a.prev dupes w s) y fun _ s => y = (.ok (.inl ⟨a.rest.tail, some p.2, some r⟩), s)) ∧ (a.rest.head? = none → y = (.ok (.inr (a.ok.getD .nil)), s))
theorem cmaBuild_iff {full dfile mode dupes w a s y} : CmaBuild full dfile mode dupes w a s y ↔ Gives (cmaBuild full dfile mode dupes a) w s y := by
  unfold CmaBuild cmaBuild; exact optL_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => cmaLink_iff) fun _ _ => gives_pure) (gives_pure)
/-- (:265-270), (:277-282): is the error printed? -/
def cmaHead (e : X) (full quiet : V) : L Bool := do let b ← lift (geM quiet (.int 2)); let b ← lift (truthM b); if b = true then return false else do let b ← lift (truthM quiet); if b = true then do let _ ← cmaShown "*** Error compiling " "..." full (handling e); return true else do let _ ← fn "print" [st "*** "] ([(cs "end", st "")] ++ handling e); return true
def CmaHead (e : X) (full quiet : V) (w : World) (s : S) (y : R Bool) : Prop := GeM quiet (.int 2) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (false), s)) ∧ (¬b = true → Truth quiet w s y fun b s => (b = true → Behind (CmaShown "*** Error compiling " "..." full (handling e) w s) y fun _ s => y = (.ok (true), s)) ∧ (¬b = true → On (w.ask "print" [st "*** "] s ([(cs "end", st "")] ++ handling e)) y fun _ s => y = (.ok (true), s)))
theorem cmaHead_iff {e full quiet w s y} : CmaHead e full quiet w s y ↔ Gives (cmaHead e full quiet) w s y := by
  unfold CmaHead cmaHead; exact step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => cmaShown_iff) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- `sys.stdout.encoding or sys.getdefaultencoding()` -/
def cmaCode (e : X) : L V := do let q ← rd (cls "sys") "stdout"; let q ← rd q "encoding"; let b ← lift (truthM q); if b = true then return q else fn "sys.getdefaultencoding" [] (handling e) >>= fun q => return q
def CmaCode (e : X) (w : World) (s : S) (y : R V) : Prop := ReadP (cls "sys") "stdout" w s y fun q s => ReadP q "encoding" w s y fun q s => Truth q w s y fun b s => (b = true → y = (.ok (q), s)) ∧ (¬b = true → On (w.ask "sys.getdefaultencoding" [] s (handling e)) y fun q s => y = (.ok (q), s))
theorem cmaCode_iff {e w s y} : CmaCode e w s y ↔ Gives (cmaCode e) w s y := by
  unfold CmaCode cmaCode; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- The two except clauses (:263-283); e.msg is an object of the outside. -/
def cmaBad (e : X) (full quiet : V) : L V := do let b ← cmaHead e full quiet; if b = true then do if e.is "PyCompileError" = true then do let c ← cmaCode e; let m ← rd (excObj e) "msg"; let m ← me m "encode" [c] ([(cs "errors", st "backslashreplace")] ++ handling e); let m ← me m "decode" [c] (handling e); let _ ← fn "print" [m] (handling e); return V.bool false else do let _ ← fn "print" [.str (e.mro.headD [] ++ cs ":"), excObj e] (handling e); return V.bool false else return V.bool false
def CmaBad (e : X) (full quiet : V) (w : World) (s : S) (y : R V) : Prop := Behind (CmaHead e full quiet w s) y fun b s => (b = true → (e.is "PyCompileError" = true → Behind (CmaCode e w s) y fun c s => ReadP (excObj e) "msg" w s y fun m s => MethK m "encode" [c] ([(cs "errors", st "backslashreplace")] ++ handling e) w s y fun m s => MethK m "decode" [c] (handling e) w s y fun m s => On (w.ask "print" [m] s (handling e)) y fun _ s => y = (.ok (V.bool false), s)) ∧ (¬(e.is "PyCompileError" = true) → On (w.ask "print" [.str (e.mro.headD [] ++ cs ":"), excObj e] s (handling e)) y fun _ s => y = (.ok (V.bool false), s))) ∧ (¬b = true → y = (.ok (V.bool false), s))
theorem cmaBad_iff {e full quiet w s y} : CmaBad e full quiet w s y ↔ Gives (cmaBad e full quiet) w s y := by
  unfold CmaBad cmaBad; exact behind_iff (fun _ => cmaHead_iff) fun _ _ => gives_if (gives_if (behind_iff (fun _ => cmaCode_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)) (gives_pure)
def cmaNoOk : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'ok' where it is not associated with a value")
/-- (:250-251) -/
def cmaTell (b : Bool) (full : V) : L V := do if b = true then return V.none else cmaShown "Compiling " "..." full []
def CmaTell (b : Bool) (full : V) (w : World) (s : S) (y : R V) : Prop := (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → CmaShown "Compiling " "..." full [] w s y)
theorem cmaTell_iff {b full w s y} : CmaTell b full w s y ↔ Gives (cmaTell b full) w s y := by
  unfold CmaTell cmaTell; exact gives_if (gives_pure) (cmaShown_iff)
/-- (:250-286) -/
def cmaCompile (full dfile quiet mode dupes : V) (l : CmaPairs) : L V := do let b ← lift (truthM quiet); let _ ← cmaTell b full; match ← tryL (α := V) (loop (cmaBuild full dfile mode dupes) ⟨l, none, none⟩ >>= fun v => return v) ["PyCompileError", "SyntaxError", "UnicodeError", "OSError"] with | .inl e => (cmaBad e full quiet) | .inr v => (do if v = .nil then fail cmaNoOk else do let b ← lift (eqNum v 0); let b ← lift (truthM b); return (V.bool !b))
def CmaCompile (full dfile quiet mode dupes : V) (l : CmaPairs) (w : World) (s : S) (y : R V) : Prop := Truth quiet w s y fun b s => Behind (CmaTell b full w s) y fun _ s => Caught (fun z' : R V => Behind (Runs (CmaBuild full dfile mode dupes w) ⟨l, none, none⟩ s) z' fun v s => z' = (.ok (v), s)) ["PyCompileError", "SyntaxError", "UnicodeError", "OSError"] y (fun e s => CmaBad e full quiet w s y) (fun v s => (v = .nil → y = (.error cmaNoOk, s)) ∧ (¬v = .nil → EqNum v 0 w s y fun b s => Truth b w s y fun b s => y = (.ok ((V.bool !b)), s)))
theorem cmaCompile_iff {full dfile quiet mode dupes l w s y} : CmaCompile full dfile quiet mode dupes l w s y ↔ Gives (cmaCompile full dfile quiet mode dupes l) w s y := by
  unfold CmaCompile cmaCompile; exact step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => cmaTell_iff) fun _ _ => caught_iff (fun _ => behind_iff (fun _ => gives_loop (At := CmaBuild _ _ _ _ w) (step := cmaBuild _ _ _ _) fun _ _ _ => cmaBuild_iff) fun _ _ => gives_pure) (fun _ _ => cmaBad_iff) (fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure))
/-- `name[-3:] == '.py'`, for a str or bytes -/
def cmaPy (name : V) : Bool := match strOf name with | some t => decide (t.drop (t.length - 3) = cs ".py") | none => false
/-- (:236-249) -/
def cmaStill (force : Bool) (full : V) (l : CmaPairs) : L V := do if force = true then return V.bool false else cmaUpToDate full l
def CmaStill (force : Bool) (full : V) (l : CmaPairs) (w : World) (s : S) (y : R V) : Prop := (force = true → y = (.ok (V.bool false), s)) ∧ (¬force = true → CmaUpToDate full l w s y)
theorem cmaStill_iff {force full l w s y} : CmaStill force full l w s y ↔ Gives (cmaStill force full l) w s y := by
  unfold CmaStill cmaStill; exact gives_if (gives_pure) (cmaUpToDate_iff)
/-- (:209-287), for the sorted levels -/
def cmaFile (full name dfile levels : V) (t : CmaTo) : L V := do let b ← cmaSkip full t.rx t.limit; if b = true then return V.bool true else do let b ← askF "os.path.isfile" [full] []; if b = true then do let l ← forL levels ([] : CmaPairs) fun l o => (do let c ← cmaCfile full t.legacy o; return l ++ [(o, c)]); if cmaPy name = true then do let b ← lift (truthM t.force); let u ← cmaStill b full l; if u = .bool true then return V.bool true else cmaCompile full dfile t.quiet t.mode t.dupes l else return V.bool true else return V.bool true
def CmaFile (full name dfile levels : V) (t : CmaTo) (w : World) (s : S) (y : R V) : Prop := Behind (CmaSkip full t.rx t.limit w s) y fun b s => (b = true → y = (.ok (V.bool true), s)) ∧ (¬b = true → Behind (AskF "os.path.isfile" [full] [] w s) y fun b s => (b = true → For levels ([] : CmaPairs) (fun l o s z' => Behind (CmaCfile full t.legacy o w s) z' fun c s => z' = (.ok (l ++ [(o, c)]), s)) w s y fun l s => (cmaPy name = true → Truth t.force w s y fun b s => Behind (CmaStill b full l w s) y fun u s => (u = .bool true → y = (.ok (V.bool true), s)) ∧ (¬(u = .bool true) → CmaCompile full dfile t.quiet t.mode t.dupes l w s y)) ∧ (¬(cmaPy name = true) → y = (.ok (V.bool true), s))) ∧ (¬b = true → y = (.ok (V.bool true), s)))
theorem cmaFile_iff {full name dfile levels t w s y} : CmaFile full name dfile levels t w s y ↔ Gives (cmaFile full name dfile levels t) w s y := by
  unfold CmaFile cmaFile; exact behind_iff (fun _ => cmaSkip_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => askF_iff) fun _ _ => gives_if (for_iff (fun _ _ _ _ => behind_iff (fun _ => cmaCfile_iff) fun _ _ => gives_pure) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => cmaStill_iff) fun _ _ => gives_if (gives_pure) (cmaCompile_iff)) (gives_pure)) (gives_pure))
/-- `hardlink_dupes and len(optimize) < 2` -/
def cmaFew (b : Bool) (o : V) : L Bool := do if b = true then do let n ← lift (lenZ o); return decide (n < 2) else return false
def CmaFew (b : Bool) (o : V) (w : World) (s : S) (y : R Bool) : Prop := (b = true → LenZ o w s y fun n s => y = (.ok (decide (n < 2)), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem cmaFew_iff {b o w s y} : CmaFew b o w s y ↔ Gives (cmaFew b o) w s y := by
  unfold CmaFew cmaFew; exact gives_if (step_iff (fun _ h => lenZ_iff h) fun _ _ => gives_pure) (gives_pure)
/-- (:198-287) -/
def cmaLevelled (full name dfile : V) (t : CmaTo) : L V := do let o ← cmaSorted t.optimize; let b ← lift (truthM t.dupes); let c ← cmaFew b o; if c = true then fail (valueX (cs "Hardlinking of duplicated bytecode makes sense only for more than one optimization level")) else cmaFile full name dfile o t
def CmaLevelled (full name dfile : V) (t : CmaTo) (w : World) (s : S) (y : R V) : Prop := Behind (CmaSorted t.optimize w s) y fun o s => Truth t.dupes w s y fun b s => Behind (CmaFew b o w s) y fun c s => (c = true → y = (.error (valueX (cs "Hardlinking of duplicated bytecode makes sense only for more than one optimization level")), s)) ∧ (¬c = true → CmaFile full name dfile o t w s y)
theorem cmaLevelled_iff {full name dfile t w s y} : CmaLevelled full name dfile t w s y ↔ Gives (cmaLevelled full name dfile t) w s y := by
  unfold CmaLevelled cmaLevelled; exact behind_iff (fun _ => cmaSorted_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => cmaFew_iff) fun _ _ => gives_if (gives_raise) (cmaFile_iff)
/-- Can the name of a pyc be made (:170)? -/
def cmaTagged (legacy : V) : L Bool := do let b ← lift (truthM legacy); if b = true then return true else do let t ← rd (cls "sys.implementation") "cache_tag"; return (!decide (t = V.none))
def CmaTagged (legacy : V) (w : World) (s : S) (y : R Bool) : Prop := Truth legacy w s y fun b s => (b = true → y = (.ok (true), s)) ∧ (¬b = true → ReadP (cls "sys.implementation") "cache_tag" w s y fun t s => y = (.ok ((!decide (t = V.none))), s))
theorem cmaTagged_iff {legacy w s y} : CmaTagged legacy w s y ↔ Gives (cmaTagged legacy) w s y := by
  unfold CmaTagged cmaTagged; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure)
/-- (:165) -/
def cmaPath (v : V) : L V := do if v = .none then return V.none else fn "os.fspath" [v] [] >>= fun r => return r
def CmaPath (v : V) (w : World) (s : S) (y : R V) : Prop := (v = .none → y = (.ok (V.none), s)) ∧ (¬v = .none → On (w.ask "os.fspath" [v] s []) y fun r s => y = (.ok (r), s))
theorem cmaPath_iff {v w s y} : CmaPath v w s y ↔ Gives (cmaPath v) w s y := by
  unfold CmaPath cmaPath; exact gives_if (gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure)
/-- (:163-287) -/
def cmaDo (name : V) (t : CmaTo) : L V := do let f ← fn "os.fspath" [name] []; let sv ← cmaPath t.stripdir; let n ← fn "os.path.basename" [f] []; let b ← cmaTagged t.legacy; if b = true then do let d ← cmaInside f n t.ddir sv t.prependdir t.quiet; cmaLevelled f n d t else do let b ← lift (truthM t.quiet); if b = true then return V.bool false else do let r ← lift (repA f); let _ ← fn "print" [st "No cache tag is available to generate .pyc path for", .str r] []; return V.bool false
def CmaDo (name : V) (t : CmaTo) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.fspath" [name] s []) y fun f s => Behind (CmaPath t.stripdir w s) y fun sv s => On (w.ask "os.path.basename" [f] s []) y fun n s => Behind (CmaTagged t.legacy w s) y fun b s => (b = true → Behind (CmaInside f n t.ddir sv t.prependdir t.quiet w s) y fun d s => CmaLevelled f n d t w s y) ∧ (¬b = true → Truth t.quiet w s y fun b s => (b = true → y = (.ok (V.bool false), s)) ∧ (¬b = true → RepW w y .whole f s fun r s => On (w.ask "print" [st "No cache tag is available to generate .pyc path for", .str r] s []) y fun _ s => y = (.ok (V.bool false), s)))
theorem cmaDo_iff {name t w s y} : CmaDo name t w s y ↔ Gives (cmaDo name t) w s y := by
  unfold CmaDo cmaDo; exact step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => cmaPath_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => behind_iff (fun _ => cmaTagged_iff) fun _ _ => gives_if (behind_iff (fun _ => cmaInside_iff) fun _ _ => cmaLevelled_iff) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- compile_file(fullname, ...) (:132-287); maxlevels and workers are no arguments of it. -/
def cmaOneFile (a : CmaBy) : L V := do let d := dflt a.ddir .none; let f := dflt a.force (.bool false); let x := dflt a.rx .none; let q := dflt a.quiet (.int 0); let g := dflt a.legacy (.bool false); let o := dflt a.optimize (.int (-1)); let i := dflt a.mode .none; let sv := dflt a.stripdir .none; let p := dflt a.prependdir .none; let l := dflt a.limit .none; let h := dflt a.dupes (.bool false); if d = .none ∨ (sv = .none ∧ p = .none) then cmaDo a.name ⟨d, f, x, q, g, o, i, sv, p, l, h⟩ else fail cmaClash
def CmaOneFile (a : CmaBy) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.ddir .none d → ∀ f, Arg a.force (.bool false) f → ∀ x, Arg a.rx .none x → ∀ q, Arg a.quiet (.int 0) q → ∀ g, Arg a.legacy (.bool false) g → ∀ o, Arg a.optimize (.int (-1)) o → ∀ i, Arg a.mode .none i → ∀ sv, Arg a.stripdir .none sv → ∀ p, Arg a.prependdir .none p → ∀ l, Arg a.limit .none l → ∀ h, Arg a.dupes (.bool false) h → (d = .none ∨ (sv = .none ∧ p = .none) → CmaDo a.name ⟨d, f, x, q, g, o, i, sv, p, l, h⟩ w s y) ∧ (¬(d = .none ∨ (sv = .none ∧ p = .none)) → y = (.error cmaClash, s))
theorem cmaOneFile_iff {a w s y} : CmaOneFile a w s y ↔ Gives (cmaOneFile a) w s y := by
  unfold CmaOneFile cmaOneFile; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (gives_if (cmaDo_iff) (gives_raise))))))))))))

structure CmaPathBy where
  skip : Option V
  maxlevels : Option V
  force : Option V
  quiet : Option V
  legacy : Option V
  optimize : Option V
  mode : Option V
/-- `dir == os.curdir` for a dir that is true -/
def cmaDot (b : Bool) (d : V) : L Bool := do if b = true then do let e ← lift (eqZ d (st ".")); lift (truthM e) >>= fun e => return e else return true
def CmaDot (b : Bool) (d : V) (w : World) (s : S) (y : R Bool) : Prop := (b = true → EqZ w y d (st ".") s fun e s => Truth e w s y fun e s => y = (.ok (e), s)) ∧ (¬b = true → y = (.ok (true), s))
theorem cmaDot_iff {b d w s y} : CmaDot b d w s y ↔ Gives (cmaDot b d) w s y := by
  unfold CmaDot cmaDot; exact gives_if (step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `(not dir or dir == os.curdir) and skip_curdir` -/
def cmaHere (d skip : V) : L Bool := do let b ← lift (truthM d); let e ← cmaDot b d; if e = true then lift (truthM skip) >>= fun b => return b else return false
def CmaHere (d skip : V) (w : World) (s : S) (y : R Bool) : Prop := Truth d w s y fun b s => Behind (CmaDot b d w s) y fun e s => (e = true → Truth skip w s y fun b s => y = (.ok (b), s)) ∧ (¬e = true → y = (.ok (false), s))
theorem cmaHere_iff {d skip w s y} : CmaHere d skip w s y ↔ Gives (cmaHere d skip) w s y := by
  unfold CmaHere cmaHere; exact step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => cmaDot_iff) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- (:307-308) -/
def cmaSkipped (b : Bool) : L V := do if b = true then cmaSay (cs "Skipping current directory") [] else return V.none
def CmaSkipped (b : Bool) (w : World) (s : S) (y : R V) : Prop := (b = true → CmaSay (cs "Skipping current directory") [] w s y) ∧ (¬b = true → y = (.ok (V.none), s))
theorem cmaSkipped_iff {b w s y} : CmaSkipped b w s y ↔ Gives (cmaSkipped b) w s y := by
  unfold CmaSkipped cmaSkipped; exact gives_if (cmaSay_iff) (gives_pure)
/-- compile_path(...) (:289-320) -/
def cmaPaths (a : CmaPathBy) : L V := do let k := dflt a.skip (.int 1); let m := dflt a.maxlevels (.int 0); let f := dflt a.force (.bool false); let q := dflt a.quiet (.int 0); let g := dflt a.legacy (.bool false); let o := dflt a.optimize (.int (-1)); let i := dflt a.mode .none; let l ← rd (cls "sys") "path"; (forL l (V.bool true) fun v d => (do let b ← cmaHere d k; if b = true then do let b ← cmaBelow2 q; let _ ← cmaSkipped b; return v else do let b ← lift (truthM v); if b = true then fn "compile_dir" [d, m, .none, f] [(cs "quiet", q), (cs "legacy", g), (cs "optimize", o), (cs "invalidation_mode", i)] >>= fun r => return r else return v)) >>= fun v => return v
def CmaPaths (a : CmaPathBy) (w : World) (s : S) (y : R V) : Prop := ∀ k, Arg a.skip (.int 1) k → ∀ m, Arg a.maxlevels (.int 0) m → ∀ f, Arg a.force (.bool false) f → ∀ q, Arg a.quiet (.int 0) q → ∀ g, Arg a.legacy (.bool false) g → ∀ o, Arg a.optimize (.int (-1)) o → ∀ i, Arg a.mode .none i → ReadP (cls "sys") "path" w s y fun l s => For l (V.bool true) (fun v d s z' => Behind (CmaHere d k w s) z' fun b s => (b = true → Behind (CmaBelow2 q w s) z' fun b s => Behind (CmaSkipped b w s) z' fun _ s => z' = (.ok (v), s)) ∧ (¬b = true → Truth v w s z' fun b s => (b = true → On (w.ask "compile_dir" [d, m, .none, f] s [(cs "quiet", q), (cs "legacy", g), (cs "optimize", o), (cs "invalidation_mode", i)]) z' fun r s => z' = (.ok (r), s)) ∧ (¬b = true → z' = (.ok (v), s)))) w s y fun v s => y = (.ok (v), s)
theorem cmaPaths_iff {a w s y} : CmaPaths a w s y ↔ Gives (cmaPaths a) w s y := by
  unfold CmaPaths cmaPaths; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => cmaHere_iff) fun _ _ => gives_if (behind_iff (fun _ => cmaBelow2_iff) fun _ _ => behind_iff (fun _ => cmaSkipped_iff) fun _ _ => gives_pure) (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (gives_pure))) fun _ _ => gives_pure)))))))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

