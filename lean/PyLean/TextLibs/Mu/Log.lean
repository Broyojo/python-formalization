import PyLean.TextLibs.Mf.WrongReport

/-! Lib/multiprocessing/util.py, CPython 3.15.2: the log functions, abstract sockets and the temporary directory, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small parts -/
/-- The global `n` of the module, as it is at this moment -/
def gM (n : String) : M V := heldM ("util." ++ n) (noGlobalX n)
def GAt {β : Type} (n : String) (s : S) (y : R β) (K : V → Prop) : Prop := Held s ("util." ++ n) (builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))) y K
theorem g_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : GAt n s y K ↔ y = Then (gM n w s) k := held_iff h
/-- The state after `n = v` for a global -/
def nowG (n : String) (v : V) (s : S) : S := s.put [(cs ("util." ++ n), v)]
def setG (n : String) (v : V) : M Unit := fun _ s => (.ok (), nowG n v s)
theorem setG_run (n v) (w : World) (s) : setG n v w s = (.ok (), nowG n v s) := rfl
theorem meth_end {o n a w s} {y : R V} : (Meth o n a w s y fun v s => y = (.ok v, s)) ↔ y = meth o n a w s := meth_last
/-- `list(v)`: bytes give numbers, and a float is refused. -/
def iterZ (v : V) : M (List V) := if fltOf v = none then iterB v else raise (typeX (cs "'float' object is not iterable"))
def IterZ {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (fltOf v = none → IterB v w s y K) ∧ (¬fltOf v = none → y = (.error (builtinX "TypeError" [] (cs "'float' object is not iterable")), s))
theorem iterZ_iff {β : Type} {v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IterZ v w s y K ↔ y = Then (iterZ v w s) k := by unfold IterZ iterZ; rw [ite_run, then_ite]; exact if_iff (iterB_iff h) Iff.rfl
/-- `len(v)`, for bytes and floats too -/
def lenZ (v : V) : M Int := match rawIn v with | some t => return t.length | none => if fltOf v = none then lenM v else raise (typeX (cs "object of type 'float' has no len()"))
def LenZ {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ t, rawIn v = some t → K t.length s) ∧ (rawIn v = none → (fltOf v = none → Len v w s y K) ∧ (¬fltOf v = none → y = (.error (builtinX "TypeError" [] (cs "object of type 'float' has no len()")), s)))
theorem lenZ_iff {β : Type} {v w s} {y : R β} {K} {k : Int → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LenZ v w s y K ↔ y = Then (lenZ v w s) k := by
  unfold LenZ lenZ; cases rawIn v with
  | some t => exact ⟨fun g => (h _ _).1 (g.1 t rfl), fun g => ⟨fun _ e => (by cases e; exact (h _ _).2 g), fun e => by cases e⟩⟩
  | none => refine Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩ ?_; dsimp only; rw [ite_run, then_ite]; exact if_iff (len_iff h) Iff.rfl
/-- `len(v) + r < m` -/
def shorter (v : V) (r m : Int) : M Bool := do let n ← lenZ v; return decide (n + r < m)
def Shorter {β : Type} (v : V) (r m : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := LenZ v w s y fun n s => (n + r < m → K true s) ∧ (¬n + r < m → K false s)
theorem shorter_iff {β : Type} {v r m w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Shorter v r m w s y K ↔ y = Then (shorter v r m w s) k := by
  unfold Shorter shorter; simp only [bind_run, then_then, pure_run, then_ok]; exact lenZ_iff fun _ _ => dec_iff h

macro "mu" : tactic => `(tactic| (
  try simp only [bind_run, ite_run, pure_run, raise_run, call_run, newM_run, setG_run, tryE_run, then_then, then_ite, then_ok, then_error, then_else]
  repeat' first
    | with_reducible exact Iff.rfl
    | with_reducible exact ask_end
    | with_reducible exact meth_end
    | with_reducible refine if_iff ?_ ?_
    | with_reducible refine g_iff fun _ => ?_
    | with_reducible refine methK_iff' fun _ _ => ?_
    | with_reducible refine meth_iff fun _ _ => ?_
    | with_reducible refine readP_iff fun _ _ => ?_
    | with_reducible refine called_iff fun _ _ => ?_
    | with_reducible refine on_iff fun _ _ => ?_
    | with_reducible refine put_iff fun _ _ => ?_
    | with_reducible refine truth_iff fun _ _ => ?_
    | with_reducible refine shorter_iff fun _ _ => ?_
    | with_reducible refine compared_iff' fun _ _ => ?_
    | with_reducible refine notSame_iff fun _ _ => ?_
    | with_reducible refine in_iff fun _ _ => ?_
    | with_reducible refine inC_iff fun _ _ => ?_
    | with_reducible refine iter_iff fun _ _ => ?_
    | with_reducible refine iterZ_iff fun _ _ => ?_
    | with_reducible refine unpackTwo_iff fun _ _ _ => ?_
    | with_reducible refine itemAt_iff fun _ _ => ?_
    | with_reducible refine itemSet_iff fun _ _ => ?_
    | with_reducible refine repW_iff fun _ _ => ?_
    | with_reducible refine strA_iff fun _ _ => ?_
    | with_reducible refine str_iff fun _ _ => ?_
    | with_reducible refine getOr_iff fun _ _ => ?_
    | with_reducible refine orV_iff fun _ _ => ?_
    | with_reducible refine Ut.hasT_iff fun _ _ => ?_
    | with_reducible refine or_iff (fun _ _ => ?_) fun _ _ => ?_
    | refine on_iff fun _ _ => ?_
    | refine meth_iff fun _ _ => ?_
    | refine readP_iff fun _ _ => ?_
    | refine called_iff fun _ _ => ?_
    | refine inC_iff fun _ _ => ?_
    | refine itemSet_iff fun _ _ => ?_
    | refine put_iff fun _ _ => ?_))

/-! ### sub_debug, debug, info, warn, sub_warning (:45-63) -/
/-- The body of the five functions; lv is SUBDEBUG = 5, DEBUG = 10, INFO = 20, WARNING = 30 or SUBWARNING = 25, a is msg and args. -/
def logM (lv : Int) (a : V × List V) : M V := do
  if (← truthM (← gM "_logger")) = true then do let l ← gM "_logger"; let _ ← methK l "log" (.int lv :: a.1 :: a.2) [(cs "stacklevel", .int 2)]; return .none else return .none
def LogAt (lv : Int) (a : V × List V) (w : World) (s : S) (y : R V) : Prop := GAt "_logger" s y fun l => Truth l w s y fun b s =>
  (b = true → GAt "_logger" s y fun l => MethK l "log" (.int lv :: a.1 :: a.2) [(cs "stacklevel", .int 2)] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem log_iff {lv a w s y} : LogAt lv a w s y ↔ y = logM lv a w s := by unfold LogAt logM; mu

/-! ### get_logger (:65-86) and log_to_stderr (:88-104) -/
abbrev logV : V := .meth (cs "logging")
abbrev atexitV : V := .meth (cs "atexit")
abbrev exitF : V := .meth (cs "_exit_function")
/-- `(_exit_function, (), {})` -/
abbrev exitT : V := V.list [.meth (cs "_exit_function"), V.list [], .dict .nil]
/-- What is done under the lock of logging -/
def makeLogger : M V := do
  if (← truthM (← gM "_logger")) = true then return .none
  else do
    let l ← call "logging.getLogger" [st "multiprocessing"]; setG "_logger" l
    let _ ← setV (← gM "_logger") "propagate" (.int 0)
    if (← Ut.hasT atexitV (cs "unregister")) = true then do
      let _ ← meth atexitV "unregister" [exitF]; let _ ← meth atexitV "register" [exitF]; return .none
    else do
      let _ ← meth (← readP atexitV "_exithandlers") "remove" [exitT]; let _ ← meth (← readP atexitV "_exithandlers") "append" [exitT]; return .none
def MakeLogger (w : World) (s : S) (y : R V) : Prop := GAt "_logger" s y fun l => Truth l w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true →
  On (w.ask "logging.getLogger" [.str (cs "multiprocessing")] s) y fun l s => GAt "_logger" (nowG "_logger" l s) y fun l' => Put l' "propagate" (.int 0) w (nowG "_logger" l s) y fun s => Ut.HasT (.meth (cs "atexit")) (cs "unregister") w s y fun b s =>
    (b = true → Meth (.meth (cs "atexit")) "unregister" [.meth (cs "_exit_function")] w s y fun _ s => Meth (.meth (cs "atexit")) "register" [.meth (cs "_exit_function")] w s y fun _ s => y = (.ok .none, s)) ∧
    (¬b = true → ReadP (.meth (cs "atexit")) "_exithandlers" w s y fun h s => Meth h "remove" [V.list [.meth (cs "_exit_function"), V.list [], .dict .nil]] w s y fun _ s =>
      ReadP (.meth (cs "atexit")) "_exithandlers" w s y fun h s => Meth h "append" [V.list [.meth (cs "_exit_function"), V.list [], .dict .nil]] w s y fun _ s => y = (.ok .none, s)))
theorem makeLogger_iff {w s y} : MakeLogger w s y ↔ y = makeLogger w s := by unfold MakeLogger makeLogger; mu
def getLogger (_ : Unit) : M V := do let _ ← call "import" [st "logging"]; let _ ← within (← readP logV "_lock") fun _ => makeLogger; gM "_logger"
def GetLoggerAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "logging")] s) y fun _ s => ReadP (.meth (cs "logging")) "_lock" w s y fun k s =>
  Within k (fun _ s r => MakeLogger w s r) w s y fun _ s => GAt "_logger" s y fun l => y = (.ok l, s)
theorem getLogger_iff {a w s y} : GetLoggerAt a w s y ↔ y = getLogger a w s := by
  unfold GetLoggerAt getLogger; simp only [bind_run]
  exact on_iff fun _ _ => readP_iff fun _ _ => within_iff (fun _ _ _ => makeLogger_iff) fun _ _ => (g_iff (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (by rw [then_pure])
/-- The level may be left out. -/
def logToStderr (level : Option V) : M V := do
  let _ ← call "import" [st "logging"]; let l ← call "get_logger"
  let f ← call "logging.Formatter" [st "[%(levelname)s/%(processName)s] %(message)s"]; let h ← call "logging.StreamHandler"
  let _ ← meth h "setFormatter" [f]; let _ ← meth l "addHandler" [h]
  if (← truthM (dflt level .none)) = true then do let _ ← meth l "setLevel" [dflt level .none]; setG "_log_to_stderr" (.bool true); gM "_logger"
  else do setG "_log_to_stderr" (.bool true); gM "_logger"
def LogToStderrAt (level : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg level .none v → On (w.ask "import" [.str (cs "logging")] s) y fun _ s => On (w.ask "get_logger" [] s) y fun l s =>
  On (w.ask "logging.Formatter" [.str (cs "[%(levelname)s/%(processName)s] %(message)s")] s) y fun f s => On (w.ask "logging.StreamHandler" [] s) y fun h s => Meth h "setFormatter" [f] w s y fun _ s => Meth l "addHandler" [h] w s y fun _ s =>
    let Done : S → Prop := fun s => GAt "_logger" (nowG "_log_to_stderr" (.bool true) s) y fun l => y = (.ok l, nowG "_log_to_stderr" (.bool true) s)
    Truth v w s y fun b s => (b = true → Meth l "setLevel" [v] w s y fun _ s => Done s) ∧ (¬b = true → Done s)
theorem logToStderr_iff {a w s y} : LogToStderrAt a w s y ↔ y = logToStderr a w s := by
  unfold LogToStderrAt logToStderr; rw [arg_all]
  have e : ∀ s, (GAt "_logger" (nowG "_log_to_stderr" (.bool true) s) y fun l => y = (.ok l, nowG "_log_to_stderr" (.bool true) s)) ↔ y = gM "_logger" w (nowG "_log_to_stderr" (.bool true) s) := fun s => (g_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (by rw [then_pure])
  simp only [bind_run, ite_run, setG_run, then_ok, e]; mu

/-! ### Abstract sockets (:109-120) -/
/-- `sys.platform in ("linux", "android")`: an object as the platform is outside. -/
def supportsAbstract (_ : Unit) : M V := do let p ← readP sysV "platform"; if isObj p = true then raise badShape else return .bool (decide (p = st "linux" ∨ p = st "android"))
def SupportsAbstractAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "platform" w s y fun p s => (isObj p = true → y = (.error badShape, s)) ∧ (¬isObj p = true →
  (p = .str (cs "linux") ∨ p = .str (cs "android") → y = (.ok (.bool true), s)) ∧ (¬(p = .str (cs "linux") ∨ p = .str (cs "android")) → y = (.ok (.bool false), s)))
theorem supportsAbstract_iff {a w s y} : SupportsAbstractAt a w s y ↔ y = supportsAbstract a w s := by
  unfold SupportsAbstractAt supportsAbstract; simp only [bind_run, ite_run]
  exact readP_iff fun p s => if_iff Iff.rfl (dec_iff (K := fun b s => y = (.ok (V.bool b), s)) (k := fun b s => (.ok (V.bool b), s)) fun _ _ => Iff.rfl)
/-- The first character or byte of a text or of bytes is zero -/
def zeroFirst (a : V) : M V := match bytesIn a with
  | some t => return .bool (t.head? = some 0)
  | none => textOr a (fun t => return V.bool (t.head? = some 0)) (do let r ← repA a; (raise (typeX (cs "address type of " ++ (r ++ cs " unrecognized"))) : M V))
def isAbstract (a : V) : M V := do if (← truthM a) = true then zeroFirst a else return .bool false
def IsAbstractAt (a : V) (w : World) (s : S) (y : R V) : Prop := Truth a w s y fun b s => (¬b = true → y = (.ok (.bool false), s)) ∧ (b = true →
  (∀ t : T, bytesIn a = some t ∨ a = .str t → ((∃ r, t = 0 :: r) → y = (.ok (.bool true), s)) ∧ (¬(∃ r, t = 0 :: r) → y = (.ok (.bool false), s))) ∧
  (bytesIn a = none → (∀ t, a ≠ .str t) → RepW w y .whole a s fun r s => y = (.error (builtinX "TypeError" [] (cs "address type of " ++ (r ++ cs " unrecognized"))), s)))
theorem zero_iff {t : T} {s : S} {y : R V} : (((∃ r, t = 0 :: r) → y = (.ok (.bool true), s)) ∧ (¬(∃ r, t = 0 :: r) → y = (.ok (.bool false), s))) ↔ y = (.ok (.bool (decide (t.head? = some 0))), s) := by
  have e : (∃ r, t = 0 :: r) ↔ t.head? = some 0 := by cases t <;> simp
  rw [e]; by_cases q : t.head? = some 0
  · rw [decide_eq_true q]; exact ⟨fun l => l.1 q, fun l => ⟨fun _ => l, fun n => absurd q n⟩⟩
  · rw [decide_eq_false q]; exact ⟨fun l => l.2 q, fun l => ⟨fun n => absurd n q, fun _ => l⟩⟩
theorem isAbstract_iff {a w s y} : IsAbstractAt a w s y ↔ y = isAbstract a w s := by
  unfold IsAbstractAt isAbstract; simp only [bind_run, ite_run]
  refine truth_iff fun b s => Iff.trans (and_comm.trans (if_iff (b := (.ok (V.bool false), s)) ?_ Iff.rfl)) Iff.rfl
  unfold zeroFirst; cases e : bytesIn a with
  | some t =>
    dsimp only; rw [pure_run, ← zero_iff]
    exact ⟨fun l => l.1 t (.inl rfl), fun l => ⟨fun u q => (by rcases q with q | q; (cases q; exact l); (subst q; cases e)), fun q => by cases q⟩⟩
  | none =>
    refine Iff.trans ?_ (textOr_iff (v := a) (w := w) (s := s) (A := fun t => y = (.ok (.bool (decide (t.head? = some 0))), s)) (B := RepW w y .whole a s fun r s => y = (.error (builtinX "TypeError" [] (cs "address type of " ++ (r ++ cs " unrecognized"))), s)) (fun t => Iff.rfl) (by simp only [bind_run]; exact repW_iff fun _ _ => Iff.rfl))
    exact ⟨fun l => ⟨fun t q => zero_iff.1 (l.1 t (.inr q)), fun n => l.2 rfl n⟩, fun l => ⟨fun t q => zero_iff.2 (l.1 t (q.resolve_left fun q => by cases q)), fun _ n => l.2 n⟩⟩

/-! ### The temporary directory (:182-282) -/
abbrev curP : String := "process.current_process"
/-- a is rmtree and tempdir. -/
def removeTemp (a : V × V) : M V := do let _ ← callV a.1 [a.2]; let p ← call curP; if p = .none then return .none else do let _ ← itemSet (← readP p "_config") (st "tempdir") .none; return .none
def RemoveTempAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Called a.1 [a.2] [] w s y fun _ s => On (w.ask "process.current_process" [] s) y fun p s => (p = .none → y = (.ok .none, s)) ∧
  (¬p = .none → ReadP p "_config" w s y fun c s => ItemSet c (.str (cs "tempdir")) .none w s y fun s => y = (.ok .none, s))
theorem removeTemp_iff {a w s y} : RemoveTempAt a w s y ↔ y = removeTemp a w s := by unfold RemoveTempAt removeTemp; mu
/-- tempfile, and the two constants _SUN_PATH_LEN_RESERVED and _SUN_PATH_MAX -/
structure Base where
  tempfile : V
  reserved : Int := 32
  max : Int := 108
def tmpDirs : V := V.list [st "/tmp", st "/var/tmp", st "/usr/tmp"]
def noDirText : V := st "Process-wide temporary directory %s will not be usable for creating socket files and no usable system-wide temporary directory was found in %s"
def baseDir (a : Base) : M V := do
  if (← truthM (← eqM (← readP osV "name") (st "nt"))) = true then return .none
  else do
    let b ← meth a.tempfile "gettempdir"
    if (← shorter b a.reserved a.max) = true then return b
    else do
      let d ← newM 0 tmpDirs
      match ← tryE (meth a.tempfile "_get_default_tempdir" [d]) ["FileNotFoundError"] with
      | .inl _ => do let _ ← call "warn" [noDirText, b, d]; return b
      | .inr p => do
        let _ ← call "warn" [st "Ignoring user-defined temporary directory: %s", b]
        if (← shorter p a.reserved a.max) = true then return p else raise (builtinX "AssertionError" [])
def BaseDirAt (a : Base) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "os")) "name" w s y fun n s => Compared n (.str (cs "nt")) w s y fun e s => Truth e w s y fun e s => (e = true → y = (.ok .none, s)) ∧ (¬e = true →
  Meth a.tempfile "gettempdir" [] w s y fun b s => Shorter b a.reserved a.max w s y fun q s => (q = true → y = (.ok b, s)) ∧ (¬q = true →
    let d := newV s 0 (V.list [.str (cs "/tmp"), .str (cs "/var/tmp"), .str (cs "/usr/tmp")])
    Attempt (fun r => Meth a.tempfile "_get_default_tempdir" [d] w s r fun v s => r = (.ok v, s)) ["FileNotFoundError"] y
      (fun _ s => On (w.ask "warn" [.str (cs "Process-wide temporary directory %s will not be usable for creating socket files and no usable system-wide temporary directory was found in %s"), b, d] s) y fun _ s => y = (.ok b, s))
      fun p s => On (w.ask "warn" [.str (cs "Ignoring user-defined temporary directory: %s"), b] s) y fun _ s => Shorter p a.reserved a.max w s y fun q s => (q = true → y = (.ok p, s)) ∧ (¬q = true → y = (.error (builtinX "AssertionError" [] []), s))))
theorem baseDir_iff {a w s y} : BaseDirAt a w s y ↔ y = baseDir a w s := by
  unfold BaseDirAt baseDir; simp only [bind_run, ite_run, newM_run, then_ok, tryE_run]
  exact readP_iff fun _ _ => compared_iff' fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (meth_iff fun _ _ => shorter_iff fun _ _ => if_iff Iff.rfl (attempt_iff (fun _ => meth_last) (fun _ _ => by mu) fun _ _ => by mu))
abbrev tempV : V := .meth (cs "tempfile")
def getTempDir (_ : Unit) : M V := do
  let t ← meth (← readP (← call curP) "_config") "get" [st "tempdir"]
  if t = .none then do
    let _ ← call "import" [st "shutil"]; let _ ← call "import" [st "tempfile"]
    let b ← call "_get_base_temp_dir" [tempV]; let t ← call "tempfile.mkdtemp" [] [(cs "prefix", st "pymp-"), (cs "dir", b)]
    let _ ← call "info" [st "created temp directory %s", t]
    let _ ← call "Finalize" [.none, cls "_remove_temp_dir"] [(cs "args", V.list [cls "shutil.rmtree", t]), (cs "exitpriority", .int (-100))]
    let _ ← itemSet (← readP (← call curP) "_config") (st "tempdir") t; return t
  else return t
def GetTempDirAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "process.current_process" [] s) y fun p s => ReadP p "_config" w s y fun c s => Meth c "get" [.str (cs "tempdir")] w s y fun t s => (t = .none →
  On (w.ask "import" [.str (cs "shutil")] s) y fun _ s => On (w.ask "import" [.str (cs "tempfile")] s) y fun _ s => On (w.ask "_get_base_temp_dir" [.meth (cs "tempfile")] s) y fun b s =>
  On (w.ask "tempfile.mkdtemp" [] s [(cs "prefix", .str (cs "pymp-")), (cs "dir", b)]) y fun t s => On (w.ask "info" [.str (cs "created temp directory %s"), t] s) y fun _ s =>
  On (w.ask "Finalize" [.none, .meth (cs "_remove_temp_dir")] s [(cs "args", V.list [.meth (cs "shutil.rmtree"), t]), (cs "exitpriority", .int (-100))]) y fun _ s =>
  On (w.ask "process.current_process" [] s) y fun p s => ReadP p "_config" w s y fun c s => ItemSet c (.str (cs "tempdir")) t w s y fun s => y = (.ok t, s)) ∧ (¬t = .none → y = (.ok t, s))
theorem getTempDir_iff {a w s y} : GetTempDirAt a w s y ↔ y = getTempDir a w s := by unfold GetTempDirAt getTempDir; mu
def hasTemp (_ : Unit) : M V := do
  let _ ← call "import" [st "tempfile"]
  match ← tryE (call "_get_base_temp_dir" [tempV]) ["OSError"] with
  | .inl _ => return .bool false
  | .inr p => if p = .none then return .bool false else do
    match ← tryE (do let f ← call "tempfile.NamedTemporaryFile" [] [(cs "dir", p)]; within f fun _ => return V.bool true) ["OSError"] with
    | .inl _ => return .bool false | .inr v => return v
def HasTempAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "tempfile")] s) y fun _ s => Or (w.ask "_get_base_temp_dir" [.meth (cs "tempfile")] s) ["OSError"] y (fun _ s => y = (.ok (.bool false), s)) fun p s =>
  (p = .none → y = (.ok (.bool false), s)) ∧ (¬p = .none → Attempt (fun r => On (w.ask "tempfile.NamedTemporaryFile" [] s [(cs "dir", p)]) r fun f s => Within f (fun _ s q => q = (.ok (V.bool true), s)) w s r fun v s => r = (.ok v, s)) ["OSError"] y
    (fun _ s => y = (.ok (.bool false), s)) fun v s => y = (.ok v, s))
theorem hasTemp_iff {a w s y} : HasTempAt a w s y ↔ y = hasTemp a w s := by
  unfold HasTempAt hasTemp; simp only [bind_run, tryE_run]
  refine on_iff fun _ _ => or_iff (fun _ _ => Iff.rfl) fun p s => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  rw [bind_run, tryE_run]
  exact attempt_iff (fun r => by rw [bind_run]; exact on_iff fun _ _ => (within_iff (β := V) (m := fun _ => (pure (V.bool true) : M V)) (k := fun v s => (.ok v, s)) (fun _ _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu
