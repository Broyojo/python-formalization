import PyLean.TextLibs.Os.Environ

/-! Lib/os.py: popen and _wrap_close, fdopen, _fspath, PathLike and process_cpu_count (:1049-1164, 1207-1214), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A value whose type is known by the value: None, a bool, an int, a text, a dict or a list -/
def known : V → Bool | .obj _ | .meth _ => false | _ => true
/-- `"%s" % type(v)`: for an object its type is asked, and then the text of this. -/
def typeStr (v : V) : M T := if known v = true then return cs "<class '" ++ (typeName v ++ cs "'>") else do text (← call "str" [← call "type" [v]])
def TypeStr (v : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (known v = true → K (cs "<class '" ++ (typeName v ++ cs "'>")) s) ∧ (¬known v = true → On (w.ask "type" [v] s) y fun c s => On (w.ask "str" [c] s) y fun t s => IsText t s y fun t => K t s)
theorem typeStr_iff {v w s y K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TypeStr v w s y K ↔ y = Then (typeStr v w s) k := by
  unfold typeStr; simp only [ite_run, then_ite, bind_run, ask_run, then_then, pure_run, then_ok]
  exact if_iff (h _ _) (on_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => h _ _)

/-! ### popen (:1049-1068) -/
def popenKw (end_ : String) (pipe buffering : V) : List (T × V) := [(cs "shell", .bool true), (cs "text", .bool true), (cs end_, pipe), (cs "bufsize", buffering)]
def popenWith (end_ : String) (cmd buffering : V) : M V := do
  let pipe ← modA "subprocess" "PIPE"
  let p ← call "subprocess.Popen" [cmd] (popenKw end_ pipe buffering)
  let f ← call "getattr" [p, st end_]
  call "_wrap_close" [f, p]
def popenRun (cmd mode buffering : V) : M V :=
  let no : M V := raise (builtinX "ValueError" [] (cs "popen() does not support unbuffered streams"))
  sameM buffering (.int 0) no (if buffering = .none then no else sameM mode (st "r") (popenWith "stdout" cmd buffering) (popenWith "stdin" cmd buffering))
def popen (cmd mode buffering : V) : M V := match cmd with
  | .str t => sameM mode (st "r") (popenRun (.str t) mode buffering) (sameM mode (st "w") (popenRun (.str t) mode buffering) do let m ← reprM mode; raise (builtinX "ValueError" [] (cs "invalid mode " ++ m)))
  | v => do let t ← typeStr v; raise (typeX (cs "invalid cmd type (" ++ (t ++ cs ", expected string)")))
def popenA (cmd : V) (mode buffering : Option V) : M V := popen cmd (dflt mode (st "r")) (dflt buffering (.int (-1)))
/-- The process gets the command for a shell, text mode, one end of a pipe and the size of the buffer; this end and the process go to _wrap_close. -/
def PopenWith (end_ : String) (cmd buffering : V) (w : World) (s : S) (y : R V) : Prop := OfMod s "subprocess" "PIPE" y fun pipe =>
  On (w.ask "subprocess.Popen" [cmd] s [(cs "shell", .bool true), (cs "text", .bool true), (cs end_, pipe), (cs "bufsize", buffering)]) y fun p s => On (w.ask "getattr" [p, .str (cs end_)] s) y fun f s => y = w.ask "_wrap_close" [f, p] s
def PopenRun (cmd mode buffering : V) (w : World) (s : S) (y : R V) : Prop :=
  let No (s : S) : Prop := y = (.error (builtinX "ValueError" [] (cs "popen() does not support unbuffered streams")), s)
  Same buffering (.int 0) w s y No fun s => (buffering = .none → No s) ∧ (¬buffering = .none → Same mode (.str (cs "r")) w s y (PopenWith "stdout" cmd buffering w · y) (PopenWith "stdin" cmd buffering w · y))
/-- The command is looked at first, then the mode, which is r or w, then the buffering. -/
def PopenAt (cmd mode buffering : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, cmd = .str t → Same mode (.str (cs "r")) w s y (PopenRun cmd mode buffering w · y) fun s => Same mode (.str (cs "w")) w s y (PopenRun cmd mode buffering w · y) fun s => Repr mode w s y fun m s => y = (.error (builtinX "ValueError" [] (cs "invalid mode " ++ m)), s)) ∧
  ((∀ t, cmd ≠ .str t) → TypeStr cmd w s y fun t s => y = (.error (typeX (cs "invalid cmd type (" ++ (t ++ cs ", expected string)"))), s))
theorem popenWith_iff {e c b w s y} : PopenWith e c b w s y ↔ y = popenWith e c b w s := by
  unfold popenWith; simp only [bind_run, ask_run]; exact ofMod_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
theorem popenRun_iff {c m b w s y} : PopenRun c m b w s y ↔ y = popenRun c m b w s := by
  unfold popenRun PopenRun; dsimp only
  exact sameM_iff (fun _ => Iff.rfl) fun _ => by rw [ite_run]; exact if_iff Iff.rfl (sameM_iff (fun _ => popenWith_iff) fun _ => popenWith_iff)
theorem popen_iff {c m b w s y} : PopenAt c m b w s y ↔ y = popen c m b w s := by
  unfold PopenAt
  by_cases h : ∃ t, c = .str t
  · obtain ⟨t, rfl⟩ := h
    have k : (Same m (.str (cs "r")) w s y (PopenRun (.str t) m b w · y) fun s => Same m (.str (cs "w")) w s y (PopenRun (.str t) m b w · y) fun s => Repr m w s y fun m s => y = (.error (builtinX "ValueError" [] (cs "invalid mode " ++ m)), s)) ↔ y = popen (.str t) m b w s := by
      refine sameM_iff (fun _ => popenRun_iff) fun _ => sameM_iff (fun _ => popenRun_iff) fun _ => ?_
      simp only [bind_run]; exact repr_iff fun _ _ => Iff.rfl
    exact ⟨fun l => k.1 (l.1 t rfl), fun l => ⟨fun _ _ => k.2 l, fun q => absurd rfl (q t)⟩⟩
  · have e : popen c m b = (do let t ← typeStr c; raise (typeX (cs "invalid cmd type (" ++ (t ++ cs ", expected string)"))) : M V) := by cases c <;> first | rfl | exact absurd ⟨_, rfl⟩ h
    have z : (TypeStr c w s y fun t s => y = (.error (typeX (cs "invalid cmd type (" ++ (t ++ cs ", expected string)"))), s)) ↔ y = popen c m b w s := by rw [e, bind_run]; exact typeStr_iff fun _ _ => Iff.rfl
    exact ⟨fun l => z.1 (l.2 fun t q => h ⟨t, q⟩), fun l => ⟨fun t q => absurd ⟨t, q⟩ h, fun _ => z.2 l⟩⟩

/-! ### _wrap_close (:1071-1091) -/
def recursionX : X := builtinX "RecursionError" ["RuntimeError"] (cs "maximum recursion depth exceeded")
/-- `self._stream`: without it `__getattr__` asks for it again, without an end. -/
def streamM : M V := fun _ s => match s.attrs (cs "self._stream") with | some v => (.ok v, s) | none => (.error recursionX, s)
/-- `self._proc`: without it `__getattr__` asks the stream. -/
def procM : M V := fun w s => match s.attrs (cs "self._proc") with | some v => (.ok v, s) | none => (do let f ← streamM; call "getattr" [f, st "_proc"]) w s
def shifted (v : V) : M V := match v with
  | .int i => return .int (i * 256)
  | .bool b => return .int (if b then 256 else 0)
  | .obj n => call "<<" [.obj n, .int 8]
  | v => raise (typeX (cs "unsupported operand type(s) for <<: '" ++ (typeName v ++ cs "' and 'int'")))
def wrapInit (stream proc : V) : M V := do puts [(cs "self._stream", stream), (cs "self._proc", proc)]; return .none
def wrapClose : M V := do
  let _ ← call "close" [← streamM]
  let c ← call "wait" [← procM]
  sameM c (.int 0) (return .none) do if (← nameM "name") = st "nt" then return c else shifted c
def wrapEnter : M V := return me
def wrapExit : M V := do let _ ← call "self.close"; return .none
def wrapGetattr (name : V) : M V := do let f ← streamM; call "getattr" [f, name]
def wrapIter : M V := do let f ← streamM; call "iter" [f]
def OfStream (s : S) (y : R V) (K : V → Prop) : Prop := (s.attrs (cs "self._stream") = none → y = (.error (builtinX "RecursionError" ["RuntimeError"] (cs "maximum recursion depth exceeded")), s)) ∧ ∀ v, s.attrs (cs "self._stream") = some v → K v
theorem ofStream_iff {s : S} {y : R V} {K} {k : V → S → R V} {w} (h : ∀ v, K v ↔ y = k v s) : OfStream s y K ↔ y = Then (streamM w s) k := by
  unfold OfStream streamM
  cases s.attrs (cs "self._stream") with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some a => exact ⟨fun l => (h a).1 (l.2 a rfl), fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h a).2 l⟩⟩
/-- What x << 8 is: an int, also for a bool, a call for an object, and a TypeError for all else -/
def ShiftedAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, num v = .int i → y = (.ok (.int (i * 2 ^ 8)), s)) ∧ (∀ n, v = .obj n → y = w.ask "<<" [v, .int 8] s) ∧ ((∀ i, num v ≠ .int i) → (∀ n, v ≠ .obj n) → y = (.error (typeX (cs "unsupported operand type(s) for <<: '" ++ (typeName v ++ cs "' and 'int'"))), s))
theorem shifted_iff {v w s y} : ShiftedAt v w s y ↔ y = shifted v w s := by
  unfold ShiftedAt
  cases v with
  | int i => exact ⟨fun h => h.1 i rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun _ q => (by cases q), fun q => absurd rfl (q i)⟩⟩
  | bool b => cases b <;> exact ⟨fun h => h.1 _ rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun _ q => (by cases q), fun q => absurd rfl (q _)⟩⟩
  | obj n => exact ⟨fun h => h.2.1 n rfl, fun h => ⟨fun _ q => (by cases q), fun _ q => (by cases q; exact h), fun _ q => absurd rfl (q n)⟩⟩
  | _ => exact ⟨fun h => h.2.2 (fun _ q => by cases q) (fun _ q => by cases q), fun h => ⟨fun _ q => (by cases q), fun _ q => (by cases q), fun _ _ => h⟩⟩
/-- The stream is closed and the process waited for, in this order. The code 0 gives None, another one stands in the upper byte, but not on Windows. -/
def WrapCloseAt (w : World) (s : S) (y : R V) : Prop := OfStream s y fun f => On (w.ask "close" [f] s) y fun _ s => Step (fun x => (∀ p, s.attrs (cs "self._proc") = some p → x = (.ok p, s)) ∧ (s.attrs (cs "self._proc") = none → OfStream s x fun f => x = w.ask "getattr" [f, .str (cs "_proc")] s)) y fun p s =>
  On (w.ask "wait" [p] s) y fun c s => Same c (.int 0) w s y (fun s => y = (.ok .none, s)) fun s => OfName s "name" y fun n => (n = .str (cs "nt") → y = (.ok c, s)) ∧ (¬n = .str (cs "nt") → ShiftedAt c w s y)
theorem wrapClose_iff {w s y} : WrapCloseAt w s y ↔ y = wrapClose w s := by
  unfold wrapClose; simp only [bind_run, ask_run]
  refine ofStream_iff fun _ => on_iff fun _ s => step_iff (fun x => ?_) fun _ _ => on_iff fun c s => sameM_iff (x := pure V.none) (fun _ => Iff.rfl) fun s => ?_
  · unfold procM
    cases s.attrs (cs "self._proc") with
    | some v => exact ⟨fun h => h.1 v rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun q => by cases q⟩⟩
    | none => simp only [bind_run]; exact ⟨fun h => (ofStream_iff fun _ => Iff.rfl).1 (h.2 trivial), fun h => ⟨fun _ q => (by cases q), fun _ => (ofStream_iff fun _ => Iff.rfl).2 h⟩⟩
  · simp only [bind_run, ite_run]; exact ofName_iff fun _ => if_iff Iff.rfl shifted_iff

/-! ### fdopen (:1096-1102) -/
/-- `"b" in mode` -/
def hasB (mode : V) : M Bool := match mode with
  | .str t => return decide (98 ∈ t)
  | .obj n => do return (← call "in" [st "b", .obj n]).truth
  | v => raise (typeX (cs "argument of type '" ++ (typeName v ++ cs "' is not a container or iterable")))
def isInt : V → Bool | .int _ | .bool _ => true | _ => false
def fdopen (fd mode buffering encoding : V) (args : List V) (kw : List (T × V)) : M V := if isInt fd = true then do
    let e ← if (← hasB mode) = true then pure encoding else call "io.text_encoding" [encoding]
    call "io.open" ([fd, mode, buffering, e] ++ args) kw
  else do let t ← typeStr fd; raise (typeX (cs "invalid fd type (" ++ (t ++ cs ", expected integer)")))
def fdopenA (fd : V) (mode buffering encoding : Option V) (args : List V) (kw : List (T × V)) : M V := fdopen fd (dflt mode (st "r")) (dflt buffering (.int (-1))) (dflt encoding .none) args kw
def HasB (mode : V) (w : World) (s : S) (y : R V) (K : Prop → S → Prop) : Prop := (∀ t, mode = .str t → K (98 ∈ t) s) ∧ (∀ n, mode = .obj n → On (w.ask "in" [.str (cs "b"), mode] s) y fun b s => K (b.truth = true) s) ∧
  ((∀ t, mode ≠ .str t) → (∀ n, mode ≠ .obj n) → y = (.error (typeX (cs "argument of type '" ++ (typeName mode ++ cs "' is not a container or iterable"))), s))
/-- What is no int is a TypeError. Without a b in the mode the encoding goes through io.text_encoding; then io.open gets all. -/
def FdopenAt (fd mode buffering encoding : V) (args : List V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop :=
  ((∃ i, num fd = .int i) → HasB mode w s y fun b s => (b → y = w.ask "io.open" ([fd, mode, buffering, encoding] ++ args) s kw) ∧ (¬b → On (w.ask "io.text_encoding" [encoding] s) y fun e s => y = w.ask "io.open" ([fd, mode, buffering, e] ++ args) s kw)) ∧
  (¬(∃ i, num fd = .int i) → TypeStr fd w s y fun t s => y = (.error (typeX (cs "invalid fd type (" ++ (t ++ cs ", expected integer)"))), s))
theorem hasB_iff {m w s y} {K : Prop → S → Prop} {k : Bool → S → R V} (h : ∀ (c : Prop) [Decidable c] s, K c s ↔ y = k (decide c) s) : HasB m w s y K ↔ y = Then (hasB m w s) k := by
  unfold HasB
  cases m with
  | str t => exact ⟨fun l => (h _ _).1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact (h _ _).2 l), fun _ q => (by cases q), fun q => absurd rfl (q t)⟩⟩
  | obj n =>
    have z : (On (w.ask "in" [.str (cs "b"), .obj n] s) y fun b s => K (b.truth = true) s) ↔ y = Then (hasB (.obj n) w s) k := by
      unfold hasB; simp only [bind_run, ask_run, then_then, pure_run, then_ok]; exact on_iff fun b s => by rw [h (b.truth = true) s, Bool.decide_eq_true]
    exact ⟨fun l => z.1 (l.2.1 n rfl), fun l => ⟨fun _ q => (by cases q), fun _ q => (by cases q; exact z.2 l), fun _ q => absurd rfl (q n)⟩⟩
  | _ => exact ⟨fun l => l.2.2 (fun _ q => by cases q) (fun _ q => by cases q), fun l => ⟨fun _ q => (by cases q), fun _ q => (by cases q), fun _ _ => l⟩⟩
theorem isInt_iff {v : V} : (∃ i, num v = .int i) ↔ isInt v = true := by cases v <;> simp [num, isInt]
theorem fdopen_iff {f m b e a k w s y} : FdopenAt f m b e a k w s y ↔ y = fdopen f m b e a k w s := by
  unfold fdopen FdopenAt; rw [ite_run, isInt_iff]
  refine if_iff ?_ ?_
  · simp only [bind_run, ask_run, ite_run]
    refine hasB_iff fun c _ s => ?_
    by_cases h : c
    · simp only [h, decide_true, if_true, forall_const, not_true, false_implies, and_true, pure_run, then_ok]
    · simp only [h, decide_false, Bool.false_eq_true, if_false, false_implies, not_false_eq_true, forall_const, true_and]; exact on_iff fun _ _ => Iff.rfl
  · simp only [bind_run]; exact typeStr_iff fun _ _ => Iff.rfl

/-! ### PathLike, process_cpu_count (:1156-1164, 1207-1214) -/
def pathLikeFspath : M V := raise (builtinX "NotImplementedError" ["RuntimeError"])
/-- same: the class is PathLike itself. -/
def subclassHook (same : Bool) (sub : V) : M V := if same = true then call "_check_methods" [sub, st "__fspath__"] else return .meth (cs "NotImplemented")
def processCpuCount : M V := do let a ← call "sched_getaffinity" [.int 0]; call "len" [a]

/-! ### The laws for any function -/
def PopenLaw (p : V → Option V → Option V → M V) : Prop := ∀ cmd mode buffering m b, Arg mode (.str (cs "r")) m → Arg buffering (.int (-1)) b → ∀ w s, PopenAt cmd m b w s (p cmd mode buffering w s)
def WrapInitLaw (p : V → V → M V) : Prop := ∀ f q w s, ∃ s', p f q w s = (.ok .none, s') ∧ s'.log = s.log ∧ s'.attrs (cs "self._stream") = some f ∧ s'.attrs (cs "self._proc") = some q ∧ ∀ n, n ≠ cs "self._stream" → n ≠ cs "self._proc" → s'.attrs n = s.attrs n
def WrapCloseLaw (p : M V) : Prop := ∀ w s, WrapCloseAt w s (p w s)
def WrapEnterLaw (p : M V) : Prop := ∀ w s, p w s = (.ok me, s)
def WrapExitLaw (p : List V → M V) : Prop := ∀ a w s, On (w.ask "self.close" [] s) (p a w s) fun _ s' => p a w s = (.ok .none, s')
def WrapGetattrLaw (p : V → M V) : Prop := ∀ n w s, OfStream s (p n w s) fun f => p n w s = w.ask "getattr" [f, n] s
def WrapIterLaw (p : M V) : Prop := ∀ w s, OfStream s (p w s) fun f => p w s = w.ask "iter" [f] s
def FdopenLaw (p : V → Option V → Option V → Option V → List V → List (T × V) → M V) : Prop := ∀ fd mode buffering encoding a k m b e, Arg mode (.str (cs "r")) m → Arg buffering (.int (-1)) b → Arg encoding .none e → ∀ w s, FdopenAt fd m b e a k w s (p fd mode buffering encoding a k w s)
def PathLikeFspathLaw (p : V → M V) : Prop := ∀ a w s, p a w s = (.error ⟨[cs "NotImplementedError", cs "RuntimeError", cs "Exception", cs "BaseException", cs "object"], []⟩, s)
def SubclassHookLaw (p : Bool → V → M V) : Prop := ∀ c w s, p true c w s = w.ask "_check_methods" [c, .str (cs "__fspath__")] s ∧ p false c w s = (.ok (.meth (cs "NotImplemented")), s)
def ProcessCpuCountLaw (p : M V) : Prop := ∀ w s, On (w.ask "sched_getaffinity" [.int 0] s) (p w s) fun a s' => p w s = w.ask "len" [a] s'
def PopenHere : Prop := PopenLaw popenA ∧ WrapInitLaw wrapInit ∧ WrapCloseLaw wrapClose ∧ WrapEnterLaw wrapEnter ∧ WrapExitLaw (fun _ => wrapExit) ∧ WrapGetattrLaw wrapGetattr ∧ WrapIterLaw wrapIter ∧ FdopenLaw fdopenA ∧ PathLikeFspathLaw (fun _ => pathLikeFspath) ∧ SubclassHookLaw subclassHook ∧ ProcessCpuCountLaw processCpuCount
theorem popenHere : PopenHere := ⟨fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact popen_iff.2 rfl, fun _ _ _ _ => ⟨_, rfl, rfl, rfl, rfl, fun _ h1 h2 => by simp [S.put, h1, h2]⟩, fun _ _ => wrapClose_iff.2 rfl, fun _ _ => rfl,
  fun _ _ _ => (on_iff fun _ _ => Iff.rfl).2 rfl, fun _ _ _ => (ofStream_iff fun _ => Iff.rfl).2 rfl, fun _ _ => (ofStream_iff fun _ => Iff.rfl).2 rfl, fun _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact fdopen_iff.2 rfl,
  fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => (on_iff fun _ _ => Iff.rfl).2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
