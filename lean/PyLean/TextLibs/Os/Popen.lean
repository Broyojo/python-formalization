import PyLean.TextLibs.Os.Environ

/-! Lib/os.py: popen and _wrap_close, fdopen, _fspath, PathLike and process_cpu_count (:1049-1164, 1207-1214), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A value whose type is known by the value: None, a bool, an int, a text, a dict or a list -/
def known : V → Bool | .obj _ | .meth _ => false | _ => true
/-- The name of the type of a known value; a tuple and bytes have values of their own (tupleV, bytesV). -/
def typeWord (v : V) : T := if (tupleOf v).isSome = true then cs "tuple" else if (bytesOf v).isSome = true then cs "bytes" else typeName v
/-- `"%s" % type(v)`: for an object its type is asked, and then the text of this. -/
def typeStr (v : V) : M T := if known v = true then return cs "<class '" ++ (typeWord v ++ cs "'>") else do text (← call "str" [← call "type" [v]])
def TypeStr (v : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := (known v = true → K (cs "<class '" ++ (typeWord v ++ cs "'>")) s) ∧ (¬known v = true → On (w.ask "type" [v] s) y fun c s => On (w.ask "str" [c] s) y fun t s => IsText t s y fun t => K t s)
theorem typeStr_iff {v w s y K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : TypeStr v w s y K ↔ y = Then (typeStr v w s) k := by
  unfold typeStr; simp only [ite_run, then_ite, bind_run, ask_run, then_then, pure_run, then_ok]
  exact if_iff (h _ _) (on_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => h _ _)

/-- `if isinstance(v, c): a else: b`; own says it for a known value, and any other object is asked, as it may be of a subclass. -/
def ifIs (v : V) (c : String) (own : Bool) (a b : M V) : M V := if known v = true then (if own = true then a else b) else do if (← call "isinstance" [v, .meth (cs c)]).truth = true then a else b
def IfIs (v : V) (c : String) (own : Bool) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := (known v = true → (own = true → A s) ∧ (¬own = true → B s)) ∧ (¬known v = true → On (w.ask "isinstance" [v, .meth (cs c)] s) y fun b s => (b.truth = true → A s) ∧ (¬b.truth = true → B s))
theorem ifIs_iff {v c o w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IfIs v c o w s y A B ↔ y = ifIs v c o a b w s := by
  unfold ifIs; simp only [ite_run, bind_run, ask_run]; exact if_iff (if_iff (h1 _) (h2 _)) (on_iff fun _ _ => if_iff (h1 _) (h2 _))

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
def popen (cmd mode buffering : V) : M V := ifIs cmd "str" (isStr cmd)
  (sameM mode (st "r") (popenRun cmd mode buffering) (sameM mode (st "w") (popenRun cmd mode buffering) do let m ← Dt.pctR mode; raise (builtinX "ValueError" [] (cs "invalid mode " ++ m))))
  (do let t ← typeStr cmd; raise (typeX (cs "invalid cmd type (" ++ (t ++ cs ", expected string)"))))
def popenA (cmd : V) (mode buffering : Option V) : M V := popen cmd (dflt mode (st "r")) (dflt buffering (.int (-1)))
/-- The process gets the command for a shell, text mode, one end of a pipe and the size of the buffer; this end and the process go to _wrap_close. -/
def PopenWith (end_ : String) (cmd buffering : V) (w : World) (s : S) (y : R V) : Prop := OfMod s "subprocess" "PIPE" y fun pipe =>
  On (w.ask "subprocess.Popen" [cmd] s [(cs "shell", .bool true), (cs "text", .bool true), (cs end_, pipe), (cs "bufsize", buffering)]) y fun p s => On (w.ask "getattr" [p, .str (cs end_)] s) y fun f s => y = w.ask "_wrap_close" [f, p] s
def PopenRun (cmd mode buffering : V) (w : World) (s : S) (y : R V) : Prop :=
  let No (s : S) : Prop := y = (.error (builtinX "ValueError" [] (cs "popen() does not support unbuffered streams")), s)
  Same buffering (.int 0) w s y No fun s => (buffering = .none → No s) ∧ (¬buffering = .none → Same mode (.str (cs "r")) w s y (PopenWith "stdout" cmd buffering w · y) (PopenWith "stdin" cmd buffering w · y))
/-- The command is looked at first: a text, or an object that isinstance takes for one; then the mode, which is r or w, then the buffering. The mode goes to % as it is, so that a tuple is taken apart. -/
def PopenAt (cmd mode buffering : V) (w : World) (s : S) (y : R V) : Prop := IfIs cmd "str" (isStr cmd) w s y
  (fun s => Same mode (.str (cs "r")) w s y (PopenRun cmd mode buffering w · y) fun s => Same mode (.str (cs "w")) w s y (PopenRun cmd mode buffering w · y) fun s => Dt.PctR mode w s y fun m s => y = (.error (builtinX "ValueError" [] (cs "invalid mode " ++ m)), s))
  fun s => TypeStr cmd w s y fun t s => y = (.error (typeX (cs "invalid cmd type (" ++ (t ++ cs ", expected string)"))), s)
theorem popenWith_iff {e c b w s y} : PopenWith e c b w s y ↔ y = popenWith e c b w s := by
  unfold popenWith; simp only [bind_run, ask_run]; exact ofMod_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
theorem popenRun_iff {c m b w s y} : PopenRun c m b w s y ↔ y = popenRun c m b w s := by
  unfold popenRun PopenRun; dsimp only
  exact sameM_iff (fun _ => Iff.rfl) fun _ => by rw [ite_run]; exact if_iff Iff.rfl (sameM_iff (fun _ => popenWith_iff) fun _ => popenWith_iff)
theorem popen_iff {c m b w s y} : PopenAt c m b w s y ↔ y = popen c m b w s := by
  refine ifIs_iff (fun _ => sameM_iff (fun _ => popenRun_iff) fun _ => sameM_iff (fun _ => popenRun_iff) fun _ => ?_) fun _ => ?_
  · simp only [bind_run]; exact Dt.pctR_iff fun _ _ => Iff.rfl
  · simp only [bind_run]; exact typeStr_iff fun _ _ => Iff.rfl

/-! ### _wrap_close (:1071-1091) -/
def recursionX : X := builtinX "RecursionError" ["RuntimeError"] (cs "maximum recursion depth exceeded")
/-- `self._stream`: without it `__getattr__` asks for it again, without an end. -/
def streamM : M V := fun _ s => match s.attrs (cs "self._stream") with | some v => (.ok v, s) | none => (.error recursionX, s)
/-- `self._proc`: without it `__getattr__` asks the stream. -/
def procM : M V := fun w s => match s.attrs (cs "self._proc") with | some v => (.ok v, s) | none => (do let f ← streamM; call "getattr" [f, st "_proc"]) w s
def shifted (v : V) : M V := match v with
  | .int i => return .int (i * 256)
  | .bool b => return .int (if b then 256 else 0)
  | v => if known v = true then raise (typeX (cs "unsupported operand type(s) for <<: '" ++ (typeWord v ++ cs "' and 'int'"))) else call "<<" [v, .int 8]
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
def ShiftedAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ i, num v = .int i → y = (.ok (.int (i * 2 ^ 8)), s)) ∧ (¬known v = true → y = w.ask "<<" [v, .int 8] s) ∧ ((∀ i, num v ≠ .int i) → known v = true → y = (.error (typeX (cs "unsupported operand type(s) for <<: '" ++ (typeWord v ++ cs "' and 'int'"))), s))
theorem shifted_iff {v w s y} : ShiftedAt v w s y ↔ y = shifted v w s := by
  unfold ShiftedAt
  cases v with
  | int i => exact ⟨fun h => h.1 i rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun q => absurd rfl q, fun q => absurd rfl (q i)⟩⟩
  | bool b => cases b <;> exact ⟨fun h => h.1 _ rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun q => absurd rfl q, fun q => absurd rfl (q _)⟩⟩
  | obj n => exact ⟨fun h => h.2.1 (by simp [known]), fun h => ⟨fun _ q => (by cases q), fun _ => h, fun _ q => by simp [known] at q⟩⟩
  | meth n => exact ⟨fun h => h.2.1 (by simp [known]), fun h => ⟨fun _ q => (by cases q), fun _ => h, fun _ q => by simp [known] at q⟩⟩
  | _ => exact ⟨fun h => h.2.2 (fun _ q => by cases q) rfl, fun h => ⟨fun _ q => (by cases q), fun q => absurd rfl q, fun _ _ => h⟩⟩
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
/-- What `in` looks through: the members of a list or a tuple, the keys of a dict -/
def heldBy (v : V) : Option (List V) := match v with
  | .dict l => l.members.map fun l => l.map fun p => match p with | .cons k _ => k | p => p
  | v => match tupleOf v with | some l => some l | none => v.members
/-- One of the members equals b, as each is asked in turn: a, else b. -/
def ifAny (a b : M V) : List V → M V
  | [] => b
  | m :: l => sameM m (st "b") a (ifAny a b l)
/-- `if "b" in mode: a else: b` -/
def ifB (mode : V) (a b : M V) : M V := match mode with
  | .str t => if 98 ∈ t then a else b
  | v => if known v = true then (match bytesOf v with
      | some _ => raise (typeX (cs "a bytes-like object is required, not 'str'"))
      | none => match heldBy v with
        | some l => ifAny a b l
        | none => raise (typeX (cs "argument of type '" ++ (typeName v ++ cs "' is not a container or iterable"))))
    else do if (← call "in" [st "b", v]).truth = true then a else b
def isInt : V → Bool | .int _ | .bool _ => true | _ => false
def fdopen (fd mode buffering encoding : V) (args : List V) (kw : List (T × V)) : M V := ifIs fd "int" (isInt fd)
  (ifB mode (call "io.open" ([fd, mode, buffering, encoding] ++ args) kw) do let e ← call "io.text_encoding" [encoding]; call "io.open" ([fd, mode, buffering, e] ++ args) kw)
  (do let t ← typeStr fd; raise (typeX (cs "invalid fd type (" ++ (t ++ cs ", expected integer)"))))
def fdopenA (fd : V) (mode buffering encoding : Option V) (args : List V) (kw : List (T × V)) : M V := fdopen fd (dflt mode (st "r")) (dflt buffering (.int (-1))) (dflt encoding .none) args kw
def AnyIs (w : World) (y : R V) (A B : S → Prop) : List V → S → Prop
  | [], s => B s
  | m :: l, s => Same m (.str (cs "b")) w s y A fun s => AnyIs w y A B l s
/-- A holds where there is a b in the mode, else B: a letter of a text; a member of a list or a tuple or a key of a dict that equals it; an object is asked. For bytes, and for a value that holds nothing, it is a TypeError. -/
def HasB (mode : V) (w : World) (s : S) (y : R V) (A B : S → Prop) : Prop := (∀ t, mode = .str t → (98 ∈ t → A s) ∧ (¬98 ∈ t → B s)) ∧ ((∀ t, mode ≠ .str t) →
  (¬known mode = true → On (w.ask "in" [.str (cs "b"), mode] s) y fun b s => (b.truth = true → A s) ∧ (¬b.truth = true → B s)) ∧
  (known mode = true → (bytesOf mode ≠ none → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (bytesOf mode = none →
    (∀ l, heldBy mode = some l → AnyIs w y A B l s) ∧ (heldBy mode = none → y = (.error (typeX (cs "argument of type '" ++ (typeName mode ++ cs "' is not a container or iterable"))), s)))))
/-- What is no int, and of no subclass of it, is a TypeError. Without a b in the mode the encoding goes through io.text_encoding; then io.open gets all. -/
def FdopenAt (fd mode buffering encoding : V) (args : List V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := IfIs fd "int" (isInt fd) w s y
  (fun s => HasB mode w s y (fun s => y = w.ask "io.open" ([fd, mode, buffering, encoding] ++ args) s kw) fun s => On (w.ask "io.text_encoding" [encoding] s) y fun e s => y = w.ask "io.open" ([fd, mode, buffering, e] ++ args) s kw)
  fun s => TypeStr fd w s y fun t s => y = (.error (typeX (cs "invalid fd type (" ++ (t ++ cs ", expected integer)"))), s)
theorem anyIs_iff {w y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : ∀ l s, AnyIs w y A B l s ↔ y = ifAny a b l w s
  | [], s => h2 s
  | _ :: l, _ => sameM_iff h1 fun s => anyIs_iff h1 h2 l s
theorem hasB_iff {m w s y} {A B : S → Prop} {a b : M V} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : HasB m w s y A B ↔ y = ifB m a b w s := by
  unfold HasB
  by_cases c : ∃ t, m = .str t
  · obtain ⟨t, rfl⟩ := c
    have z : ((98 ∈ t → A s) ∧ (¬98 ∈ t → B s)) ↔ y = ifB (.str t) a b w s := by unfold ifB; simp only [ite_run]; exact if_iff (h1 s) (h2 s)
    exact ⟨fun l => z.1 (l.1 t rfl), fun l => ⟨fun _ q => (by cases q; exact z.2 l), fun q => absurd rfl (q t)⟩⟩
  · have n : ∀ t, m ≠ .str t := fun t q => c ⟨t, q⟩
    have e : ifB m a b = (if known m = true then (match bytesOf m with
      | some _ => raise (typeX (cs "a bytes-like object is required, not 'str'"))
      | none => match heldBy m with
        | some l => ifAny a b l
        | none => raise (typeX (cs "argument of type '" ++ (typeName m ++ cs "' is not a container or iterable"))))
      else (do if (← call "in" [st "b", m]).truth = true then a else b) : M V) := by cases m <;> first | rfl | exact absurd rfl (n _)
    rw [e, ite_run]; simp only [bind_run, ask_run, ite_run]
    refine Iff.trans ⟨fun l => l.2 n, fun l => ⟨fun t q => absurd q (n t), fun _ => l⟩⟩ (And.comm.trans (if_iff ?_ (on_iff fun _ _ => if_iff (h1 _) (h2 _))))
    cases bytesOf m with
    | some t => exact ⟨fun l => l.1 (by simp), fun l => ⟨fun _ => l, fun q => by cases q⟩⟩
    | none =>
      cases heldBy m with
      | some l => exact ⟨fun q => (anyIs_iff h1 h2 l s).1 ((q.2 rfl).1 l rfl), fun q => ⟨fun q => absurd rfl q, fun _ => ⟨fun _ e => (by cases e; exact (anyIs_iff h1 h2 _ s).2 q), fun q => by cases q⟩⟩⟩
      | none => exact ⟨fun q => (q.2 rfl).2 rfl, fun q => ⟨fun q => absurd rfl q, fun _ => ⟨fun _ e => (by cases e), fun _ => q⟩⟩⟩
theorem fdopen_iff {f m b e a k w s y} : FdopenAt f m b e a k w s y ↔ y = fdopen f m b e a k w s := by
  refine ifIs_iff (fun _ => hasB_iff (fun _ => Iff.rfl) fun _ => ?_) fun _ => ?_
  · simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
  · simp only [bind_run]; exact typeStr_iff fun _ _ => Iff.rfl

/-! ### PathLike, process_cpu_count (:1156-1164, 1207-1214) -/
def pathLikeFspath : M V := raise (builtinX "NotImplementedError" ["RuntimeError"])
/-- cls is the number of the class that is asked; `cls is PathLike` compares it with what the module has under this name. -/
def subclassHook (cls : Nat) (sub : V) : M V := do if .obj cls = (← nameM "PathLike") then call "_check_methods" [sub, st "__fspath__"] else return .meth (cs "NotImplemented")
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
/-- Only the class that is os.PathLike itself asks for the method; all others, a subclass or one of the same name, know nothing. -/
def SubclassHookAt (cls : Nat) (sub : V) (w : World) (s : S) (y : R V) : Prop := OfName s "PathLike" y fun c => (c = .obj cls → y = w.ask "_check_methods" [sub, .str (cs "__fspath__")] s) ∧ (¬c = .obj cls → y = (.ok (.meth (cs "NotImplemented")), s))
theorem subclassHook_iff {c x w s y} : SubclassHookAt c x w s y ↔ y = subclassHook c x w s := by
  unfold subclassHook SubclassHookAt; simp only [bind_run, ite_run, ask_run, eq_comm (a := V.obj c)]; exact ofName_iff fun _ => if_iff Iff.rfl Iff.rfl
def SubclassHookLaw (p : Nat → V → M V) : Prop := ∀ c x w s, SubclassHookAt c x w s (p c x w s)
def ProcessCpuCountLaw (p : M V) : Prop := ∀ w s, On (w.ask "sched_getaffinity" [.int 0] s) (p w s) fun a s' => p w s = w.ask "len" [a] s'
def PopenHere : Prop := PopenLaw popenA ∧ WrapInitLaw wrapInit ∧ WrapCloseLaw wrapClose ∧ WrapEnterLaw wrapEnter ∧ WrapExitLaw (fun _ => wrapExit) ∧ WrapGetattrLaw wrapGetattr ∧ WrapIterLaw wrapIter ∧ FdopenLaw fdopenA ∧ PathLikeFspathLaw (fun _ => pathLikeFspath) ∧ SubclassHookLaw subclassHook ∧ ProcessCpuCountLaw processCpuCount
theorem popenHere : PopenHere := ⟨fun _ _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact popen_iff.2 rfl, fun _ _ _ _ => ⟨_, rfl, rfl, rfl, rfl, fun _ h1 h2 => by simp [S.put, h1, h2]⟩, fun _ _ => wrapClose_iff.2 rfl, fun _ _ => rfl,
  fun _ _ _ => (on_iff fun _ _ => Iff.rfl).2 rfl, fun _ _ _ => (ofStream_iff fun _ => Iff.rfl).2 rfl, fun _ _ => (ofStream_iff fun _ => Iff.rfl).2 rfl, fun _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact fdopen_iff.2 rfl,
  fun _ _ _ => rfl, fun _ _ _ _ => subclassHook_iff.2 rfl, fun _ _ => (on_iff fun _ _ => Iff.rfl).2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
