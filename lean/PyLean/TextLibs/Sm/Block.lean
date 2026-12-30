import PyLean.TextLibs.Ha.Rest

/-! Lib/multiprocessing/shared_memory.py:40-254: _make_filename and class SharedMemory, over the outside: secrets, _posixshmem, os, mmap, resource_tracker, memoryview() and self -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- `v == 0`: an object is asked, a number is compared by its value, and any other value is not equal. -/
def isZero (v : V) : M V := if isObj v = true then call "==" [v, .int 0] else return .bool (match numOf v with | some i => decide (i = 0) | none => match fltOf v with | some x => decide (F64.eq x (F64.ofInt 0) = true) | none => false)
def IsZero {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "==" [v, .int 0] s) y K) ∧ (¬isObj v = true → ∀ b : Bool, (b = true ↔ (∃ i, numOf v = some i ∧ i = 0) ∨ (numOf v = none ∧ ∃ x, fltOf v = some x ∧ F64.eq x (F64.ofInt 0) = true)) → K (.bool b) s)
theorem isZero_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsZero v w s y K ↔ y = Then (isZero v w s) k := by
  unfold IsZero isZero; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  refine Iff.trans ⟨fun g => g _ ?_, fun g b e => ?_⟩ (h _ _)
  · cases numOf v <;> cases fltOf v <;> simp
  · refine cast (congrArg (fun b => K (.bool b) s) (Bool.eq_iff_iff.2 (Iff.trans ?_ e.symm))) g
    cases numOf v <;> cases fltOf v <;> simp
/-- `v.startswith("/")`: a text is looked at, an object is asked, and None, a number, a tuple, a list and a dict have no such method; bytes want bytes. -/
def slashed (v : V) : M V := match v with
  | .str t => return .bool (decide (t.head? = some 47))
  | v => if isObj v = true then meth v "startswith" [.str (cs "/")] else if (rawIn v).isSome = true then raise (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")) else raise (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'startswith'")))
def Slashed {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ t, v = .str t → ∀ b : Bool, (b = true ↔ ∃ l, t = 47 :: l) → K (.bool b) s) ∧ ((∀ t, v ≠ .str t) → (isObj v = true → Meth v "startswith" [.str (cs "/")] w s y K) ∧ (¬isObj v = true →
  ((rawIn v).isSome = true → y = (.error (builtinX "TypeError" [] (cs "startswith first arg must be bytes or a tuple of bytes, not str")), s)) ∧ (¬(rawIn v).isSome = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'startswith'"))), s))))
theorem slashed_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Slashed v w s y K ↔ y = Then (slashed v w s) k := by
  have o : ∀ v : V, (∀ t, v ≠ .str t) → (Slashed v w s y K ↔ y = Then ((if isObj v = true then meth v "startswith" [.str (cs "/")] else if (rawIn v).isSome = true then raise (typeX (cs "startswith first arg must be bytes or a tuple of bytes, not str")) else raise (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute 'startswith'"))) : M V) w s) k) := fun v n => by
    refine Iff.trans ⟨fun g => g.2 n, fun g => ⟨fun t e => absurd e (n t), fun _ => g⟩⟩ ?_
    rw [ite_run, then_ite]; refine if_iff (meth_iff h) ?_; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
  cases v with
  | str t =>
    refine Iff.trans ⟨fun g => g.1 t rfl (decide (t.head? = some 47)) (by cases t <;> simp), fun g => ⟨fun u e b q => ?_, fun n => absurd rfl (n t)⟩⟩ (h _ _)
    cases e; refine cast (congrArg (fun b => K (.bool b) s) (Bool.eq_iff_iff.2 (Iff.trans ?_ q.symm))) g
    cases t <;> simp
  | _ => exact o _ fun _ e => by cases e
/-- `v[1:]`: of a text, bytes, a tuple or a list, which is a new one, all but the first member; a dict has no such key, None and a number have no members; an object is asked. -/
def behind1 (v : V) : M V := if isObj v = true then call "[]" [v, V.list [cls "slice", .int 1, .none, .none]] else cutM v "slice(1, None, None)" fun _ l => l.drop 1
def Behind1 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "[]" [v, V.list [cls "slice", .int 1, .none, .none]] s) y K) ∧ (¬isObj v = true → Cut v "slice(1, None, None)" (fun _ l => l.drop 1) w s y K)
theorem behind1_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Behind1 v w s y K ↔ y = Then (behind1 v w s) k := by
  unfold Behind1 behind1; rw [ite_run, then_ite]; exact if_iff (on_iff h) (cut_iff h)
/-- The text of an answer that is documented to be a text -/
def textL (v : V) : M T := match v with | .str t => return t | _ => raise badShape
def TextL {β : Type} (v : V) (s : S) (y : R β) (K : T → S → Prop) : Prop := (∀ t, v = .str t → K t s) ∧ ((∀ t, v ≠ .str t) → y = (.error badShape, s))
theorem textL_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TextL v s y K ↔ y = Then (textL v w s) k := by
  unfold TextL textL; cases v with
  | str t => exact Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun n => absurd rfl (n t)⟩⟩ (h _ _)
  | _ => exact ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => isZero_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (behind1_iff fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => slashed_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => behind1_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => textL_iff h) fun _ _ => ?_
)

/-- _make_filename (:40-47): the prefix is /psm_, so (14 - 5) // 2 = 4 bytes. -/
def makeName (_a : Unit) : L V := do let h ← fn "secrets.token_hex" [.int 4] []; let t ← lift (textL h); if (cs "/psm_" ++ t).length ≤ 14 then return (V.str (cs "/psm_" ++ t)) else fail (builtinX "AssertionError" [] ([]))
def MakeNameAt (_a : Unit) (w : World) (s : S) (y : R V) : Prop := On (w.ask "secrets.token_hex" [.int 4] s []) y fun h s => TextL h s y fun t s => ((cs "/psm_" ++ t).length ≤ 14 → y = (.ok (V.str (cs "/psm_" ++ t)), s)) ∧ (¬((cs "/psm_" ++ t).length ≤ 14) → y = (.error (builtinX "AssertionError" [] ([])), s))
theorem makeName_iff {_a w s y} : MakeNameAt _a w s y ↔ Gives (makeName _a) w s y := by unfold MakeNameAt makeName; cz

/-- One turn of `while True:` (:93-104) -/
def nameTurn (o : V) (_a : Unit) : L (Unit ⊕ V) := do let n ← makeName (); do match ← tryL (do let f ← rd o "_flags"; let m ← rd o "_mode"; let d ← fn "_posixshmem.shm_open" [n, f] [(cs "mode", m)]; let _ ← sets o "_fd" d; return n) ["FileExistsError"] with | .inl _e => (return (.inl ())) | .inr n => (do let _ ← sets o "_name" n; return (.inr V.none))
def NameTurnAt (o : V) (_a : Unit) (w : World) (s : S) (y : R (Unit ⊕ V)) : Prop := Behind (MakeNameAt () w s) y fun n s => Caught (fun z0 : R V => ReadP o "_flags" w s z0 fun f s => ReadP o "_mode" w s z0 fun m s => On (w.ask "_posixshmem.shm_open" [n, f] s [(cs "mode", m)]) z0 fun d s => Put o "_fd" d w s z0 fun s => z0 = (.ok n, s)) ["FileExistsError"] y (fun _e s => y = (.ok (.inl ()), s)) fun n s => Put o "_name" n w s y fun s => y = (.ok (.inr V.none), s)
theorem nameTurn_iff {o _a w s y} : NameTurnAt o _a w s y ↔ Gives (nameTurn o _a) w s y := by unfold NameTurnAt nameTurn; repeat' (first | cz1 | exact makeName_iff | refine behind_iff (fun _ => makeName_iff) fun _ _ => ?_)

/-- The try statement of __init__ behind ftruncate() (:115-117): the new size -/
def mapFd (o : V) : L V := do let d ← rd o "_fd"; let t ← fn "os.fstat" [d] []; let z ← rd t "st_size"; let d ← rd o "_fd"; let m ← fn "mmap.mmap" [d, z] []; let _ ← sets o "_mmap" m; return z
def MapFdAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fd" w s y fun d s => On (w.ask "os.fstat" [d] s []) y fun t s => ReadP t "st_size" w s y fun z s => ReadP o "_fd" w s y fun d s => On (w.ask "mmap.mmap" [d, z] s []) y fun m s => Put o "_mmap" m w s y fun s => y = (.ok z, s)
theorem mapFd_iff {o w s y} : MapFdAt o w s y ↔ Gives (mapFd o) w s y := by unfold MapFdAt mapFd; cz

/-- The body of the try statement of __init__ (:113-117); a is self, create and size. -/
def sizeFd (a : V × V × V) : L V := do if (← is a.2.1) = true then do if (← is a.2.2) = true then do let d ← rd a.1 "_fd"; let _ ← fn "os.ftruncate" [d, a.2.2] []; mapFd a.1 else mapFd a.1 else mapFd a.1
def SizeFdAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Truth a.2.1 w s y fun b2 s => (b2 = true → Truth a.2.2 w s y fun b1 s => (b1 = true → ReadP a.1 "_fd" w s y fun d s => On (w.ask "os.ftruncate" [d, a.2.2] s []) y fun _ s => MapFdAt a.1 w s y) ∧ (¬b1 = true → MapFdAt a.1 w s y)) ∧ (¬b2 = true → MapFdAt a.1 w s y)
theorem sizeFd_iff {a w s y} : SizeFdAt a w s y ↔ Gives (sizeFd a) w s y := by unfold SizeFdAt sizeFd; repeat' (first | cz1 | exact mapFd_iff | refine behind_iff (fun _ => mapFd_iff) fun _ _ => ?_)

/-- __init__ behind shm_open() (:114-124, :184-185); a is self, create and size. -/
def mapShm (a : V × V × V) : L V := do match ← tryL (sizeFd a) ["OSError"] with | .inl e => (do let _ ← me a.1 "unlink" [] (handling e); fail (e)) | .inr z => (do let t ← rd a.1 "_track"; do if (← is t) = true then do let n ← rd a.1 "_name"; let _ ← fn "resource_tracker.register" [n, (.str (cs "shared_memory"))] []; let _ ← sets a.1 "_size" z; let m ← rd a.1 "_mmap"; let b ← fn "memoryview" [m] []; let _ ← sets a.1 "_buf" b; return V.none else do let _ ← sets a.1 "_size" z; let m ← rd a.1 "_mmap"; let b ← fn "memoryview" [m] []; let _ ← sets a.1 "_buf" b; return V.none)
def MapShmAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z4 : R V => SizeFdAt a w s z4) ["OSError"] y (fun e s => MethK a.1 "unlink" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun z s => ReadP a.1 "_track" w s y fun t s => Truth t w s y fun b3 s => (b3 = true → ReadP a.1 "_name" w s y fun n s => On (w.ask "resource_tracker.register" [n, (.str (cs "shared_memory"))] s []) y fun _ s => Put a.1 "_size" z w s y fun s => ReadP a.1 "_mmap" w s y fun m s => On (w.ask "memoryview" [m] s []) y fun b s => Put a.1 "_buf" b w s y fun s => y = (.ok V.none, s)) ∧ (¬b3 = true → Put a.1 "_size" z w s y fun s => ReadP a.1 "_mmap" w s y fun m s => On (w.ask "memoryview" [m] s []) y fun b s => Put a.1 "_buf" b w s y fun s => y = (.ok V.none, s))
theorem mapShm_iff {a w s y} : MapShmAt a w s y ↔ Gives (mapShm a) w s y := by unfold MapShmAt mapShm; repeat' (first | cz1 | exact sizeFd_iff | refine behind_iff (fun _ => sizeFd_iff) fun _ _ => ?_)

/-- __init__ behind the checks (:88-124, :184-185); a is self, name, create and size. -/
def openShm (a : V × V × V × V) : L V := do if a.2.1 = V.none then do let _ ← loop (nameTurn a.1) (); mapShm (a.1, a.2.2) else do let p ← rd a.1 "_prepend_leading_slash"; do if (← is p) = true then do let n ← lift (plusM "+" (.str (cs "/")) a.2.1); let f ← rd a.1 "_flags"; let m ← rd a.1 "_mode"; let d ← fn "_posixshmem.shm_open" [n, f] [(cs "mode", m)]; let _ ← sets a.1 "_fd" d; let _ ← sets a.1 "_name" n; mapShm (a.1, a.2.2) else do let n := a.2.1; let f ← rd a.1 "_flags"; let m ← rd a.1 "_mode"; let d ← fn "_posixshmem.shm_open" [n, f] [(cs "mode", m)]; let _ ← sets a.1 "_fd" d; let _ ← sets a.1 "_name" n; mapShm (a.1, a.2.2)
def OpenShmAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := (a.2.1 = V.none → Behind (Runs (fun u s q => NameTurnAt a.1 u w s q) () s) y fun _ s => MapShmAt (a.1, a.2.2) w s y) ∧ (¬(a.2.1 = V.none) → ReadP a.1 "_prepend_leading_slash" w s y fun p s => Truth p w s y fun b5 s => (b5 = true → PlusAt "+" (.str (cs "/")) a.2.1 w s y fun n s => ReadP a.1 "_flags" w s y fun f s => ReadP a.1 "_mode" w s y fun m s => On (w.ask "_posixshmem.shm_open" [n, f] s [(cs "mode", m)]) y fun d s => Put a.1 "_fd" d w s y fun s => Put a.1 "_name" n w s y fun s => MapShmAt (a.1, a.2.2) w s y) ∧ (¬b5 = true → let n := a.2.1; ReadP a.1 "_flags" w s y fun f s => ReadP a.1 "_mode" w s y fun m s => On (w.ask "_posixshmem.shm_open" [n, f] s [(cs "mode", m)]) y fun d s => Put a.1 "_fd" d w s y fun s => Put a.1 "_name" n w s y fun s => MapShmAt (a.1, a.2.2) w s y))
theorem openShm_iff {a w s y} : OpenShmAt a w s y ↔ Gives (openShm a) w s y := by
  have L : ∀ s, (Behind (Runs (fun u s q => NameTurnAt a.1 u w s q) () s) y fun _ s => MapShmAt (a.1, a.2.2) w s y) ↔ Gives (do let _ ← loop (nameTurn a.1) (); mapShm (a.1, a.2.2)) w s y := fun s =>
    behind_iff (fun r => gives_loop (At := fun u s q => NameTurnAt a.1 u w s q) (fun u s x => nameTurn_iff)) (fun _ _ => mapShm_iff)
  unfold OpenShmAt openShm; repeat' (first | cz1 | exact mapShm_iff | exact L _)

/-- SharedMemory.__init__ (:76-185); a is self, name, create, size and track. O_CREAT | O_EXCL | O_RDWR is 194, O_EXCL is 128. -/
def shmInit (a : V × Option V × Option V × Option V × Option V) : L V := do let name := dflt a.2.1 .none; let create := dflt a.2.2.1 (.bool false); let size := dflt a.2.2.2.1 (.int 0); let track := dflt a.2.2.2.2 (.bool true); let b ← lift (leastI size 0); if b = true then do if (← is create) = true then do let _ ← sets a.1 "_flags" (.int 194); let e ← lift (isZero size); do if (← is e) = true then fail (builtinX "ValueError" [] (cs "'size' must be a positive number different from zero")) else if name = V.none then do let f ← rd a.1 "_flags"; let i ← lift (intL f); if i / 128 % 2 = 0 then fail (builtinX "ValueError" [] (cs "'name' can only be None if create=True")) else do let _ ← sets a.1 "_track" track; openShm (a.1, name, create, size) else do let _ ← sets a.1 "_track" track; openShm (a.1, name, create, size) else if name = V.none then do let f ← rd a.1 "_flags"; let i ← lift (intL f); if i / 128 % 2 = 0 then fail (builtinX "ValueError" [] (cs "'name' can only be None if create=True")) else do let _ ← sets a.1 "_track" track; openShm (a.1, name, create, size) else do let _ ← sets a.1 "_track" track; openShm (a.1, name, create, size) else fail (builtinX "ValueError" [] (cs "'size' must be a positive integer"))
def ShmInitAt (a : V × Option V × Option V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ name, Arg a.2.1 .none name → ∀ create, Arg a.2.2.1 (.bool false) create → ∀ size, Arg a.2.2.2.1 (.int 0) size → ∀ track, Arg a.2.2.2.2 (.bool true) track → LeastI size 0 w s y fun b s => (b = true → Truth create w s y fun b7 s => (b7 = true → Put a.1 "_flags" (.int 194) w s y fun s => IsZero size w s y fun e s => Truth e w s y fun b6 s => (b6 = true → y = (.error (builtinX "ValueError" [] (cs "'size' must be a positive number different from zero")), s)) ∧ (¬b6 = true → (name = V.none → ReadP a.1 "_flags" w s y fun f s => IntIs f s y fun i s => (i / 128 % 2 = 0 → y = (.error (builtinX "ValueError" [] (cs "'name' can only be None if create=True")), s)) ∧ (¬(i / 128 % 2 = 0) → Put a.1 "_track" track w s y fun s => OpenShmAt (a.1, name, create, size) w s y)) ∧ (¬(name = V.none) → Put a.1 "_track" track w s y fun s => OpenShmAt (a.1, name, create, size) w s y))) ∧ (¬b7 = true → (name = V.none → ReadP a.1 "_flags" w s y fun f s => IntIs f s y fun i s => (i / 128 % 2 = 0 → y = (.error (builtinX "ValueError" [] (cs "'name' can only be None if create=True")), s)) ∧ (¬(i / 128 % 2 = 0) → Put a.1 "_track" track w s y fun s => OpenShmAt (a.1, name, create, size) w s y)) ∧ (¬(name = V.none) → Put a.1 "_track" track w s y fun s => OpenShmAt (a.1, name, create, size) w s y))) ∧ (¬(b = true) → y = (.error (builtinX "ValueError" [] (cs "'size' must be a positive integer")), s))
theorem shmInit_iff {a w s y} : ShmInitAt a w s y ↔ Gives (shmInit a) w s y := by unfold ShmInitAt shmInit; simp only [leastI, LeastI]; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact openShm_iff | refine behind_iff (fun _ => openShm_iff) fun _ _ => ?_)

/-- SharedMemory.__del__ (:187-191) -/
def shmDel (o : V) : L V := do match ← tryL (do let r ← me o "close" [] []; return r) ["OSError"] with | .inl _e => (return V.none) | .inr _r => (return V.none)
def ShmDelAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z8 : R V => MethK o "close" [] [] w s z8 fun r s => z8 = (.ok r, s)) ["OSError"] y (fun _e s => y = (.ok V.none, s)) fun _r s => y = (.ok V.none, s)
theorem shmDel_iff {o w s y} : ShmDelAt o w s y ↔ Gives (shmDel o) w s y := by unfold ShmDelAt shmDel; cz

/-- SharedMemory.__reduce__ (:193-201) -/
def shmReduce (o : V) : L V := do let c ← rd o "__class__"; let n ← rd o "name"; let z ← rd o "size"; return (V.list [c, V.list [n, V.bool false, z]])
def ShmReduceAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP o "name" w s y fun n s => ReadP o "size" w s y fun z s => y = (.ok (V.list [c, V.list [n, V.bool false, z]]), s)
theorem shmReduce_iff {o w s y} : ShmReduceAt o w s y ↔ Gives (shmReduce o) w s y := by unfold ShmReduceAt shmReduce; cz

/-- SharedMemory.__repr__ (:203-204) -/
def shmRepr (o : V) : L V := do let c ← rd o "__class__"; let c ← rd c "__name__"; let c ← lift (fmtA c); let n ← rd o "name"; let n ← lift (repA n); let z ← rd o "size"; let z ← lift (fmtA z); return (V.str (c ++ (cs "(" ++ (n ++ (cs ", size=" ++ (z ++ cs ")"))))))
def ShmReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun c s => FmtA c w s y fun c s => ReadP o "name" w s y fun n s => RepW w y .whole n s fun n s => ReadP o "size" w s y fun z s => FmtA z w s y fun z s => y = (.ok (V.str (c ++ (cs "(" ++ (n ++ (cs ", size=" ++ (z ++ cs ")")))))), s)
theorem shmRepr_iff {o w s y} : ShmReprAt o w s y ↔ Gives (shmRepr o) w s y := by unfold ShmReprAt shmRepr; cz

/-- SharedMemory.buf (:207-209) -/
def shmBuf (o : V) : L V := do let r ← rd o "_buf"; return r
def ShmBufAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buf" w s y fun r s => y = (.ok r, s)
theorem shmBuf_iff {o w s y} : ShmBufAt o w s y ↔ Gives (shmBuf o) w s y := by unfold ShmBufAt shmBuf; cz

/-- SharedMemory.name (:212-218) -/
def shmName (o : V) : L V := do let n ← rd o "_name"; let p ← rd o "_prepend_leading_slash"; do if (← is p) = true then do let m ← rd o "_name"; let b ← lift (slashed m); do if (← is b) = true then do let m ← rd o "_name"; let r ← lift (behind1 m); return r else return n else return n
def ShmNameAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_name" w s y fun n s => ReadP o "_prepend_leading_slash" w s y fun p s => Truth p w s y fun b10 s => (b10 = true → ReadP o "_name" w s y fun m s => Slashed m w s y fun b s => Truth b w s y fun b9 s => (b9 = true → ReadP o "_name" w s y fun m s => Behind1 m w s y fun r s => y = (.ok r, s)) ∧ (¬b9 = true → y = (.ok n, s))) ∧ (¬b10 = true → y = (.ok n, s))
theorem shmName_iff {o w s y} : ShmNameAt o w s y ↔ Gives (shmName o) w s y := by unfold ShmNameAt shmName; cz

/-- SharedMemory.size (:221-223) -/
def shmSize (o : V) : L V := do let r ← rd o "_size"; return r
def ShmSizeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_size" w s y fun r s => y = (.ok r, s)
theorem shmSize_iff {o w s y} : ShmSizeAt o w s y ↔ Gives (shmSize o) w s y := by unfold ShmSizeAt shmSize; cz

/-- The last lines of close() (:234-236) -/
def closeFd (o : V) : L V := do let d ← rd o "_fd"; let b ← lift (leastI d 0); if b = true then do let d ← rd o "_fd"; let _ ← fn "os.close" [d] []; let _ ← sets o "_fd" (.int (-1)); return V.none else return V.none
def CloseFdAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_fd" w s y fun d s => LeastI d 0 w s y fun b s => (b = true → ReadP o "_fd" w s y fun d s => On (w.ask "os.close" [d] s []) y fun _ s => Put o "_fd" (.int (-1)) w s y fun s => y = (.ok V.none, s)) ∧ (¬(b = true) → y = (.ok V.none, s))
theorem closeFd_iff {o w s y} : CloseFdAt o w s y ↔ Gives (closeFd o) w s y := by unfold CloseFdAt closeFd; simp only [leastI, LeastI]; cz

/-- close() behind the memoryview (:231-236) -/
def closeMap (o : V) : L V := do let m ← rd o "_mmap"; if m = V.none then closeFd o else do let m ← rd o "_mmap"; let _ ← me m "close" [] []; let _ ← sets o "_mmap" .none; closeFd o
def CloseMapAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mmap" w s y fun m s => (m = V.none → CloseFdAt o w s y) ∧ (¬(m = V.none) → ReadP o "_mmap" w s y fun m s => MethK m "close" [] [] w s y fun _ s => Put o "_mmap" .none w s y fun s => CloseFdAt o w s y)
theorem closeMap_iff {o w s y} : CloseMapAt o w s y ↔ Gives (closeMap o) w s y := by unfold CloseMapAt closeMap; repeat' (first | cz1 | exact closeFd_iff | refine behind_iff (fun _ => closeFd_iff) fun _ _ => ?_)

/-- SharedMemory.close (:225-236) -/
def shmClose (o : V) : L V := do let b ← rd o "_buf"; if b = V.none then closeMap o else do let b ← rd o "_buf"; let _ ← me b "release" [] []; let _ ← sets o "_buf" .none; closeMap o
def ShmCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_buf" w s y fun b s => (b = V.none → CloseMapAt o w s y) ∧ (¬(b = V.none) → ReadP o "_buf" w s y fun b s => MethK b "release" [] [] w s y fun _ s => Put o "_buf" .none w s y fun s => CloseMapAt o w s y)
theorem shmClose_iff {o w s y} : ShmCloseAt o w s y ↔ Gives (shmClose o) w s y := by unfold ShmCloseAt shmClose; repeat' (first | cz1 | exact closeMap_iff | refine behind_iff (fun _ => closeMap_iff) fun _ _ => ?_)

/-- SharedMemory.unlink (:238-254) -/
def shmUnlink (o : V) : L V := do let n ← rd o "_name"; do if (← is n) = true then do let n ← rd o "_name"; let _ ← fn "_posixshmem.shm_unlink" [n] []; let t ← rd o "_track"; do if (← is t) = true then do let n ← rd o "_name"; let _ ← fn "resource_tracker.unregister" [n, (.str (cs "shared_memory"))] []; return V.none else return V.none else return V.none
def ShmUnlinkAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_name" w s y fun n s => Truth n w s y fun b12 s => (b12 = true → ReadP o "_name" w s y fun n s => On (w.ask "_posixshmem.shm_unlink" [n] s []) y fun _ s => ReadP o "_track" w s y fun t s => Truth t w s y fun b11 s => (b11 = true → ReadP o "_name" w s y fun n s => On (w.ask "resource_tracker.unregister" [n, (.str (cs "shared_memory"))] s []) y fun _ s => y = (.ok V.none, s)) ∧ (¬b11 = true → y = (.ok V.none, s))) ∧ (¬b12 = true → y = (.ok V.none, s))
theorem shmUnlink_iff {o w s y} : ShmUnlinkAt o w s y ↔ Gives (shmUnlink o) w s y := by unfold ShmUnlinkAt shmUnlink; cz

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm
