import PyLean.TextLibs.Cp.Executor

/-! Lib/multiprocessing/connection.py, CPython 3.15.2, up to the class Connection (:62-274): the time limit, the families of addresses and _ConnectionBase, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### Small parts -/
/-- `a > b` for numbers, floats and texts: b <= a, and not a <= b -/
def gtV (a b : V) : Option Bool := match leV b a, leV a b with | some x, some z => some (x && !z) | _, _ => none
def noGtX (a b : V) : X := typeX (cs "'>' not supported between instances of '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))
def gtM (a b : V) : M V := if isObj a = true then call ">" [a, b] else if isObj b = true then call "<" [b, a] else match gtV a b with | some r => return .bool r | none => raise (noGtX a b)
def GtAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true → On (w.ask ">" [a, b] s) y K) ∧ (¬isObj a = true → (isObj b = true → On (w.ask "<" [b, a] s) y K) ∧ (¬isObj b = true →
  (∀ x z, LeIs b a x → LeIs a b z → K (.bool (x && !z)) s) ∧ ((¬∃ x z, LeIs b a x ∧ LeIs a b z) → y = (.error (typeX (cs "'>' not supported between instances of '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))), s))))
theorem gt_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GtAt a b w s y K ↔ y = Then (gtM a b w s) k := by
  unfold GtAt gtM; rw [ite_run, then_ite, ite_run, then_ite]; refine if_iff (on_iff h) (if_iff (on_iff h) ?_)
  simp only [leIs_iff, gtV]; rcases leV b a with _ | x <;> rcases leV a b with _ | z
  · exact ⟨fun g => g.2 (by simp), fun g => ⟨fun _ _ q => (by cases q), fun _ => g⟩⟩
  · exact ⟨fun g => g.2 (by simp), fun g => ⟨fun _ _ q => (by cases q), fun _ => g⟩⟩
  · exact ⟨fun g => g.2 (by simp), fun g => ⟨fun _ _ _ q => (by cases q), fun _ => g⟩⟩
  · exact ⟨fun g => (h _ _).1 (g.1 x z rfl rfl), fun g => ⟨fun _ _ p q => (by cases p; cases q; exact (h _ _).2 g), fun n => absurd ⟨x, z, rfl, rfl⟩ n⟩⟩
/-- An int that a call of the outside gives by its documentation; for another answer the law says nothing about Python. -/
def intL (v : V) : M Int := match numOf v with | some i => return i | none => raise badShape
def IntIs {β : Type} (v : V) (s : S) (y : R β) (K : Int → S → Prop) : Prop := (∀ i, numOf v = some i → K i s) ∧ (numOf v = none → y = (.error badShape, s))
theorem intL_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : Int → S → R β} (h : ∀ i s, K i s ↔ y = k i s) : IntIs v s y K ↔ y = Then (intL v w s) k := by
  unfold IntIs intL; rw [opt_two]; cases numOf v with | some i => exact h _ _ | none => exact Iff.rfl
/-- `v == t` for a text t: an object is asked, and no other value but the text is equal. -/
def isTxt (v : V) (t : String) : M Bool := if isObj v = true then isA "==" [v, .str (cs t)] else return decide (v = .str (cs t))
def IsTxt {β : Type} (v : V) (t : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → IsA "==" [v, .str (cs t)] w s y K) ∧ (¬isObj v = true → (v = .str (cs t) → K true s) ∧ (¬v = .str (cs t) → K false s))
theorem isTxt_iff {β : Type} {v t} {w : World} {s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ i s, K i s ↔ y = k i s) : IsTxt v t w s y K ↔ y = Then (isTxt v t w s) k := by
  unfold IsTxt isTxt; rw [ite_run, then_ite]; refine if_iff (isA_iff h) ?_
  by_cases e : v = .str (cs t)
  · refine Iff.trans ⟨fun g => g.1 e, fun g => ⟨fun _ => g, fun n => absurd e n⟩⟩ ((h _ _).trans ?_); rw [decide_eq_true e]; exact Iff.rfl
  · refine Iff.trans ⟨fun g => g.2 e, fun g => ⟨fun n => absurd n e, fun _ => g⟩⟩ ((h _ _).trans ?_); rw [decide_eq_false e]; exact Iff.rfl
def osErr (t : String) : X := builtinX "OSError" [] (cs t)
macro "cq" : tactic => `(tactic| (try simp only [below, reached, lessI, moreI, leastI, Below, Reached, LessI, MoreI, LeastI]) <;> repeat' first
  | cp1
  | with_reducible exact last_iff (plusAt_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (gt_iff fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => subAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => intL_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => isTxt_iff h) fun _ _ => ?_)

/-! ### The time limit (:62-66) and the families (:72-116) -/
/-- a is timeout; without it CONNECTION_TIMEOUT, 20.0. -/
def initTimeout (a : Option V) : L V := do let n ← fn "time.monotonic"; let v ← lift (plusM "+" n (dflt a (fltV (F64.ofInt 20)))); return v
def InitTimeoutAt (a : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a (fltV (F64.ofInt 20)) t → On (w.ask "time.monotonic" [] s) y fun n s => PlusAt "+" n t w s y fun v s => y = (.ok v, s)
theorem initTimeout_iff {a w s y} : InitTimeoutAt a w s y ↔ Gives (initTimeout a) w s y := by unfold InitTimeoutAt initTimeout; rw [one_iff fun _ => arg_iff]; cq
def checkTimeout (t : V) : L V := do let n ← fn "time.monotonic"; let v ← lift (gtM n t); return v
def CheckTimeoutAt (t : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "time.monotonic" [] s) y fun n s => GtAt n t w s y fun v s => y = (.ok v, s)
theorem checkTimeout_iff {a w s y} : CheckTimeoutAt a w s y ↔ Gives (checkTimeout a) w s y := by unfold CheckTimeoutAt checkTimeout; cq
def anyAddress (f : V) : L V := do
  if (← lift (isTxt f "AF_INET")) = true then return V.list [.str (cs "localhost"), .int 0] else do
    if (← lift (isTxt f "AF_UNIX")) = true then do
      let x ← me (← fn "os.urandom" [.int 6]) "hex"; let d ← fn "util.get_temp_dir"; let t ← lift (fmtA x); let v ← fn "os.path.join" [d, .str (cs "sock-" ++ t)]; return v
    else do
      if (← lift (isTxt f "AF_PIPE")) = true then do
        let p ← fn "os.getpid"; let n ← fn "next" [cls "_mmap_counter"]; let x ← me (← fn "os.urandom" [.int 8]) "hex"
        let p ← lift (intL p); let n ← lift (intL n); let t ← lift (strA x)
        return .str (cs "\\\\.\\pipe\\pyc-" ++ (Bd.num p ++ (cs "-" ++ (Bd.num n ++ (cs "-" ++ t)))))
      else fail (builtinX "ValueError" [] (cs "unrecognized family"))
def AnyAddressAt (f : V) (w : World) (s : S) (y : R V) : Prop := IsTxt f "AF_INET" w s y fun e s => (e = true → y = (.ok (V.list [.str (cs "localhost"), .int 0]), s)) ∧ (¬e = true →
  IsTxt f "AF_UNIX" w s y fun e s => (e = true → On (w.ask "os.urandom" [.int 6] s) y fun b s => MethK b "hex" [] [] w s y fun x s => On (w.ask "util.get_temp_dir" [] s) y fun d s => FmtA x w s y fun t s =>
    On (w.ask "os.path.join" [d, .str (cs "sock-" ++ t)] s) y fun v s => y = (.ok v, s)) ∧ (¬e = true →
  IsTxt f "AF_PIPE" w s y fun e s => (e = true → On (w.ask "os.getpid" [] s) y fun p s => On (w.ask "next" [.meth (cs "_mmap_counter")] s) y fun n s => On (w.ask "os.urandom" [.int 8] s) y fun b s => MethK b "hex" [] [] w s y fun x s =>
    IntIs p s y fun p s => IntIs n s y fun n s => StrA x w s y fun t s => y = (.ok (.str (cs "\\\\.\\pipe\\pyc-" ++ (Bd.num p ++ (cs "-" ++ (Bd.num n ++ (cs "-" ++ t)))))), s)) ∧
    (¬e = true → y = (.error (builtinX "ValueError" [] (cs "unrecognized family")), s))))
theorem anyAddress_iff {a w s y} : AnyAddressAt a w s y ↔ Gives (anyAddress a) w s y := by unfold AnyAddressAt anyAddress; cq
def noFamily (f : V) : L V := do let t ← lift (strA f); fail (builtinX "ValueError" [] (cs "Family " ++ (t ++ cs " is not recognized.")))
def NoFamily (f : V) (w : World) (s : S) (y : R V) : Prop := StrA f w s y fun t s => y = (.error (builtinX "ValueError" [] (cs "Family " ++ (t ++ cs " is not recognized."))), s)
theorem noFamily_iff {f w s y} : NoFamily f w s y ↔ Gives (noFamily f) w s y := by unfold NoFamily noFamily; cq
/-- The second check -/
def unixFamily (f : V) : L V := do
  if (← is (← lift (eqM (← rd sysV "platform") (.str (cs "win32"))))) = true then do
    if (← lift (isTxt f "AF_UNIX")) = true then do if (← is (← fn "hasattr" [cls "socket", f])) = true then return .none else noFamily f else return .none
  else return .none
def UnixFamily (f : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "platform" w s y fun p s => Compared p (.str (cs "win32")) w s y fun e s => Truth e w s y fun e s => (e = true → IsTxt f "AF_UNIX" w s y fun e s =>
  (e = true → On (w.ask "hasattr" [.meth (cs "socket"), f] s) y fun h s => Truth h w s y fun h s => (h = true → y = (.ok .none, s)) ∧ (¬h = true → NoFamily f w s y)) ∧ (¬e = true → y = (.ok .none, s))) ∧ (¬e = true → y = (.ok .none, s))
theorem unixFamily_iff {f w s y} : UnixFamily f w s y ↔ Gives (unixFamily f) w s y := by unfold UnixFamily unixFamily; cq; exact noFamily_iff
def checkFamily (f : V) : L V := do
  if (← is (← lift (Ut.neM (← rd sysV "platform") (.str (cs "win32"))))) = true then do if (← lift (isTxt f "AF_PIPE")) = true then noFamily f else unixFamily f else unixFamily f
def CheckFamilyAt (f : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "sys")) "platform" w s y fun p s => NotSame p (.str (cs "win32")) w s y fun e s => Truth e w s y fun e s =>
  (e = true → IsTxt f "AF_PIPE" w s y fun e s => (e = true → NoFamily f w s y) ∧ (¬e = true → UnixFamily f w s y)) ∧ (¬e = true → UnixFamily f w s y)
theorem checkFamily_iff {a w s y} : CheckFamilyAt a w s y ↔ Gives (checkFamily a) w s y := by unfold CheckFamilyAt checkFamily; cq <;> first | exact noFamily_iff | exact unixFamily_iff
/-- `raise ValueError('address type of %r unrecognized' % address)`: the members of a tuple, here one of a subclass, are the arguments of `%`, and it takes one. -/
def noTypeOf (v : V) : L V := match kdOf v with
  | .tup [] => fail (typeX (cs "not enough arguments for format string (got 0)"))
  | .tup (a :: l) => do let t ← lift (repA a); if l = [] then fail (builtinX "ValueError" [] (cs "address type of " ++ (t ++ cs " unrecognized"))) else fail (typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")")))
  | _ => do let t ← lift (repA v); fail (builtinX "ValueError" [] (cs "address type of " ++ (t ++ cs " unrecognized")))
def NoTypeOf (v : V) (w : World) (s : S) (y : R V) : Prop := (kdOf v = .tup [] → y = (.error (builtinX "TypeError" [] (cs "not enough arguments for format string (got 0)")), s)) ∧
  (∀ a l, kdOf v = .tup (a :: l) → RepW w y .whole a s fun t s => (l = [] → y = (.error (builtinX "ValueError" [] (cs "address type of " ++ (t ++ cs " unrecognized"))), s)) ∧
    (¬l = [] → y = (.error (builtinX "TypeError" [] (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")"))), s))) ∧
  ((∀ l, kdOf v ≠ .tup l) → RepW w y .whole v s fun t s => y = (.error (builtinX "ValueError" [] (cs "address type of " ++ (t ++ cs " unrecognized"))), s))
theorem noTypeOf_iff {v w s y} : NoTypeOf v w s y ↔ Gives (noTypeOf v) w s y := by
  unfold NoTypeOf noTypeOf; cases kdOf v with
  | tup l => cases l with
    | nil => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => (by cases e), fun n => absurd rfl (n [])⟩⟩ gives_raise
    | cons a l => refine Iff.trans ⟨fun g => g.2.1 a l rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact g), fun n => absurd rfl (n _)⟩⟩ ?_
                  dsimp only; cq; exact gives_raise
  | _ => refine Iff.trans ⟨fun g => g.2.2 fun _ e => (by cases e), fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e), fun _ => g⟩⟩ ?_
         dsimp only; cq
def abstractL (v : V) : L V := do if (← is (← fn "util.is_abstract_socket_namespace" [v])) = true then return .str (cs "AF_UNIX") else noTypeOf v
def AbstractAt (v : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "util.is_abstract_socket_namespace" [v] s) y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.str (cs "AF_UNIX")), s)) ∧
  (¬b = true → NoTypeOf v w s y)
theorem abstractL_iff {v w s y} : AbstractAt v w s y ↔ Gives (abstractL v) w s y := by unfold AbstractAt abstractL; cq; exact noTypeOf_iff
/-- a is address, and whether its type is tuple or str itself and no subclass. -/
def addressType (a : V × Bool) : L V :=
  if a.2 = true then match kdOf a.1 with | .tup _ => return .str (cs "AF_INET") | .str t => if (cs "\\\\").isPrefixOf t = true then return .str (cs "AF_PIPE") else return .str (cs "AF_UNIX") | _ => abstractL a.1
  else abstractL a.1
def AddressTypeAt (a : V × Bool) (w : World) (s : S) (y : R V) : Prop := (a.2 = true → (∀ l, kdOf a.1 = .tup l → y = (.ok (.str (cs "AF_INET")), s)) ∧
    (∀ t, kdOf a.1 = .str t → ((∃ r, t = cs "\\\\" ++ r) → y = (.ok (.str (cs "AF_PIPE")), s)) ∧ ((¬∃ r, t = cs "\\\\" ++ r) → y = (.ok (.str (cs "AF_UNIX")), s))) ∧
    ((∀ l, kdOf a.1 ≠ .tup l) → (∀ t, kdOf a.1 ≠ .str t) → AbstractAt a.1 w s y)) ∧ (¬a.2 = true → AbstractAt a.1 w s y)
theorem pre_iff {p t : T} : (∃ r, t = p ++ r) ↔ p.isPrefixOf t = true := by rw [List.isPrefixOf_iff_prefix]; exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩
theorem addressType_iff {a w s y} : AddressTypeAt a w s y ↔ Gives (addressType a) w s y := by
  unfold AddressTypeAt addressType; refine gives_if ?_ abstractL_iff
  simp only [pre_iff]; cases h : kdOf a.1 with
  | tup l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ _ => g, fun _ e => (by cases e), fun n => absurd rfl (n l)⟩⟩ gives_pure
  | str t =>
    refine Iff.trans ⟨fun g => g.2.1 t rfl, fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e; exact g), fun _ n => absurd rfl (n t)⟩⟩ ?_
    dsimp only; exact gives_if gives_pure gives_pure
  | _ => exact Iff.trans ⟨fun g => g.2.2 (by simp) (by simp), fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ => g⟩⟩ abstractL_iff

/-! ### _ConnectionBase (:125-191) -/
structure ConnArgs where
  self : V
  handle : V
  readable : Option V := none
  writable : Option V := none
/-- `v.__index__()`: an object is asked, an int gives itself as an int. -/
def ownIndex (v : V) : L V := if isObj v = true then do let r ← me v "__index__"; return r else match numOf v with | some i => return .int i | none => fail (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute '__index__'")))
def OwnIndex (v : V) (w : World) (s : S) (y : R V) : Prop := (isObj v = true → MethK v "__index__" [] [] w s y fun r s => y = (.ok r, s)) ∧
  (¬isObj v = true → (∀ i, numOf v = some i → y = (.ok (.int i), s)) ∧ (numOf v = none → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs "' object has no attribute '__index__'"))), s)))
theorem ownIndex_iff {v w s y} : OwnIndex v w s y ↔ Gives (ownIndex v) w s y := by
  unfold OwnIndex ownIndex; refine gives_if (by cq) ?_
  rw [opt_two]; cases numOf v with | some i => exact gives_pure | none => exact gives_raise
def connStore (a : ConnArgs) (h : V) : L V := do let _ ← sets a.self "_handle" h; let _ ← sets a.self "_readable" (dflt a.readable (.bool true)); let _ ← sets a.self "_writable" (dflt a.writable (.bool true)); return .none
def connInit (a : ConnArgs) : L V := do
  let h ← ownIndex a.handle
  if (← lift (lessI h 0)) = true then fail (builtinX "ValueError" [] (cs "invalid handle")) else do
    if (← is (dflt a.readable (.bool true))) = true then connStore a h else do
      if (← is (dflt a.writable (.bool true))) = true then connStore a h else fail (builtinX "ValueError" [] (cs "at least one of `readable` and `writable` must be True"))
def ConnStore (o h r x : V) (w : World) (s : S) (y : R V) : Prop := Put o "_handle" h w s y fun s => Put o "_readable" r w s y fun s => Put o "_writable" x w s y fun s => y = (.ok .none, s)
theorem connStore_iff {a h w s y} : ConnStore a.self h (dflt a.readable (.bool true)) (dflt a.writable (.bool true)) w s y ↔ Gives (connStore a h) w s y := by unfold ConnStore connStore; cq
def ConnInitAt (a : ConnArgs) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg a.readable (.bool true) r → ∀ x, Arg a.writable (.bool true) x → Behind (OwnIndex a.handle w s) y fun h s => LessI h 0 w s y fun b s =>
  (b = true → y = (.error (builtinX "ValueError" [] (cs "invalid handle")), s)) ∧ (¬b = true → Truth r w s y fun b s => (b = true → ConnStore a.self h r x w s y) ∧ (¬b = true → Truth x w s y fun b s =>
    (b = true → ConnStore a.self h r x w s y) ∧ (¬b = true → y = (.error (builtinX "ValueError" [] (cs "at least one of `readable` and `writable` must be True")), s))))
theorem connInit_iff {a w s y} : ConnInitAt a w s y ↔ Gives (connInit a) w s y := by
  unfold ConnInitAt connInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; refine behind_iff (fun _ => ownIndex_iff) fun _ _ => ?_; cq <;> exact connStore_iff
def connDel (o : V) : L V := do if (← rd o "_handle") = .none then return .none else do let _ ← me o "_close"; return .none
def ConnDelAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_handle" w s y fun h s => (h = .none → y = (.ok .none, s)) ∧ (¬h = .none → MethK o "_close" [] [] w s y fun _ s => y = (.ok .none, s))
theorem connDel_iff {o w s y} : ConnDelAt o w s y ↔ Gives (connDel o) w s y := by unfold ConnDelAt connDel; cq
def checkClosed (o : V) : L V := do if (← rd o "_handle") = .none then fail (osErr "handle is closed") else return .none
def CheckClosedAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_handle" w s y fun h s => (h = .none → y = (.error (osErr "handle is closed"), s)) ∧ (¬h = .none → y = (.ok .none, s))
theorem checkClosed_iff {o w s y} : CheckClosedAt o w s y ↔ Gives (checkClosed o) w s y := by unfold CheckClosedAt checkClosed; cq
def checkReadable (o : V) : L V := do if (← is (← rd o "_readable")) = true then return .none else fail (osErr "connection is write-only")
def CheckReadableAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_readable" w s y fun h s => Truth h w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error (osErr "connection is write-only"), s))
theorem checkReadable_iff {o w s y} : CheckReadableAt o w s y ↔ Gives (checkReadable o) w s y := by unfold CheckReadableAt checkReadable; cq
def checkWritable (o : V) : L V := do if (← is (← rd o "_writable")) = true then return .none else fail (osErr "connection is read-only")
def CheckWritableAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_writable" w s y fun h s => Truth h w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error (osErr "connection is read-only"), s))
theorem checkWritable_iff {o w s y} : CheckWritableAt o w s y ↔ Gives (checkWritable o) w s y := by unfold CheckWritableAt checkWritable; cq
def badLength (o : V) : L V := do
  if (← is (← rd o "_writable")) = true then do let _ ← sets o "_readable" (.bool false); fail (osErr "bad message length") else do let _ ← me o "close"; fail (osErr "bad message length")
def BadLengthAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_writable" w s y fun h s => Truth h w s y fun b s => (b = true → Put o "_readable" (.bool false) w s y fun s => y = (.error (osErr "bad message length"), s)) ∧
  (¬b = true → MethK o "close" [] [] w s y fun _ s => y = (.error (osErr "bad message length"), s))
theorem badLength_iff {o w s y} : BadLengthAt o w s y ↔ Gives (badLength o) w s y := by unfold BadLengthAt badLength; cq
def closedP (o : V) : L V := do if (← rd o "_handle") = .none then return .bool true else return .bool false
def ClosedAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_handle" w s y fun h s => (h = .none → y = (.ok (.bool true), s)) ∧ (¬h = .none → y = (.ok (.bool false), s))
theorem closedP_iff {o w s y} : ClosedAt o w s y ↔ Gives (closedP o) w s y := by unfold ClosedAt closedP; cq
/-- The properties readable and writable; n is the attribute. -/
def flagP (n : String) (o : V) : L V := do let v ← rd o n; return v
def FlagAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o n w s y fun v s => y = (.ok v, s)
theorem flagP_iff {n o w s y} : FlagAt n o w s y ↔ Gives (flagP n o) w s y := by unfold FlagAt flagP; cq
def filenoM (o : V) : L V := do let _ ← me o "_check_closed"; let v ← rd o "_handle"; return v
def FilenoAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => ReadP o "_handle" w s y fun v s => y = (.ok v, s)
theorem filenoM_iff {o w s y} : FilenoAt o w s y ↔ Gives (filenoM o) w s y := by unfold FilenoAt filenoM; cq
def closeC (o : V) : L V := do
  if (← rd o "_handle") = .none then return .none else do
    match ← tryL (do let v ← me o "_close"; return v) ["BaseException"] with
    | .inl e => do let _ ← sets o "_handle" .none; fail e
    | .inr _ => do let _ ← sets o "_handle" .none; return .none
def CloseCAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_handle" w s y fun h s => (h = .none → y = (.ok .none, s)) ∧ (¬h = .none →
  Caught (fun r : R V => MethK o "_close" [] [] w s r fun v s => r = (.ok v, s)) ["BaseException"] y (fun e s => Put o "_handle" .none w s y fun s => y = (.error e, s)) fun _ s => Put o "_handle" .none w s y fun s => y = (.ok .none, s))
theorem closeC_iff {o w s y} : CloseCAt o w s y ↔ Gives (closeC o) w s y := by unfold CloseCAt closeC; cq
def detachC (o : V) : L V := do let _ ← sets o "_handle" .none; return .none
def DetachCAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_handle" .none w s y fun s => y = (.ok .none, s)
theorem detachC_iff {o w s y} : DetachCAt o w s y ↔ Gives (detachC o) w s y := by unfold DetachCAt detachC; cq

/-! ### Sending and receiving (:193-274) -/
structure BytesArgs where
  self : V
  buf : V
  offset : Option V := none
  size : Option V := none
/-- `self._send_bytes(m[offset:offset + size])` -/
def sendPart (o m f z : V) : L V := do
  let p ← rd o "_send_bytes"; let e ← lift (plusM "+" f z); let b ← fn "[]" [m, V.list [cls "slice", f, e, .none]]; let _ ← app p [b]; return .none
def SendPart (o m f z : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_send_bytes" w s y fun p s => PlusAt "+" f z w s y fun e s => On (w.ask "[]" [m, V.list [.meth (cs "slice"), f, e, .none]] s) y fun b s => Called p [b] [] w s y fun _ s => y = (.ok .none, s)
theorem sendPart_iff {o m f z w s y} : SendPart o m f z w s y ↔ Gives (sendPart o m f z) w s y := by unfold SendPart sendPart; cq
/-- The checks of offset and size for a memoryview m of bytes, and the sending -/
def sendChecked (o m f z : V) : L V := do
  let nb ← rd m "nbytes"
  if (← lift (lessI f 0)) = true then fail (builtinX "ValueError" [] (cs "offset is negative")) else do
    let n ← lift (intL nb)
    if (← lift (below n f)) = true then fail (builtinX "ValueError" [] (cs "buffer length < offset")) else do
      if z = .none then do let z ← lift (subM nb f); sendPart o m f z else do
        if (← lift (lessI z 0)) = true then fail (builtinX "ValueError" [] (cs "size is negative")) else do
          if (← lift (moreI (← lift (plusM "+" f z)) n)) = true then fail (builtinX "ValueError" [] (cs "buffer length < offset + size")) else sendPart o m f z
def SendChecked (o m f z : V) (w : World) (s : S) (y : R V) : Prop := ReadP m "nbytes" w s y fun nb s => LessI f 0 w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "offset is negative")), s)) ∧ (¬b = true → IntIs nb s y fun n s =>
  Below n f w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "buffer length < offset")), s)) ∧ (¬b = true → (z = .none → SubAt nb f w s y fun z s => SendPart o m f z w s y) ∧
    (¬z = .none → LessI z 0 w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "size is negative")), s)) ∧ (¬b = true → PlusAt "+" f z w s y fun e s => MoreI e n w s y fun b s =>
      (b = true → y = (.error (builtinX "ValueError" [] (cs "buffer length < offset + size")), s)) ∧ (¬b = true → SendPart o m f z w s y)))))
theorem sendChecked_iff {o m f z w s y} : SendChecked o m f z w s y ↔ Gives (sendChecked o m f z) w s y := by unfold SendChecked sendChecked; cq <;> exact sendPart_iff
def sendBytes (a : BytesArgs) : L V := do
  let _ ← me a.self "_check_closed"; let _ ← me a.self "_check_writable"; let m ← fn "memoryview" [a.buf]
  if (← lift (moreI (← rd m "itemsize") 1)) = true then do let m ← me m "cast" [.str (cs "B")]; sendChecked a.self m (dflt a.offset (.int 0)) (dflt a.size .none) else sendChecked a.self m (dflt a.offset (.int 0)) (dflt a.size .none)
def SendBytesAt (a : BytesArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.offset (.int 0) f → ∀ z, Arg a.size .none z → MethK a.self "_check_closed" [] [] w s y fun _ s => MethK a.self "_check_writable" [] [] w s y fun _ s =>
  On (w.ask "memoryview" [a.buf] s) y fun m s => ReadP m "itemsize" w s y fun i s => MoreI i 1 w s y fun b s => (b = true → MethK m "cast" [.str (cs "B")] [] w s y fun m s => SendChecked a.self m f z w s y) ∧ (¬b = true → SendChecked a.self m f z w s y)
theorem sendBytes_iff {a w s y} : SendBytesAt a w s y ↔ Gives (sendBytes a) w s y := by unfold SendBytesAt sendBytes; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cq <;> exact sendChecked_iff
/-- a is self and obj. -/
def sendC (a : V × V) : L V := do
  let _ ← me a.1 "_check_closed"; let _ ← me a.1 "_check_writable"; let p ← rd a.1 "_send_bytes"; let b ← fn "_ForkingPickler.dumps" [a.2]; let _ ← app p [b]; return .none
def SendCAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_check_closed" [] [] w s y fun _ s => MethK a.1 "_check_writable" [] [] w s y fun _ s => ReadP a.1 "_send_bytes" w s y fun p s =>
  On (w.ask "_ForkingPickler.dumps" [a.2] s) y fun b s => Called p [b] [] w s y fun _ s => y = (.ok .none, s)
theorem sendC_iff {a w s y} : SendCAt a w s y ↔ Gives (sendC a) w s y := by unfold SendCAt sendC; cq
def recvEnd (o m : V) : L V := do
  let b ← me o "_recv_bytes" [m]
  if b = .none then do let _ ← me o "_bad_message_length"; fail (noAttrOf .none "getvalue") else do let v ← me b "getvalue"; return v
def RecvEnd (o m : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_recv_bytes" [m] [] w s y fun b s => (b = .none → MethK o "_bad_message_length" [] [] w s y fun _ s => y = (.error (noAttrOf .none "getvalue"), s)) ∧ (¬b = .none → MethK b "getvalue" [] [] w s y fun v s => y = (.ok v, s))
theorem recvEnd_iff {o m w s y} : RecvEnd o m w s y ↔ Gives (recvEnd o m) w s y := by unfold RecvEnd recvEnd; cq
/-- a is self and maxlength. -/
def recvBytes (a : V × Option V) : L V := do
  let _ ← me a.1 "_check_closed"; let _ ← me a.1 "_check_readable"
  if dflt a.2 .none = .none then recvEnd a.1 (dflt a.2 .none) else do if (← lift (lessI (dflt a.2 .none) 0)) = true then fail (builtinX "ValueError" [] (cs "negative maxlength")) else recvEnd a.1 (dflt a.2 .none)
def RecvBytesAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.2 .none m → MethK a.1 "_check_closed" [] [] w s y fun _ s => MethK a.1 "_check_readable" [] [] w s y fun _ s => (m = .none → RecvEnd a.1 m w s y) ∧
  (¬m = .none → LessI m 0 w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "negative maxlength")), s)) ∧ (¬b = true → RecvEnd a.1 m w s y))
theorem recvBytes_iff {a w s y} : RecvBytesAt a w s y ↔ Gives (recvBytes a) w s y := by unfold RecvBytesAt recvBytes; rw [one_iff fun _ => arg_iff]; cq <;> exact recvEnd_iff
/-- `raise BufferTooShort(v)` for bytes v -/
def tooShort (v : V) : L V := if (rawIn v).isSome = true then do let t ← lift (repA v); fail (builtinX "BufferTooShort" ["ProcessError"] t) else fail badShape
def TooShort (v : V) (w : World) (s : S) (y : R V) : Prop := ((rawIn v).isSome = true → RepW w y .whole v s fun t s => y = (.error (builtinX "BufferTooShort" ["ProcessError"] t), s)) ∧ (¬(rawIn v).isSome = true → y = (.error badShape, s))
theorem tooShort_iff {v w s y} : TooShort v w s y ↔ Gives (tooShort v) w s y := by unfold TooShort tooShort; cq
def divZeroX : X := builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")
/-- `v // i` for an int i: an object is asked; the quotient of a float is a float (Objects/floatobject.c:614-680). -/
def floorM (v : V) (i : Int) : M V := if isObj v = true then call "//" [v, .int i] else match kdOf v with
  | .num n => if i = 0 then raise divZeroX else return .int (n.fdiv i)
  | .flt x => if (F64.ofInt i).isInf = true then raise bigX else if i = 0 then raise divZeroX else return fltV (Binary64.float_div_mod x (F64.ofInt i)).1
  | _ => raise (noOpX "//" v (.int i))
def FloorAt {β : Type} (v : V) (i : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "//" [v, .int i] s) y K) ∧ (¬isObj v = true →
  (∀ n, kdOf v = .num n → (i = 0 → y = (.error (builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")), s)) ∧ (¬i = 0 → ∀ q r : Int, n = i * q + r → (0 ≤ r ∧ r < i ∨ i < r ∧ r ≤ 0) → K (.int q) s)) ∧
  (∀ x, kdOf v = .flt x → ((F64.ofInt i).isInf = true → y = (.error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float")), s)) ∧ (¬(F64.ofInt i).isInf = true →
    (i = 0 → y = (.error (builtinX "ZeroDivisionError" ["ArithmeticError"] (cs "division by zero")), s)) ∧ (¬i = 0 → K (fltV (Binary64.float_div_mod x (F64.ofInt i)).1) s))) ∧
  ((∀ n, kdOf v ≠ .num n) → (∀ x, kdOf v ≠ .flt x) → y = (.error (builtinX "TypeError" [] (cs "unsupported operand type(s) for //: '" ++ (kindName v ++ cs "' and 'int'"))), s)))
theorem quot_iff {n i q r : Int} (h : ¬i = 0) (e : n = i * q + r) (b : 0 ≤ r ∧ r < i ∨ i < r ∧ r ≤ 0) : q = n.fdiv i := by
  subst e; rw [Int.mul_comm, Int.add_comm, Int.add_mul_fdiv_right _ _ h]
  rcases b with ⟨a, b⟩ | ⟨a, b⟩
  · rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.ediv_eq_zero_of_lt a b]; omega
  · rw [← Int.neg_fdiv_neg, Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
theorem floor_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FloorAt v i w s y K ↔ y = Then (floorM v i w s) k := by
  unfold FloorAt floorM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  cases kdOf v with
  | num n =>
    refine Iff.trans ⟨fun g => g.1 n rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => (by cases e), fun m => absurd rfl (m n)⟩⟩ ?_
    dsimp only; by_cases q : i = 0
    · rw [if_pos q]; exact ⟨fun g => g.1 q, fun g => ⟨fun _ => g, fun m => absurd q m⟩⟩
    · rw [if_neg q]
      refine ⟨fun g => (h _ _).1 (g.2 q (n.fdiv i) (n.fmod i) (Int.mul_fdiv_add_fmod n i).symm ?_), fun g => ⟨fun m => absurd m q, fun _ a r e b => by rw [quot_iff q e b]; exact (h _ _).2 g⟩⟩
      rcases Int.lt_or_gt_of_ne q with m | m
      · have a := Int.fmod_nonneg_of_pos (-n) (b := -i) (by omega); have b := Int.fmod_lt_of_pos (-n) (b := -i) (by omega)
        rw [Int.neg_fmod_neg] at a b; exact .inr ⟨by omega, by omega⟩
      · exact .inl ⟨Int.fmod_nonneg_of_pos _ m, Int.fmod_lt_of_pos _ m⟩
  | flt x =>
    refine Iff.trans ⟨fun g => g.2.1 x rfl, fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e; exact g), fun _ m => absurd rfl (m x)⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
    rw [ite_run, then_ite]; exact if_iff Iff.rfl (h _ _)
  | _ => exact ⟨fun g => g.2.2 (fun _ e => by cases e) (fun _ e => by cases e), fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ => g⟩⟩
/-- What is received goes into m from offset f on; i is the size of an item and n their number. -/
def intoRest (o m : V) (i n : Int) (f : V) : L V := do
  if (← lift (lessI f 0)) = true then fail (builtinX "ValueError" [] (cs "negative offset")) else do
    if (← lift (moreI f (i * n))) = true then fail (builtinX "ValueError" [] (cs "offset too large")) else do
      let r ← me o "_recv_bytes"; let z ← me r "tell"
      if (← lift (below (i * n) (← lift (plusM "+" f z)))) = true then do let v ← me r "getvalue"; tooShort v else do
        let _ ← me r "seek" [.int 0]; let p ← rd r "readinto"; let a ← lift (floorM f i)
        let c ← lift (floorM (← lift (plusM "+" f z)) i); let b ← fn "[]" [m, V.list [cls "slice", a, c, .none]]; let _ ← app p [b]; return z
def IntoRest (o m : V) (i n : Int) (f : V) (w : World) (s : S) (y : R V) : Prop := LessI f 0 w s y fun b s => (b = true → y = (.error (builtinX "ValueError" [] (cs "negative offset")), s)) ∧ (¬b = true → MoreI f (i * n) w s y fun b s =>
  (b = true → y = (.error (builtinX "ValueError" [] (cs "offset too large")), s)) ∧ (¬b = true → MethK o "_recv_bytes" [] [] w s y fun r s => MethK r "tell" [] [] w s y fun z s => PlusAt "+" f z w s y fun e s => Below (i * n) e w s y fun b s =>
    (b = true → MethK r "getvalue" [] [] w s y fun v s => TooShort v w s y) ∧ (¬b = true → MethK r "seek" [.int 0] [] w s y fun _ s => ReadP r "readinto" w s y fun p s => FloorAt f i w s y fun a s =>
      PlusAt "+" f z w s y fun e s => FloorAt e i w s y fun c s =>
        On (w.ask "[]" [m, V.list [.meth (cs "slice"), a, c, .none]] s) y fun b s => Called p [b] [] w s y fun _ s => y = (.ok z, s))))
theorem intoRest_iff {o m i n f w s y} : IntoRest o m i n f w s y ↔ Gives (intoRest o m i n f) w s y := by
  unfold IntoRest intoRest; cq
  · exact tooShort_iff
  · refine step_iff (fun _ h => floor_iff h) fun _ _ => ?_
    cq
    refine step_iff (fun _ h => floor_iff h) fun _ _ => ?_
    cq
/-- a is self, buf and offset. -/
def recvInto (a : V × V × Option V) : L V := do
  let _ ← me a.1 "_check_closed"; let _ ← me a.1 "_check_readable"; let m ← fn "memoryview" [a.2.1]
  let v ← withL m (do let i ← lift (intL (← rd m "itemsize")); let n ← lift (lenZ m); intoRest a.1 m i n (dflt a.2.2 (.int 0)))
  return v
def RecvIntoAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2 (.int 0) f → MethK a.1 "_check_closed" [] [] w s y fun _ s => MethK a.1 "_check_readable" [] [] w s y fun _ s => On (w.ask "memoryview" [a.2.1] s) y fun m s =>
  WithL m (fun s (r : R V) => ReadP m "itemsize" w s r fun i s => IntIs i s r fun i s => LenZ m w s r fun n s => IntoRest a.1 m i n f w s r) w s y fun v s => y = (.ok v, s)
theorem recvInto_iff {a w s y} : RecvIntoAt a w s y ↔ Gives (recvInto a) w s y := by
  unfold RecvIntoAt recvInto; rw [one_iff fun _ => arg_iff]; cq
  exact gives_ret (withL_iff (fun _ _ => by cq; exact intoRest_iff) fun _ _ => gives_pure)
def recvC (o : V) : L V := do
  let _ ← me o "_check_closed"; let _ ← me o "_check_readable"; let b ← me o "_recv_bytes"; let g ← me b "getbuffer"; let v ← fn "_ForkingPickler.loads" [g]; return v
def RecvCAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_check_closed" [] [] w s y fun _ s => MethK o "_check_readable" [] [] w s y fun _ s => MethK o "_recv_bytes" [] [] w s y fun b s => MethK b "getbuffer" [] [] w s y fun g s =>
  On (w.ask "_ForkingPickler.loads" [g] s) y fun v s => y = (.ok v, s)
theorem recvC_iff {o w s y} : RecvCAt o w s y ↔ Gives (recvC o) w s y := by unfold RecvCAt recvC; cq
/-- a is self and timeout; without it 0.0. -/
def pollC (a : V × Option V) : L V := do let _ ← me a.1 "_check_closed"; let _ ← me a.1 "_check_readable"; let v ← me a.1 "_poll" [dflt a.2 (fltV (F64.ofInt 0))]; return v
def PollCAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 (fltV (F64.ofInt 0)) t → MethK a.1 "_check_closed" [] [] w s y fun _ s => MethK a.1 "_check_readable" [] [] w s y fun _ s => MethK a.1 "_poll" [t] [] w s y fun v s => y = (.ok v, s)
theorem pollC_iff {a w s y} : PollCAt a w s y ↔ Gives (pollC a) w s y := by unfold PollCAt pollC; rw [one_iff fun _ => arg_iff]; cq
/-- `return self` -/
def enterC (o : V) : L V := return o
def EnterCAt (o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok o, s)
theorem enterC_iff {o w s y} : EnterCAt o w s y ↔ Gives (enterC o) w s y := gives_pure
/-- a is self, exc_type, exc_value and exc_tb. -/
def exitC (a : V × V × V × V) : L V := do let _ ← me a.1 "close"; return .none
def ExitCAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "close" [] [] w s y fun _ s => y = (.ok .none, s)
theorem exitC_iff {a w s y} : ExitCAt a w s y ↔ Gives (exitC a) w s y := by unfold ExitCAt exitC; cq
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
