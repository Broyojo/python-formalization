import PyLean.TextLibs.Cx.Start
import PyLean.TextLibs.Pr.Proc

/-! Lib/asyncio/transports.py, CPython 3.15.2: the base classes and _FlowControlMixin, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### Small parts -/
/-- `4 * v` for a v that is no object: a number is computed, a text, bytes, a bytearray, a tuple and a list are repeated, and None and a dict have no `*` (Objects/abstract.c:1155-1190); s names a new list. -/
def fourV (v : V) (s : S) : Except X V := match kdOf v with
  | .num i => .ok (.int (4 * i))
  | .flt x => .ok (fltV (F64.mul (F64.ofInt 4) x))
  | .str t => .ok (.str (List.replicate 4 t).flatten)
  | .raw t => .ok (rawAs v (List.replicate 4 t).flatten)
  | .tup l => .ok (V.list (List.replicate 4 l).flatten)
  | .lst l => .ok (newV s 0 (V.list (List.replicate 4 l).flatten))
  | .other => .error (noOpX "*" (.int 4) v)
def fourM (v : V) : M V := if isObj v = true then call "*" [.int 4, v] else fun _ s => (fourV v s, s)
def FourV (v : V) (s : S) (r : Except X V) : Prop := (∀ i, kdOf v = .num i → r = .ok (.int (4 * i))) ∧ (∀ x, kdOf v = .flt x → r = .ok (fltV (F64.mul (F64.ofInt 4) x))) ∧ (∀ t, kdOf v = .str t → r = .ok (.str (t ++ (t ++ (t ++ t))))) ∧
  (∀ t, kdOf v = .raw t → r = .ok (.dict (V.list [.meth (kindName v), .str (t ++ (t ++ (t ++ t)))]))) ∧ (∀ l, kdOf v = .tup l → r = .ok (V.list (l ++ (l ++ (l ++ l))))) ∧ (∀ l, kdOf v = .lst l → r = .ok (newV s 0 (V.list (l ++ (l ++ (l ++ l)))))) ∧
  (kdOf v = .other → r = .error (typeX (cs "unsupported operand type(s) for *: 'int' and '" ++ (kindName v ++ cs "'"))))
theorem four_flat {α : Type} {l : List α} : (List.replicate 4 l).flatten = l ++ (l ++ (l ++ l)) := by simp [List.replicate]
theorem fourV_iff {v s r} : FourV v s r ↔ r = fourV v s := by
  have e : noOpX "*" (.int 4) v = typeX (cs "unsupported operand type(s) for *: 'int' and '" ++ (kindName v ++ cs "'")) := by
    unfold noOpX; congr 1
  unfold FourV fourV; rw [e]; cases kdOf v <;> simp [four_flat, rawAs]
/-- The result r of a computation without the outside, and then K -/
def Comes {β : Type} (P : Except X V → Prop) (s : S) (y : R β) (K : V → S → Prop) : Prop := ∀ r, P r → (∀ v, r = .ok v → K v s) ∧ ∀ e, r = .error e → y = (.error e, s)
theorem comes_iff {β : Type} {P : Except X V → Prop} {c : Except X V} {s : S} {y : R β} {K} {k : V → S → R β} (hP : ∀ r, P r ↔ r = c) (h : ∀ v s, K v s ↔ y = k v s) : Comes P s y K ↔ y = Then (c, s) k := by
  unfold Comes; rw [one_iff hP]; cases c with
  | ok v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ (h _ _)
  | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact g⟩⟩
def Four {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "*" [.int 4, v] s) y K) ∧ (¬isObj v = true → Comes (FourV v s) s y K)
theorem four_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Four v w s y K ↔ y = Then (fourM v w s) k := by
  unfold Four fourM; rw [ite_run, then_ite]; exact if_iff (on_iff h) (comes_iff (fun _ => fourV_iff) h)
/-- `v // 4`: an int goes down to the next int, a float by `_float_div_mod` (Objects/floatobject.c:614-650), and no other value but an object has a `//`. -/
def quarterV (v : V) : Except X V := match kdOf v with
  | .num i => .ok (.int (i.fdiv 4))
  | .flt x => .ok (fltV (PyLean.Binary64.float_div_mod x (F64.ofInt 4)).1)
  | _ => .error (noOpX "//" v (.int 4))
def quarterM (v : V) : M V := if isObj v = true then call "//" [v, .int 4] else fun _ s => (quarterV v, s)
def QuarterV (v : V) (r : Except X V) : Prop := (∀ i, kdOf v = .num i → ∀ q : Int, 4 * q ≤ i → i < 4 * q + 4 → r = .ok (.int q)) ∧ (∀ x, kdOf v = .flt x → r = .ok (fltV (PyLean.Binary64.float_div_mod x (F64.ofInt 4)).1)) ∧
  ((∀ i, kdOf v ≠ .num i) → (∀ x, kdOf v ≠ .flt x) → r = .error (typeX (cs "unsupported operand type(s) for //: '" ++ (kindName v ++ cs "' and 'int'"))))
theorem quarterV_iff {v r} : QuarterV v r ↔ r = quarterV v := by
  have e : noOpX "//" v (.int 4) = typeX (cs "unsupported operand type(s) for //: '" ++ (kindName v ++ cs "' and 'int'")) := by
    unfold noOpX; congr 1
  have d (i : Int) : i.fdiv 4 = i / 4 := Int.fdiv_eq_ediv_of_nonneg i (by decide)
  unfold QuarterV quarterV; rw [e]; cases kdOf v with
  | num i =>
    dsimp only; rw [d]; refine ⟨fun g => g.1 i rfl _ (by omega) (by omega), fun g => ⟨fun j h q a b => ?_, fun _ h => (by cases h), fun n => absurd rfl (n i)⟩⟩
    cases h; rw [g]; congr 2; omega
  | _ => simp
def Quarter {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "//" [v, .int 4] s) y K) ∧ (¬isObj v = true → Comes (QuarterV v) s y K)
theorem quarter_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Quarter v w s y K ↔ y = Then (quarterM v w s) k := by
  unfold Quarter quarterM; rw [ite_run, then_ite]; exact if_iff (on_iff h) (comes_iff (fun _ => quarterV_iff) h)
/-- Two tuples, two lists, or two of bytes and bytearray: they are compared by what is in them, which is outside of the law. -/
def bothHold (a b : V) : Bool := match kdOf a, kdOf b with | .tup _, .tup _ | .lst _, .lst _ | .raw _, .raw _ => true | _, _ => false
def leQ (a b : V) : Option Bool := leV a b
def geQ (a b : V) : Option Bool := leV b a
/-- `a op b`: an object on the left is asked for it, one on the right for the comparison that is turned round; numbers and texts are compared by f. -/
def ordM (op back : String) (f : V → V → Option Bool) (a b : V) : M V := if isObj a = true then call op [a, b] else if isObj b = true then call back [b, a] else match f a b with
  | some r => return .bool r
  | none => if bothHold a b = true then raise badShape else raise (typeX (cs ("'" ++ op ++ "' not supported between instances of '") ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'")))))
def OrdAt {β : Type} (op back : String) (P : V → V → Bool → Prop) (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true → On (w.ask op [a, b] s) y K) ∧ (¬isObj a = true → (isObj b = true → On (w.ask back [b, a] s) y K) ∧ (¬isObj b = true →
  (∀ r, P a b r → K (.bool r) s) ∧ ((¬∃ r, P a b r) → (bothHold a b = true → y = (.error badShape, s)) ∧
    (¬bothHold a b = true → y = (.error (typeX (cs ("'" ++ op ++ "' not supported between instances of '") ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))), s)))))
theorem ordM_iff {β : Type} {op back f a b w s} {P : V → V → Bool → Prop} {y : R β} {K} {k : V → S → R β} (hP : ∀ r, P a b r ↔ f a b = some r) (h : ∀ v s, K v s ↔ y = k v s) : OrdAt op back P a b w s y K ↔ y = Then (ordM op back f a b w s) k := by
  unfold OrdAt ordM; rw [ite_run, then_ite, ite_run, then_ite]; refine if_iff (on_iff h) (if_iff (on_iff h) ?_)
  cases q : f a b with
  | none =>
    refine Iff.trans ⟨fun g => g.2 fun ⟨r, e⟩ => (by rw [hP, q] at e; cases e), fun g => ⟨fun r e => (by rw [hP, q] at e; cases e), fun _ => g⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl Iff.rfl
  | some r => exact Iff.trans ⟨fun g => g.1 r ((hP r).2 q), fun g => ⟨fun _ e => (by rw [hP, q] at e; cases e; exact g), fun n => absurd ⟨r, (hP r).2 q⟩ n⟩⟩ (h _ _)
/-- `a >= b` and `a <= b` -/
def geM (a b : V) : M V := ordM ">=" "<=" geQ a b
def GeM {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := OrdAt ">=" "<=" (fun a b r => LeIs b a r) a b w s y K
theorem geM_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GeM a b w s y K ↔ y = Then (geM a b w s) k := ordM_iff (fun _ => leIs_iff) h
def loM (a b : V) : M V := ordM "<=" ">=" leQ a b
def LoM {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := OrdAt "<=" ">=" LeIs a b w s y K
theorem loM_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LoM a b w s y K ↔ y = Then (loM a b w s) k := ordM_iff (fun _ => leIs_iff) h
/-- `d.get(a, b)`: a dict is searched, for a key that is the same as a; an object is asked; no other value has a get. -/
def getM (d a b : V) : M V := match pairsIn d with
  | some l => (match Cx.noHash a with
    | some t => raise (typeX (cs "cannot use '" ++ (kindName a ++ (cs "' as a dict key (unhashable type: '" ++ (t ++ cs "')")))))
    | none => match l.find? fun p => keyEq p.1 a with | some p => return p.2 | none => return b)
  | none => if isObj d = true then methK d "get" [a, b] [] else raise (builtinX "AttributeError" [] (cs "'" ++ (kindName d ++ cs "' object has no attribute 'get'")))
def GetAt {β : Type} (d a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, pairsIn d = some l → (∀ t, Cx.noHash a = some t → y = (.error (typeX (cs "cannot use '" ++ (kindName a ++ (cs "' as a dict key (unhashable type: '" ++ (t ++ cs "')"))))), s)) ∧
    (Cx.noHash a = none → FirstIn (fun p : V × V => keyEq p.1 a) l (fun p => K p.2 s) (K b s))) ∧
  (pairsIn d = none → (isObj d = true → MethK d "get" [a, b] [] w s y K) ∧ (¬isObj d = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName d ++ cs "' object has no attribute 'get'"))), s)))
theorem getM_iff {β : Type} {d a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GetAt d a b w s y K ↔ y = Then (getM d a b w s) k := by
  unfold GetAt getM; rw [opt_two]; cases pairsIn d with
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff (methK_iff' h) Iff.rfl
  | some l =>
    dsimp only; rw [opt_two]; cases Cx.noHash a with
    | some t => exact Iff.rfl
    | none => dsimp only; rw [firstIn_iff]; cases l.find? fun p => keyEq p.1 a with | some p => exact h _ _ | none => exact h _ _
/-- The bytes in the members for b''.join; i counts those before; n names the type of an object, which is asked for its buffer: whatever that raises is a TypeError with this name. -/
def noBufX (i : Nat) (t : T) : X := typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (cut80 t ++ cs " found"))))
def bufsM (n : V → T) : Nat → List V → M (List T)
  | _, [] => return []
  | i, v :: l => match rawIn v with
    | some t => do let r ← bufsM n (i + 1) l; return t :: r
    | none => if isObj v = true then do
        let b ← tryX (call "buffer" [v]) ["BaseException"] fun _ => raise (noBufX i (n v))
        match rawIn b with | some t => do let r ← bufsM n (i + 1) l; return t :: r | none => raise badShape
      else raise (noBufX i (kindName v))
def Bufs {β : Type} (n : V → T) (w : World) (y : R β) : Nat → List V → S → (List T → S → Prop) → Prop
  | _, [], s, K => K [] s
  | i, v :: l, s, K => (∀ t, rawIn v = some t → Bufs n w y (i + 1) l s fun r s => K (t :: r) s) ∧ (rawIn v = none →
    (isObj v = true → Attempt (fun r => On (w.ask "buffer" [v] s) r fun b s => r = (.ok b, s)) ["BaseException"] y (fun _ s => y = (.error (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (cut80 (n v) ++ cs " found"))))), s)) fun b s =>
      (∀ t, rawIn b = some t → Bufs n w y (i + 1) l s fun r s => K (t :: r) s) ∧ (rawIn b = none → y = (.error badShape, s))) ∧
    (¬isObj v = true → y = (.error (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (cut80 (kindName v) ++ cs " found"))))), s)))
theorem bufs_iff {β : Type} {n : V → T} {w} {y : R β} : ∀ {l i s K} {k : List T → S → R β}, (∀ t s, K t s ↔ y = k t s) → (Bufs n w y i l s K ↔ y = Then (bufsM n i l w s) k)
  | [], _, _, _, _, h => h _ _
  | v :: l, i, s, K, k, h => by
    unfold Bufs bufsM; rw [opt_two]; cases rawIn v with
    | some t => dsimp only; rw [bind_run, then_then]; exact bufs_iff fun _ _ => h _ _
    | none =>
      dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ Iff.rfl
      rw [bind_run, then_then, try_run, then_else]
      refine attempt_iff (fun r => (on_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure]; rfl)) (fun _ _ => Iff.rfl) fun b s => ?_
      simp only [then_ok]; rw [opt_two]; cases rawIn b with
      | none => exact Iff.rfl
      | some t => dsimp only; rw [bind_run, then_then]; exact bufs_iff fun _ _ => h _ _
/-- The list for `b''.join(v)`: the members one after the other. A TypeError of iter() gets another text, one of a member goes on. -/
def joinL (v : V) : L (List V) := do
  match ← tryL (lift (srcM v)) ["TypeError"] with | .inl _ => fail (builtinX "TypeError" [] (cs "can only join an iterable")) | .inr q => loop (forTurn fun l x => return l ++ [x]) (q, [])
def JoinL (v : V) (w : World) (s : S) (y : R (List V)) : Prop := Caught (fun r : R Src => Source v w s r fun q s => r = (.ok q, s)) ["TypeError"] y (fun _ s => y = (.error (builtinX "TypeError" [] (cs "can only join an iterable")), s))
  fun q s => Runs (ForTurn (fun l x s r => r = (.ok (l ++ [x]), s)) w) (q, []) s y
theorem joinL_iff {v w s y} : JoinL v w s y ↔ Gives (joinL v) w s y := by
  unfold JoinL joinL; exact caught_iff (fun _ => last_iff (source_iff fun _ _ => Iff.rfl)) (fun _ _ => gives_raise) fun _ _ => by dsimp only; exact gives_loop (forTurn_iff (b := fun l x => return l ++ [x]) fun _ _ _ _ => gives_pure)

/-! ### The bodies that are `raise NotImplementedError` -/
def notImplX : X := builtinX "NotImplementedError" ["RuntimeError"] []
/-- y is a NotImplementedError without a text, and nothing has been asked or changed. -/
def NotImplAt {α : Type} (_ : α) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "NotImplementedError" ["RuntimeError"] []), s)
/-- BaseTransport (:23-43) -/
def isClosing (_self : V) : L V := fail notImplX
def closeT (_self : V) : L V := fail notImplX
def setProtocol (_self_protocol : V × V) : L V := fail notImplX
def getProtocol (_self : V) : L V := fail notImplX
/-- ReadTransport (:51-69) -/
def isReading (_self : V) : L V := fail notImplX
def pauseReading (_self : V) : L V := fail notImplX
def resumeReading (_self : V) : L V := fail notImplX
/-- WriteTransport (:77-145) without writelines -/
def setLimitsW (_self_high_low : V × Option V × Option V) : L V := fail notImplX
def bufferSizeW (_self : V) : L V := fail notImplX
def getLimitsW (_self : V) : L V := fail notImplX
def writeW (_self_data : V × V) : L V := fail notImplX
def writeEof (_self : V) : L V := fail notImplX
def canWriteEof (_self : V) : L V := fail notImplX
def abortW (_self : V) : L V := fail notImplX
/-- DatagramTransport (:177-196) -/
def sendtoD (_self_data_addr : V × V × Option V) : L V := fail notImplX
def abortD (_self : V) : L V := fail notImplX
/-- SubprocessTransport (:203-250) -/
def getPid (_self : V) : L V := fail notImplX
def getReturncode (_self : V) : L V := fail notImplX
def getPipe (_self_fd : V × V) : L V := fail notImplX
def sendSignal (_self_signal : V × V) : L V := fail notImplX
def terminateS (_self : V) : L V := fail notImplX
def killS (_self : V) : L V := fail notImplX
/-- _FlowControlMixin.get_write_buffer_size() (:336-337) -/
def bufferSizeF (_self : V) : L V := fail notImplX

/-! ### BaseTransport.__init__, get_extra_info and WriteTransport.writelines (:14-21, 116-123) -/
/-- a is self and extra. -/
def transInit (a : V × Option V) : L V := do
  if dflt a.2 .none = .none then do let d ← lift newD; let _ ← sets a.1 "_extra" d; return .none
  else do let _ ← sets a.1 "_extra" (dflt a.2 .none); return .none
def TransInitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.2 .none x → (x = .none → NewD s y fun d s => Put a.1 "_extra" d w s y fun s => y = (.ok .none, s)) ∧ (¬x = .none → Put a.1 "_extra" x w s y fun s => y = (.ok .none, s))
theorem transInit_iff {a w s y} : TransInitAt a w s y ↔ Gives (transInit a) w s y := by unfold TransInitAt transInit; rw [one_iff fun _ => arg_iff]; pk
/-- a is self, name and default. -/
def getExtra (a : V × V × Option V) : L V := do let d ← rd a.1 "_extra"; let v ← lift (getM d a.2.1 (dflt a.2.2 .none)); return v
def GetExtraAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Arg a.2.2 .none x → ReadP a.1 "_extra" w s y fun d s => GetAt d a.2.1 x w s y fun v s => y = (.ok v, s)
theorem getExtra_iff {a w s y} : GetExtraAt a w s y ↔ Gives (getExtra a) w s y := by
  unfold GetExtraAt getExtra; rw [one_iff fun _ => arg_iff]; refine step_iff (fun _ h => readP_iff h) fun _ _ => ?_; exact last_iff (getM_iff fun _ _ => Iff.rfl)
/-- The arguments of writelines(): self and list_of_data -/
structure LinesArgs where
  self : V
  data : V
  /-- The names of the types of the objects -/
  name : V → T
def writeLines (a : LinesArgs) : L V := do let l ← joinL a.data; let t ← lift (bufsM a.name 0 l); let _ ← me a.self "write" [bytesV t.flatten]; return .none
def WriteLinesAt (a : LinesArgs) (w : World) (s : S) (y : R V) : Prop := Behind (JoinL a.data w s) y fun l s => Bufs a.name w y 0 l s fun t s => MethK a.self "write" [bytesV t.flatten] [] w s y fun _ s => y = (.ok .none, s)
theorem writeLines_iff {a w s y} : WriteLinesAt a w s y ↔ Gives (writeLines a) w s y := by unfold WriteLinesAt writeLines; refine behind_iff (fun _ => joinL_iff) fun _ _ => step_iff (fun _ h => bufs_iff h) fun _ _ => ?_; pk

/-! ### _FlowControlMixin (:272-334) -/
/-- super().__init__() is that of BaseTransport. a is self, extra and loop. -/
def flowInit (a : V × Option V × Option V) : L V := do
  let _ ← transInit (a.1, a.2.1)
  if dflt a.2.2 .none = .none then fail (builtinX "AssertionError" [] []) else do
    let _ ← sets a.1 "_loop" (dflt a.2.2 .none); let _ ← sets a.1 "_protocol_paused" (.bool false); let _ ← me a.1 "_set_write_buffer_limits"; return .none
def FlowInitAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ l, Arg a.2.2 .none l → Behind (TransInitAt (a.1, a.2.1) w s) y fun _ s => (l = .none → y = (.error (builtinX "AssertionError" [] []), s)) ∧
  (¬l = .none → Put a.1 "_loop" l w s y fun s => Put a.1 "_protocol_paused" (.bool false) w s y fun s => MethK a.1 "_set_write_buffer_limits" [] [] w s y fun _ s => y = (.ok .none, s))
theorem flowInit_iff {a w s y} : FlowInitAt a w s y ↔ Gives (flowInit a) w s y := by unfold FlowInitAt flowInit; rw [one_iff fun _ => arg_iff]; refine behind_iff (fun _ => transInit_iff) fun _ _ => ?_; pk
/-- The dict for the handler of the loop -/
def tellDict (n : String) (e : X) (o p : V) : V := .dict (V.list [V.list [.str (cs "message"), .str (cs ("protocol." ++ n ++ "() failed"))], V.list [.str (cs "exception"), excObj e], V.list [.str (cs "transport"), o], V.list [.str (cs "protocol"), p]])
/-- `self._protocol.n()`, with what is done with its exceptions: SystemExit and KeyboardInterrupt go on, of another one the loop is told. -/
def tellProto (n : String) (o : V) : L V := do
  match ← tryL (do let _ ← me (← rd o "_protocol") n; return V.none) ["BaseException"] with
  | .inr _ => return .none
  | .inl e => if e.is "SystemExit" = true ∨ e.is "KeyboardInterrupt" = true then fail e else do
    let f ← rd (← rd o "_loop") "call_exception_handler"; let p ← rd o "_protocol"; let d ← lift (newM 0 (tellDict n e o p)); let _ ← app f [d] (handling e); return .none
def TellProto (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => ReadP o "_protocol" w s r fun p s => MethK p n [] [] w s r fun _ s => r = (.ok .none, s)) ["BaseException"] y
  (fun e s => (e.is "SystemExit" = true ∨ e.is "KeyboardInterrupt" = true → y = (.error e, s)) ∧ (¬(e.is "SystemExit" = true ∨ e.is "KeyboardInterrupt" = true) → ReadP o "_loop" w s y fun l s => ReadP l "call_exception_handler" w s y fun f s => ReadP o "_protocol" w s y fun p s =>
    Called f [newV s 0 (.dict (V.list [V.list [.str (cs "message"), .str (cs ("protocol." ++ n ++ "() failed"))], V.list [.str (cs "exception"), excObj e], V.list [.str (cs "transport"), o], V.list [.str (cs "protocol"), p]]))] (handling e) w s y fun _ s => y = (.ok .none, s)))
  fun _ s => y = (.ok .none, s)
theorem newM_step {k : V → L V} {v : V} {w : World} {s y} {P : Prop} (h : P ↔ Gives (k (newV s 0 v)) w s y) : P ↔ Gives (lift (newM 0 v) >>= k) w s y :=
  h.trans (step_iff (m := newM 0 v) (K := fun d s => Gives (k d) w s y) (fun _ g => g _ _) fun _ _ => Iff.rfl)
theorem tellProto_iff {n o w s y} : TellProto n o w s y ↔ Gives (tellProto n o) w s y := by
  unfold TellProto tellProto; refine caught_iff (fun _ => by pk) (fun _ _ => gives_if gives_raise ?_) fun _ _ => gives_pure
  refine step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => newM_step ?_; pk
def pauseMaybe (o : V) : L V := do
  let z ← me o "get_write_buffer_size"; let h ← rd o "_high_water"
  if (← is (← lift (loM z h))) = true then return .none else do
    if (← is (← rd o "_protocol_paused")) = true then return .none else do let _ ← sets o "_protocol_paused" (.bool true); tellProto "pause_writing" o
def PauseMaybeAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "get_write_buffer_size" [] [] w s y fun z s => ReadP o "_high_water" w s y fun h s => LoM z h w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok .none, s)) ∧
  (¬b = true → ReadP o "_protocol_paused" w s y fun p s => Truth p w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → Put o "_protocol_paused" (.bool true) w s y fun s => TellProto "pause_writing" o w s y))
theorem pauseMaybe_iff {o w s y} : PauseMaybeAt o w s y ↔ Gives (pauseMaybe o) w s y := by
  unfold PauseMaybeAt pauseMaybe; pk; refine step_iff (fun _ h => loM_iff h) fun _ _ => ?_; pk; exact tellProto_iff
def resumeMaybe (o : V) : L V := do
  if (← is (← rd o "_protocol_paused")) = true then do
    let z ← me o "get_write_buffer_size"; let l ← rd o "_low_water"
    if (← is (← lift (loM z l))) = true then do let _ ← sets o "_protocol_paused" (.bool false); tellProto "resume_writing" o else return .none
  else return .none
def ResumeMaybeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_protocol_paused" w s y fun p s => Truth p w s y fun b s => (b = true → MethK o "get_write_buffer_size" [] [] w s y fun z s => ReadP o "_low_water" w s y fun l s => LoM z l w s y fun c s => Truth c w s y fun b s =>
  (b = true → Put o "_protocol_paused" (.bool false) w s y fun s => TellProto "resume_writing" o w s y) ∧ (¬b = true → y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))
theorem resumeMaybe_iff {o w s y} : ResumeMaybeAt o w s y ↔ Gives (resumeMaybe o) w s y := by
  unfold ResumeMaybeAt resumeMaybe; pk; refine step_iff (fun _ h => loM_iff h) fun _ _ => ?_; pk; exact tellProto_iff
def getLimits (o : V) : L V := do let l ← rd o "_low_water"; let h ← rd o "_high_water"; return V.list [l, h]
def GetLimitsAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_low_water" w s y fun l s => ReadP o "_high_water" w s y fun h s => y = (.ok (V.list [l, h]), s)
theorem getLimits_iff {o w s y} : GetLimitsAt o w s y ↔ Gives (getLimits o) w s y := by unfold GetLimitsAt getLimits; pk
/-- The ValueError, with the repr of both -/
def refuseLimits (h l : V) : L V := do let t ← lift (repA h); let u ← lift (repA l); fail (builtinX "ValueError" [] (cs "high (" ++ (t ++ (cs ") must be >= low (" ++ (u ++ cs ") must be >= 0")))))
def RefuseLimits (h l : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole h s fun t s => RepW w y .whole l s fun u s => y = (.error (builtinX "ValueError" [] (cs "high (" ++ (t ++ (cs ") must be >= low (" ++ (u ++ cs ") must be >= 0"))))), s)
theorem refuseLimits_iff {h l w s y} : RefuseLimits h l w s y ↔ Gives (refuseLimits h l) w s y := by unfold RefuseLimits refuseLimits; exact step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- `>= 0` in `if not high >= low >= 0: raise ...`, and the two attributes -/
def limitsZero (o h l : V) : L V := do if (← is (← lift (geM l (.int 0)))) = true then do let _ ← sets o "_high_water" h; let _ ← sets o "_low_water" l; return .none else refuseLimits h l
def LimitsZero (o h l : V) (w : World) (s : S) (y : R V) : Prop := GeM l (.int 0) w s y fun c s => Truth c w s y fun b s =>
  (b = true → Put o "_high_water" h w s y fun s => Put o "_low_water" l w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → RefuseLimits h l w s y)
theorem limitsZero_iff {o h l w s y} : LimitsZero o h l w s y ↔ Gives (limitsZero o h l) w s y := by
  unfold LimitsZero limitsZero; refine step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if ?_ refuseLimits_iff; pk
/-- `if not high >= low >= 0: raise ...` and what follows -/
def limitsEnd (o h l : V) : L V := do if (← is (← lift (geM h l))) = true then limitsZero o h l else refuseLimits h l
def LimitsEnd (o h l : V) (w : World) (s : S) (y : R V) : Prop := GeM h l w s y fun c s => Truth c w s y fun b s => (b = true → LimitsZero o h l w s y) ∧ (¬b = true → RefuseLimits h l w s y)
theorem limitsEnd_iff {o h l w s y} : LimitsEnd o h l w s y ↔ Gives (limitsEnd o h l) w s y := by
  unfold LimitsEnd limitsEnd; exact step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if limitsZero_iff refuseLimits_iff
/-- How many members a tuple or a list has, or how many bytes; none for another value -/
def heldLen (v : V) : Option Nat := match kdOf v with | .tup l | .lst l => some l.length | .raw t => some t.length | _ => none
/-- `high >= low` for a high that is 4 * low. Of two tuples, two lists or two bytes that have the same objects at each place that both have, the one with as many or more is >= the other (Objects/tupleobject.c:737-788, Objects/listobject.c:3458-3519). -/
def geFour (h l : V) : M V := match heldLen h, heldLen l with | some n, some m => return .bool (decide (m ≤ n)) | _, _ => geM h l
def GeFour {β : Type} (h l : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ n m, heldLen h = some n → heldLen l = some m → (m ≤ n → K (.bool true) s) ∧ (n < m → K (.bool false) s)) ∧ (heldLen h = none ∨ heldLen l = none → GeM h l w s y K)
theorem geFour_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GeFour a b w s y K ↔ y = Then (geFour a b w s) k := by
  unfold GeFour geFour; cases heldLen a with
  | none => exact Iff.trans ⟨fun g => g.2 (.inl rfl), fun g => ⟨fun _ _ e => (by cases e), fun _ => g⟩⟩ (geM_iff h)
  | some n => cases heldLen b with
    | none => exact Iff.trans ⟨fun g => g.2 (.inr rfl), fun g => ⟨fun _ _ _ e => (by cases e), fun _ => g⟩⟩ (geM_iff h)
    | some m =>
      dsimp only; rw [pure_run, then_ok, ← h]; by_cases p : m ≤ n
      · rw [decide_eq_true p]; exact ⟨fun g => (g.1 n m rfl rfl).1 p, fun g => ⟨fun _ _ e f => (by cases e; cases f; exact ⟨fun _ => g, fun q => by omega⟩), fun q => by rcases q with q | q <;> cases q⟩⟩
      · rw [decide_eq_false p]; exact ⟨fun g => (g.1 n m rfl rfl).2 (by omega), fun g => ⟨fun _ _ e f => (by cases e; cases f; exact ⟨fun q => absurd q p, fun _ => g⟩), fun q => by rcases q with q | q <;> cases q⟩⟩
/-- What follows `high = 4 * low` -/
def limitsFour (o h l : V) : L V := do if (← is (← lift (geFour h l))) = true then limitsZero o h l else refuseLimits h l
def LimitsFour (o h l : V) (w : World) (s : S) (y : R V) : Prop := GeFour h l w s y fun c s => Truth c w s y fun b s => (b = true → LimitsZero o h l w s y) ∧ (¬b = true → RefuseLimits h l w s y)
theorem limitsFour_iff {o h l w s y} : LimitsFour o h l w s y ↔ Gives (limitsFour o h l) w s y := by
  unfold LimitsFour limitsFour; exact step_iff (fun _ h => geFour_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if limitsZero_iff refuseLimits_iff
/-- `if low is None: low = high // 4` and what follows -/
def limitsLow (o h l : V) : L V := do if l = .none then do let l ← lift (quarterM h); limitsEnd o h l else limitsEnd o h l
def LimitsLow (o h l : V) (w : World) (s : S) (y : R V) : Prop := (l = .none → Quarter h w s y fun l s => LimitsEnd o h l w s y) ∧ (¬l = .none → LimitsEnd o h l w s y)
theorem limitsLow_iff {o h l w s y} : LimitsLow o h l w s y ↔ Gives (limitsLow o h l) w s y := by
  unfold LimitsLow limitsLow; exact gives_if (step_iff (fun _ h => quarter_iff h) fun _ _ => limitsEnd_iff) limitsEnd_iff
/-- _set_write_buffer_limits(); a is self, high and low. -/
def setLimits (a : V × Option V × Option V) : L V := do
  let h := dflt a.2.1 .none; let l := dflt a.2.2 .none
  if h = .none then do if l = .none then limitsLow a.1 (.int 65536) l else do let h ← lift (fourM l); limitsFour a.1 h l
  else limitsLow a.1 h l
def SetLimitsAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.2.1 .none h → ∀ l, Arg a.2.2 .none l →
  (h = .none → (l = .none → LimitsLow a.1 (.int 65536) l w s y) ∧ (¬l = .none → Four l w s y fun h s => LimitsFour a.1 h l w s y)) ∧ (¬h = .none → LimitsLow a.1 h l w s y)
theorem setLimits_iff {a w s y} : SetLimitsAt a w s y ↔ Gives (setLimits a) w s y := by
  unfold SetLimitsAt setLimits; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  exact gives_if (gives_if limitsLow_iff (step_iff (fun _ h => four_iff h) fun _ _ => limitsFour_iff)) limitsLow_iff
/-- set_write_buffer_limits() -/
def setLimitsF (a : V × Option V × Option V) : L V := do
  let _ ← me a.1 "_set_write_buffer_limits" [] [(cs "high", dflt a.2.1 .none), (cs "low", dflt a.2.2 .none)]; let _ ← me a.1 "_maybe_pause_protocol"; return .none
def SetLimitsFAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.2.1 .none h → ∀ l, Arg a.2.2 .none l →
  MethK a.1 "_set_write_buffer_limits" [] [(cs "high", h), (cs "low", l)] w s y fun _ s => MethK a.1 "_maybe_pause_protocol" [] [] w s y fun _ s => y = (.ok .none, s)
theorem setLimitsF_iff {a w s y} : SetLimitsFAt a w s y ↔ Gives (setLimitsF a) w s y := by unfold SetLimitsFAt setLimitsF; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; pk
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
