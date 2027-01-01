import PyLean.TextLibs.Aio.BeBind

/-! Lib/asyncio/trsock.py, CPython 3.15.2, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- `v == n` for a number n -/
def eqNum (v : V) (n : Int) : M V := if isObj v = true then call "==" [v, .int n] else return .bool (sameVal v (.int n))
def EqNum {β : Type} (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "==" [v, .int n] s) y K) ∧ (¬isObj v = true → (SameVal v (.int n) → K (.bool true) s) ∧ (¬SameVal v (.int n) → K (.bool false) s))
theorem eqNum_iff {β : Type} {v n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : EqNum v n w s y K ↔ y = Then (eqNum v n w s) k := by
  unfold EqNum eqNum; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [sameVal_iff, pure_run, then_ok]; cases sameVal v (.int n) with
  | true => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun n => absurd rfl n⟩⟩ (h _ _)
  | false => exact Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun n => (by cases n), fun _ => g⟩⟩ (h _ _)

/-! ### TransportSocket (:4-98) -/
/-- __init__(sock) (:15-16) -/
def tsInit (a : V × V) : L V := do let _ ← sets a.1 "_sock" a.2; return .none
def TsInit (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_sock" a.2 w s y fun s => y = (.ok (.none), s)
theorem tsInit_iff {a w s y} : TsInit a w s y ↔ Gives (tsInit a) w s y := by
  unfold TsInit tsInit; exact step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- The properties family, type and proto (:18-28): `return self._sock.n` -/
def tsRead (n : String) (o : V) : L V := do let k ← rd o "_sock"; rd k n >>= fun v => return v
def TsRead (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sock" w s y fun k s => ReadP k n w s y fun v s => y = (.ok (v), s)
theorem tsRead_iff {n o w s y} : TsRead n o w s y ↔ Gives (tsRead n o) w s y := by
  unfold TsRead tsRead; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- fileno(), dup(), get_inheritable(), getpeername(), getsockname() and getsockbyname() (:56-63, 76-83): `return self._sock.n()` -/
def tsAsk (n : String) (o : V) : L V := do let k ← rd o "_sock"; me k n [] [] >>= fun v => return v
def TsAsk (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_sock" w s y fun k s => MethK k n [] [] w s y fun v s => y = (.ok (v), s)
theorem tsAsk_iff {n o w s y} : TsAsk n o w s y ↔ Gives (tsAsk n o) w s y := by
  unfold TsAsk tsAsk; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- shutdown(how) (:65-68) -/
def tsShut (a : V × V) : L V := do let k ← rd a.1 "_sock"; let _ ← me k "shutdown" [a.2] []; return .none
def TsShut (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_sock" w s y fun k s => MethK k "shutdown" [a.2] [] w s y fun _ s => y = (.ok (.none), s)
theorem tsShut_iff {a w s y} : TsShut a w s y ↔ Gives (tsShut a) w s y := by
  unfold TsShut tsShut; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- self, *args and **kwargs -/
structure SockOpt where
  self : V
  args : List V
  kw : Names
/-- getsockopt(*args, **kwargs) (:70-71) -/
def tsGetOpt (a : SockOpt) : L V := do let k ← rd a.self "_sock"; me k "getsockopt" a.args a.kw >>= fun v => return v
def TsGetOpt (a : SockOpt) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_sock" w s y fun k s => MethK k "getsockopt" a.args a.kw w s y fun v s => y = (.ok (v), s)
theorem tsGetOpt_iff {a w s y} : TsGetOpt a w s y ↔ Gives (tsGetOpt a) w s y := by
  unfold TsGetOpt tsGetOpt; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- setsockopt(*args, **kwargs) (:73-74) -/
def tsSetOpt (a : SockOpt) : L V := do let k ← rd a.self "_sock"; let _ ← me k "setsockopt" a.args a.kw; return .none
def TsSetOpt (a : SockOpt) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "_sock" w s y fun k s => MethK k "setsockopt" a.args a.kw w s y fun _ s => y = (.ok (.none), s)
theorem tsSetOpt_iff {a w s y} : TsSetOpt a w s y ↔ Gives (tsSetOpt a) w s y := by
  unfold TsSetOpt tsSetOpt; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- __getstate__() (:53-54) -/
def tsState (_o : V) : L V := fail (typeX (cs "Cannot serialize asyncio.TransportSocket object"))
def TsState (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (typeX (cs "Cannot serialize asyncio.TransportSocket object")), s)
theorem tsState_iff {_o w s y} : TsState _o w s y ↔ Gives (tsState _o) w s y := by
  unfold TsState tsState; exact gives_raise
/-- gettimeout() (:91-92) -/
def tsGetTime (_o : V) : L V := return .int 0
def TsGetTime (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.int 0), s)
theorem tsGetTime_iff {_o w s y} : TsGetTime _o w s y ↔ Gives (tsGetTime _o) w s y := by
  unfold TsGetTime tsGetTime; exact gives_pure
/-- settimeout(value) (:85-89) -/
def tsSetTime (a : V × V) : L V := do let e ← lift (eqNum a.2 0); let b ← lift (truthM e); if b = true then return .none else fail (valueE "settimeout(): only 0 timeout is allowed on transport sockets")
def TsSetTime (a : V × V) (w : World) (s : S) (y : R V) : Prop := EqNum a.2 0 w s y fun e s => Truth e w s y fun b s => (b = true → y = (.ok (.none), s)) ∧ (¬b = true → y = (.error (valueE "settimeout(): only 0 timeout is allowed on transport sockets"), s))
theorem tsSetTime_iff {a w s y} : TsSetTime a w s y ↔ Gives (tsSetTime a) w s y := by
  unfold TsSetTime tsSetTime; exact step_iff (fun _ h => eqNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_raise)
/-- setblocking(flag) (:94-98) -/
def tsBlock (a : V × V) : L V := do let b ← lift (truthM a.2); if b = true then fail (valueE "setblocking(): transport sockets cannot be blocking") else return .none
def TsBlock (a : V × V) (w : World) (s : S) (y : R V) : Prop := Truth a.2 w s y fun b s => (b = true → y = (.error (valueE "setblocking(): transport sockets cannot be blocking"), s)) ∧ (¬b = true → y = (.ok (.none), s))
theorem tsBlock_iff {a w s y} : TsBlock a w s y ↔ Gives (tsBlock a) w s y := by
  unfold TsBlock tsBlock; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (gives_pure)
/-- One address in the repr (:38-49): z, and behind it t and the address that self.n() gives, when it is true. With an OSError of any of these steps z stays as it is. -/
def tsAddr (n t : String) (o : V) (z : T) : L T := do match ← tryL (α := T) (do let a ← me o n [] []; let b ← lift (truthM a); if b = true then do let r ← lift (fmtA a); return z ++ (cs t ++ r) else return z) ["OSError"] with | .inl _e => (return z) | .inr r => (return r)
def TsAddr (n t : String) (o : V) (z : T) (w : World) (s : S) (y : R T) : Prop := Caught (fun z' : R T => MethK o n [] [] w s z' fun a s => Truth a w s z' fun b s => (b = true → FmtA a w s z' fun r s => z' = (.ok (z ++ (cs t ++ r)), s)) ∧ (¬b = true → z' = (.ok (z), s))) ["OSError"] y (fun _e s => y = (.ok (z), s)) (fun r s => y = (.ok (r), s))
theorem tsAddr_iff {n t o z w s y} : TsAddr n t o z w s y ↔ Gives (tsAddr n t o z) w s y := by
  unfold TsAddr tsAddr; exact caught_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure) (gives_pure)) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- __repr__() (:30-51) -/
def tsRepr (o : V) : L V := do let n ← me o "fileno" [] []; let a ← lift (fmtA n); let f ← rd o "family"; let b ← lift (strA f); let t ← rd o "type"; let c ← lift (strA t); let p ← rd o "proto"; let d ← lift (fmtA p); let n ← me o "fileno" [] []; let q ← lift (neNum n (-1)); let q ← lift (truthM q); if q = true then do let z ← tsAddr "getsockname" ", laddr=" o (cs "<asyncio.TransportSocket fd=" ++ (a ++ (cs ", family=" ++ (b ++ (cs ", type=" ++ (c ++ (cs ", proto=" ++ d))))))); let z ← tsAddr "getpeername" ", raddr=" o z; return .str (z ++ cs ">") else return .str (cs "<asyncio.TransportSocket fd=" ++ (a ++ (cs ", family=" ++ (b ++ (cs ", type=" ++ (c ++ (cs ", proto=" ++ (d ++ cs ">"))))))))
def TsRepr (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "fileno" [] [] w s y fun n s => FmtA n w s y fun a s => ReadP o "family" w s y fun f s => StrA f w s y fun b s => ReadP o "type" w s y fun t s => StrA t w s y fun c s => ReadP o "proto" w s y fun p s => FmtA p w s y fun d s => MethK o "fileno" [] [] w s y fun n s => NeNum n (-1) w s y fun q s => Truth q w s y fun q s => (q = true → Behind (TsAddr "getsockname" ", laddr=" o (cs "<asyncio.TransportSocket fd=" ++ (a ++ (cs ", family=" ++ (b ++ (cs ", type=" ++ (c ++ (cs ", proto=" ++ d))))))) w s) y fun z s => Behind (TsAddr "getpeername" ", raddr=" o z w s) y fun z s => y = (.ok (.str (z ++ cs ">")), s)) ∧ (¬q = true → y = (.ok (.str (cs "<asyncio.TransportSocket fd=" ++ (a ++ (cs ", family=" ++ (b ++ (cs ", type=" ++ (c ++ (cs ", proto=" ++ (d ++ cs ">"))))))))), s))
theorem tsRepr_iff {o w s y} : TsRepr o w s y ↔ Gives (tsRepr o) w s y := by
  unfold TsRepr tsRepr; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neNum_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => tsAddr_iff) fun _ _ => behind_iff (fun _ => tsAddr_iff) fun _ _ => gives_pure) (gives_pure)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

