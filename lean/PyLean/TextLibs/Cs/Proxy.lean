import PyLean.TextLibs.Cs.Manager

/-! Lib/multiprocessing/managers.py:756-1010: BaseProxy, RebuildProxy, MakeProxyType and AutoProxy -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-- `v[-1]` -/
def lastM (v : V) : M V := match kdOf v with
  | .tup l => (match l.getLast? with | some x => return x | none => raise (noItemX "tuple")) | .lst l => (match l.getLast? with | some x => return x | none => raise (noItemX "list")) | _ => itemGet v (.int (-1))
def LastAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ l, kdOf v = .tup l → (∀ p x, l = p ++ [x] → K x s) ∧ (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")), s))) ∧
  (∀ l, kdOf v = .lst l → (∀ p x, l = p ++ [x] → K x s) ∧ (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ∧
  ((∀ l, kdOf v ≠ .tup l) → (∀ l, kdOf v ≠ .lst l) → ItemGet v (.int (-1)) w s y K)
theorem lastOpt {β : Type} {l : List V} {e : X} {w : World} {s} {y : R β} {K : V → S → Prop} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ((∀ p x, l = p ++ [x] → K x s) ∧ (l = [] → y = (.error e, s))) ↔ y = Then ((match l.getLast? with | some x => return x | none => raise e : M V) w s) k := by
  rcases List.eq_nil_or_concat l with rfl | ⟨p, x, rfl⟩
  · exact ⟨fun g => g.2 rfl, fun g => ⟨fun p x e => (by simp at e), fun _ => g⟩⟩
  · rw [List.concat_eq_append, List.getLast?_concat]
    exact Iff.trans ⟨fun g => g.1 p x rfl, fun g => ⟨fun p' x' e => (by have := (List.append_inj' e rfl).2; injection this with this; exact this ▸ g), fun e => by simp at e⟩⟩ (h _ _)
theorem lastM_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LastAt v w s y K ↔ y = Then (lastM v w s) k := by
  unfold LastAt lastM; cases kdOf v with
  | tup l => exact Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => (by cases e), fun n => absurd rfl (n l)⟩⟩ (lastOpt h)
  | lst l => exact Iff.trans ⟨fun g => g.2.1 l rfl, fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e; exact g), fun _ n => absurd rfl (n l)⟩⟩ (lastOpt h)
  | _ => exact Iff.trans ⟨fun g => g.2.2 (fun _ e => by cases e) (fun _ e => by cases e), fun g => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ => g⟩⟩ (itemGet_iff h)
/-- `raise v`: v is an exception, or it is none -/
def raiseO (v : V) : L V := match asX v with | some e => fail e | none => fail (typeX (cs "exceptions must derive from BaseException"))
def RaiseO (v : V) (s : S) (y : R V) : Prop := (∀ e, asX v = some e → y = (.error e, s)) ∧ (asX v = none → y = (.error (builtinX "TypeError" [] (cs "exceptions must derive from BaseException")), s))
theorem raiseO_iff {v} {w : World} {s y} : RaiseO v s y ↔ Gives (raiseO v) w s y := by
  unfold RaiseO raiseO; cases asX v with
  | some e => exact Iff.trans ⟨fun g => g.1 e rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun q => by cases q⟩⟩ gives_raise
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨fun _ q => (by cases q), fun _ => g⟩⟩ gives_raise
/-- How many calls there were until now: this names a dict that is made here and gets its members later (as newV does). -/
def nowM : M Nat := fun _ s => (.ok s.log.length, s)
def NowAt {β : Type} (s : S) (_ : R β) (K : Nat → S → Prop) : Prop := K s.log.length s
theorem nowM_iff {β : Type} {w : World} {s} {y : R β} {K} {k : Nat → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NowAt s y K ↔ y = Then (nowM w s) k := h _ _
/-- The dict that was made when there were n calls, with these members -/
def dictAt (n : Nat) (k : Names) : V := .dict (V.list [.int n, .int 0, .dict (V.list (k.map fun p => V.list [.str p.1, p.2]))])
/-- `'...%s...' % v`: what stands in the place of `%s`, when v may be a tuple -/
def pctS (v : V) : M T := match kdOf v with
  | .tup [] => raise noArgsX | .tup (a :: l) => do let t ← strA a; if l = [] then return t else raise (manyArgsX (l.length + 1)) | _ => strA v
def PctS {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := (kdOf v = .tup [] → y = (.error (builtinX "TypeError" [] (cs "not enough arguments for format string (got 0)")), s)) ∧
  (∀ a l, kdOf v = .tup (a :: l) → StrA a w s y fun t s => (l = [] → K t s) ∧ (¬l = [] → y = (.error (builtinX "TypeError" [] (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num (l.length + 1) ++ cs ")"))), s))) ∧
  ((∀ l, kdOf v ≠ .tup l) → StrA v w s y K)
theorem pctS_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : PctS v w s y K ↔ y = Then (pctS v w s) k := by
  unfold PctS pctS; cases kdOf v with
  | tup l => cases l with
    | nil => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ _ e => (by cases e), fun n => absurd rfl (n [])⟩⟩
    | cons a l =>
      refine Iff.trans ⟨fun g => g.2.1 a l rfl, fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact g), fun n => absurd rfl (n _)⟩⟩ ?_
      dsimp only; rw [bind_run, then_then]; exact strA_iff fun _ _ => by rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
  | _ => exact Iff.trans ⟨fun g => g.2.2 fun _ e => (by cases e), fun g => ⟨fun e => (by cases e), fun _ _ e => (by cases e), fun _ => g⟩⟩ (strA_iff h)
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible exact raiseO_iff
  | with_reducible refine step_iff (fun _ h => lastM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => nowM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => pctS_iff h) fun _ _ => ?_)
abbrev baseP : V := cls "BaseProxy"

structure ProxyInit where
  self : V
  token : V
  serializer : V
  manager : Option V := none
  authkey : Option V := none
  exposed : Option V := none
  incref : Option V := none
  owned : Option V := none

/-- tls_serials (:769-772): the thread-local object and the set for the address of the token t, which all proxies for this address share -/
def pairOf (t : V) : L V := do let d ← rd baseP "_address_to_local"; let f ← rd d "get"; let a ← rd t "address"; let v ← app f [a, .none] []; if v = .none then do let x ← fn "util.ForkAwareLocal" [] []; let z ← fn "ProcessLocalSet" [] []; let d ← rd baseP "_address_to_local"; let a ← rd t "address"; let _ ← lift (itemSet d a (V.list [x, z])); return (V.list [x, z]) else return v
def PairOfAt (t : V) (w : World) (s : S) (y : R V) : Prop := ReadP baseP "_address_to_local" w s y fun d s => ReadP d "get" w s y fun f s => ReadP t "address" w s y fun a s => Called f [a, .none] [] w s y fun v s => (v = .none → On (w.ask "util.ForkAwareLocal" [] s []) y fun x s => On (w.ask "ProcessLocalSet" [] s []) y fun z s => ReadP baseP "_address_to_local" w s y fun d s => ReadP t "address" w s y fun a s => ItemSet d a (V.list [x, z]) w s y fun s => y = (.ok (V.list [x, z]), s)) ∧ (¬(v = .none) → y = (.ok v, s))
theorem pairOf_iff {t w s y} : PairOfAt t w s y ↔ Gives (pairOf t) w s y := by unfold PairOfAt pairOf; cz

/-- The end of __init__ (:805-808); r is incref. -/
def proxyLast (o r : V) : L V := do if (← is r) = true then do let _ ← me o "_incref" [] []; let f ← rd baseP "_after_fork"; let _ ← fn "util.register_after_fork" [o, f] []; return V.none else do let f ← rd baseP "_after_fork"; let _ ← fn "util.register_after_fork" [o, f] []; return V.none
def ProxyLastAt (o r : V) (w : World) (s : S) (y : R V) : Prop := Truth r w s y fun b0 s => (b0 = true → MethK o "_incref" [] [] w s y fun _ s => ReadP baseP "_after_fork" w s y fun f s => On (w.ask "util.register_after_fork" [o, f] s []) y fun _ s => y = (.ok V.none, s)) ∧ (¬b0 = true → ReadP baseP "_after_fork" w s y fun f s => On (w.ask "util.register_after_fork" [o, f] s []) y fun _ s => y = (.ok V.none, s))
theorem proxyLast_iff {o r w s y} : ProxyLastAt o r w s y ↔ Gives (proxyLast o r) w s y := by unfold ProxyLastAt proxyLast; cz

/-- The key (:798-803), and what follows; k is authkey. -/
def proxyKey (o k r : V) : L V := do if k = .none then do let m ← rd o "_manager"; if m = .none then do let p ← fn "process.current_process" [] []; let k ← rd p "authkey"; let _ ← sets o "_authkey" k; proxyLast o r else do let m ← rd o "_manager"; let k ← rd m "_authkey"; let _ ← sets o "_authkey" k; proxyLast o r else do let k ← fn "process.AuthenticationString" [k] []; let _ ← sets o "_authkey" k; proxyLast o r
def ProxyKeyAt (o k r : V) (w : World) (s : S) (y : R V) : Prop := (k = .none → ReadP o "_manager" w s y fun m s => (m = .none → On (w.ask "process.current_process" [] s []) y fun p s => ReadP p "authkey" w s y fun k s => Put o "_authkey" k w s y fun s => ProxyLastAt o r w s y) ∧ (¬(m = .none) → ReadP o "_manager" w s y fun m s => ReadP m "_authkey" w s y fun k s => Put o "_authkey" k w s y fun s => ProxyLastAt o r w s y)) ∧ (¬(k = .none) → On (w.ask "process.AuthenticationString" [k] s []) y fun k s => Put o "_authkey" k w s y fun s => ProxyLastAt o r w s y)
theorem proxyKey_iff {o k r w s y} : ProxyKeyAt o k r w s y ↔ Gives (proxyKey o k r) w s y := by unfold ProxyKeyAt proxyKey; repeat' (first | cz1 | exact proxyLast_iff | refine behind_iff (fun _ => proxyLast_iff) fun _ _ => ?_)

/-- BaseProxy.__init__ (:766-808); the argument exposed is not looked at. -/
def proxyInit (a : ProxyInit) : L V := do let m := dflt a.manager .none; let k := dflt a.authkey .none; let r := dflt a.incref (.bool true); let z := dflt a.owned (.bool false); let u ← rd baseP "_mutex"; let p ← withL u (do let p ← pairOf a.token; let n ← rd baseP "_next_serial"; let _ ← sets a.self "_serial" n; let n ← rd baseP "_next_serial"; let n ← lift (plusM "+=" n (.int 1)); let _ ← sets baseP "_next_serial" n; return p); let x ← lift (elemM p 0); let _ ← sets a.self "_tls" x; let x ← lift (elemM p 1); let _ ← sets a.self "_all_serials" x; let _ ← sets a.self "_token" a.token; let t ← rd a.self "_token"; let i ← rd t "id"; let _ ← sets a.self "_id" i; let _ ← sets a.self "_manager" m; let _ ← sets a.self "_serializer" a.serializer; let l ← lift (itemGet (cls "listener_client") a.serializer); let c ← lift (elemM l 1); let _ ← sets a.self "_Client" c; let _ ← sets a.self "_owned_by_manager" z; proxyKey a.self k r
def ProxyInitAt (a : ProxyInit) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.manager .none m → ∀ k, Arg a.authkey .none k → ∀ r, Arg a.incref (.bool true) r → ∀ z, Arg a.owned (.bool false) z → ReadP baseP "_mutex" w s y fun u s => WithL u (fun s (z1 : R V) => Behind (PairOfAt a.token w s) z1 fun p s => ReadP baseP "_next_serial" w s z1 fun n s => Put a.self "_serial" n w s z1 fun s => ReadP baseP "_next_serial" w s z1 fun n s => PlusAt "+=" n (.int 1) w s z1 fun n s => Put baseP "_next_serial" n w s z1 fun s => z1 = (.ok p, s)) w s y fun p s => ElemAt p 0 w s y fun x s => Put a.self "_tls" x w s y fun s => ElemAt p 1 w s y fun x s => Put a.self "_all_serials" x w s y fun s => Put a.self "_token" a.token w s y fun s => ReadP a.self "_token" w s y fun t s => ReadP t "id" w s y fun i s => Put a.self "_id" i w s y fun s => Put a.self "_manager" m w s y fun s => Put a.self "_serializer" a.serializer w s y fun s => ItemGet (cls "listener_client") a.serializer w s y fun l s => ElemAt l 1 w s y fun c s => Put a.self "_Client" c w s y fun s => Put a.self "_owned_by_manager" z w s y fun s => ProxyKeyAt a.self k r w s y
theorem proxyInit_iff {a w s y} : ProxyInitAt a w s y ↔ Gives (proxyInit a) w s y := by unfold ProxyInitAt proxyInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact pairOf_iff | exact proxyKey_iff | refine behind_iff (fun _ => pairOf_iff) fun _ _ => ?_ | refine behind_iff (fun _ => proxyKey_iff) fun _ _ => ?_)

/-- The connection (:815-817); n is the name. -/
def connectEnd (o n : V) : L V := do let f ← rd o "_Client"; let t ← rd o "_token"; let a ← rd t "address"; let k ← rd o "_authkey"; let c ← app f [a] [(cs "authkey", k)]; let _ ← fn "dispatch" [c, .none, (.str (cs "accept_connection")), V.list [n]] []; let t ← rd o "_tls"; let _ ← sets t "connection" c; return V.none
def ConnectEndAt (o n : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_Client" w s y fun f s => ReadP o "_token" w s y fun t s => ReadP t "address" w s y fun a s => ReadP o "_authkey" w s y fun k s => Called f [a] [(cs "authkey", k)] w s y fun c s => On (w.ask "dispatch" [c, .none, (.str (cs "accept_connection")), V.list [n]] s []) y fun _ s => ReadP o "_tls" w s y fun t s => Put t "connection" c w s y fun s => y = (.ok V.none, s)
theorem connectEnd_iff {o n w s y} : ConnectEndAt o n w s y ↔ Gives (connectEnd o n) w s y := by unfold ConnectEndAt connectEnd; cz

/-- BaseProxy._connect (:810-817) -/
def connectP (o : V) : L V := do let _ ← fn "util.debug" [st "making connection to manager"] []; let p ← fn "process.current_process" [] []; let n ← rd p "name"; let t ← fn "threading.current_thread" [] []; let m ← rd t "name"; let b ← lift (Ut.neM m (.str (cs "MainThread"))); do if (← is b) = true then do let t ← fn "threading.current_thread" [] []; let m ← rd t "name"; let m ← lift (plusM "+" (.str (cs "|")) m); let n ← lift (plusM "+=" n m); connectEnd o n else connectEnd o n
def ConnectPAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "util.debug" [st "making connection to manager"] s []) y fun _ s => On (w.ask "process.current_process" [] s []) y fun p s => ReadP p "name" w s y fun n s => On (w.ask "threading.current_thread" [] s []) y fun t s => ReadP t "name" w s y fun m s => NotSame m (.str (cs "MainThread")) w s y fun b s => Truth b w s y fun b2 s => (b2 = true → On (w.ask "threading.current_thread" [] s []) y fun t s => ReadP t "name" w s y fun m s => PlusAt "+" (.str (cs "|")) m w s y fun m s => PlusAt "+=" n m w s y fun n s => ConnectEndAt o n w s y) ∧ (¬b2 = true → ConnectEndAt o n w s y)
theorem connectP_iff {o w s y} : ConnectPAt o w s y ↔ Gives (connectP o) w s y := by unfold ConnectPAt connectP; repeat' (first | cz1 | exact connectEnd_iff | refine behind_iff (fun _ => connectEnd_iff) fun _ _ => ?_)

/-- The connection of this thread (:823-829) -/
def connOf (o : V) : L V := do match ← tryL (do let t ← rd o "_tls"; let c ← rd t "connection"; return c) ["AttributeError"] with | .inl e => (do let t ← fn "threading.current_thread" [] (handling e); let n ← rd t "name"; let _ ← fn "util.debug" [st "thread %r does not own a connection", n] (handling e); let _ ← me o "_connect" [] (handling e); let t ← rd o "_tls"; let c ← rd t "connection"; return c) | .inr v => (return v)
def ConnOfAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z3 : R V => ReadP o "_tls" w s z3 fun t s => ReadP t "connection" w s z3 fun c s => z3 = (.ok c, s)) ["AttributeError"] y (fun e s => On (w.ask "threading.current_thread" [] s (handling e)) y fun t s => ReadP t "name" w s y fun n s => On (w.ask "util.debug" [st "thread %r does not own a connection", n] s (handling e)) y fun _ s => MethK o "_connect" [] (handling e) w s y fun _ s => ReadP o "_tls" w s y fun t s => ReadP t "connection" w s y fun c s => y = (.ok c, s)) fun v s => y = (.ok v, s)
theorem connOf_iff {o w s y} : ConnOfAt o w s y ↔ Gives (connOf o) w s y := by unfold ConnOfAt connOf; cz

/-- The answer '#PROXY' (:837-847); r is `(exposed, token)`. -/
def newProxy (o r : V) : L V := do let l ← unpackL 2 r; let m ← rd o "_manager"; let g ← rd m "_registry"; let i ← rd (l.getD 1 .none) "typeid"; let e ← lift (itemGet g i); let p ← lift (lastM e); let t ← rd o "_token"; let a ← rd t "address"; let _ ← sets (l.getD 1 .none) "address" a; let z ← rd o "_serializer"; let m ← rd o "_manager"; let k ← rd o "_authkey"; let p ← app p [l.getD 1 .none, z] [(cs "manager", m), (cs "authkey", k), (cs "exposed", l.getD 0 .none)]; let f ← rd o "_Client"; let a ← rd (l.getD 1 .none) "address"; let k ← rd o "_authkey"; let c ← app f [a] [(cs "authkey", k)]; let i ← rd (l.getD 1 .none) "id"; let _ ← fn "dispatch" [c, .none, (.str (cs "decref")), V.list [i]] []; return p
def NewProxyAt (o r : V) (w : World) (s : S) (y : R V) : Prop := Unpacks 2 r w s y fun l s => ReadP o "_manager" w s y fun m s => ReadP m "_registry" w s y fun g s => ReadP (l.getD 1 .none) "typeid" w s y fun i s => ItemGet g i w s y fun e s => LastAt e w s y fun p s => ReadP o "_token" w s y fun t s => ReadP t "address" w s y fun a s => Put (l.getD 1 .none) "address" a w s y fun s => ReadP o "_serializer" w s y fun z s => ReadP o "_manager" w s y fun m s => ReadP o "_authkey" w s y fun k s => Called p [l.getD 1 .none, z] [(cs "manager", m), (cs "authkey", k), (cs "exposed", l.getD 0 .none)] w s y fun p s => ReadP o "_Client" w s y fun f s => ReadP (l.getD 1 .none) "address" w s y fun a s => ReadP o "_authkey" w s y fun k s => Called f [a] [(cs "authkey", k)] w s y fun c s => ReadP (l.getD 1 .none) "id" w s y fun i s => On (w.ask "dispatch" [c, .none, (.str (cs "decref")), V.list [i]] s []) y fun _ s => y = (.ok p, s)
theorem newProxy_iff {o r w s y} : NewProxyAt o r w s y ↔ Gives (newProxy o r) w s y := by unfold NewProxyAt newProxy; cz

structure CallArgs where
  self : V
  name : V
  args : Option V := none
  kwds : Option V := none

/-- BaseProxy._callmethod (:819-850) -/
def callMethodP (q : CallArgs) : L V := do let a := dflt q.args (V.list []); let k := dflt q.kwds (.dict .nil); let c ← connOf q.self; let f ← rd c "send"; let i ← rd q.self "_id"; let _ ← app f [V.list [i, q.name, a, k]] []; let r ← me c "recv" [] []; let l ← unpackL 2 r; let b ← lift (eqM (l.getD 0 .none) (.str (cs "#RETURN"))); do if (← is b) = true then return (l.getD 1 V.none) else do let b ← lift (eqM (l.getD 0 .none) (.str (cs "#PROXY"))); do if (← is b) = true then newProxy q.self (l.getD 1 .none) else do let v ← fn "convert_to_error" [l.getD 0 .none, l.getD 1 .none] []; raiseO v
def CallMethodPAt (q : CallArgs) (w : World) (s : S) (y : R V) : Prop := ∀ a, Arg q.args (V.list []) a → ∀ k, Arg q.kwds (.dict .nil) k → Behind (ConnOfAt q.self w s) y fun c s => ReadP c "send" w s y fun f s => ReadP q.self "_id" w s y fun i s => Called f [V.list [i, q.name, a, k]] [] w s y fun _ s => MethK c "recv" [] [] w s y fun r s => Unpacks 2 r w s y fun l s => Compared (l.getD 0 .none) (.str (cs "#RETURN")) w s y fun b s => Truth b w s y fun b5 s => (b5 = true → y = (.ok (l.getD 1 V.none), s)) ∧ (¬b5 = true → Compared (l.getD 0 .none) (.str (cs "#PROXY")) w s y fun b s => Truth b w s y fun b4 s => (b4 = true → NewProxyAt q.self (l.getD 1 .none) w s y) ∧ (¬b4 = true → On (w.ask "convert_to_error" [l.getD 0 .none, l.getD 1 .none] s []) y fun v s => RaiseO v s y))
theorem callMethodP_iff {q w s y} : CallMethodPAt q w s y ↔ Gives (callMethodP q) w s y := by unfold CallMethodPAt callMethodP; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact connOf_iff | exact newProxy_iff | refine behind_iff (fun _ => connOf_iff) fun _ _ => ?_ | refine behind_iff (fun _ => newProxy_iff) fun _ _ => ?_)

/-- BaseProxy._getvalue (:852-856) -/
def getValueP (o : V) : L V := do let v ← me o "_callmethod" [(.str (cs "#GETVALUE"))] []; return v
def GetValuePAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_callmethod" [(.str (cs "#GETVALUE"))] [] w s y fun v s => y = (.ok v, s)
theorem getValueP_iff {o w s y} : GetValuePAt o w s y ↔ Gives (getValueP o) w s y := by unfold GetValuePAt getValueP; cz

/-- The finalizer (:871-876); m is state. -/
def holdEnd (o m : V) : L V := do let f ← rd baseP "_decref"; let t ← rd o "_token"; let n ← rd o "_serial"; let k ← rd o "_authkey"; let x ← rd o "_tls"; let z ← rd o "_all_serials"; let c ← rd o "_Client"; let f ← fn "util.Finalize" [o, f] [(cs "args", V.list [t, n, k, m, x, z, c]), (cs "exitpriority", .int 10)]; let _ ← sets o "_close" f; return V.none
def HoldEndAt (o m : V) (w : World) (s : S) (y : R V) : Prop := ReadP baseP "_decref" w s y fun f s => ReadP o "_token" w s y fun t s => ReadP o "_serial" w s y fun n s => ReadP o "_authkey" w s y fun k s => ReadP o "_tls" w s y fun x s => ReadP o "_all_serials" w s y fun z s => ReadP o "_Client" w s y fun c s => On (w.ask "util.Finalize" [o, f] s [(cs "args", V.list [t, n, k, m, x, z, c]), (cs "exitpriority", .int 10)]) y fun f s => Put o "_close" f w s y fun s => y = (.ok V.none, s)
theorem holdEnd_iff {o m w s y} : HoldEndAt o m w s y ↔ Gives (holdEnd o m) w s y := by unfold HoldEndAt holdEnd; cz

/-- BaseProxy._incref (:858-876) -/
def increfP (o : V) : L V := do let b ← rd o "_owned_by_manager"; do if (← is b) = true then do let t ← rd o "_token"; let i ← rd t "id"; let _ ← fn "util.debug" [st "owned_by_manager skipped INCREF of %r", i] []; return V.none else do let f ← rd o "_Client"; let t ← rd o "_token"; let a ← rd t "address"; let k ← rd o "_authkey"; let c ← app f [a] [(cs "authkey", k)]; let i ← rd o "_id"; let _ ← fn "dispatch" [c, .none, (.str (cs "incref")), V.list [i]] []; let t ← rd o "_token"; let i ← rd t "id"; let _ ← fn "util.debug" [st "INCREF %r", i] []; let z ← rd o "_all_serials"; let f ← rd z "add"; let n ← rd o "_serial"; let _ ← app f [n] []; let m ← rd o "_manager"; do if (← is m) = true then do let m ← rd o "_manager"; let m ← rd m "_state"; holdEnd o m else holdEnd o m
def IncrefPAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_owned_by_manager" w s y fun b s => Truth b w s y fun b7 s => (b7 = true → ReadP o "_token" w s y fun t s => ReadP t "id" w s y fun i s => On (w.ask "util.debug" [st "owned_by_manager skipped INCREF of %r", i] s []) y fun _ s => y = (.ok V.none, s)) ∧ (¬b7 = true → ReadP o "_Client" w s y fun f s => ReadP o "_token" w s y fun t s => ReadP t "address" w s y fun a s => ReadP o "_authkey" w s y fun k s => Called f [a] [(cs "authkey", k)] w s y fun c s => ReadP o "_id" w s y fun i s => On (w.ask "dispatch" [c, .none, (.str (cs "incref")), V.list [i]] s []) y fun _ s => ReadP o "_token" w s y fun t s => ReadP t "id" w s y fun i s => On (w.ask "util.debug" [st "INCREF %r", i] s []) y fun _ s => ReadP o "_all_serials" w s y fun z s => ReadP z "add" w s y fun f s => ReadP o "_serial" w s y fun n s => Called f [n] [] w s y fun _ s => ReadP o "_manager" w s y fun m s => Truth m w s y fun b6 s => (b6 = true → ReadP o "_manager" w s y fun m s => ReadP m "_state" w s y fun m s => HoldEndAt o m w s y) ∧ (¬b6 = true → HoldEndAt o m w s y))
theorem increfP_iff {o w s y} : IncrefPAt o w s y ↔ Gives (increfP o) w s y := by unfold IncrefPAt increfP; repeat' (first | cz1 | exact holdEnd_iff | refine behind_iff (fun _ => holdEnd_iff) fun _ _ => ?_)

structure DecArgs where
  token : V
  serial : V
  authkey : V
  state : V
  tls : V
  idset : V
  client : V

/-- The message to a manager that is alive (:886-891) -/
def sayDecref (a : DecArgs) : L V := do match ← tryL (do let i ← rd a.token "id"; let _ ← fn "util.debug" [st "DECREF %r", i] []; let d ← rd a.token "address"; let c ← app a.client [d] [(cs "authkey", a.authkey)]; let i ← rd a.token "id"; let _ ← fn "dispatch" [c, .none, (.str (cs "decref")), V.list [i]] []; return V.none) ["Exception"] with | .inl e => (do let _ ← fn "util.debug" [st "... decref failed %s", excObj e] (handling e); return V.none) | .inr v => (return v)
def SayDecrefAt (a : DecArgs) (w : World) (s : S) (y : R V) : Prop := Caught (fun z8 : R V => ReadP a.token "id" w s z8 fun i s => On (w.ask "util.debug" [st "DECREF %r", i] s []) z8 fun _ s => ReadP a.token "address" w s z8 fun d s => Called a.client [d] [(cs "authkey", a.authkey)] w s z8 fun c s => ReadP a.token "id" w s z8 fun i s => On (w.ask "dispatch" [c, .none, (.str (cs "decref")), V.list [i]] s []) z8 fun _ s => z8 = (.ok V.none, s)) ["Exception"] y (fun e s => On (w.ask "util.debug" [st "... decref failed %s", excObj e] s (handling e)) y fun _ s => y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem sayDecref_iff {a w s y} : SayDecrefAt a w s y ↔ Gives (sayDecref a) w s y := by unfold SayDecrefAt sayDecref; cz

/-- The connection of this thread (:897-901) -/
def closeTls (a : DecArgs) : L V := do if (← is a.idset) = true then return V.none else do let b ← lift (Ut.hasT a.tls (cs "connection")); if b = true then do let t ← fn "threading.current_thread" [] []; let n ← rd t "name"; let _ ← fn "util.debug" [st "thread %r has no more proxies so closing conn", n] []; let c ← rd a.tls "connection"; let _ ← me c "close" [] []; let _ ← fn "delattr" [a.tls, st "connection"] []; return V.none else return V.none
def CloseTlsAt (a : DecArgs) (w : World) (s : S) (y : R V) : Prop := Truth a.idset w s y fun b9 s => (b9 = true → y = (.ok V.none, s)) ∧ (¬b9 = true → Ut.HasT a.tls (cs "connection") w s y fun b s => (b = true → On (w.ask "threading.current_thread" [] s []) y fun t s => ReadP t "name" w s y fun n s => On (w.ask "util.debug" [st "thread %r has no more proxies so closing conn", n] s []) y fun _ s => ReadP a.tls "connection" w s y fun c s => MethK c "close" [] [] w s y fun _ s => On (w.ask "delattr" [a.tls, st "connection"] s []) y fun _ s => y = (.ok V.none, s)) ∧ (¬(b = true) → y = (.ok V.none, s)))
theorem closeTls_iff {a w s y} : CloseTlsAt a w s y ↔ Gives (closeTls a) w s y := by unfold CloseTlsAt closeTls; cz

/-- BaseProxy._decref (:879-901) -/
def decrefP (a : DecArgs) : L V := do let _ ← me a.idset "discard" [a.serial] []; if a.state = .none then do let _ ← sayDecref a; closeTls a else do let v ← rd a.state "value"; let b ← lift (eqM v (.int 1)); do if (← is b) = true then do let _ ← sayDecref a; closeTls a else do let i ← rd a.token "id"; let _ ← fn "util.debug" [st "DECREF %r -- manager already shutdown", i] []; closeTls a
def DecrefPAt (a : DecArgs) (w : World) (s : S) (y : R V) : Prop := MethK a.idset "discard" [a.serial] [] w s y fun _ s => (a.state = .none → Behind (SayDecrefAt a w s) y fun _ s => CloseTlsAt a w s y) ∧ (¬(a.state = .none) → ReadP a.state "value" w s y fun v s => Compared v (.int 1) w s y fun b s => Truth b w s y fun b10 s => (b10 = true → Behind (SayDecrefAt a w s) y fun _ s => CloseTlsAt a w s y) ∧ (¬b10 = true → ReadP a.token "id" w s y fun i s => On (w.ask "util.debug" [st "DECREF %r -- manager already shutdown", i] s []) y fun _ s => CloseTlsAt a w s y))
theorem decrefP_iff {a w s y} : DecrefPAt a w s y ↔ Gives (decrefP a) w s y := by unfold DecrefPAt decrefP; repeat' (first | cz1 | exact sayDecref_iff | exact closeTls_iff | refine behind_iff (fun _ => sayDecref_iff) fun _ _ => ?_ | refine behind_iff (fun _ => closeTls_iff) fun _ _ => ?_)

/-- BaseProxy._after_fork (:903-909) -/
def afterForkP (o : V) : L V := do let _ ← sets o "_manager" .none; do match ← tryL (do let _ ← me o "_incref" [] []; return V.none) ["Exception"] with | .inl e => (do let _ ← fn "util.info" [.str (cs "incref failed: " ++ e.text)] (handling e); return V.none) | .inr v => (return v)
def AfterForkPAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_manager" .none w s y fun s => Caught (fun z11 : R V => MethK o "_incref" [] [] w s z11 fun _ s => z11 = (.ok V.none, s)) ["Exception"] y (fun e s => On (w.ask "util.info" [.str (cs "incref failed: " ++ e.text)] s (handling e)) y fun _ s => y = (.ok V.none, s)) fun v s => y = (.ok v, s)
theorem afterForkP_iff {o w s y} : AfterForkPAt o w s y ↔ Gives (afterForkP o) w s y := by unfold AfterForkPAt afterForkP; cz

/-- What follows the key (:916-922); n names the dict kwds, and k is in it. -/
def reduceEnd (o : V) (n : Nat) (k : Names) : L V := do let b ← lift (getOr o "_isauto" (.bool false)); do if (← is b) = true then do let x ← rd o "_exposed_"; let t ← rd o "_token"; let z ← rd o "_serializer"; return (V.list [cls "RebuildProxy", V.list [cls "AutoProxy", t, z, dictAt n (k ++ [(cs "exposed", x)])]]) else do let c ← fn "type" [o] []; let t ← rd o "_token"; let z ← rd o "_serializer"; return (V.list [cls "RebuildProxy", V.list [c, t, z, dictAt n k]])
def ReduceEndAt (o : V) (n : Nat) (k : Names) (w : World) (s : S) (y : R V) : Prop := GetOr o "_isauto" (.bool false) w s y fun b s => Truth b w s y fun b12 s => (b12 = true → ReadP o "_exposed_" w s y fun x s => ReadP o "_token" w s y fun t s => ReadP o "_serializer" w s y fun z s => y = (.ok (V.list [cls "RebuildProxy", V.list [cls "AutoProxy", t, z, dictAt n (k ++ [(cs "exposed", x)])]]), s)) ∧ (¬b12 = true → On (w.ask "type" [o] s []) y fun c s => ReadP o "_token" w s y fun t s => ReadP o "_serializer" w s y fun z s => y = (.ok (V.list [cls "RebuildProxy", V.list [c, t, z, dictAt n k]]), s))
theorem reduceEnd_iff {o n k w s y} : ReduceEndAt o n k w s y ↔ Gives (reduceEnd o n k) w s y := by unfold ReduceEndAt reduceEnd; cz

/-- BaseProxy.__reduce__ (:911-922) -/
def reduceP (o : V) : L V := do let n ← lift nowM; let p ← fn "get_spawning_popen" [] []; if p = .none then reduceEnd o n [] else do let k ← rd o "_authkey"; reduceEnd o n [(cs "authkey", k)]
def ReducePAt (o : V) (w : World) (s : S) (y : R V) : Prop := NowAt s y fun n s => On (w.ask "get_spawning_popen" [] s []) y fun p s => (p = .none → ReduceEndAt o n [] w s y) ∧ (¬(p = .none) → ReadP o "_authkey" w s y fun k s => ReduceEndAt o n [(cs "authkey", k)] w s y)
theorem reduceP_iff {o w s y} : ReducePAt o w s y ↔ Gives (reduceP o) w s y := by unfold ReducePAt reduceP; repeat' (first | cz1 | exact reduceEnd_iff | refine behind_iff (fun _ => reduceEnd_iff) fun _ _ => ?_)

/-- BaseProxy.__deepcopy__ (:924-925); a is self and memo. -/
def deepcopyP (a : V × V) : L V := do let v ← me a.1 "_getvalue" [] []; return v
def DeepcopyPAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_getvalue" [] [] w s y fun v s => y = (.ok v, s)
theorem deepcopyP_iff {a w s y} : DeepcopyPAt a w s y ↔ Gives (deepcopyP a) w s y := by unfold DeepcopyPAt deepcopyP; cz

/-- BaseProxy.__repr__ (:927-929) -/
def reprP (o : V) : L V := do let t ← fn "type" [o] []; let n ← rd t "__name__"; let t ← rd o "_token"; let i ← rd t "typeid"; let d ← fn "id" [o] []; let n ← lift (strA n); let r ← lift (repA i); let d ← lift (intL d); return (V.str (cs "<" ++ (n ++ (cs " object, typeid " ++ (r ++ (cs " at 0x" ++ (hexT d ++ (cs ">"))))))))
def ReprPAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s []) y fun t s => ReadP t "__name__" w s y fun n s => ReadP o "_token" w s y fun t s => ReadP t "typeid" w s y fun i s => On (w.ask "id" [o] s []) y fun d s => StrA n w s y fun n s => RepW w y .whole i s fun r s => IntIs d s y fun d s => y = (.ok (V.str (cs "<" ++ (n ++ (cs " object, typeid " ++ (r ++ (cs " at 0x" ++ (hexT d ++ (cs ">")))))))), s)
theorem reprP_iff {o w s y} : ReprPAt o w s y ↔ Gives (reprP o) w s y := by unfold ReprPAt reprP; cz

/-- BaseProxy.__str__ (:931-938) -/
def strP (o : V) : L V := do match ← tryL (do let v ← me o "_callmethod" [(.str (cs "__repr__"))] []; return v) ["Exception"] with | .inl _e => (do let r ← lift (repA o); return (V.str (r.dropLast ++ cs "; '__str__()' failed>"))) | .inr v => (return v)
def StrPAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z13 : R V => MethK o "_callmethod" [(.str (cs "__repr__"))] [] w s z13 fun v s => z13 = (.ok v, s)) ["Exception"] y (fun _e s => RepW w y .whole o s fun r s => y = (.ok (V.str (r.dropLast ++ cs "; '__str__()' failed>")), s)) fun v s => y = (.ok v, s)
theorem strP_iff {o w s y} : StrPAt o w s y ↔ Gives (strP o) w s y := by unfold StrPAt strP; cz

/-- `d[n] = v` for a dict with the members k: an entry that is there keeps its place. -/
def setK (n : String) (v : V) (k : Names) : Names := if k.any (·.1 = cs n) then k.map fun p => if p.1 = cs n then (cs n, v) else p else k ++ [(cs n, v)]
structure Rebuild where
  func : V
  token : V
  serializer : V
  kwds : Names

/-- incref and the call (:955-959): k is in kwds, and u is what pop('incref', True) gives. The answer stands before what is in kwds afterwards. -/
def rebuildCall (a : Rebuild) (k : Names) (u : V) : L V := do if (← is u) = true then do let p ← fn "process.current_process" [] []; let g ← lift (getOr p "_inheriting" (.bool false)); do if (← is g) = true then do let p ← app a.func [a.token, a.serializer] ((cs "incref", (.bool false)) :: (k.filter fun p => p.1 ≠ cs "incref")); return (V.list [p, .dict (V.list ((k.filter fun p => p.1 ≠ cs "incref").map fun p => V.list [V.str p.1, p.2]))]) else do let p ← app a.func [a.token, a.serializer] ((cs "incref", (.bool true)) :: (k.filter fun p => p.1 ≠ cs "incref")); return (V.list [p, .dict (V.list ((k.filter fun p => p.1 ≠ cs "incref").map fun p => V.list [V.str p.1, p.2]))]) else do let p ← app a.func [a.token, a.serializer] ((cs "incref", u) :: (k.filter fun p => p.1 ≠ cs "incref")); return (V.list [p, .dict (V.list ((k.filter fun p => p.1 ≠ cs "incref").map fun p => V.list [V.str p.1, p.2]))])
def RebuildCallAt (a : Rebuild) (k : Names) (u : V) (w : World) (s : S) (y : R V) : Prop := Truth u w s y fun b15 s => (b15 = true → On (w.ask "process.current_process" [] s []) y fun p s => GetOr p "_inheriting" (.bool false) w s y fun g s => Truth g w s y fun b14 s => (b14 = true → Called a.func [a.token, a.serializer] ((cs "incref", (.bool false)) :: (k.filter fun p => p.1 ≠ cs "incref")) w s y fun p s => y = (.ok (V.list [p, .dict (V.list ((k.filter fun p => p.1 ≠ cs "incref").map fun p => V.list [V.str p.1, p.2]))]), s)) ∧ (¬b14 = true → Called a.func [a.token, a.serializer] ((cs "incref", (.bool true)) :: (k.filter fun p => p.1 ≠ cs "incref")) w s y fun p s => y = (.ok (V.list [p, .dict (V.list ((k.filter fun p => p.1 ≠ cs "incref").map fun p => V.list [V.str p.1, p.2]))]), s))) ∧ (¬b15 = true → Called a.func [a.token, a.serializer] ((cs "incref", u) :: (k.filter fun p => p.1 ≠ cs "incref")) w s y fun p s => y = (.ok (V.list [p, .dict (V.list ((k.filter fun p => p.1 ≠ cs "incref").map fun p => V.list [V.str p.1, p.2]))]), s))
theorem rebuildCall_iff {a k u w s y} : RebuildCallAt a k u w s y ↔ Gives (rebuildCall a k u) w s y := by unfold RebuildCallAt rebuildCall; cz

/-- RebuildProxy (:944-959) -/
def rebuildP (a : Rebuild) : L V := do let p ← fn "process.current_process" [] []; let v ← lift (getOr p "_manager_server" .none); do if (← is v) = true then do let x ← rd v "address"; let z ← rd a.token "address"; let b ← lift (eqM x z); do if (← is b) = true then do let _ ← fn "util.debug" [st "Rebuild a proxy owned by manager, token=%r", a.token] []; let i ← rd a.token "id"; let d ← rd v "id_to_local_proxy_obj"; let h ← lift (inN i d); if h = true then rebuildCall a (setK "manager_owned" (.bool true) a.kwds) (((setK "manager_owned" (.bool true) a.kwds).find? (·.1 = cs "incref")).elim (.bool true) (·.2)) else do let d ← rd v "id_to_obj"; let i ← rd a.token "id"; let e ← lift (itemGet d i); let d ← rd v "id_to_local_proxy_obj"; let i ← rd a.token "id"; let _ ← lift (itemSet d i e); rebuildCall a (setK "manager_owned" (.bool true) a.kwds) (((setK "manager_owned" (.bool true) a.kwds).find? (·.1 = cs "incref")).elim (.bool true) (·.2)) else rebuildCall a a.kwds ((a.kwds.find? (·.1 = cs "incref")).elim (.bool true) (·.2)) else rebuildCall a a.kwds ((a.kwds.find? (·.1 = cs "incref")).elim (.bool true) (·.2))
def RebuildPAt (a : Rebuild) (w : World) (s : S) (y : R V) : Prop := On (w.ask "process.current_process" [] s []) y fun p s => GetOr p "_manager_server" .none w s y fun v s => Truth v w s y fun b17 s => (b17 = true → ReadP v "address" w s y fun x s => ReadP a.token "address" w s y fun z s => Compared x z w s y fun b s => Truth b w s y fun b16 s => (b16 = true → On (w.ask "util.debug" [st "Rebuild a proxy owned by manager, token=%r", a.token] s []) y fun _ s => ReadP a.token "id" w s y fun i s => ReadP v "id_to_local_proxy_obj" w s y fun d s => InN i d w s y fun h s => (h = true → RebuildCallAt a (setK "manager_owned" (.bool true) a.kwds) (((setK "manager_owned" (.bool true) a.kwds).find? (·.1 = cs "incref")).elim (.bool true) (·.2)) w s y) ∧ (¬(h = true) → ReadP v "id_to_obj" w s y fun d s => ReadP a.token "id" w s y fun i s => ItemGet d i w s y fun e s => ReadP v "id_to_local_proxy_obj" w s y fun d s => ReadP a.token "id" w s y fun i s => ItemSet d i e w s y fun s => RebuildCallAt a (setK "manager_owned" (.bool true) a.kwds) (((setK "manager_owned" (.bool true) a.kwds).find? (·.1 = cs "incref")).elim (.bool true) (·.2)) w s y)) ∧ (¬b16 = true → RebuildCallAt a a.kwds ((a.kwds.find? (·.1 = cs "incref")).elim (.bool true) (·.2)) w s y)) ∧ (¬b17 = true → RebuildCallAt a a.kwds ((a.kwds.find? (·.1 = cs "incref")).elim (.bool true) (·.2)) w s y)
theorem rebuildP_iff {a w s y} : RebuildPAt a w s y ↔ Gives (rebuildP a) w s y := by unfold RebuildPAt rebuildP; repeat' (first | cz1 | exact rebuildCall_iff | refine behind_iff (fun _ => rebuildCall_iff) fun _ _ => ?_)

/-- The text of one method (:978-979); d is dic. -/
def oneMeth (d : V) (_u : V) (m : V) : L V := do let t ← lift (strA m); let r ← lift (repA m); let _ ← fn "exec" [.str (cs "def " ++ (t ++ (cs "(self, /, *args, **kwds):\n        return self._callmethod(" ++ (r ++ cs ", args, kwds)")))), d] []; return V.none
def OneMethAt (d : V) (_u : V) (m : V) (w : World) (s : S) (y : R V) : Prop := StrA m w s y fun t s => RepW w y .whole m s fun r s => On (w.ask "exec" [.str (cs "def " ++ (t ++ (cs "(self, /, *args, **kwds):\n        return self._callmethod(" ++ (r ++ cs ", args, kwds)")))), d] s []) y fun _ s => y = (.ok V.none, s)
theorem oneMeth_iff {d _u m w s y} : OneMethAt d _u m w s y ↔ Gives (oneMeth d _u m) w s y := by unfold OneMethAt oneMeth; cz

/-- MakeProxyType (:965-984); a is name, exposed and _cache. -/
def typeMake (a : V × V × Option V) : L V := do let g := dflt a.2.2 (cls "_cache"); let l ← listL a.2.1; do match ← tryL (do let v ← lift (itemGet g (V.list [a.1, V.list l])); return v) ["KeyError"] with | .inl _e => (do let n ← lift nowM; let _x ← forL (V.list l) .none (fun _x i => oneMeth (dictAt n []) .none i); let t ← fn "type" [a.1, V.list [baseP], dictAt n []] []; let _ ← sets t "_exposed_" (V.list l); let _ ← lift (itemSet g (V.list [a.1, V.list l]) t); return t) | .inr v => (return v)
def TypeMakeAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg a.2.2 (cls "_cache") g → ListOf a.2.1 w s y fun l s => Caught (fun z19 : R V => ItemGet g (V.list [a.1, V.list l]) w s z19 fun v s => z19 = (.ok v, s)) ["KeyError"] y (fun _e s => NowAt s y fun n s => For (V.list l) .none (fun _x i s (z18 : R V) => OneMethAt (dictAt n []) .none i w s z18) w s y fun _x s => On (w.ask "type" [a.1, V.list [baseP], dictAt n []] s []) y fun t s => Put t "_exposed_" (V.list l) w s y fun s => ItemSet g (V.list [a.1, V.list l]) t w s y fun s => y = (.ok t, s)) fun v s => y = (.ok v, s)
theorem typeMake_iff {a w s y} : TypeMakeAt a w s y ↔ Gives (typeMake a) w s y := by unfold TypeMakeAt typeMake; rw [one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact oneMeth_iff | refine behind_iff (fun _ => oneMeth_iff) fun _ _ => ?_)

/-- A call of the method m that MakeProxyType makes: a has self, args and kwds, and its typeid is not used. -/
def viaMethod (m : V) (a : MakeArgs) : L V := do let n ← lift nowM; let v ← me a.self "_callmethod" [m, V.list a.args, dictAt n a.kwds] []; return v
def ViaMethodAt (m : V) (a : MakeArgs) (w : World) (s : S) (y : R V) : Prop := NowAt s y fun n s => MethK a.self "_callmethod" [m, V.list a.args, dictAt n a.kwds] [] w s y fun v s => y = (.ok v, s)
theorem viaMethod_iff {m a w s y} : ViaMethodAt m a w s y ↔ Gives (viaMethod m a) w s y := by unfold ViaMethodAt viaMethod; cz

structure Auto where
  token : V
  serializer : V
  manager : Option V := none
  authkey : Option V := none
  exposed : Option V := none
  incref : Option V := none
  owned : Option V := none

/-- The type and the proxy (:1006-1010) -/
def autoMake (a : Auto) (m r z x k : V) : L V := do let i ← rd a.token "typeid"; let t ← lift (pctS i); let f ← fn "MakeProxyType" [.str (cs "AutoProxy[" ++ (t ++ cs "]")), x] []; let p ← app f [a.token, a.serializer] [(cs "manager", m), (cs "authkey", k), (cs "incref", r), (cs "manager_owned", z)]; let _ ← sets p "_isauto" (.bool true); return p
def AutoMakeAt (a : Auto) (m r z x k : V) (w : World) (s : S) (y : R V) : Prop := ReadP a.token "typeid" w s y fun i s => PctS i w s y fun t s => On (w.ask "MakeProxyType" [.str (cs "AutoProxy[" ++ (t ++ cs "]")), x] s []) y fun f s => Called f [a.token, a.serializer] [(cs "manager", m), (cs "authkey", k), (cs "incref", r), (cs "manager_owned", z)] w s y fun p s => Put p "_isauto" (.bool true) w s y fun s => y = (.ok p, s)
theorem autoMake_iff {a m r z x k w s y} : AutoMakeAt a m r z x k w s y ↔ Gives (autoMake a m r z x k) w s y := by unfold AutoMakeAt autoMake; cz

/-- The key of the process (:1003-1004) -/
def autoKey2 (a : Auto) (m r z x k : V) : L V := do if k = .none then do let p ← fn "process.current_process" [] []; let k ← rd p "authkey"; autoMake a m r z x k else autoMake a m r z x k
def AutoKey2At (a : Auto) (m r z x k : V) (w : World) (s : S) (y : R V) : Prop := (k = .none → On (w.ask "process.current_process" [] s []) y fun p s => ReadP p "authkey" w s y fun k s => AutoMakeAt a m r z x k w s y) ∧ (¬(k = .none) → AutoMakeAt a m r z x k w s y)
theorem autoKey2_iff {a m r z x k w s y} : AutoKey2At a m r z x k w s y ↔ Gives (autoKey2 a m r z x k) w s y := by unfold AutoKey2At autoKey2; repeat' (first | cz1 | exact autoMake_iff | refine behind_iff (fun _ => autoMake_iff) fun _ _ => ?_)

/-- The key of the manager (:1001-1002) -/
def autoKey (a : Auto) (m r z k x : V) : L V := do if k = .none ∧ m ≠ .none then do let k ← rd m "_authkey"; autoKey2 a m r z x k else autoKey2 a m r z x k
def AutoKeyAt (a : Auto) (m r z k x : V) (w : World) (s : S) (y : R V) : Prop := (k = .none ∧ m ≠ .none → ReadP m "_authkey" w s y fun k s => AutoKey2At a m r z x k w s y) ∧ (¬(k = .none ∧ m ≠ .none) → AutoKey2At a m r z x k w s y)
theorem autoKey_iff {a m r z k x w s y} : AutoKeyAt a m r z k x w s y ↔ Gives (autoKey a m r z k x) w s y := by unfold AutoKeyAt autoKey; repeat' (first | cz1 | exact autoKey2_iff | refine behind_iff (fun _ => autoKey2_iff) fun _ _ => ?_)

/-- AutoProxy (:987-1010) -/
def autoP (a : Auto) : L V := do let m := dflt a.manager .none; let k := dflt a.authkey .none; let x := dflt a.exposed .none; let r := dflt a.incref (.bool true); let z := dflt a.owned (.bool false); let l ← lift (itemGet (cls "listener_client") a.serializer); let f ← lift (elemM l 1); if x = .none then do let d ← rd a.token "address"; let c ← app f [d] [(cs "authkey", k)]; do match ← tryL (do let v ← fn "dispatch" [c, .none, (.str (cs "get_methods")), V.list [a.token]] []; return v) ["BaseException"] with | .inl e => (do let _ ← me c "close" [] (handling e); fail (e)) | .inr v => (do let _ ← me c "close" [] []; autoKey a m r z k v) else autoKey a m r z k x
def AutoPAt (a : Auto) (w : World) (s : S) (y : R V) : Prop := ∀ m, Arg a.manager .none m → ∀ k, Arg a.authkey .none k → ∀ x, Arg a.exposed .none x → ∀ r, Arg a.incref (.bool true) r → ∀ z, Arg a.owned (.bool false) z → ItemGet (cls "listener_client") a.serializer w s y fun l s => ElemAt l 1 w s y fun f s => (x = .none → ReadP a.token "address" w s y fun d s => Called f [d] [(cs "authkey", k)] w s y fun c s => Caught (fun z20 : R V => On (w.ask "dispatch" [c, .none, (.str (cs "get_methods")), V.list [a.token]] s []) z20 fun v s => z20 = (.ok v, s)) ["BaseException"] y (fun e s => MethK c "close" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun v s => MethK c "close" [] [] w s y fun _ s => AutoKeyAt a m r z k v w s y) ∧ (¬(x = .none) → AutoKeyAt a m r z k x w s y)
theorem autoP_iff {a w s y} : AutoPAt a w s y ↔ Gives (autoP a) w s y := by unfold AutoPAt autoP; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact autoKey_iff | refine behind_iff (fun _ => autoKey_iff) fun _ _ => ?_)

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
