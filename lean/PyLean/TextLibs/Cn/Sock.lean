import PyLean.TextLibs.Cn.Conn

/-! Lib/multiprocessing/connection.py, CPython 3.15.2: Listener, Client, Pipe, SocketListener and SocketClient (:470-691), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Small parts -/
/-- `with f as g: ...` as the last statement of a function: m gets what __enter__() gave. An exception of the block goes to __exit__(); when its answer is true, the exception is over and the function gives None. -/
def withA (f : V) (m : V → L V) : L V := do
  if plain f = true then lift (raise (noWithX f)) else do
    let g ← lift (call "with" [f])
    match ← tryL (m g) ["BaseException"] with
    | .inl e => do let x ← lift (call "with end" [f, excObj e]); if (← is x) = true then return .none else lift (raise e)
    | .inr v => do let _ ← lift (call "with end" [f, .none]); return v
def WithA (f : V) (A : V → S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := (plain f = true → y = (.error (builtinX "TypeError" [] (cs "'" ++ (kindName f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))), s)) ∧
  (¬plain f = true → On (w.ask "with" [f] s) y fun g s => Caught (A g s) ["BaseException"] y (fun e s => On (w.ask "with end" [f, excObj e] s) y fun x s => Truth x w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → y = (.error e, s)))
    fun v s => On (w.ask "with end" [f, .none] s) y fun _ s => y = (.ok v, s))
theorem withA_iff {f : V} {A : V → S → R V → Prop} {m : V → L V} {w s y} (hA : ∀ g s r, A g s r ↔ Gives (m g) w s r) : WithA f A w s y ↔ Gives (withA f m) w s y := by
  unfold WithA withA; refine gives_if gives_raise ?_
  refine step_iff (fun _ h => on_iff h) fun g s => caught_iff (hA g s) (fun e s => ?_) fun v s => ?_
  · exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if gives_pure gives_raise
  · exact step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- The first and the second of two members -/
abbrev one (l : List V) : V := nthV l 0
abbrev other (l : List V) : V := nthV l 1
abbrev sockV : V := .meth (cs "socket")
/-- The global n of the module -/
def gC (n : String) : M V := heldM ("connection." ++ n) (noGlobalX n)
def GCAt {β : Type} (n : String) (s : S) (y : R β) (K : V → S → Prop) : Prop := Held s ("connection." ++ n) (builtinX "NameError" [] (cs "name '" ++ (cs n ++ cs "' is not defined"))) y fun v => K v s
theorem gC_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : GCAt n s y K ↔ y = Then (gC n w s) k := held_iff fun _ => h _ _
def nowC (n : String) (v : V) (s : S) : S := s.put [(cs ("connection." ++ n), v)]
def setC (n : String) (v : V) : M V := fun _ s => (.ok .none, nowC n v s)
/-- The global n is v now. -/
def PutC (n : String) (v : V) (s : S) (K : S → Prop) : Prop := K (nowC n v s)
theorem putC_iff {β : Type} {n v} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : PutC n v s K ↔ y = Then (setC n v w s) k := h .none _
macro "ck" : tactic => `(tactic| (try simp only [below, reached, lessI, moreI, leastI, Below, Reached, LessI, MoreI, LeastI]) <;> repeat' first
  | cp1
  | with_reducible exact last_iff (plusAt_iff fun _ _ => Iff.rfl)
  | with_reducible exact last_iff (gC_iff fun _ _ => Iff.rfl)
  | exact gives_raise
  | with_reducible refine withA_iff fun _ _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gC_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => putC_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => newOf_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => gt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => itemAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => subAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => intL_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => isTxt_iff h) fun _ _ => ?_)

/-! ### Listener (:477-541) -/
structure ListenArgs where
  self : V
  address : Option V := none
  family : Option V := none
  backlog : Option V := none
  authkey : Option V := none
/-- `family or (address and address_type(address)) or default_family` -/
def pickFamily (f a : V) : L V := do
  if (← is f) = true then return f else do
    if (← is a) = true then do let t ← fn "address_type" [a]; if (← is t) = true then return t else lift (gC "default_family")
    else lift (gC "default_family")
def PickFamily (f a : V) (w : World) (s : S) (y : R V) : Prop := Truth f w s y fun b s => (b = true → y = (.ok f, s)) ∧ (¬b = true → Truth a w s y fun b s =>
  (b = true → On (w.ask "address_type" [a] s) y fun t s => Truth t w s y fun b s => (b = true → y = (.ok t, s)) ∧ (¬b = true → GCAt "default_family" s y fun d s => y = (.ok d, s))) ∧ (¬b = true → GCAt "default_family" s y fun d s => y = (.ok d, s)))
theorem pickFamily_iff {f a w s y} : PickFamily f a w s y ↔ Gives (pickFamily f a) w s y := by unfold PickFamily pickFamily; ck
/-- One turn of the search for a free name of a pipe; n is attempts. -/
def pipeTurn (o f b : V) (n : Nat) : L (Nat ⊕ V) := do
  let a ← fn "arbitrary_address" [f]
  match ← tryL (do let p ← fn "PipeListener" [a, b]; let _ ← sets o "_listener" p; return V.none) ["OSError"] with
  | .inl e => do
    if 100 ≤ n then fail e else do
      let c ← fn "exc.winerror" [excObj e]; let p ← rd (cls "_winapi") "ERROR_PIPE_BUSY"; let d ← rd (cls "_winapi") "ERROR_ACCESS_DENIED"
      if (← lift (inC c (V.list [p, d]))) = true then return .inl (n + 1) else fail e
  | .inr _ => return .inr .none
def PipeTurn (o f b : V) (w : World) (n : Nat) (s : S) (y : R (Nat ⊕ V)) : Prop := On (w.ask "arbitrary_address" [f] s) y fun a s =>
  Caught (fun r : R V => On (w.ask "PipeListener" [a, b] s) r fun p s => Put o "_listener" p w s r fun s => r = (.ok .none, s)) ["OSError"] y
    (fun e s => (100 ≤ n → y = (.error e, s)) ∧ (¬100 ≤ n → On (w.ask "exc.winerror" [excObj e] s) y fun c s => ReadP (.meth (cs "_winapi")) "ERROR_PIPE_BUSY" w s y fun p s => ReadP (.meth (cs "_winapi")) "ERROR_ACCESS_DENIED" w s y fun d s =>
      InC c (V.list [p, d]) w s y fun b s => (b = true → y = (.ok (.inl (n + 1)), s)) ∧ (¬b = true → y = (.error e, s)))) fun _ s => y = (.ok (.inr .none), s)
theorem pipeTurn_iff {o f b w} (n s y) : PipeTurn o f b w n s y ↔ Gives (pipeTurn o f b n) w s y := by unfold PipeTurn pipeTurn; ck
def keepKey (o k : V) : L V := do let _ ← sets o "_authkey" k; return .none
def KeepKey (o k : V) (w : World) (s : S) (y : R V) : Prop := Put o "_authkey" k w s y fun s => y = (.ok .none, s)
theorem keepKey_iff {o k w s y} : KeepKey o k w s y ↔ Gives (keepKey o k) w s y := by unfold KeepKey keepKey; ck
/-- The listener for the family f -/
def listenOn (o a f b k : V) : L V := do
  if (← lift (isTxt f "AF_PIPE")) = true then do
    if (← is a) = true then do let p ← fn "PipeListener" [a, b]; let _ ← sets o "_listener" p; keepKey o k
    else do let _ ← loop (pipeTurn o f b) 0; keepKey o k
  else do
    if (← is a) = true then do let p ← fn "SocketListener" [a, f, b]; let _ ← sets o "_listener" p; keepKey o k
    else do let x ← fn "arbitrary_address" [f]; let p ← fn "SocketListener" [x, f, b]; let _ ← sets o "_listener" p; keepKey o k
def ListenOn (o a f b k : V) (w : World) (s : S) (y : R V) : Prop := IsTxt f "AF_PIPE" w s y fun e s => (e = true → Truth a w s y fun t s =>
    (t = true → On (w.ask "PipeListener" [a, b] s) y fun p s => Put o "_listener" p w s y fun s => KeepKey o k w s y) ∧ (¬t = true → Behind (Runs (PipeTurn o f b w) 0 s) y fun _ s => KeepKey o k w s y)) ∧
  (¬e = true → Truth a w s y fun t s => (t = true → On (w.ask "SocketListener" [a, f, b] s) y fun p s => Put o "_listener" p w s y fun s => KeepKey o k w s y) ∧
    (¬t = true → On (w.ask "arbitrary_address" [f] s) y fun x s => On (w.ask "SocketListener" [x, f, b] s) y fun p s => Put o "_listener" p w s y fun s => KeepKey o k w s y))
theorem listenOn_iff {o a f b k w s y} : ListenOn o a f b k w s y ↔ Gives (listenOn o a f b k) w s y := by
  unfold ListenOn listenOn; ck <;> first | exact keepKey_iff | exact behind_iff (fun _ => gives_loop pipeTurn_iff) fun _ _ => keepKey_iff
def keyX : X := builtinX "TypeError" [] (cs "authkey should be a byte string")
def listenInit (a : ListenArgs) : L V := do
  let k := dflt a.authkey .none
  let f ← pickFamily (dflt a.family .none) (dflt a.address .none); let _ ← fn "_validate_family" [f]
  if k = .none ∨ (bytesIn k).isSome = true then listenOn a.self (dflt a.address .none) f (dflt a.backlog (.int 1)) k else fail keyX
def ListenInitAt (a : ListenArgs) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.address .none d → ∀ f, Arg a.family .none f → ∀ b, Arg a.backlog (.int 1) b → ∀ k, Arg a.authkey .none k → Behind (PickFamily f d w s) y fun f s =>
  On (w.ask "_validate_family" [f] s) y fun _ s => (k = .none ∨ (bytesIn k).isSome = true → ListenOn a.self d f b k w s y) ∧ (¬(k = .none ∨ (bytesIn k).isSome = true) → y = (.error (builtinX "TypeError" [] (cs "authkey should be a byte string")), s))
theorem listenInit_iff {a w s y} : ListenInitAt a w s y ↔ Gives (listenInit a) w s y := by
  unfold ListenInitAt listenInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  refine behind_iff (fun _ => pickFamily_iff) fun _ _ => ?_; ck; exact listenOn_iff
def listenAccept (o : V) : L V := do
  if (← rd o "_listener") = .none then fail (osErr "listener is closed") else do
    let c ← me (← rd o "_listener") "accept"
    if (← rd o "_authkey") = .none then return c else do
      let k ← rd o "_authkey"; let _ ← fn "deliver_challenge" [c, k]; let k ← rd o "_authkey"; let _ ← fn "answer_challenge" [c, k]; return c
def ListenAcceptAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_listener" w s y fun l s => (l = .none → y = (.error (osErr "listener is closed"), s)) ∧ (¬l = .none → ReadP o "_listener" w s y fun l s => MethK l "accept" [] [] w s y fun c s =>
  ReadP o "_authkey" w s y fun k s => (k = .none → y = (.ok c, s)) ∧ (¬k = .none → ReadP o "_authkey" w s y fun k s => On (w.ask "deliver_challenge" [c, k] s) y fun _ s => ReadP o "_authkey" w s y fun k s =>
    On (w.ask "answer_challenge" [c, k] s) y fun _ s => y = (.ok c, s)))
theorem listenAccept_iff {o w s y} : ListenAcceptAt o w s y ↔ Gives (listenAccept o) w s y := by unfold ListenAcceptAt listenAccept; ck
def listenClose (o : V) : L V := do
  let l ← rd o "_listener"
  if l = .none then return .none else do let _ ← sets o "_listener" .none; let _ ← me l "close"; return .none
def ListenCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_listener" w s y fun l s => (l = .none → y = (.ok .none, s)) ∧ (¬l = .none → Put o "_listener" .none w s y fun s => MethK l "close" [] [] w s y fun _ s => y = (.ok .none, s))
theorem listenClose_iff {o w s y} : ListenCloseAt o w s y ↔ Gives (listenClose o) w s y := by unfold ListenCloseAt listenClose; ck
/-- The properties address and last_accepted; n is the attribute of the listener below. -/
def belowP (n : String) (o : V) : L V := do let l ← rd o "_listener"; let v ← rd l n; return v
def BelowPAt (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_listener" w s y fun l s => ReadP l n w s y fun v s => y = (.ok v, s)
theorem belowP_iff {n o w s y} : BelowPAt n o w s y ↔ Gives (belowP n o) w s y := by unfold BelowPAt belowP; ck
/-- `return self` -/
def listenEnter (o : V) : L V := return o
def ListenEnterAt (o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok o, s)
theorem listenEnter_iff {o w s y} : ListenEnterAt o w s y ↔ Gives (listenEnter o) w s y := gives_pure
/-- a is self, exc_type, exc_value and exc_tb. -/
def listenExit (a : V × V × V × V) : L V := do let _ ← me a.1 "close"; return .none
def ListenExitAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "close" [] [] w s y fun _ s => y = (.ok .none, s)
theorem listenExit_iff {a w s y} : ListenExitAt a w s y ↔ Gives (listenExit a) w s y := by unfold ListenExitAt listenExit; ck

/-! ### Client (:544-562) and Pipe (:567-633) -/
structure ClientArgs where
  address : V
  family : Option V := none
  authkey : Option V := none
/-- What is done with the connection c -/
def greet (c k : V) : L V := do
  if k = .none then return c else do
    if (bytesIn k).isSome = true then do let _ ← fn "answer_challenge" [c, k]; let _ ← fn "deliver_challenge" [c, k]; return c else fail keyX
def Greet (c k : V) (w : World) (s : S) (y : R V) : Prop := (k = .none → y = (.ok c, s)) ∧ (¬k = .none →
  ((bytesIn k).isSome = true → On (w.ask "answer_challenge" [c, k] s) y fun _ s => On (w.ask "deliver_challenge" [c, k] s) y fun _ s => y = (.ok c, s)) ∧ (¬(bytesIn k).isSome = true → y = (.error (builtinX "TypeError" [] (cs "authkey should be a byte string")), s)))
theorem greet_iff {c k w s y} : Greet c k w s y ↔ Gives (greet c k) w s y := by unfold Greet greet; ck
def dial (a f k : V) : L V := do
  let _ ← fn "_validate_family" [f]
  if (← lift (isTxt f "AF_PIPE")) = true then do let c ← fn "PipeClient" [a]; greet c k else do let c ← fn "SocketClient" [a]; greet c k
def Dial (a f k : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_validate_family" [f] s) y fun _ s => IsTxt f "AF_PIPE" w s y fun e s =>
  (e = true → On (w.ask "PipeClient" [a] s) y fun c s => Greet c k w s y) ∧ (¬e = true → On (w.ask "SocketClient" [a] s) y fun c s => Greet c k w s y)
theorem dial_iff {a f k w s y} : Dial a f k w s y ↔ Gives (dial a f k) w s y := by unfold Dial dial; ck <;> exact greet_iff
def clientM (a : ClientArgs) : L V := do
  if (← is (dflt a.family .none)) = true then dial a.address (dflt a.family .none) (dflt a.authkey .none) else do let f ← fn "address_type" [a.address]; dial a.address f (dflt a.authkey .none)
def ClientAt (a : ClientArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.family .none f → ∀ k, Arg a.authkey .none k → Truth f w s y fun b s =>
  (b = true → Dial a.address f k w s y) ∧ (¬b = true → On (w.ask "address_type" [a.address] s) y fun f s => Dial a.address f k w s y)
theorem clientM_iff {a w s y} : ClientAt a w s y ↔ Gives (clientM a) w s y := by unfold ClientAt clientM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; ck <;> exact dial_iff
/-- Pipe() without Windows; a is duplex. -/
def pipeM (a : Option V) : L V := do
  if (← is (dflt a (.bool true))) = true then do
    let l ← lift (unpackZ 2 (← me sockV "socketpair")); let _ ← me (one l) "setblocking" [.bool true]; let _ ← me (other l) "setblocking" [.bool true]
    let c ← fn "Connection" [← me (one l) "detach"]; let d ← fn "Connection" [← me (other l) "detach"]; return V.list [c, d]
  else do
    let l ← lift (unpackZ 2 (← fn "os.pipe")); let c ← fn "Connection" [one l] [(cs "writable", .bool false)]; let d ← fn "Connection" [other l] [(cs "readable", .bool false)]; return V.list [c, d]
def PipeAt (a : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a (.bool true) d → Truth d w s y fun b s =>
  (b = true → MethK (.meth (cs "socket")) "socketpair" [] [] w s y fun p s => UnpackZ 2 p w s y fun l s => MethK (one l) "setblocking" [.bool true] [] w s y fun _ s => MethK (other l) "setblocking" [.bool true] [] w s y fun _ s =>
    MethK (one l) "detach" [] [] w s y fun h s => On (w.ask "Connection" [h] s) y fun c s => MethK (other l) "detach" [] [] w s y fun h s => On (w.ask "Connection" [h] s) y fun d s => y = (.ok (V.list [c, d]), s)) ∧
  (¬b = true → On (w.ask "os.pipe" [] s) y fun p s => UnpackZ 2 p w s y fun l s => On (w.ask "Connection" [one l] s [(cs "writable", .bool false)]) y fun c s => On (w.ask "Connection" [other l] s [(cs "readable", .bool false)]) y fun d s =>
    y = (.ok (V.list [c, d]), s))
theorem pipeM_iff {a w s y} : PipeAt a w s y ↔ Gives (pipeM a) w s y := by unfold PipeAt pipeM; rw [one_iff fun _ => arg_iff]; ck
/-- `a | b` for constants of _winapi: ints that are not negative -/
def barM (a b : V) : M V := match a, b with | .int (.ofNat i), .int (.ofNat j) => return .int (i ||| j : Nat) | _, _ => raise badShape
def BarAt {β : Type} (a b : V) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ i j : Nat, a = .int i → b = .int j → K (.int (i ||| j : Nat)) s) ∧ ((¬∃ i j : Nat, a = .int i ∧ b = .int j) → y = (.error badShape, s))
theorem bar_iff {β : Type} {a b} {w : World} {s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : BarAt a b s y K ↔ y = Then (barM a b w s) k := by
  unfold BarAt barM; split
  · next i j => exact Iff.trans ⟨fun g => g.1 i j rfl rfl, fun g => ⟨fun _ _ p q => (by cases p; cases q; exact g), fun n => absurd ⟨i, j, rfl, rfl⟩ n⟩⟩ (h _ _)
  · next n => exact ⟨fun g => g.2 fun ⟨i, j, p, q⟩ => n i j p q, fun g => ⟨fun i j p q => absurd q (n i j p), fun _ => g⟩⟩
abbrev winV : V := .meth (cs "_winapi")
/-- One turn of the search for a free name; m, x and z are openmode, obsize and ibsize, n is attempts. The handle and the address are the end. -/
def nameTurn (m : V) (x z : Int) (n : Nat) : L (Nat ⊕ (V × V)) := do
  let a ← fn "arbitrary_address" [.str (cs "AF_PIPE")]
  match ← tryL (do
      let f ← rd winV "CreateNamedPipe"; let c ← rd winV "FILE_FLAG_OVERLAPPED"; let q ← lift (barM m c); let c ← rd winV "FILE_FLAG_FIRST_PIPE_INSTANCE"; let q ← lift (barM q c)
      let b ← rd winV "PIPE_TYPE_MESSAGE"; let c ← rd winV "PIPE_READMODE_MESSAGE"; let r ← lift (barM b c); let c ← rd winV "PIPE_WAIT"; let r ← lift (barM r c)
      let t ← rd winV "NMPWAIT_WAIT_FOREVER"; let u ← rd winV "NULL"; let h ← app f [a, q, r, .int 1, .int x, .int z, t, u]; return h) ["OSError"] with
  | .inl e => do
    if 100 ≤ n then fail e else do
      let c ← fn "exc.winerror" [excObj e]; let p ← rd winV "ERROR_PIPE_BUSY"; let d ← rd winV "ERROR_ACCESS_DENIED"
      if (← lift (inC c (V.list [p, d]))) = true then return .inl (n + 1) else fail e
  | .inr h => return .inr (h, a)
def NameTurn (m : V) (x z : Int) (w : World) (n : Nat) (s : S) (y : R (Nat ⊕ (V × V))) : Prop := On (w.ask "arbitrary_address" [.str (cs "AF_PIPE")] s) y fun a s =>
  Caught (fun r : R V => ReadP (.meth (cs "_winapi")) "CreateNamedPipe" w s r fun f s => ReadP (.meth (cs "_winapi")) "FILE_FLAG_OVERLAPPED" w s r fun c s => BarAt m c s r fun q s => ReadP (.meth (cs "_winapi")) "FILE_FLAG_FIRST_PIPE_INSTANCE" w s r fun c s => BarAt q c s r fun q s =>
      ReadP (.meth (cs "_winapi")) "PIPE_TYPE_MESSAGE" w s r fun b s => ReadP (.meth (cs "_winapi")) "PIPE_READMODE_MESSAGE" w s r fun c s => BarAt b c s r fun u s => ReadP (.meth (cs "_winapi")) "PIPE_WAIT" w s r fun c s => BarAt u c s r fun u s =>
      ReadP (.meth (cs "_winapi")) "NMPWAIT_WAIT_FOREVER" w s r fun t s => ReadP (.meth (cs "_winapi")) "NULL" w s r fun v s => Called f [a, q, u, .int 1, .int x, .int z, t, v] [] w s r fun h s => r = (.ok h, s)) ["OSError"] y
    (fun e s => (100 ≤ n → y = (.error e, s)) ∧ (¬100 ≤ n → On (w.ask "exc.winerror" [excObj e] s) y fun c s => ReadP (.meth (cs "_winapi")) "ERROR_PIPE_BUSY" w s y fun p s => ReadP (.meth (cs "_winapi")) "ERROR_ACCESS_DENIED" w s y fun d s =>
      InC c (V.list [p, d]) w s y fun b s => (b = true → y = (.ok (.inl (n + 1)), s)) ∧ (¬b = true → y = (.error e, s)))) fun h s => y = (.ok (.inr (h, a)), s)
theorem nameTurn_iff {m x z w} (n s y) : NameTurn m x z w n s y ↔ Gives (nameTurn m x z n) w s y := by
  unfold NameTurn nameTurn; repeat' first | with_reducible refine step_iff (fun _ h => bar_iff h) fun _ _ => ?_ | cp1
/-- The other end is opened and the two are joined; p is the handle and the address, c the access and d duplex. -/
def joinEnds (p : V × V) (c d : V) : L V := do
  let f ← rd winV "CreateFile"; let u ← rd winV "NULL"; let x ← rd winV "OPEN_EXISTING"; let l ← rd winV "FILE_FLAG_OVERLAPPED"; let v ← rd winV "NULL"
  let h ← app f [p.2, c, .int 0, u, x, l, v]; let f ← rd winV "SetNamedPipeHandleState"; let m ← rd winV "PIPE_READMODE_MESSAGE"; let _ ← app f [h, m, .none, .none]
  let o ← me winV "ConnectNamedPipe" [p.1] [(cs "overlapped", .bool true)]; let r ← lift (unpackZ 2 (← me o "GetOverlappedResult" [.bool true]))
  if (← is (← lift (eqM (other r) (.int 0)))) = true then do
    let a ← fn "PipeConnection" [p.1] [(cs "writable", d)]; let b ← fn "PipeConnection" [h] [(cs "readable", d)]; return V.list [a, b]
  else fail (builtinX "AssertionError" [] [])
def JoinEnds (p : V × V) (c d : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "_winapi")) "CreateFile" w s y fun f s => ReadP (.meth (cs "_winapi")) "NULL" w s y fun u s => ReadP (.meth (cs "_winapi")) "OPEN_EXISTING" w s y fun x s =>
  ReadP (.meth (cs "_winapi")) "FILE_FLAG_OVERLAPPED" w s y fun l s => ReadP (.meth (cs "_winapi")) "NULL" w s y fun v s => Called f [p.2, c, .int 0, u, x, l, v] [] w s y fun h s => ReadP (.meth (cs "_winapi")) "SetNamedPipeHandleState" w s y fun f s =>
  ReadP (.meth (cs "_winapi")) "PIPE_READMODE_MESSAGE" w s y fun m s => Called f [h, m, .none, .none] [] w s y fun _ s => MethK (.meth (cs "_winapi")) "ConnectNamedPipe" [p.1] [(cs "overlapped", .bool true)] w s y fun o s =>
  MethK o "GetOverlappedResult" [.bool true] [] w s y fun r s => UnpackZ 2 r w s y fun r s => Compared (other r) (.int 0) w s y fun e s => Truth e w s y fun e s =>
    (e = true → On (w.ask "PipeConnection" [p.1] s [(cs "writable", d)]) y fun a s => On (w.ask "PipeConnection" [h] s [(cs "readable", d)]) y fun b s => y = (.ok (V.list [a, b]), s)) ∧ (¬e = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem joinEnds_iff {p c d w s y} : JoinEnds p c d w s y ↔ Gives (joinEnds p c d) w s y := by unfold JoinEnds joinEnds; ck
/-- Pipe() of Windows; a is duplex. -/
def pipeW (a : Option V) : L V := do
  if (← is (dflt a (.bool true))) = true then do
    let m ← rd winV "PIPE_ACCESS_DUPLEX"; let r ← rd winV "GENERIC_READ"; let x ← rd winV "GENERIC_WRITE"; let c ← lift (barM r x)
    let p ← loop (nameTurn m 65536 65536) 0; joinEnds p c (dflt a (.bool true))
  else do let m ← rd winV "PIPE_ACCESS_INBOUND"; let c ← rd winV "GENERIC_WRITE"; let p ← loop (nameTurn m 0 65536) 0; joinEnds p c (dflt a (.bool true))
def PipeWAt (a : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a (.bool true) d → Truth d w s y fun b s =>
  (b = true → ReadP (.meth (cs "_winapi")) "PIPE_ACCESS_DUPLEX" w s y fun m s => ReadP (.meth (cs "_winapi")) "GENERIC_READ" w s y fun r s => ReadP (.meth (cs "_winapi")) "GENERIC_WRITE" w s y fun x s => BarAt r x s y fun c s =>
    Behind (Runs (NameTurn m 65536 65536 w) 0 s) y fun p s => JoinEnds p c d w s y) ∧
  (¬b = true → ReadP (.meth (cs "_winapi")) "PIPE_ACCESS_INBOUND" w s y fun m s => ReadP (.meth (cs "_winapi")) "GENERIC_WRITE" w s y fun c s => Behind (Runs (NameTurn m 0 65536 w) 0 s) y fun p s => JoinEnds p c d w s y)
theorem pipeW_iff {a w s y} : PipeWAt a w s y ↔ Gives (pipeW a) w s y := by
  unfold PipeWAt pipeW; rw [one_iff fun _ => arg_iff]
  repeat' first | exact behind_iff (fun _ => gives_loop nameTurn_iff) fun _ _ => joinEnds_iff | with_reducible refine step_iff (fun _ h => bar_iff h) fun _ _ => ?_ | cp1

/-! ### SocketListener and SocketClient (:643-691) -/
structure SockArgs where
  self : V
  address : V
  family : V
  backlog : Option V := none
def sockBind (o a b : V) : L V := do
  let _ ← me (← rd o "_socket") "setblocking" [.bool true]; let _ ← me (← rd o "_socket") "bind" [a]; let _ ← me (← rd o "_socket") "listen" [b]; let n ← me (← rd o "_socket") "getsockname"; let _ ← sets o "_address" n; return .none
def SockBind (o a b : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_socket" w s y fun k s => MethK k "setblocking" [.bool true] [] w s y fun _ s => ReadP o "_socket" w s y fun k s => MethK k "bind" [a] [] w s y fun _ s =>
  ReadP o "_socket" w s y fun k s => MethK k "listen" [b] [] w s y fun _ s => ReadP o "_socket" w s y fun k s => MethK k "getsockname" [] [] w s y fun n s => Put o "_address" n w s y fun s => y = (.ok .none, s)
theorem sockBind_iff {o a b w s y} : SockBind o a b w s y ↔ Gives (sockBind o a b) w s y := by unfold SockBind sockBind; ck
/-- The part of the try statement -/
def sockOpen (o a b : V) : L V := do
  if (← is (← lift (eqM (← rd (cls "os") "name") (.str (cs "posix"))))) = true then do
    let p ← rd (← rd o "_socket") "setsockopt"; let l ← rd sockV "SOL_SOCKET"; let r ← rd sockV "SO_REUSEADDR"; let _ ← app p [l, r, .int 1]; sockBind o a b
  else sockBind o a b
def SockOpen (o a b : V) (w : World) (s : S) (y : R V) : Prop := ReadP (.meth (cs "os")) "name" w s y fun n s => Compared n (.str (cs "posix")) w s y fun e s => Truth e w s y fun e s =>
  (e = true → ReadP o "_socket" w s y fun k s => ReadP k "setsockopt" w s y fun p s => ReadP (.meth (cs "socket")) "SOL_SOCKET" w s y fun l s => ReadP (.meth (cs "socket")) "SO_REUSEADDR" w s y fun r s => Called p [l, r, .int 1] [] w s y fun _ s => SockBind o a b w s y) ∧
  (¬e = true → SockBind o a b w s y)
theorem sockOpen_iff {o a b w s y} : SockOpen o a b w s y ↔ Gives (sockOpen o a b) w s y := by unfold SockOpen sockOpen; ck <;> exact sockBind_iff
/-- What is done when the socket listens -/
def sockKeep (o a f : V) : L V := do
  let _ ← sets o "_family" f; let _ ← sets o "_last_accepted" .none
  if (← lift (isTxt f "AF_UNIX")) = true then do
    if (← is (← fn "util.is_abstract_socket_namespace" [a])) = true then do let _ ← sets o "_unlink" .none; return .none
    else do let u ← fn "util.Finalize" [o, cls "os.unlink"] [(cs "args", V.list [a]), (cs "exitpriority", .int 0)]; let _ ← sets o "_unlink" u; return .none
  else do let _ ← sets o "_unlink" .none; return .none
def SockKeep (o a f : V) (w : World) (s : S) (y : R V) : Prop := Put o "_family" f w s y fun s => Put o "_last_accepted" .none w s y fun s => IsTxt f "AF_UNIX" w s y fun e s =>
  (e = true → On (w.ask "util.is_abstract_socket_namespace" [a] s) y fun b s => Truth b w s y fun b s => (b = true → Put o "_unlink" .none w s y fun s => y = (.ok .none, s)) ∧
    (¬b = true → On (w.ask "util.Finalize" [o, .meth (cs "os.unlink")] s [(cs "args", V.list [a]), (cs "exitpriority", .int 0)]) y fun u s => Put o "_unlink" u w s y fun s => y = (.ok .none, s))) ∧
  (¬e = true → Put o "_unlink" .none w s y fun s => y = (.ok .none, s))
theorem sockKeep_iff {o a f w s y} : SockKeep o a f w s y ↔ Gives (sockKeep o a f) w s y := by unfold SockKeep sockKeep; ck
def sockInit (a : SockArgs) : L V := do
  let k ← rd sockV "socket"; let n ← fn "getattr" [sockV, a.family]; let k ← app k [n]; let _ ← sets a.self "_socket" k
  match ← tryL (sockOpen a.self a.address (dflt a.backlog (.int 1))) ["OSError"] with
  | .inl e => do let _ ← me (← rd a.self "_socket") "close" [] (handling e); fail e
  | .inr _ => sockKeep a.self a.address a.family
def SockInitAt (a : SockArgs) (w : World) (s : S) (y : R V) : Prop := ∀ b, Arg a.backlog (.int 1) b → ReadP (.meth (cs "socket")) "socket" w s y fun k s => On (w.ask "getattr" [.meth (cs "socket"), a.family] s) y fun n s => Called k [n] [] w s y fun k s =>
  Put a.self "_socket" k w s y fun s => Caught (SockOpen a.self a.address b w s) ["OSError"] y (fun e s => ReadP a.self "_socket" w s y fun k s => MethK k "close" [] (handling e) w s y fun _ s => y = (.error e, s)) fun _ s => SockKeep a.self a.address a.family w s y
theorem sockInit_iff {a w s y} : SockInitAt a w s y ↔ Gives (sockInit a) w s y := by unfold SockInitAt sockInit; rw [one_iff fun _ => arg_iff]; ck <;> first | exact sockOpen_iff | exact sockKeep_iff
def sockAccept (o : V) : L V := do
  let l ← lift (unpackZ 2 (← me (← rd o "_socket") "accept")); let _ ← sets o "_last_accepted" (other l); let _ ← me (one l) "setblocking" [.bool true]; let h ← me (one l) "detach"; let c ← fn "Connection" [h]; return c
def SockAcceptAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_socket" w s y fun k s => MethK k "accept" [] [] w s y fun p s => UnpackZ 2 p w s y fun l s => Put o "_last_accepted" (other l) w s y fun s =>
  MethK (one l) "setblocking" [.bool true] [] w s y fun _ s => MethK (one l) "detach" [] [] w s y fun h s => On (w.ask "Connection" [h] s) y fun c s => y = (.ok c, s)
theorem sockAccept_iff {o w s y} : SockAcceptAt o w s y ↔ Gives (sockAccept o) w s y := by unfold SockAcceptAt sockAccept; ck
/-- The part behind finally; h says which exception is on its way. -/
def sockUnlink (o : V) (h : Names) : L V := do let u ← rd o "_unlink"; if u = .none then return .none else do let _ ← sets o "_unlink" .none; let _ ← app u [] h; return .none
def SockUnlink (o : V) (h : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "_unlink" w s y fun u s => (u = .none → y = (.ok .none, s)) ∧ (¬u = .none → Put o "_unlink" .none w s y fun s => Called u [] h w s y fun _ s => y = (.ok .none, s))
theorem sockUnlink_iff {o h w s y} : SockUnlink o h w s y ↔ Gives (sockUnlink o h) w s y := by unfold SockUnlink sockUnlink; ck
def sockClose (o : V) : L V := do
  match ← tryL (do let v ← me (← rd o "_socket") "close"; return v) ["BaseException"] with
  | .inl e => do let _ ← sockUnlink o (handling e); fail e
  | .inr _ => sockUnlink o []
def SockCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun r : R V => ReadP o "_socket" w s r fun k s => MethK k "close" [] [] w s r fun v s => r = (.ok v, s)) ["BaseException"] y
  (fun e s => Behind (SockUnlink o (handling e) w s) y fun _ s => y = (.error e, s)) fun _ s => SockUnlink o [] w s y
theorem sockClose_iff {o w s y} : SockCloseAt o w s y ↔ Gives (sockClose o) w s y := by
  unfold SockCloseAt sockClose; ck <;> first | exact behind_iff (fun _ => sockUnlink_iff) fun _ _ => gives_raise | exact sockUnlink_iff
def sockClient (a : V) : L V := do
  let f ← fn "address_type" [a]; let k ← rd sockV "socket"; let n ← fn "getattr" [sockV, f]; let k ← app k [n]
  withA k fun s => do let _ ← me s "setblocking" [.bool true]; let _ ← me s "connect" [a]; let h ← me s "detach"; let c ← fn "Connection" [h]; return c
def SockClientAt (a : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "address_type" [a] s) y fun f s => ReadP (.meth (cs "socket")) "socket" w s y fun k s => On (w.ask "getattr" [.meth (cs "socket"), f] s) y fun n s => Called k [n] [] w s y fun k s =>
  WithA k (fun k s r => MethK k "setblocking" [.bool true] [] w s r fun _ s => MethK k "connect" [a] [] w s r fun _ s => MethK k "detach" [] [] w s r fun h s => On (w.ask "Connection" [h] s) r fun c s => r = (.ok c, s)) w s y
theorem sockClient_iff {a w s y} : SockClientAt a w s y ↔ Gives (sockClient a) w s y := by unfold SockClientAt sockClient; ck
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
