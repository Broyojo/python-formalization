import PyLean.TextLibs.Sk.Files
import PyLean.TextLibs.Sl.Conn

/-! Lib/socket.py:579-681, 812-978: recv_fds, _fallback_socketpair, socketpair, getfqdn, create_connection, has_dualstack_ipv6 and create_server, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### recv_fds (:579-597) -/
/-- The value of the kind of v, bytes or a bytearray, with t in it -/
def rawAs (v : V) (t : T) : V := .dict (V.list [.meth (kindName v), .str t])
/-- `v * z` for a v that is no object and the size z of an item, an int: a number is computed, a text, bytes, a bytearray, a tuple and a list are repeated, and None and a dict have no `*` (Objects/abstract.c:1155-1190, 1008-1062); s names a new list. -/
def timesV (v z : V) (s : S) : Except X V := match numOf z with
  | none => .error badShape
  | some j => match kdOf v with
    | .num i => .ok (.int (i * j))
    | .flt x => asF j (F64.mul x)
    | .str t => .ok (.str (List.replicate j.toNat t).flatten)
    | .raw t => .ok (rawAs v (List.replicate j.toNat t).flatten)
    | .tup l => .ok (V.list (List.replicate j.toNat l).flatten)
    | .lst l => .ok (newV s 0 (V.list (List.replicate j.toNat l).flatten))
    | .other => .error (noOpX "*" v z)
def timesM (v z : V) : M V := if isObj v = true then call "*" [v, z] else fun _ s => (timesV v z s, s)
def TimesV (v z : V) (s : S) (r : Except X V) : Prop := (numOf z = none → r = .error badShape) ∧ ∀ j, numOf z = some j →
  (∀ i, kdOf v = .num i → r = .ok (.int (i * j))) ∧
  (∀ x, kdOf v = .flt x → ((F64.ofInt j).isInf = true → r = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float"))) ∧ (¬(F64.ofInt j).isInf = true → r = .ok (fltV (F64.mul x (F64.ofInt j))))) ∧
  (∀ t, kdOf v = .str t → r = .ok (.str (List.replicate j.toNat t).flatten)) ∧ (∀ t, kdOf v = .raw t → r = .ok (.dict (V.list [.meth (kindName v), .str (List.replicate j.toNat t).flatten]))) ∧
  (∀ l, kdOf v = .tup l → r = .ok (V.list (List.replicate j.toNat l).flatten)) ∧ (∀ l, kdOf v = .lst l → r = .ok (newV s 0 (V.list (List.replicate j.toNat l).flatten))) ∧
  (kdOf v = .other → r = .error (typeX (cs "unsupported operand type(s) for *: '" ++ (kindName v ++ (cs "' and '" ++ (kindName z ++ cs "'"))))))
theorem timesV_iff {v z s r} : TimesV v z s r ↔ r = timesV v z s := by
  unfold TimesV timesV asF; cases numOf z with
  | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩
  | some j =>
    refine Iff.trans ⟨fun g => g.2 j rfl, fun g => ⟨fun e => (by cases e), fun _ e => by cases e; exact g⟩⟩ ?_
    cases kdOf v <;> simp [bigX, noOpX, rawAs, V.list, typeX] <;> split <;> simp_all
def Times {β : Type} (v z : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "*" [v, z] s) y K) ∧ (¬isObj v = true →
  ∀ r, TimesV v z s r → (∀ v, r = .ok v → K v s) ∧ ∀ e, r = .error e → y = (.error e, s))
theorem times_iff {β : Type} {v z w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Times v z w s y K ↔ y = Then (timesM v z w s) k := by
  unfold Times timesM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [one_iff fun _ => timesV_iff]; cases timesV v z s with
  | ok v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ (h _ _)
  | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact g⟩⟩
/-- `d[:len(d) - (len(d) % fds.itemsize)]` -/
def wholeM (d fds : V) : M V := match rawIn d with
  | none => raise badShape
  | some b => do let z ← readP fds "itemsize"; match numOf z with | some i => if 0 < i then return rawAs d (b.take (b.length - b.length % i.toNat)) else raise badShape | none => raise badShape
def Whole {β : Type} (d fds : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ b, rawIn d = some b → ReadP fds "itemsize" w s y fun z s =>
  (∀ i, numOf z = some i → (0 < i → ∀ u, u = b.take (b.length - b.length % i.toNat) → K (rawAs d u) s) ∧ (¬0 < i → y = (.error badShape, s))) ∧ (numOf z = none → y = (.error badShape, s))) ∧ (rawIn d = none → y = (.error badShape, s))
theorem whole_iff {β : Type} {d f w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Whole d f w s y K ↔ y = Then (wholeM d f w s) k := by
  unfold Whole wholeM; rw [opt_two]; cases rawIn d with
  | none => exact Iff.rfl
  | some b =>
    dsimp only; rw [bind_run, then_then]; refine readP_iff fun z s => ?_
    rw [opt_two]; cases numOf z with
    | none => exact Iff.rfl
    | some i => dsimp only; rw [ite_run, then_ite]; refine if_iff ?_ Iff.rfl; rw [one_iff fun _ => Iff.rfl]; exact h _ _
def takeIn (P : Plat) (fds v : V) : M Unit := do
  let c ← unpackN 3 v
  if (← eqP P (nthV c 0) (cls "SOL_SOCKET")) = true then do
    if (← eqP P (nthV c 1) (cls "SCM_RIGHTS")) = true then do let g ← readP fds "frombytes"; let _ ← callV g [← wholeM (nthV c 2) fds]; return () else return ()
  else return ()
def TakeIn {β : Type} (P : Plat) (fds : V) (w : World) (y : R β) (v : V) (s : S) (K : S → Prop) : Prop := UnpackN 3 v w s y fun c s => EqP P (nthV c 0) (.meth (cs "SOL_SOCKET")) w s y fun b s =>
  (b = true → EqP P (nthV c 1) (.meth (cs "SCM_RIGHTS")) w s y fun b s => (b = true → ReadP fds "frombytes" w s y fun g s => Whole (nthV c 2) fds w s y fun d s => Called g [d] [] w s y fun _ s => K s) ∧ (¬b = true → K s)) ∧ (¬b = true → K s)
theorem takeIn_iff {β : Type} {P f v w s} {y : R β} {K} {k : Unit → S → R β} (h : ∀ s, K s ↔ y = k () s) : TakeIn P f w y v s K ↔ y = Then (takeIn P f v w s) k := by
  unfold TakeIn takeIn; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact unpackN_iff fun _ _ => eqP_iff fun _ _ => if_iff (eqP_iff fun _ _ => if_iff (readP_iff fun _ _ => whole_iff fun _ _ => called_iff fun _ _ => h _) (h _)) (h _)
/-- The arguments are sock, bufsize, maxfds and flags. -/
def recvFds (a : Plat × (V × V × V) × Option V) : M V := do
  let (P, (sock, size, maxfds), _) := a
  let m ← call "import" [st "array"]; let fds ← callV (← readP m "array") [st "i"]
  let f ← readP sock "recvmsg"; let n ← timesM maxfds (← readP fds "itemsize")
  let v ← unpackN 4 (← callV f [size, ← call "_socket.CMSG_LEN" [n]])
  let l ← iterM (nthV v 1); let _ ← eachM (takeIn P fds) l
  let r ← iterM fds; let r ← newM 0 (V.list r); return V.list [nthV v 0, r, nthV v 2, nthV v 3]
def RecvFdsAt (a : Plat × (V × V × V) × Option V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "array")] s) y fun m s => ReadP m "array" w s y fun g s => Called g [.str (cs "i")] [] w s y fun fds s =>
  ReadP a.2.1.1 "recvmsg" w s y fun f s => ReadP fds "itemsize" w s y fun z s => Times a.2.1.2.2 z w s y fun n s => On (w.ask "_socket.CMSG_LEN" [n] s) y fun n s => Called f [a.2.1.2.1, n] [] w s y fun r s =>
  UnpackN 4 r w s y fun v s => Iter (nthV v 1) w s y fun l s => Each (TakeIn a.1 fds w y) l s fun s => Iter fds w s y fun r s => y = (.ok (V.list [nthV v 0, newV s 0 (V.list r), nthV v 2, nthV v 3]), s)
theorem recvFds_iff {a w s y} : RecvFdsAt a w s y ↔ y = recvFds a w s := by
  obtain ⟨P, ⟨sock, size, maxfds⟩, fl⟩ := a
  unfold RecvFdsAt recvFds; simp only [bind_run]
  refine on_iff fun _ _ => readP_iff fun _ _ => called_iff fun fds _ => readP_iff fun _ _ => readP_iff fun _ _ => times_iff fun _ _ => on_iff fun _ _ => called_iff fun _ _ => unpackN_iff fun _ _ => iter_iff fun _ _ => ?_
  exact Ut.each_iff (P := TakeIn P fds w y) (f := takeIn P fds) (fun _ _ _ _ h => takeIn_iff h) fun _ => iter_iff fun _ _ => Iff.rfl

/-! ### Statements that do something behind an exception -/
/-- `try: m except: f; raise`, for every exception -/
def failM {α : Type} (m : M α) (f : M V) : M α := fun w s => match m w s with | (.ok v, s) => (.ok v, s) | (.error e, s) => Then (f w s) fun _ s => (.error e, s)
def Fail {α β : Type} (A : R α → Prop) (y : R β) (B : S → (S → Prop) → Prop) (K : α → S → Prop) : Prop := ∀ r, A r → (∀ e s, r = (.error e, s) → B s fun s => y = (.error e, s)) ∧ ∀ v s, r = (.ok v, s) → K v s
theorem fail_iff {α β : Type} {A : R α → Prop} {y : R β} {B K} {m : M α} {f : M V} {w s} {k : α → S → R β} (hA : ∀ r, A r ↔ r = m w s) (hB : ∀ s (e : X), (B s fun s' => y = (.error e, s')) ↔ y = Then (f w s) fun _ s' => (.error e, s'))
    (h : ∀ v s, K v s ↔ y = k v s) : Fail A y B K ↔ y = Then (failM m f w s) k := by
  unfold Fail failM; rw [one_iff hA]; rcases m w s with ⟨e | v, s⟩
  · refine Iff.trans ⟨fun g => g.1 e s rfl, fun g => ⟨fun _ _ q => (by cases q; exact g), fun _ _ q => by cases q⟩⟩ ((hB _ _).trans ?_)
    dsimp only; rcases f w s with ⟨_ | _, _⟩ <;> exact Iff.rfl
  · exact Iff.trans ⟨fun g => g.2 v s rfl, fun g => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact g⟩⟩ (h _ _)
/-- `try: m finally: f`, with more statements behind it -/
def lastM {α : Type} (m : M α) (f : M V) : M α := fun w s => Then (f w (m w s).2) fun _ s' => ((m w s).1, s')
def Last {α β : Type} (A : R α → Prop) (y : R β) (B : S → (S → Prop) → Prop) (K : α → S → Prop) : Prop := ∀ r, A r → B r.2 fun s => (∀ e, r.1 = .error e → y = (.error e, s)) ∧ ∀ v, r.1 = .ok v → K v s
theorem last_iff {α β : Type} {A : R α → Prop} {y : R β} {B K} {m : M α} {f : M V} {w s} {k : α → S → R β} (hA : ∀ r, A r ↔ r = m w s) (hB : ∀ s K' (k' : S → R β), (∀ s, K' s ↔ y = k' s) → (B s K' ↔ y = Then (f w s) fun _ s' => k' s'))
    (h : ∀ v s, K v s ↔ y = k v s) : Last A y B K ↔ y = Then (lastM m f w s) k := by
  unfold Last lastM; rw [one_iff hA, then_then]; refine hB _ _ _ fun s' => ?_
  rcases m w s with ⟨e | v, s⟩
  · exact ⟨fun g => g.1 e rfl, fun g => ⟨fun _ q => (by cases q; exact g), fun _ q => by cases q⟩⟩
  · exact Iff.trans ⟨fun g => g.2 v rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact g⟩⟩ (h _ _)
theorem methB {β : Type} {o n w} {y : R β} (s : S) (K' : S → Prop) (k' : S → R β) (h : ∀ s, K' s ↔ y = k' s) : (Meth o n [] w s y fun _ s => K' s) ↔ y = Then (meth o n [] w s) fun _ s' => k' s' := meth_iff fun _ _ => h _

/-! ### _fallback_socketpair (:613-669) -/
/-- `if a != b:` -/
def neP (P : Plat) (a b : V) : M Bool := if asks P a = true ∨ asks P b = true then isA "!=" [a, b] else return !((numP P a).isSome && decide (numP P a = numP P b))
def NeP {β : Type} (P : Plat) (a b : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (asks P a = true ∨ asks P b = true → IsA "!=" [a, b] w s y K) ∧
  (¬(asks P a = true ∨ asks P b = true) → ((∃ q, numP P a = some q ∧ numP P b = some q) → K false s) ∧ (¬(∃ q, numP P a = some q ∧ numP P b = some q) → K true s))
theorem neP_iff {β : Type} {P a b w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NeP P a b w s y K ↔ y = Then (neP P a b w s) k := by
  unfold NeP neP; rw [ite_run, then_ite]; refine if_iff (isA_iff h) ?_
  rw [same_num]; refine Iff.trans ?_ (h _ _); cases ((numP P a).isSome && decide (numP P a = numP P b)) <;> simp
/-- None, a bool, an int, a text, or a tuple of such values: `==` of two of them asks nobody. -/
def flat : V → Bool | .nil => true | .cons a l => plain a && flat l | v => plain v
def neT (a b : V) : M V := if flat a = true ∧ flat b = true then return .bool (!keyEq a b) else call "!=" [a, b]
def NeT {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (flat a = true ∧ flat b = true → (KeyEq a b → K (.bool false) s) ∧ (¬KeyEq a b → K (.bool true) s)) ∧ (¬(flat a = true ∧ flat b = true) → On (w.ask "!=" [a, b] s) y K)
theorem neT_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NeT a b w s y K ↔ y = Then (neT a b w s) k := by
  unfold NeT neT; rw [ite_run, then_ite]; refine if_iff ?_ (on_iff h)
  rw [keyEq_iff]; refine Iff.trans ?_ (h _ _); cases keyEq a b <;> simp
structure PairArgs where
  family : Option V := none
  type : Option V := none
  proto : Option V := none
/-- The two sockets that are connected with each other over the listening one l -/
def joined (host l f t p : V) : M (V × V) := do
  let _ ← meth l "bind" [V.list [host, .int 0]]; let _ ← meth l "listen"
  let (addr, port) ← unpackTwo (← Hs.front (← meth l "getsockname"))
  let c ← call "socket" [f, t, p]
  let g ← failM (do
    let _ ← meth c "setblocking" [.bool false]
    let _ ← tryX (meth c "connect" [V.list [addr, port]]) ["BlockingIOError", "InterruptedError"] fun _ => return .none
    let _ ← meth c "setblocking" [.bool true]
    let (g, _) ← unpackTwo (← meth l "accept"); return g) (meth c "close")
  return (g, c)
def Joined (host l f t p : V) (w : World) (s : S) (y : R (V × V)) : Prop :=
  Meth l "bind" [V.list [host, .int 0]] w s y fun _ s => Meth l "listen" [] w s y fun _ s => Meth l "getsockname" [] w s y fun a s => Hs.Front a w s y fun a s => UnpackTwo a w s y fun addr port s =>
  On (w.ask "socket" [f, t, p] s) y fun c s => Fail (fun r => Meth c "setblocking" [.bool false] w s r fun _ s =>
      Attempt (fun r => Meth c "connect" [V.list [addr, port]] w s r fun v s => r = (.ok v, s)) ["BlockingIOError", "InterruptedError"] r (fun _ s => Meth c "setblocking" [.bool true] w s r fun _ s => Meth l "accept" [] w s r fun a s => UnpackTwo a w s r fun g _ s => r = (.ok g, s))
        fun _ s => Meth c "setblocking" [.bool true] w s r fun _ s => Meth l "accept" [] w s r fun a s => UnpackTwo a w s r fun g _ s => r = (.ok g, s))
    y (fun s K => Meth c "close" [] w s y fun _ s => K s) fun g s => y = (.ok (g, c), s)
theorem joined_iff {h l f t p w s y} : Joined h l f t p w s y ↔ y = joined h l f t p w s := by
  unfold Joined joined; simp only [bind_run]
  refine meth_iff fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => Hs.front_iff fun _ _ => unpackTwo_iff fun _ _ _ => on_iff fun c _ => ?_
  refine fail_iff (fun r => ?_) (fun _ _ => meth_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  simp only [bind_run, try_run, then_else, pure_run, then_ok]
  exact meth_iff fun _ _ => attempt_iff (fun _ => meth_last) (fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => unpackTwo_iff fun _ _ _ => Iff.rfl) fun _ _ => meth_iff fun _ _ => meth_iff fun _ _ => unpackTwo_iff fun _ _ _ => Iff.rfl
def peerX : X := builtinX "ConnectionError" ["OSError"] (cs "Unexpected peer connection")
def judge (g c : V) : M V := do
  let a ← meth g "getsockname"; let b ← meth c "getpeername"
  if (← truthM (← neT a b)) = true then raise peerX else do
    let a ← meth c "getsockname"; let b ← meth g "getpeername"; if (← truthM (← neT a b)) = true then raise peerX else return .none
def Judge (g c : V) (w : World) (s : S) (y : R V) : Prop := Meth g "getsockname" [] w s y fun a s => Meth c "getpeername" [] w s y fun b s => NeT a b w s y fun v s => Truth v w s y fun n s => (n = true → y = (.error peerX, s)) ∧
  (¬n = true → Meth c "getsockname" [] w s y fun a s => Meth g "getpeername" [] w s y fun b s => NeT a b w s y fun v s => Truth v w s y fun n s => (n = true → y = (.error peerX, s)) ∧ (¬n = true → y = (.ok .none, s)))
theorem judge_iff {g c w s y} : Judge g c w s y ↔ y = judge g c w s := by
  unfold Judge judge; simp only [bind_run, ite_run]
  exact meth_iff fun _ _ => meth_iff fun _ _ => neT_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (meth_iff fun _ _ => meth_iff fun _ _ => neT_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
def badFamilyX : X := valueX (cs "Only AF_INET and AF_INET6 socket address families are supported")
def hostOf (P : Plat) (f : V) : M V := do if (← eqP P f (cls "AF_INET")) = true then return st "127.0.0.1" else if (← eqP P f (cls "AF_INET6")) = true then return st "::1" else raise badFamilyX
def HostOf {β : Type} (P : Plat) (f : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := EqP P f (.meth (cs "AF_INET")) w s y fun b s => (b = true → K (.str (cs "127.0.0.1")) s) ∧
  (¬b = true → EqP P f (.meth (cs "AF_INET6")) w s y fun b s => (b = true → K (.str (cs "::1")) s) ∧ (¬b = true → y = (.error (valueX (cs "Only AF_INET and AF_INET6 socket address families are supported")), s)))
theorem hostOf_iff {β : Type} {P f w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HostOf P f w s y K ↔ y = Then (hostOf P f w s) k := by
  unfold HostOf hostOf; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact eqP_iff fun _ _ => if_iff (h _ _) (eqP_iff fun _ _ => if_iff (h _ _) Iff.rfl)
/-- wasi: is sys.platform 'wasi'? -/
def fallback (a : Plat × Bool × PairArgs) : M V := do
  let (P, wasi, c) := a
  let f := dflt c.family (cls "AF_INET"); let t := dflt c.type (cls "SOCK_STREAM"); let p := dflt c.proto (.int 0)
  let host ← hostOf P f
  if (← neP P t (cls "SOCK_STREAM")) = true then raise (valueX (cs "Only SOCK_STREAM socket type is supported")) else do
    if (← neP P p (.int 0)) = true then raise (valueX (cs "Only protocol zero is supported")) else do
      let l ← call "socket" [f, t, p]
      let (g, c) ← lastM (joined host l f t p) (meth l "close")
      if wasi = true then return V.list [g, c] else do let _ ← failM (judge g c) (do let _ ← meth g "close"; meth c "close"); return V.list [g, c]
def FallbackAt (a : Plat × Bool × PairArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2.family (.meth (cs "AF_INET")) f → ∀ t, Arg a.2.2.type (.meth (cs "SOCK_STREAM")) t → ∀ p, Arg a.2.2.proto (.int 0) p →
  HostOf a.1 f w s y fun host s => NeP a.1 t (.meth (cs "SOCK_STREAM")) w s y fun n s => (n = true → y = (.error (valueX (cs "Only SOCK_STREAM socket type is supported")), s)) ∧
  (¬n = true → NeP a.1 p (.int 0) w s y fun n s => (n = true → y = (.error (valueX (cs "Only protocol zero is supported")), s)) ∧ (¬n = true → On (w.ask "socket" [f, t, p] s) y fun l s =>
    Last (Joined host l f t p w s) y (fun s K => Meth l "close" [] w s y fun _ s => K s) fun r s => (a.2.1 = true → y = (.ok (V.list [r.1, r.2]), s)) ∧
      (¬a.2.1 = true → Fail (Judge r.1 r.2 w s) y (fun s K => Meth r.1 "close" [] w s y fun _ s => Meth r.2 "close" [] w s y fun _ s => K s) fun _ s => y = (.ok (V.list [r.1, r.2]), s))))
theorem fallback_iff {a w s y} : FallbackAt a w s y ↔ y = fallback a w s := by
  obtain ⟨P, wasi, c⟩ := a
  unfold FallbackAt fallback; dsimp only; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  refine hostOf_iff fun _ _ => neP_iff fun _ _ => if_iff Iff.rfl (neP_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => ?_))
  refine last_iff (fun _ => joined_iff) (fun s K' k' h => methB s K' k' h) fun r _ => if_iff Iff.rfl ?_
  exact fail_iff (fun _ => judge_iff) (fun _ _ => by rw [bind_run, then_then]; exact meth_iff fun _ _ => meth_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### socketpair (:672-681) -/
/-- AF_UNIX is there exactly when it has a number. -/
def socketpairM (a : Plat × PairArgs) : M V := do
  let f := dflt a.2.family .none; let t := dflt a.2.type (cls "SOCK_STREAM"); let p := dflt a.2.proto (.int 0)
  let f := if f = .none then (if (a.1 (cs "AF_UNIX")).isSome = true then cls "AF_UNIX" else cls "AF_INET") else f
  let (x, z) ← unpackTwo (← call "_socket.socketpair" [f, t, p])
  let x ← call "socket" [f, t, p, ← meth x "detach"]; let z ← call "socket" [f, t, p, ← meth z "detach"]; return V.list [x, z]
def SocketpairAt (a : Plat × PairArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.family .none f → ∀ t, Arg a.2.type (.meth (cs "SOCK_STREAM")) t → ∀ p, Arg a.2.proto (.int 0) p →
  ∀ u, ((f = .none → u = if (a.1 (cs "AF_UNIX")).isSome = true then .meth (cs "AF_UNIX") else .meth (cs "AF_INET")) ∧ (¬f = .none → u = f)) →
  On (w.ask "_socket.socketpair" [u, t, p] s) y fun r s => UnpackTwo r w s y fun x z s => Meth x "detach" [] w s y fun n s => On (w.ask "socket" [u, t, p, n] s) y fun x s => Meth z "detach" [] w s y fun n s => On (w.ask "socket" [u, t, p, n] s) y fun z s => y = (.ok (V.list [x, z]), s)
theorem socketpair_iff {a w s y} : SocketpairAt a w s y ↔ y = socketpairM a w s := by
  unfold SocketpairAt socketpairM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => pick_iff]; simp only [bind_run]
  exact on_iff fun _ _ => unpackTwo_iff fun _ _ _ => meth_iff fun _ _ => on_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### getfqdn (:812-836) -/
def white (c : Nat) : Bool := (9 ≤ c && c ≤ 13) || c == 32
/-- `v.strip()` -/
def stripM (v : V) : M V := match rawIn v with | some b => return rawAs v (trimBy white b) | none => textOr v (fun t => return .str (strip t)) (meth v "strip")
def Strip {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ b, rawIn v = some b → ∀ u, TrimBy white b u → K (rawAs v u) s) ∧ (rawIn v = none → TextOr v (fun t => ∀ u, Trim t u → K (.str u) s) (Meth v "strip" [] w s y K))
theorem strip_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Strip v w s y K ↔ y = Then (stripM v w s) k := by
  unfold Strip stripM; rw [opt_two]; cases rawIn v with
  | some b => dsimp only; rw [one_iff fun _ => trimBy_iff]; exact h _ _
  | none => exact textOr_then (fun t => by rw [one_iff fun _ => trim_iff]; exact h _ _) (meth_iff h)
/-- The first of l with a dot in it, else d -/
def dotted (k : Kinds) (d : V) : List V → M V | [] => return d | v :: l => do if (← hasC k "." (asText k v)) = true then return v else dotted k d l
def Dotted (k : Kinds) (d : V) (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok d, s) | v :: l, s => ∀ m, ((∀ t, k.see v = .str t → m = .str t) ∧ ((∀ t, k.see v ≠ .str t) → m = v)) → HasC k "." m w s y fun b s => (b = true → y = (.ok v, s)) ∧ (¬b = true → Dotted k d w y l s)
theorem dotted_iff {k d w y} : ∀ {l s}, Dotted k d w y l s ↔ y = dotted k d l w s
  | [], _ => Iff.rfl
  | _ :: _, _ => by unfold Dotted dotted; rw [one_iff fun _ => asText_iff]; simp only [bind_run, ite_run]; exact hasC_iff fun _ _ => if_iff Iff.rfl dotted_iff
/-- A list with d in front of its members, which are then gone through; another object is told insert(0, d). -/
def ahead (d v : V) : M (List V) := match v with | .dict (.dict l) => (match l.members with | some l => return d :: l | none => raise badShape) | v => do let _ ← meth v "insert" [.int 0, d]; iterM v
def Ahead (d v : V) (w : World) (s : S) (y : R V) (K : List V → S → Prop) : Prop := (∀ l, v = .dict (.dict l) → (∀ m, l.members = some m → K (d :: m) s) ∧ (l.members = none → y = (.error badShape, s))) ∧
  ((∀ l, v ≠ .dict (.dict l)) → Meth v "insert" [.int 0, d] w s y fun _ s => Iter v w s y K)
theorem ahead_iff {d v w s} {y : R V} {K} {k : List V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : Ahead d v w s y K ↔ y = Then (ahead d v w s) k := by
  have o : (Meth v "insert" [.int 0, d] w s y fun _ s => Iter v w s y K) ↔ y = Then ((do let _ ← meth v "insert" [.int 0, d]; iterM v : M (List V)) w s) k := by rw [bind_run, then_then]; exact meth_iff fun _ _ => iter_iff h
  unfold Ahead ahead; split
  · rename_i l
    refine Iff.trans ⟨fun g => g.1 l rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => absurd rfl (e l)⟩⟩ ?_
    rw [opt_two]; cases l.members with | some m => exact h _ _ | none => exact Iff.rfl
  · rename_i ne; exact Iff.trans ⟨fun g => g.2 ne, fun g => ⟨fun _ e => absurd e (ne _), fun _ => g⟩⟩ o
def fqdnM (a : Kinds × Option V) : M V := do
  let n ← stripM (asText a.1 (dflt a.2 (st "")))
  let here ← (do if (← truthM n) = true then Tm.oneOf n ["0.0.0.0", "::"] else return true : M Bool)
  let n ← (if here = true then call "gethostname" [] else return n : M V)
  match ← tryE (do unpackN 3 (← call "gethostbyaddr" [n])) ["OSError"] with
  | .inl _ => return n
  | .inr l => do let m ← ahead (nthV l 0) (nthV l 1); dotted a.1 (nthV l 0) m
def FqdnAt (a : Kinds × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.2 (.str []) v → ∀ n, ((∀ t, a.1.see v = .str t → n = .str t) ∧ ((∀ t, a.1.see v ≠ .str t) → n = v)) → Strip n w s y fun n s =>
  let Go : V → S → Prop := fun n s => Attempt (fun r => On (w.ask "gethostbyaddr" [n] s) r fun v s => UnpackN 3 v w s r fun l s => r = (.ok l, s)) ["OSError"] y (fun _ s => y = (.ok n, s)) fun l s => Ahead (nthV l 0) (nthV l 1) w s y fun m s => Dotted a.1 (nthV l 0) w y m s
  let Here : S → Prop := fun s => On (w.ask "gethostname" [] s) y Go
  Truth n w s y fun b s => (b = true → Tm.OneOf n w y (fun b s => (b = true → Here s) ∧ (¬b = true → Go n s)) ["0.0.0.0", "::"] s) ∧ (¬b = true → Here s)
theorem fqdn_iff {a w s y} : FqdnAt a w s y ↔ y = fqdnM a w s := by
  unfold FqdnAt fqdnM; rw [one_iff fun _ => arg_iff, one_iff fun _ => asText_iff]; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok, tryE_run]
  have go : ∀ n s, (Attempt (fun r => On (w.ask "gethostbyaddr" [n] s) r fun v s => UnpackN 3 v w s r fun l s => r = (.ok l, s)) ["OSError"] y (fun _ s => y = (.ok n, s)) fun l s => Ahead (nthV l 0) (nthV l 1) w s y fun m s => Dotted a.1 (nthV l 0) w y m s) ↔ _ :=
    fun n s => attempt_iff (m := Then (w.ask "gethostbyaddr" [n] s) fun v s => unpackN 3 v w s) (fun _ => on_iff fun _ _ => (unpackN_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])) (fun _ _ => Iff.rfl) fun _ _ => ahead_iff fun _ _ => dotted_iff
  refine strip_iff fun _ _ => truth_iff fun _ _ => if_iff (Tm.oneOf_iff fun _ _ => if_iff (on_iff fun _ _ => go _ _) (go _ _)) ?_
  exact on_iff fun _ _ => go _ _

/-! ### create_connection (:841-889) -/
structure ConnArgs where
  address : V
  timeout : Option V := none
  source : Option V := none
  all : Option V := none
/-- The default of timeout, an object of the module's own (:239 of Lib/socket.py, `object()`): it is no other value, and may be given like one. -/
def defaultTime : V := cls "socket._GLOBAL_DEFAULT_TIMEOUT"
/-- What is done with the new socket k: settimeout() is called unless timeout is this object. -/
def reach (k sa t src : V) : M V := do
  let _ ← (if t = defaultTime then return .none else meth k "settimeout" [t] : M V)
  if (← truthM src) = true then do let _ ← meth k "bind" [src]; meth k "connect" [sa] else meth k "connect" [sa]
def Reach (k sa t src : V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : S → Prop := fun s => Truth src w s y fun b s => (b = true → Meth k "bind" [src] w s y fun _ s => Meth k "connect" [sa] w s y fun v s => y = (.ok v, s)) ∧ (¬b = true → Meth k "connect" [sa] w s y fun v s => y = (.ok v, s))
  (t = .meth (cs "socket._GLOBAL_DEFAULT_TIMEOUT") → Go s) ∧ (¬t = .meth (cs "socket._GLOBAL_DEFAULT_TIMEOUT") → Meth k "settimeout" [t] w s y fun _ s => Go s)
theorem reach_iff {k sa t src w s y} : Reach k sa t src w s y ↔ y = reach k sa t src w s := by
  unfold Reach reach; dsimp only; simp only [bind_run, ite_run, then_ite, pure_run, then_ok]
  exact if_iff (truth_iff fun _ _ => if_iff (meth_iff fun _ _ => meth_last) meth_last) (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => meth_last) meth_last)
/-- An OSError e is put into the list old, which is emptied before when all_errors is not true; then the socket is closed when there is one. -/
def noted (all : V) (old : List X) (e : X) (k : V) : M (List X) := do
  let l := (if (← truthM all) = true then old else []) ++ [e]
  if k = .none then return l else do let _ ← meth k "close"; return l
def Noted {β : Type} (all : V) (old : List X) (e : X) (k : V) (w : World) (s : S) (y : R β) (K : List X → S → Prop) : Prop := Truth all w s y fun b s => ∀ l, l = (if b = true then old else []) ++ [e] → (k = .none → K l s) ∧ (¬k = .none → Meth k "close" [] w s y fun _ s => K l s)
theorem noted_iff {β : Type} {all old e q w s} {y : R β} {K} {k : List X → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Noted all old e q w s y K ↔ y = Then (noted all old e q w s) k := by
  unfold Noted noted; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  refine truth_iff fun _ _ => ?_; rw [one_iff fun _ => Iff.rfl]; exact if_iff (h _ _) (meth_iff fun _ _ => h _ _)
/-- Each entry in turn: the first socket that is connected is the answer, else the exceptions that are left at the end. -/
def tries (t src all : V) : List V → List X → M (V ⊕ List X)
  | [], old => return .inr old
  | v :: l, old => do
    let v ← unpackN 5 v
    match ← tryE (call "socket" [nthV v 0, nthV v 1, nthV v 2]) ["OSError"] with
    | .inl e => do let old ← noted all old e .none; tries t src all l old
    | .inr k => do match ← tryE (reach k (nthV v 4) t src) ["OSError"] with | .inr _ => return .inl k | .inl e => do let old ← noted all old e k; tries t src all l old
def Tries (t src all : V) (w : World) (y : R V) (End : List X → S → Prop) : List V → List X → S → Prop
  | [], old, s => End old s
  | v :: l, old, s => UnpackN 5 v w s y fun v s => Or (w.ask "socket" [nthV v 0, nthV v 1, nthV v 2] s) ["OSError"] y (fun e s => Noted all old e .none w s y fun old s => Tries t src all w y End l old s) fun k s =>
    Attempt (Reach k (nthV v 4) t src w s) ["OSError"] y (fun e s => Noted all old e k w s y fun old s => Tries t src all w y End l old s) fun _ s => y = (.ok k, s)
def groupM (all : V) (l : List X) : M V := do
  if l = [] then raise (builtinX "OSError" [] (cs "getaddrinfo returns an empty list"))
  else if (← truthM all) = true then raiseV (← call "ExceptionGroup" [st "create_connection failed", listV (l.map excObj)]) else raise (l.headD peerX)
def GroupAt (all : V) (l : List X) (w : World) (s : S) (y : R V) : Prop := (l = [] → y = (.error (builtinX "OSError" [] (cs "getaddrinfo returns an empty list")), s)) ∧
  (¬l = [] → Truth all w s y fun b s => (b = true → On (w.ask "ExceptionGroup" [.str (cs "create_connection failed"), listV (l.map excObj)] s) y fun g s => Raised g s y) ∧ (¬b = true → ∀ e r, l = e :: r → y = (.error e, s)))
theorem group_iff {all l w s y} : GroupAt all l w s y ↔ y = groupM all l w s := by
  unfold GroupAt groupM; cases l with
  | nil => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun q => absurd rfl q⟩⟩
  | cons e r =>
    refine Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun q => (by cases q), fun _ => g⟩⟩ ?_
    rw [if_neg (by simp)]; simp only [bind_run, ite_run]
    refine truth_iff fun _ _ => if_iff (on_iff fun _ _ => raised_iff) ⟨fun g => g e r rfl, fun g _ _ q => by cases q; exact g⟩
theorem tries_iff {t src all w y End} {k : List X → S → R V} (h : ∀ l s, End l s ↔ y = k l s) : ∀ {l old s}, Tries t src all w y End l old s ↔ y = Then (tries t src all l old w s) fun r s => match r with | .inl v => (.ok v, s) | .inr l => k l s
  | [], _, _ => h _ _
  | v :: l, old, s => by
    unfold Tries tries; simp only [bind_run, then_then, tryE_run, then_else]
    refine unpackN_iff fun _ _ => or_iff (fun _ _ => noted_iff fun _ _ => tries_iff h) fun _ _ => ?_
    exact attempt_iff (fun _ => reach_iff) (fun _ _ => noted_iff fun _ _ => tries_iff h) fun _ _ => Iff.rfl
def connectM (a : ConnArgs) : M V := do
  let (host, port) ← unpackTwo a.address
  let l ← iterM (← call "getaddrinfo" [host, port, .int 0, cls "SOCK_STREAM"])
  match ← tries (dflt a.timeout defaultTime) (dflt a.source .none) (dflt a.all (.bool false)) l [] with | .inl v => return v | .inr l => groupM (dflt a.all (.bool false)) l
def ConnectAt (a : ConnArgs) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.timeout (.meth (cs "socket._GLOBAL_DEFAULT_TIMEOUT")) t → ∀ src, Arg a.source .none src → ∀ all, Arg a.all (.bool false) all →
  UnpackTwo a.address w s y fun host port s => On (w.ask "getaddrinfo" [host, port, .int 0, .meth (cs "SOCK_STREAM")] s) y fun l s => Iter l w s y fun l s => Tries t src all w y (fun l s => GroupAt all l w s y) l [] s
theorem connect_iff {a w s y} : ConnectAt a w s y ↔ y = connectM a w s := by
  unfold ConnectAt connectM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run]
  refine unpackTwo_iff fun _ _ _ => on_iff fun _ _ => iter_iff fun _ _ => (tries_iff fun _ _ => group_iff).trans ?_
  refine iff_of_eq (congrArg (y = ·) (congrArg (Then _) ?_)); funext r s; cases r <;> rfl

/-! ### has_dualstack_ipv6 (:892-907) and create_server (:910-978) -/
/-- What _socket has on the platform, and whether os.name is 'nt' or 'cygwin' -/
structure Has where
  ipv6 : Bool := true
  proto : Bool := true
  only : Bool := true
  reusePort : Bool := true
  reuseAddr : Bool := true
  windows : Bool := false
/-- `v == 0` as a value -/
def isZero (P : Plat) (v : V) : M V := if asks P v = true then call "==" [v, .int 0] else do return .bool (← eqP P v (.int 0))
def IsZero (P : Plat) (v : V) (w : World) (s : S) (y : R V) : Prop := (asks P v = true → On (w.ask "==" [v, .int 0] s) y fun v s => y = (.ok v, s)) ∧ (¬asks P v = true → EqP P v (.int 0) w s y fun b s => y = (.ok (.bool b), s))
theorem isZero_iff {P v w s y} : IsZero P v w s y ↔ y = isZero P v w s := by unfold IsZero isZero; rw [ite_run, bind_run]; exact if_iff call_end (eqP_iff fun _ _ => Iff.rfl)
def dualBody (P : Plat) (k : V) : M V := do let _ ← meth k "setsockopt" [cls "IPPROTO_IPV6", cls "IPV6_V6ONLY", .int 0]; isZero P (← meth k "getsockopt" [cls "IPPROTO_IPV6", cls "IPV6_V6ONLY"])
def dualM (a : Plat × Has) : M V := if (a.2.ipv6 && a.2.proto && a.2.only) = true then
    tryX (do let cm ← call "socket" [cls "AF_INET6", cls "SOCK_STREAM"]; fun w s => Tm.comes (Hs.withM cm (dualBody a.1) w s)) ["OSError"] fun _ => return .bool false
  else return .bool false
def DualAt (a : Plat × Has) (w : World) (s : S) (y : R V) : Prop := (a.2.ipv6 = false ∨ a.2.proto = false ∨ a.2.only = false → y = (.ok (.bool false), s)) ∧ (¬(a.2.ipv6 = false ∨ a.2.proto = false ∨ a.2.only = false) →
  Attempt (fun r => On (w.ask "socket" [.meth (cs "AF_INET6"), .meth (cs "SOCK_STREAM")] s) r fun cm s => Hs.With cm (fun k s z => Meth k "setsockopt" [.meth (cs "IPPROTO_IPV6"), .meth (cs "IPV6_V6ONLY"), .int 0] w s z fun _ s =>
    Meth k "getsockopt" [.meth (cs "IPPROTO_IPV6"), .meth (cs "IPV6_V6ONLY")] w s z fun v s => IsZero a.1 v w s z) w s fun v e s => Tm.Comes v e s r) ["OSError"] y (fun _ s => y = (.ok (.bool false), s)) fun v s => y = (.ok v, s))
theorem dual_iff {a w s y} : DualAt a w s y ↔ y = dualM a w s := by
  obtain ⟨P, h⟩ := a
  unfold DualAt dualM; dsimp only
  have go : (Attempt (fun r => On (w.ask "socket" [.meth (cs "AF_INET6"), .meth (cs "SOCK_STREAM")] s) r fun cm s => Hs.With cm (fun k s z => Meth k "setsockopt" [.meth (cs "IPPROTO_IPV6"), .meth (cs "IPV6_V6ONLY"), .int 0] w s z fun _ s =>
    Meth k "getsockopt" [.meth (cs "IPPROTO_IPV6"), .meth (cs "IPV6_V6ONLY")] w s z fun v s => IsZero P v w s z) w s fun v e s => Tm.Comes v e s r) ["OSError"] y (fun _ s => y = (.ok (.bool false), s)) fun v s => y = (.ok v, s)) ↔ _ :=
    attempt_iff (m := (do let cm ← call "socket" [cls "AF_INET6", cls "SOCK_STREAM"]; fun w s => Tm.comes (Hs.withM cm (dualBody P) w s) : M V) w s) (fun r => by
      rw [bind_run]; refine on_iff fun cm s => ?_
      exact (Hs.with_iff (m := dualBody P) fun _ _ _ => by unfold dualBody; simp only [bind_run]; exact meth_iff fun _ _ => meth_iff fun _ _ => isZero_iff).trans Tm.comes_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  rw [ite_run, try_run]
  rcases h with ⟨_ | _, _ | _, _ | _, _, _, _⟩ <;> first | (refine Iff.trans ⟨fun g => g.2 (by simp), fun g => ⟨fun q => absurd q (by simp), fun _ => g⟩⟩ go) | exact ⟨fun g => g.1 (by simp), fun g => ⟨fun _ => g, fun q => absurd (by simp) q⟩⟩
structure ServArgs where
  address : V
  family : Option V := none
  backlog : Option V := none
  port : Option V := none
  dual : Option V := none
/-- `family in (AF_INET, AF_INET6)` -/
def inetM (P : Plat) (f : V) : M Bool := do if (← eqP P f (cls "AF_INET")) = true then return true else eqP P f (cls "AF_INET6")
def Inet {β : Type} (P : Plat) (f : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := EqP P f (.meth (cs "AF_INET")) w s y fun b s => (b = true → K true s) ∧ (¬b = true → EqP P f (.meth (cs "AF_INET6")) w s y K)
theorem inet_iff {β : Type} {P f w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Inet P f w s y K ↔ y = Then (inetM P f w s) k := by unfold Inet inetM; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]; exact eqP_iff fun _ _ => if_iff (h _ _) (eqP_iff h)
def optM (k : V) (a b : String) (n : Int) : M V := meth k "setsockopt" [cls a, cls b, .int n]
/-- The text of the OSError when bind() raises e -/
def bindFail (address : V) (e : X) : M V := do
  let t ← strB (← call "strerror" [excObj e]); let r ← reprB address
  raiseV (← call "OSError" [← call "errno" [excObj e], .str (t ++ (cs " (while attempting to bind on address " ++ (r ++ cs ")")))])
def BindFail (address : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "strerror" [excObj e] s) y fun t s => StrB t w s y fun t s => ReprB address w s y fun r s => On (w.ask "errno" [excObj e] s) y fun n s =>
  On (w.ask "OSError" [n, .str (t ++ (cs " (while attempting to bind on address " ++ (r ++ cs ")")))] s) y fun x s => Raised x s y
theorem bindFail_iff {a e w s y} : BindFail a e w s y ↔ y = bindFail a e w s := by unfold BindFail bindFail; simp only [bind_run]; exact on_iff fun _ _ => strB_iff fun _ _ => reprB_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => raised_iff
def bindM (k address backlog : V) : M V := do
  let _ ← tryX (meth k "bind" [address]) ["OSError"] (bindFail address)
  if backlog = .none then do let _ ← meth k "listen"; return k else do let _ ← meth k "listen" [backlog]; return k
def BindAt (k address backlog : V) (w : World) (y : R V) (s : S) : Prop :=
  Attempt (fun r => Meth k "bind" [address] w s r fun v s => r = (.ok v, s)) ["OSError"] y (fun e s => BindFail address e w s y) fun _ s =>
    (backlog = .none → Meth k "listen" [] w s y fun _ s => y = (.ok k, s)) ∧ (¬backlog = .none → Meth k "listen" [backlog] w s y fun _ s => y = (.ok k, s))
theorem raiseV_then {α β : Type} {v : V} {w s} {k : α → S → R β} : Then ((raiseV v : M α) w s) k = (raiseV v : M β) w s := by unfold raiseV; cases asX v <;> rfl
theorem bindFail_then {a e w s} {k : V → S → R V} : Then (bindFail a e w s) k = bindFail a e w s := by unfold bindFail; simp only [bind_run, then_then, raiseV_then]
theorem bind_iff {k a b w s y} : BindAt k a b w y s ↔ y = bindM k a b w s := by
  unfold BindAt bindM; simp only [bind_run, ite_run, try_run, then_else]
  exact attempt_iff (fun _ => meth_last) (fun _ _ => bindFail_iff.trans (by rw [bindFail_then])) fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) (meth_iff fun _ _ => Iff.rfl)
/-- What is set for IPv6 -/
def only6 (P : Plat) (h : Has) (k f dual : V) : M V := if h.ipv6 = true then do
    if (← eqP P f (cls "AF_INET6")) = true then do
      if (← truthM dual) = true then optM k "IPPROTO_IPV6" "IPV6_V6ONLY" 0 else if (h.only && h.proto) = true then optM k "IPPROTO_IPV6" "IPV6_V6ONLY" 1 else return .none
    else return .none
  else return .none
def Only6 (P : Plat) (h : Has) (k f dual : V) (w : World) (y : R V) (K : S → Prop) (s : S) : Prop := (h.ipv6 = true → EqP P f (.meth (cs "AF_INET6")) w s y fun b s => (b = true → Truth dual w s y fun b s =>
    (b = true → Meth k "setsockopt" [.meth (cs "IPPROTO_IPV6"), .meth (cs "IPV6_V6ONLY"), .int 0] w s y fun _ s => K s) ∧ (¬b = true → ((h.only && h.proto) = true → Meth k "setsockopt" [.meth (cs "IPPROTO_IPV6"), .meth (cs "IPV6_V6ONLY"), .int 1] w s y fun _ s => K s) ∧ (¬(h.only && h.proto) = true → K s))) ∧
  (¬b = true → K s)) ∧ (¬h.ipv6 = true → K s)
theorem only6_iff {P h q f d w s} {y : R V} {K} {k : S → R V} (g : ∀ s, K s ↔ y = k s) : Only6 P h q f d w y K s ↔ y = Then (only6 P h q f d w s) fun _ s => k s := by
  unfold Only6 only6 optM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact if_iff (eqP_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (meth_iff fun _ _ => g _) (if_iff (meth_iff fun _ _ => g _) (g _))) (g _)) (g _)
def portM (P : Plat) (k f port : V) : M V := do if (← truthM port) = true then do (if (← inetM P f) = true then optM k "SOL_SOCKET" "SO_REUSEPORT" 1 else return .none) else return .none
def Port (P : Plat) (k f port : V) (w : World) (y : R V) (K : S → Prop) (s : S) : Prop := Truth port w s y fun b s => (b = true → Inet P f w s y fun b s => (b = true → Meth k "setsockopt" [.meth (cs "SOL_SOCKET"), .meth (cs "SO_REUSEPORT"), .int 1] w s y fun _ s => K s) ∧ (¬b = true → K s)) ∧ (¬b = true → K s)
theorem port_iff {P q f d w s} {y : R V} {K} {k : S → R V} (g : ∀ s, K s ↔ y = k s) : Port P q f d w y K s ↔ y = Then (portM P q f d w s) fun _ s => k s := by
  unfold Port portM optM; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact truth_iff fun _ _ => if_iff (inet_iff fun _ _ => if_iff (meth_iff fun _ _ => g _) (g _)) (g _)
def setUp (P : Plat) (h : Has) (k f address backlog port dual : V) : M V := do
  let _ ← (if (!h.windows && h.reuseAddr) = true then tryX (optM k "SOL_SOCKET" "SO_REUSEADDR" 1) ["OSError"] fun _ => return .none else return .none : M V)
  let _ ← portM P k f port; let _ ← only6 P h k f dual; bindM k address backlog
def SetUp (P : Plat) (h : Has) (k f address backlog port dual : V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : S → Prop := Port P k f port w y (Only6 P h k f dual w y (BindAt k address backlog w y))
  (h.windows = false ∧ h.reuseAddr = true → Attempt (fun r => Meth k "setsockopt" [.meth (cs "SOL_SOCKET"), .meth (cs "SO_REUSEADDR"), .int 1] w s r fun v s => r = (.ok v, s)) ["OSError"] y (fun _ s => Go s) fun _ s => Go s) ∧
  (¬(h.windows = false ∧ h.reuseAddr = true) → Go s)
theorem setUp_iff {P h k f a b p d w s y} : SetUp P h k f a b p d w s y ↔ y = setUp P h k f a b p d w s := by
  unfold SetUp setUp; dsimp only
  have go : ∀ s, Port P k f p w y (Only6 P h k f d w y (BindAt k a b w y)) s ↔ _ := fun s => port_iff fun _ => only6_iff fun _ => bind_iff
  rw [show (h.windows = false ∧ h.reuseAddr = true) ↔ (!h.windows && h.reuseAddr) = true by simp]
  simp only [bind_run, ite_run, then_ite, try_run, then_else, pure_run, then_ok]
  exact if_iff (attempt_iff (fun _ => meth_last) (fun _ _ => go _) fun _ _ => go _) (go _)
def serverM (a : Plat × Has × ServArgs) : M V := do
  let (P, h, c) := a
  let f := dflt c.family (cls "AF_INET"); let port := dflt c.port (.bool false); let dual := dflt c.dual (.bool false)
  if (← truthM port) = true ∧ h.reusePort = false then raise (valueX (cs "SO_REUSEPORT not supported on this platform")) else do
    if (← truthM dual) = true then do
      if (← truthM (← call "has_dualstack_ipv6" [])) = true then do
        if (← neP P f (cls "AF_INET6")) = true then raise (valueX (cs "dualstack_ipv6 requires AF_INET6 family")) else make P h c f port dual
      else raise (valueX (cs "dualstack_ipv6 not supported on this platform"))
    else make P h c f port dual
where make (P : Plat) (h : Has) (c : ServArgs) (f port dual : V) : M V := do
  let k ← call "socket" [f, cls "SOCK_STREAM"]
  tryX (setUp P h k f c.address (dflt c.backlog .none) port dual) ["OSError"] fun e => do let _ ← meth k "close"; raise e
def ServerAt (a : Plat × Has × ServArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2.family (.meth (cs "AF_INET")) f → ∀ backlog, Arg a.2.2.backlog .none backlog → ∀ port, Arg a.2.2.port (.bool false) port → ∀ dual, Arg a.2.2.dual (.bool false) dual →
  let Make : S → Prop := fun s => On (w.ask "socket" [f, .meth (cs "SOCK_STREAM")] s) y fun k s => Attempt (SetUp a.1 a.2.1 k f a.2.2.address backlog port dual w s) ["OSError"] y (fun e s => Meth k "close" [] w s y fun _ s => y = (.error e, s)) fun v s => y = (.ok v, s)
  Truth port w s y fun b s => (b = true ∧ a.2.1.reusePort = false → y = (.error (valueX (cs "SO_REUSEPORT not supported on this platform")), s)) ∧ (¬(b = true ∧ a.2.1.reusePort = false) → Truth dual w s y fun b s =>
    (b = true → On (w.ask "has_dualstack_ipv6" [] s) y fun v s => Truth v w s y fun b s => (b = true → NeP a.1 f (.meth (cs "AF_INET6")) w s y fun n s => (n = true → y = (.error (valueX (cs "dualstack_ipv6 requires AF_INET6 family")), s)) ∧ (¬n = true → Make s)) ∧
      (¬b = true → y = (.error (valueX (cs "dualstack_ipv6 not supported on this platform")), s))) ∧ (¬b = true → Make s))
theorem server_iff {a w s y} : ServerAt a w s y ↔ y = serverM a w s := by
  obtain ⟨P, h, c⟩ := a
  unfold ServerAt serverM; dsimp only; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  have go : ∀ s, (On (w.ask "socket" [dflt c.family (cls "AF_INET"), .meth (cs "SOCK_STREAM")] s) y fun k s => Attempt (SetUp P h k (dflt c.family (cls "AF_INET")) c.address (dflt c.backlog .none) (dflt c.port (.bool false)) (dflt c.dual (.bool false)) w s) ["OSError"] y
      (fun e s => Meth k "close" [] w s y fun _ s => y = (.error e, s)) fun v s => y = (.ok v, s)) ↔ y = serverM.make P h c (dflt c.family (cls "AF_INET")) (dflt c.port (.bool false)) (dflt c.dual (.bool false)) w s := fun s => by
    unfold serverM.make; simp only [bind_run, try_run]
    exact on_iff fun _ _ => attempt_iff (fun _ => setUp_iff) (fun _ _ => meth_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  simp only [bind_run, ite_run]
  exact truth_iff fun _ _ => if_iff Iff.rfl (truth_iff fun _ _ => if_iff (on_iff fun _ _ => truth_iff fun _ _ => if_iff (neP_iff fun _ _ => if_iff Iff.rfl (go _)) Iff.rfl) (go _))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
