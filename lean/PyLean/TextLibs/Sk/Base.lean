import PyLean.TextLibs.Fi.Read
import PyLean.TextLibs.Hs.Log

/-! Lib/socket.py: numbers and constants, the errno of an exception, and the functions of one step (:103-111, 225-246, 278-306, 423-432, 483-564, 567-575, 607, 981-1003) -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### The constants of the platform -/
/-- The numbers of the constants that the module takes from _socket and errno: AF_INET is `.meth "AF_INET"`, a member of an IntEnum or an int, with the number P "AF_INET". They differ between platforms, so each law is for every P. -/
abbrev Plat := T → Option Int
def numP (P : Plat) : V → Option Rat | .meth n => (P n).map fun i => (i : Rat) | v => numQ v
/-- An object that is no such constant has operators of its own. -/
def asks (P : Plat) : V → Bool | .obj _ => true | .meth n => (P n).isNone | _ => false
/-- `if a == b:` -/
def eqP (P : Plat) (a b : V) : M Bool := if asks P a = true ∨ asks P b = true then isA "==" [a, b] else return ((numP P a).isSome && decide (numP P a = numP P b))
def EqP {β : Type} (P : Plat) (a b : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (asks P a = true ∨ asks P b = true → IsA "==" [a, b] w s y K) ∧
  (¬(asks P a = true ∨ asks P b = true) → ((∃ q, numP P a = some q ∧ numP P b = some q) → K true s) ∧ (¬(∃ q, numP P a = some q ∧ numP P b = some q) → K false s))
theorem same_num {a b : Option Rat} : (∃ q, a = some q ∧ b = some q) ↔ (a.isSome && decide (a = b)) = true := by
  cases a with
  | none => simp
  | some q => cases b with | none => simp | some r => simp [eq_comm]
theorem eqP_iff {β : Type} {P a b w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : EqP P a b w s y K ↔ y = Then (eqP P a b w s) k := by
  unfold EqP eqP; rw [ite_run, then_ite]; refine if_iff (isA_iff h) ?_
  rw [same_num]; refine Iff.trans ?_ (h _ _)
  cases ((numP P a).isSome && decide (numP P a = numP P b)) <;> simp
def noCmpX (op : String) (v : V) : X := typeX (cs ("'" ++ op ++ "' not supported between instances of '") ++ (kindName v ++ cs "' and 'int'"))
/-- `if v < n:` and the like: r is what holds of a number, and an infinity counts when its sign is low. -/
def cmpP (P : Plat) (op : String) (r : Rat → Bool) (low : Bool) (v : V) (n : Int) : M Bool :=
  if asks P v = true then isA op [v, .int n] else match numP P v with
    | some q => return r q
    | none => match fltOf v with | some x => return x.isInf && x.sign == low | none => raise (noCmpX op v)
def CmpP {β : Type} (P : Plat) (op : String) (r : Rat → Bool) (low : Bool) (v : V) (n : Int) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (asks P v = true → IsA op [v, .int n] w s y K) ∧
  (¬asks P v = true → (∀ q, numP P v = some q → K (r q) s) ∧ (numP P v = none → (∀ x, fltOf v = some x → K (x.isInf && x.sign == low) s) ∧ (fltOf v = none → y = (.error (noCmpX op v), s))))
theorem opt_two {α : Type} {o : Option α} {A : α → Prop} {B : Prop} : ((∀ t, o = some t → A t) ∧ (o = none → B)) ↔ (match o with | some t => A t | none => B) := Fi.some_cases
theorem cmpP_iff {β : Type} {P op r low v n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : CmpP P op r low v n w s y K ↔ y = Then (cmpP P op r low v n w s) k := by
  unfold CmpP cmpP; rw [ite_run, then_ite]; refine if_iff (isA_iff h) ?_
  rw [opt_two, opt_two]; cases numP P v with
  | some q => exact h _ _
  | none => cases fltOf v with | some x => exact h _ _ | none => exact Iff.rfl
/-- `v < 0`, `v <= 0`, `v > 0` -/
def neg (P : Plat) (v : V) : M Bool := cmpP P "<" (fun q => decide (q < 0)) true v 0
def noneLeft (P : Plat) (v : V) : M Bool := cmpP P "<=" (fun q => decide (q ≤ 0)) true v 0
def pos (P : Plat) (v : V) : M Bool := cmpP P ">" (fun q => decide (0 < q)) false v 0
def Neg {β : Type} (P : Plat) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := CmpP P "<" (fun q => decide (q < 0)) true v 0 w s y K
def NoneLeft {β : Type} (P : Plat) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := CmpP P "<=" (fun q => decide (q ≤ 0)) true v 0 w s y K
def Pos {β : Type} (P : Plat) (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := CmpP P ">" (fun q => decide (0 < q)) false v 0 w s y K
/-- `e.errno`; the exception is known by its classes and its text. -/
def errnoM (e : X) : M V := call "errno" [excObj e]
/-- `e.errno in _blocking_errnos` -/
def blocks (P : Plat) (e : X) : M Bool := do
  let n ← errnoM e
  if (← eqP P n (cls "EAGAIN")) = true then return true else eqP P n (cls "EWOULDBLOCK")
def Blocks {β : Type} (P : Plat) (e : X) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := On (w.ask "errno" [excObj e] s) y fun n s => EqP P n (.meth (cs "EAGAIN")) w s y fun b s => (b = true → K true s) ∧ (¬b = true → EqP P n (.meth (cs "EWOULDBLOCK")) w s y K)
theorem blocks_iff {β : Type} {P e w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Blocks P e w s y K ↔ y = Then (blocks P e w s) k := by
  unfold Blocks blocks errnoM; simp only [bind_run, then_then, ite_run, then_ite]; exact on_iff fun _ _ => eqP_iff fun _ _ => if_iff (h _ _) (eqP_iff h)

/-! ### _intenum_converter (:103-111) and getaddrinfo (:981-1003) -/
def converterM (a : V × V) : M V := tryX (callV a.2 [a.1]) ["ValueError"] fun _ => return a.1
def ConverterAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Attempt (fun r => Called a.2 [a.1] [] w s r fun v s => r = (.ok v, s)) ["ValueError"] y (fun _ s => y = (.ok a.1, s)) fun v s => y = (.ok v, s)
theorem converter_iff {a w s y} : ConverterAt a w s y ↔ y = converterM a w s := by
  unfold ConverterAt converterM; rw [← then_pure (r := tryX _ _ _ w s), try_run, then_else]
  exact attempt_iff (fun _ => called_end) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def fewN (m n : Nat) : X := valueX (cs "not enough values to unpack (expected " ++ (Bd.num m ++ (cs ", got " ++ (Bd.num n ++ cs ")"))))
def manyN (m : Nat) (v : V) (n : Nat) : X := valueX (cs "too many values to unpack (expected " ++ (Bd.num m ++ ((match v with | .dict (.cons (.meth _) _) => [] | .cons _ _ | .dict _ => cs ", got " ++ Bd.num n | _ => []) ++ cs ")")))
/-- `a, b, … = v` for m names: the m members of v -/
def unpackN (m : Nat) (v : V) : M (List V) := do
  if plain v = true ∧ itemsU v = none then raise (unpackX v) else do
    let l ← iterM v
    if l.length < m then raise (fewN m l.length) else if m < l.length then raise (manyN m v l.length) else return l
def UnpackN {β : Type} (m : Nat) (v : V) (w : World) (s : S) (y : R β) (K : List V → S → Prop) : Prop := (plain v = true ∧ itemsU v = none → y = (.error (unpackX v), s)) ∧ (¬(plain v = true ∧ itemsU v = none) → Iter v w s y fun l s =>
  (l.length < m → y = (.error (fewN m l.length), s)) ∧ (¬l.length < m → (m < l.length → y = (.error (manyN m v l.length), s)) ∧ (¬m < l.length → K l s)))
theorem unpackN_iff {β : Type} {m v w s} {y : R β} {K} {k : List V → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : UnpackN m v w s y K ↔ y = Then (unpackN m v w s) k := by
  unfold UnpackN unpackN; rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
  rw [bind_run, then_then]; refine iter_iff fun l s => ?_
  simp only [ite_run, then_ite]; exact if_iff Iff.rfl (if_iff Iff.rfl (h _ _))
def nthV (l : List V) (i : Nat) : V := l.getD i .none
structure InfoArgs where
  host : V
  port : V
  family : Option V := none
  type : Option V := none
  proto : Option V := none
  flags : Option V := none
def infoM (a : InfoArgs) : M V := do
  let e ← newM 0 .nil
  let l ← iterM (← call "_socket.getaddrinfo" [a.host, a.port, dflt a.family (.int 0), dflt a.type (.int 0), dflt a.proto (.int 0), dflt a.flags (.int 0)])
  let r ← Tm.eachM (fun v => do
    let v ← unpackN 5 v
    let af ← call "_intenum_converter" [nthV v 0, cls "AddressFamily"]; let t ← call "_intenum_converter" [nthV v 1, cls "SocketKind"]
    return V.list [af, t, nthV v 2, nthV v 3, nthV v 4]) l
  return refill e (V.list r)
/-- The list is a new one, made before the first call. -/
def InfoAt (a : InfoArgs) (w : World) (s0 : S) (y : R V) : Prop := ∀ family, Arg a.family (.int 0) family → ∀ type, Arg a.type (.int 0) type → ∀ proto, Arg a.proto (.int 0) proto → ∀ flags, Arg a.flags (.int 0) flags →
  On (w.ask "_socket.getaddrinfo" [a.host, a.port, family, type, proto, flags] s0) y fun l s => Iter l w s y fun l s =>
    Tm.EachAt (fun v s K => UnpackN 5 v w s y fun v s => On (w.ask "_intenum_converter" [nthV v 0, .meth (cs "AddressFamily")] s) y fun f s => On (w.ask "_intenum_converter" [nthV v 1, .meth (cs "SocketKind")] s) y fun t s =>
      K (V.list [f, t, nthV v 2, nthV v 3, nthV v 4]) s) l s fun r s => y = (.ok (newV s0 0 (V.list r)), s)
theorem info_iff {a w s y} : InfoAt a w s y ↔ y = infoM a w s := by
  unfold InfoAt infoM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, newM_run, then_ok]
  refine on_iff fun _ _ => iter_iff fun _ _ => Tm.each_iff (fun _ _ _ _ h => ?_) fun _ _ => Iff.rfl
  simp only [bind_run, then_then]; exact unpackN_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => h _ _

/-! ### The methods of one step -/
structure SockArgs where
  family : Option V := none
  type : Option V := none
  proto : Option V := none
  fileno : Option V := none
def minus (P : Plat) (v d : V) : M V := do if (← eqP P v (.int (-1))) = true then return d else return v
def Minus {β : Type} (P : Plat) (v d : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := EqP P v (.int (-1)) w s y fun b s => (b = true → K d s) ∧ (¬b = true → K v s)
theorem minus_iff {β : Type} {P v d w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Minus P v d w s y K ↔ y = Then (minus P v d w s) k := by unfold Minus minus; simp only [bind_run, then_then, ite_run, then_ite]; exact eqP_iff fun _ _ => if_iff (h _ _) (h _ _)
def startOf (o f t p n : V) : M V := do let _ ← call "_socket.socket.__init__" [o, f, t, p, n]; let _ ← setV o "_io_refs" (.int 0); let _ ← setV o "_closed" (.bool false); return .none
/-- `__init__` (:225-239) -/
def initM (a : Plat × V × SockArgs) : M V := do
  let c := a.2.2; let f := dflt c.family (.int (-1)); let t := dflt c.type (.int (-1)); let p := dflt c.proto (.int (-1)); let n := dflt c.fileno .none
  if n = .none then do let f ← minus a.1 f (cls "AF_INET"); let t ← minus a.1 t (cls "SOCK_STREAM"); let p ← minus a.1 p (.int 0); startOf a.2.1 f t p n
  else startOf a.2.1 f t p n
def InitAt (a : Plat × V × SockArgs) (w : World) (s : S) (y : R V) : Prop := ∀ f, Arg a.2.2.family (.int (-1)) f → ∀ t, Arg a.2.2.type (.int (-1)) t → ∀ p, Arg a.2.2.proto (.int (-1)) p → ∀ n, Arg a.2.2.fileno .none n →
  let Go : V → V → V → S → Prop := fun f t p s => On (w.ask "_socket.socket.__init__" [a.2.1, f, t, p, n] s) y fun _ s => Put a.2.1 "_io_refs" (.int 0) w s y fun s => Put a.2.1 "_closed" (.bool false) w s y fun s => y = (.ok .none, s)
  (n = .none → Minus a.1 f (.meth (cs "AF_INET")) w s y fun f s => Minus a.1 t (.meth (cs "SOCK_STREAM")) w s y fun t s => Minus a.1 p (.int 0) w s y fun p s => Go f t p s) ∧ (¬n = .none → Go f t p s)
theorem init_iff {a w s y} : InitAt a w s y ↔ y = initM a w s := by
  unfold InitAt initM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; unfold startOf; simp only [bind_run, ite_run]
  exact if_iff (minus_iff fun _ _ => minus_iff fun _ _ => minus_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => put_iff fun _ _ => put_iff fun _ _ => Iff.rfl)
/-- `__exit__` (:244-246): what stands in args is not looked at. -/
def exitM (a : V × List V) : M V := do if (← truthM (← readP a.1 "_closed")) = true then return .none else do let _ ← meth a.1 "close"; return .none
def ExitAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → Meth a.1 "close" [] w s y fun _ s => y = (.ok .none, s))
theorem exit_iff {a w s y} : ExitAt a w s y ↔ y = exitM a w s := by unfold ExitAt exitM; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (meth_iff fun _ _ => Iff.rfl)
/-- `__getstate__` (:278-279) -/
def pickleM (o : V) : M V := do let t ← reprM (← readP (← readP o "__class__") "__name__"); raise (typeX (cs "cannot pickle " ++ (t ++ cs " object")))
def PickleAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__class__" w s y fun c s => ReadP c "__name__" w s y fun n s => Repr n w s y fun t s => y = (.error (typeX (cs "cannot pickle " ++ (t ++ cs " object"))), s)
theorem pickle_iff {o w s y} : PickleAt o w s y ↔ y = pickleM o w s := by unfold PickleAt pickleM; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => Iff.rfl
/-- `dup` (:281-290) -/
def dupM (o : V) : M V := do
  let fd ← call "dup" [← meth o "fileno"]
  let c ← readP o "__class__"; let f ← readP o "family"; let t ← readP o "type"; let p ← readP o "proto"
  let n ← callV c [f, t, p] (kws [("fileno", fd)])
  let g ← readP n "settimeout"; let _ ← callV g [← meth o "gettimeout"]; return n
def DupAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "fileno" [] w s y fun fd s => On (w.ask "dup" [fd] s) y fun fd s => ReadP o "__class__" w s y fun c s => ReadP o "family" w s y fun f s => ReadP o "type" w s y fun t s => ReadP o "proto" w s y fun p s =>
  Called c [f, t, p] [(cs "fileno", fd)] w s y fun n s => ReadP n "settimeout" w s y fun g s => Meth o "gettimeout" [] w s y fun t s => Called g [t] [] w s y fun _ s => y = (.ok n, s)
theorem dup_iff {o w s y} : DupAt o w s y ↔ y = dupM o w s := by
  unfold DupAt dupM; simp only [bind_run]; exact meth_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => called_iff fun _ _ => Iff.rfl
/-- `accept` (:292-306) -/
def acceptM (o : V) : M V := do
  let (fd, addr) ← unpackTwo (← meth o "_accept")
  let f ← readP o "family"; let t ← readP o "type"; let p ← readP o "proto"
  let n ← call "socket" [f, t, p] (kws [("fileno", fd)])
  if (← call "getdefaulttimeout" []) = .none then do
    if (← truthM (← meth o "gettimeout")) = true then do let _ ← meth n "setblocking" [.bool true]; return V.list [n, addr] else return V.list [n, addr]
  else return V.list [n, addr]
def AcceptAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "_accept" [] w s y fun r s => UnpackTwo r w s y fun fd addr s => ReadP o "family" w s y fun f s => ReadP o "type" w s y fun t s => ReadP o "proto" w s y fun p s =>
  On (w.ask "socket" [f, t, p] s [(cs "fileno", fd)]) y fun n s => On (w.ask "getdefaulttimeout" [] s) y fun d s =>
    (d = .none → Meth o "gettimeout" [] w s y fun g s => Truth g w s y fun b s => (b = true → Meth n "setblocking" [.bool true] w s y fun _ s => y = (.ok (V.list [n, addr]), s)) ∧ (¬b = true → y = (.ok (V.list [n, addr]), s))) ∧
    (¬d = .none → y = (.ok (V.list [n, addr]), s))
theorem accept_iff {o w s y} : AcceptAt o w s y ↔ y = acceptM o w s := by
  unfold AcceptAt acceptM; simp only [bind_run, ite_run]
  exact meth_iff fun _ _ => unpackTwo_iff fun _ _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => if_iff (meth_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) Iff.rfl) Iff.rfl
structure FileArgs where
  file : V
  offset : Option V := none
  count : Option V := none
/-- `_sendfile_use_sendfile` (:423-428), where os has sendfile -/
def useSendfile (a : V × FileArgs) : M V := do
  let z ← readP a.1 "_sendfile_zerocopy"; let p ← call "partial" [cls "os.sendfile", ← meth a.1 "fileno"]
  callV z [p, cls "_GiveupOnSendfile", a.2.file, dflt a.2.offset (.int 0), dflt a.2.count .none]
def UseSendfileAt (a : V × FileArgs) (w : World) (s : S) (y : R V) : Prop := ∀ offset, Arg a.2.offset (.int 0) offset → ∀ count, Arg a.2.count .none count →
  ReadP a.1 "_sendfile_zerocopy" w s y fun z s => Meth a.1 "fileno" [] w s y fun n s => On (w.ask "partial" [.meth (cs "os.sendfile"), n] s) y fun p s => Called z [p, .meth (cs "_GiveupOnSendfile"), a.2.file, offset, count] [] w s y fun v s => y = (.ok v, s)
theorem useSendfile_iff {a w s y} : UseSendfileAt a w s y ↔ y = useSendfile a w s := by
  unfold UseSendfileAt useSendfile; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run]; exact readP_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => called_end
/-- The same where os has none (:430-432): a constant body -/
def noSendfileX : X := builtinX "_GiveupOnSendfile" [] (cs "os.sendfile() not available on this platform")
def noSendfile (_ : V × FileArgs) : M V := raise noSendfileX
def NoSendfileAt (_ : V × FileArgs) (_ : World) (s : S) (y : R V) : Prop := y = (.error (builtinX "_GiveupOnSendfile" [] (cs "os.sendfile() not available on this platform")), s)
theorem noSendfile_iff {a w s y} : NoSendfileAt a w s y ↔ y = noSendfile a w s := Iff.rfl
/-- `sendfile` (:483-504) -/
def sendfileM (a : V × FileArgs) : M V := do
  let l := [a.2.file, dflt a.2.offset (.int 0), dflt a.2.count .none]
  match ← tryE (meth a.1 "_sendfile_use_sendfile" l) ["_GiveupOnSendfile"] with | .inl _ => meth a.1 "_sendfile_use_send" l | .inr v => return v
def SendfileAt (a : V × FileArgs) (w : World) (s : S) (y : R V) : Prop := ∀ offset, Arg a.2.offset (.int 0) offset → ∀ count, Arg a.2.count .none count →
  Attempt (fun r => Meth a.1 "_sendfile_use_sendfile" [a.2.file, offset, count] w s r fun v s => r = (.ok v, s)) ["_GiveupOnSendfile"] y (fun _ s => Meth a.1 "_sendfile_use_send" [a.2.file, offset, count] w s y fun v s => y = (.ok v, s)) fun v s => y = (.ok v, s)
theorem sendfile_iff {a w s y} : SendfileAt a w s y ↔ y = sendfileM a w s := by
  unfold SendfileAt sendfileM; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, tryE_run]
  exact attempt_iff (fun _ => meth_last) (fun _ _ => meth_last) fun _ _ => Iff.rfl
/-- `_decref_socketios` (:506-510); `n -= 1` -/
def lessX (v : V) : X := typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName v ++ cs "' and 'int'"))
def lessOne (v : V) : M V := if isObj v = true then call "-" [v, .int 1] else match numOf v with | some i => return .int (i - 1) | none => match fltOf v with | some x => return fltV (F64.sub x (F64.ofInt 1)) | none => raise (lessX v)
/-- An int, a float by the subtraction of IEEE 754, or a TypeError; an object is asked. -/
def LessOne {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → On (w.ask "-" [v, .int 1] s) y K) ∧ (¬isObj v = true →
  (∀ i, numOf v = some i → K (.int (i - 1)) s) ∧ (numOf v = none → (∀ x, fltOf v = some x → K (fltV (F64.sub x (F64.ofInt 1))) s) ∧ (fltOf v = none → y = (.error (typeX (cs "unsupported operand type(s) for -=: '" ++ (kindName v ++ cs "' and 'int'"))), s))))
theorem lessOne_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : LessOne v w s y K ↔ y = Then (lessOne v w s) k := by
  unfold LessOne lessOne; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  rw [opt_two, opt_two]; cases numOf v with
  | some i => exact h _ _
  | none => cases fltOf v with | some x => exact h _ _ | none => exact Iff.rfl
def ifClosed (o : V) : M V := do if (← truthM (← readP o "_closed")) = true then do let _ ← meth o "close"; return .none else return .none
def decref (a : Plat × V) : M V := do
  let o := a.2
  if (← pos a.1 (← readP o "_io_refs")) = true then do let _ ← setV o "_io_refs" (← lessOne (← readP o "_io_refs")); ifClosed o else ifClosed o
def DecrefAt (a : Plat × V) (w : World) (s : S) (y : R V) : Prop :=
  let Go : S → Prop := fun s => ReadP a.2 "_closed" w s y fun c s => Truth c w s y fun b s => (b = true → Meth a.2 "close" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
  ReadP a.2 "_io_refs" w s y fun n s => Pos a.1 n w s y fun b s => (b = true → ReadP a.2 "_io_refs" w s y fun n s => LessOne n w s y fun n s => Put a.2 "_io_refs" n w s y Go) ∧ (¬b = true → Go s)
theorem decref_iff {a w s y} : DecrefAt a w s y ↔ y = decref a w s := by
  unfold DecrefAt decref ifClosed; simp only [bind_run, ite_run]
  have go : ∀ s, (ReadP a.2 "_closed" w s y fun c s => Truth c w s y fun b s => (b = true → Meth a.2 "close" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))) ↔ _ := fun s => readP_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) Iff.rfl
  exact readP_iff fun _ _ => cmpP_iff fun _ _ => if_iff (readP_iff fun _ _ => lessOne_iff fun _ _ => put_iff fun _ _ => go _) (go _)
/-- `_real_close` (:512-514), with a default that is the class _socket.socket -/
def realClose (a : V × Option V) : M V := do let _ ← meth (dflt a.2 (cls "_socket.socket")) "close" [a.1]; return .none
def RealCloseAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.2 (.meth (cs "_socket.socket")) c → Meth c "close" [a.1] w s y fun _ s => y = (.ok .none, s)
theorem realClose_iff {a w s y} : RealCloseAt a w s y ↔ y = realClose a w s := by unfold RealCloseAt realClose; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact meth_iff fun _ _ => Iff.rfl
/-- `close` (:516-520) -/
def closeM (a : Plat × V) : M V := do let _ ← setV a.2 "_closed" (.bool true); if (← noneLeft a.1 (← readP a.2 "_io_refs")) = true then do let _ ← meth a.2 "_real_close"; return .none else return .none
def CloseAt (a : Plat × V) (w : World) (s : S) (y : R V) : Prop := Put a.2 "_closed" (.bool true) w s y fun s => ReadP a.2 "_io_refs" w s y fun n s => NoneLeft a.1 n w s y fun b s => (b = true → Meth a.2 "_real_close" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem close_iff {a w s y} : CloseAt a w s y ↔ y = closeM a w s := by unfold CloseAt closeM; simp only [bind_run, ite_run]; exact put_iff fun _ _ => readP_iff fun _ _ => cmpP_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `detach` (:522-530) -/
def detachM (o : V) : M V := do let _ ← setV o "_closed" (.bool true); call "super().detach" []
def DetachAt (o : V) (w : World) (s : S) (y : R V) : Prop := Put o "_closed" (.bool true) w s y fun s => On (w.ask "super().detach" [] s) y fun v s => y = (.ok v, s)
theorem detach_iff {o w s y} : DetachAt o w s y ↔ y = detachM o w s := by unfold DetachAt detachM; simp only [bind_run]; exact put_iff fun _ _ => call_end
/-- `family` and `type` (:533-542) -/
def enumOf (n k : String) (_ : V) : M V := do call "_intenum_converter" [← call ("super()." ++ n) [], cls k]
def EnumAt (n k : String) (_ : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask ("super()." ++ n) [] s) y fun v s => On (w.ask "_intenum_converter" [v, .meth (cs k)] s) y fun v s => y = (.ok v, s)
theorem enum_iff {n k o w s y} : EnumAt n k o w s y ↔ y = enumOf n k o w s := by unfold EnumAt enumOf; simp only [bind_run]; exact on_iff fun _ _ => call_end
/-- `get_inheritable` and `set_inheritable` (:550-553) -/
def getInh (o : V) : M V := do call "os.get_inheritable" [← meth o "fileno"]
def GetInhAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "fileno" [] w s y fun n s => On (w.ask "os.get_inheritable" [n] s) y fun v s => y = (.ok v, s)
theorem getInh_iff {o w s y} : GetInhAt o w s y ↔ y = getInh o w s := by unfold GetInhAt getInh; simp only [bind_run]; exact meth_iff fun _ _ => call_end
def setInh (a : V × V) : M V := do let _ ← call "os.set_inheritable" [← meth a.1 "fileno", a.2]; return .none
def SetInhAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := Meth a.1 "fileno" [] w s y fun n s => On (w.ask "os.set_inheritable" [n, a.2] s) y fun _ s => y = (.ok .none, s)
theorem setInh_iff {a w s y} : SetInhAt a w s y ↔ y = setInh a w s := by unfold SetInhAt setInh; simp only [bind_run]; exact meth_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- `fromfd` (:557-564) -/
def fromfdM (a : (V × V × V) × Option V) : M V := do let n ← call "dup" [a.1.1]; call "socket" [a.1.2.1, a.1.2.2, dflt a.2 (.int 0), n]
def FromfdAt (a : (V × V × V) × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ proto, Arg a.2 (.int 0) proto → On (w.ask "dup" [a.1.1] s) y fun n s => On (w.ask "socket" [a.1.2.1, a.1.2.2, proto, n] s) y fun v s => y = (.ok v, s)
theorem fromfd_iff {a w s y} : FromfdAt a w s y ↔ y = fromfdM a w s := by unfold FromfdAt fromfdM; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact on_iff fun _ _ => call_end
/-- `send_fds` (:567-575): flags and address are not looked at. -/
def sendFds (a : (V × V × V) × Option V × Option V) : M V := do
  let m ← call "import" [st "array"]
  let f ← readP a.1.1 "sendmsg"; let r ← callV (← readP m "array") [st "i", a.1.2.2]
  let l ← newM 0 (V.list [V.list [cls "SOL_SOCKET", cls "SCM_RIGHTS", r]])
  callV f [a.1.2.1, l]
def SendFdsAt (a : (V × V × V) × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "array")] s) y fun m s => ReadP a.1.1 "sendmsg" w s y fun f s => ReadP m "array" w s y fun g s => Called g [.str (cs "i"), a.1.2.2] [] w s y fun r s =>
  Called f [a.1.2.1, newV s 0 (V.list [V.list [.meth (cs "SOL_SOCKET"), .meth (cs "SCM_RIGHTS"), r]])] [] w s y fun v s => y = (.ok v, s)
theorem sendFds_iff {a w s y} : SendFdsAt a w s y ↔ y = sendFds a w s := by unfold SendFdsAt sendFds; simp only [bind_run, newM_run, then_ok]; exact on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => called_end
/-- `fromshare` (:601-607), where a socket has share(), as on Windows -/
def fromshareM (info : V) : M V := call "socket" [.int 0, .int 0, .int 0, info]
def FromshareAt (info : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "socket" [.int 0, .int 0, .int 0, info] s) y fun v s => y = (.ok v, s)
theorem fromshare_iff {a w s y} : FromshareAt a w s y ↔ y = fromshareM a w s := call_end
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk
