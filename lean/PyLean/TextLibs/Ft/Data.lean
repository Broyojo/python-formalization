import PyLean.TextLibs.Ft.Move
import PyLean.UnicodeObj.TextCase

/-! Lib/ftplib.py: the connection and the data connections (:109-163, :288-389, :421-591), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-! ### `with` and `while` -/
def noContext (f : V) : X := typeX (cs "'" ++ (kindOf f ++ cs "' object does not support the context manager protocol (missed __exit__ method)"))
/-- `with f as v: body`; hid is what follows when `__exit__` hides an exception. The end of the turns (fuelX) is no exception. -/
def withM {β : Type} (hid : M β) (f : V) (body : V → M β) : M β := if known f = true then raise (noContext f) else do
  let v ← call "__enter__" [f]
  fun w s => match body v w s with
    | (.ok r, s) => (do let _ ← call "__exit__" [f, .none]; return r : M β) w s
    | (.error e, s) => (if e = fuelX then raise fuelX else do ifV (← call "__exit__" [f, excObj e]) hid (raise e) : M β) w s
/-- `__exit__` is called behind the body, with its exception or None. A true answer hides the exception. -/
def WithM {β : Type} (Hid : S → R β → Prop) (f : V) (Body : V → S → R β → Prop) (w : World) (s : S) (y : R β) : Prop := (known f = true → y = (.error (noContext f), s)) ∧ (¬known f = true →
  On (w.ask "__enter__" [f] s) y fun v s => ∀ x, Body v s x → (∀ r s, x = (.ok r, s) → On (w.ask "__exit__" [f, .none] s) y fun _ s => y = (.ok r, s)) ∧
    ∀ e s, x = (.error e, s) → (e = fuelX → y = (.error fuelX, s)) ∧ (¬e = fuelX → On (w.ask "__exit__" [f, excObj e] s) y fun t s => IfV t w s y (Hid · y) fun s => y = (.error e, s)))
theorem withM_iff {β : Type} {Hid : S → R β → Prop} {hid : M β} {f} {Body : V → S → R β → Prop} {body : V → M β} {w s y} (h0 : ∀ s x, Hid s x ↔ x = hid w s) (h : ∀ v s x, Body v s x ↔ x = body v w s) :
    WithM Hid f Body w s y ↔ y = withM hid f body w s := by
  unfold withM; rw [ite_run]; refine if_iff Iff.rfl ?_
  rw [bind_run]; refine on_iff fun v s => ?_
  simp only [h, forall_eq]
  rcases body v w s with ⟨e | r, s'⟩
  · refine Iff.trans ⟨fun q => q.2 e s' rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact q)⟩⟩ ?_
    dsimp only; rw [ite_run]
    exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => h0 _ _) fun _ => Iff.rfl)
  · refine Iff.trans ⟨fun q => q.1 r s' rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun _ _ e => (by cases e)⟩⟩ ?_
    dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
theorem withM_le {β : Type} {hid : M β} {f} {b b' : V → M β} (h : ∀ v, Le (b v) (b' v)) : Le (withM hid f b) (withM hid f b') := by
  refine le_ite (le_refl _) (le_bind (le_refl _) fun v w s q => ?_)
  rcases e : b v w s with ⟨x | r, s'⟩
  · by_cases k : x = fuelX
    · subst k; rw [e] at q; exact absurd rfl q
    · rw [h v w s (by rw [e]; intro q; cases q; exact k rfl), e]
  · rw [h v w s (by rw [e]; intro q; cases q), e]
/-- `while step(): pass`, n turns at most -/
def turns (step : M Bool) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do if (← step) = true then turns step n else return .none
def Turns (Step : S → R Bool → Prop) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (Step s) y fun b s => (b = true → Turns Step y n s) ∧ (¬b = true → y = (.ok .none, s))
theorem turns_iff {Step : S → R Bool → Prop} {step w y} (h : ∀ s x, Step s x ↔ x = step w s) : ∀ n s, Turns Step y n s ↔ y = turns step n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by unfold Turns turns; rw [bind_run]; exact got_iff (h s) fun _ _ => by rw [ite_run]; exact if_iff (turns_iff h n _) Iff.rfl
theorem turns_le (step : M Bool) : ∀ n, Le (turns step n) (turns step (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ite (turns_le step n) (le_refl _)

/-! ### `sep.join(v)` (Objects/unicodeobject.c, PyUnicode_Join) -/
def onlyIter : X := typeX (cs "can only join an iterable")
def noText (i : Nat) (c : T) : X := typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (((UnicodeObj.CodecsPy.cutUtf8 80 (c.map Char.ofNat)).map Char.toNat) ++ cs " found"))))
/-- The text of a text, or of an instance of a subclass of str, which the state has -/
def textIn (v : V) (s : S) : Option T := match v with | .str t => some t | .obj n => (s.attrs (cs "text of " ++ Bd.num n)).bind textOf | _ => none
def joinS (sep : T) : Nat → List V → List T → M T
  | _, [], a => return joined sep a
  | i, v :: l, a => fun w s => match textIn v s with | some t => joinS sep (i + 1) l (a ++ [t]) w s | none => (.error (noText i (Im.nameOf v s)), s)
/-- The first member that is no text is an error with its place and its type. -/
def JoinS (sep : T) (s : S) (y : R T) : Nat → List V → List T → Prop
  | _, [], a => y = (.ok (joined sep a), s)
  | i, v :: l, a => OnSome (textIn v s) (fun t => JoinS sep s y (i + 1) l (a ++ [t])) (y = (.error (noText i (Im.nameOf v s)), s))
theorem joinS_iff {sep w s y} : ∀ l i a, JoinS sep s y i l a ↔ y = joinS sep i l a w s
  | [], _, _ => Iff.rfl
  | v :: l, i, a => by
    unfold JoinS joinS
    cases textIn v s with
    | some t => exact Iff.trans ⟨fun q => q.1 t rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ (joinS_iff l _ _)
    | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
def joinM' (sep : T) (v : V) : M T := do
  let l ← onSome (seqOf v) (fun l => return V.list l) (if known v = true then raise onlyIter else do
    let it ← tryX (call "iter" [v]) ["TypeError"] fun _ => raise onlyIter
    call "list" [it])
  onSome (listOf l) (fun l => joinS sep 0 l []) (raise badShape)
/-- An object is asked for an iterator, where a TypeError becomes that of join, and a list is made of this before the first member is looked at. -/
def JoinAt' (sep : T) (v : V) (w : World) (s : S) (y : R T) : Prop := Got (fun x => OnSome (seqOf v) (fun l => x = (.ok (V.list l), s)) ((known v = true → x = (.error onlyIter, s)) ∧ (¬known v = true →
  Got (fun z => Tried (fun z => z = w.ask "iter" [v] s) ["TypeError"] z (fun _ s => z = (.error onlyIter, s)) fun i s => z = (.ok i, s)) x fun it s => x = w.ask "list" [it] s))) y fun l s =>
  OnSome (listOf l) (fun l => JoinS sep s y 0 l []) (y = (.error badShape, s))
theorem joinM'_iff {sep v w s y} : JoinAt' sep v w s y ↔ y = joinM' sep v w s := by
  unfold joinM'; rw [bind_run]
  exact got_iff (fun _ => onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => by rw [try_run]; exact tried_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)))
    fun _ _ => onSome_iff (fun _ => joinS_iff _ _ _) Iff.rfl

/-! ### __init__ and connect (:109-163) -/
def ftpInit (host user pw acct timeout source enc : V) : M V := do
  set "self.encoding" enc
  set "self.source_address" source
  set "self.timeout" timeout
  ifV host (do let _ ← call "self.connect" [host]; ifV user (do let _ ← call "self.login" [user, pw, acct]; return .none) (return .none)) (return .none)
/-- Without a host nothing is called, and without a user login is not. -/
def FtpInitAt (host user pw acct timeout source enc : V) (w : World) (s : S) (y : R V) : Prop := IfV host w (s.put [(cs "self.encoding", enc), (cs "self.source_address", source), (cs "self.timeout", timeout)]) y
  (fun s => On (w.ask "self.connect" [host] s) y fun _ s => IfV user w s y (fun s => On (w.ask "self.login" [user, pw, acct] s) y fun _ s => y = (.ok .none, s)) fun s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem ftpInit_iff {h u p a t c e w s y} : FtpInitAt h u p a t c e w s y ↔ y = ftpInit h u p a t c e w s := by
  unfold ftpInit; simp only [bind_run, set_run, then_ok, put_put, List.cons_append, List.nil_append]
  exact ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `if b: self.n = v` -/
def setWhen (b : V) (n : String) (v : V) : M V := ifV b (do set ("self." ++ n) v; return .none) (return .none)
def SetWhen (b : V) (n : String) (v : V) (w : World) (s : S) (y : R V) : Prop := IfV b w s y (fun s => y = (.ok .none, s.put [(cs ("self." ++ n), v)])) fun s => y = (.ok .none, s)
theorem setWhen_iff {b n v w s y} : SetWhen b n v w s y ↔ y = setWhen b n v w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `v != i`; the mark for a timeout that is left out is equal to no number. -/
def neI (v : V) (i : Int) : M V := if known v = true ∨ v = anyTime then return .bool (decide (numOf v ≠ some i)) else call "!=" [v, .int i]
def NeI (v : V) (i : Int) (w : World) (s : S) (y : R V) : Prop := (known v = true ∨ v = anyTime → (numOf v = some i → y = (.ok (.bool false), s)) ∧ (¬numOf v = some i → y = (.ok (.bool true), s))) ∧ (¬(known v = true ∨ v = anyTime) → y = w.ask "!=" [v, .int i] s)
theorem neI_iff {v i w s y} : NeI v i w s y ↔ y = neI v i w s := by
  unfold neI; rw [ite_run]; refine if_iff ?_ Iff.rfl
  show _ ↔ y = (.ok (.bool (decide (numOf v ≠ some i))), s)
  by_cases h : numOf v = some i <;> simp [h]
/-- `self.file = self.sock.makefile('r', encoding=self.encoding)`, with key as the name of the mode when it has one -/
def newFile (args : List V) (kw : List (T × V)) : M V := do
  let k ← fa "sock"
  let f ← method ".makefile" k []
  let e ← fa "encoding"
  let f ← callK f args (kw ++ [(cs "encoding", e)])
  set "self.file" f
  return .none
def NewFile (args : List V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := Fa s "sock" y fun k => Got (Method ".makefile" k [] [] w s) y fun f s => Fa s "encoding" y fun e => Got (CallK f args (kw ++ [(cs "encoding", e)]) w s) y fun f s => y = (.ok .none, s.put [(cs "self.file", f)])
theorem newFile_iff {a k w s y} : NewFile a k w s y ↔ y = newFile a k w s := by
  unfold newFile; simp only [bind_run]; exact fa_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => callK_iff) fun _ _ => Iff.rfl
/-- `socket.create_connection((h, p), self.timeout, source_address=self.source_address)` -/
def dial (h p : V) : M V := do let t ← fa "timeout"; let a ← fa "source_address"; call "socket.create_connection" [Dt.tupleV [h, p], t] [(cs "source_address", a)]
def Dial (h p : V) (w : World) (s : S) (y : R V) : Prop := Fa s "timeout" y fun t => Fa s "source_address" y fun a => y = w.ask "socket.create_connection" [Dt.tupleV [h, p], t] s [(cs "source_address", a)]
theorem dial_iff {h p w s y} : Dial h p w s y ↔ y = dial h p w s := by unfold dial; simp only [bind_run]; exact fa_iff fun _ => fa_iff fun _ => Iff.rfl
def ftpConnect (host port timeout source : V) : M V := do
  let b ← neT host ""
  let _ ← setWhen b "host" host
  let b ← cmpM .gt port (.int 0)
  let _ ← setWhen b "port" port
  let b ← neI timeout (-999)
  let _ ← setWhen b "timeout" timeout
  let t ← fa "timeout"
  let _ ← goodTimeout t
  let _ ← setWhen (.bool (decide (source ≠ .none))) "source_address" source
  let h ← fa "host"
  let p ← fa "port"
  let _ ← call "sys.audit" [st "ftplib.connect", cls "self", h, p]
  let h ← fa "host"
  let p ← fa "port"
  let k ← dial h p
  set "self.sock" k
  let k ← fa "sock"
  let f ← method ".family" k []
  set "self.af" f
  let _ ← newFile [st "r"] []
  let r ← call "self.getresp"
  set "self.welcome" r
  fa "welcome"
/-- A host that is not '', a port above 0, a timeout that is not -999 and a source_address that is not None are kept in self, and what self has then is used; a false timeout that is not None is refused before anything is connected. -/
def FtpConnectAt (host port timeout source : V) (w : World) (s : S) (y : R V) : Prop := Got (NeT host "" w s) y fun b s => Got (SetWhen b "host" host w s) y fun _ s => Got (CmpAt .gt port (.int 0) w s) y fun b s => Got (SetWhen b "port" port w s) y fun _ s =>
  Got (NeI timeout (-999) w s) y fun b s => Got (SetWhen b "timeout" timeout w s) y fun _ s => Fa s "timeout" y fun t => Got (GoodTimeout t w s) y fun _ s => Got (SetWhen (.bool (decide (source ≠ .none))) "source_address" source w s) y fun _ s =>
  Fa s "host" y fun h => Fa s "port" y fun p => On (w.ask "sys.audit" [st "ftplib.connect", cls "self", h, p] s) y fun _ s => Fa s "host" y fun h => Fa s "port" y fun p => Got (Dial h p w s) y fun k s =>
  ∀ s1, s1 = s.put [(cs "self.sock", k)] → Fa s1 "sock" y fun k => Got (Method ".family" k [] [] w s1) y fun f s => Got (NewFile [st "r"] [] w (s.put [(cs "self.af", f)])) y fun _ s => On (w.ask "self.getresp" [] s) y fun r s =>
  y = (.ok r, s.put [(cs "self.welcome", r)])
theorem fa_put (n : String) (v : V) (w : World) (s : S) : fa n w (s.put [(cs ("self." ++ n), v)]) = (.ok v, s.put [(cs ("self." ++ n), v)]) := by simp [fa, held, S.put]
theorem ftpConnect_iff {h p t c w s y} : FtpConnectAt h p t c w s y ↔ y = ftpConnect h p t c w s := by
  have e (r : V) (s : S) : fa "welcome" w (s.put [(cs "self.welcome", r)]) = (.ok r, s.put [(cs "self.welcome", r)]) := fa_put "welcome" r w s
  unfold ftpConnect FtpConnectAt; simp only [bind_run, set_run, then_ok, forall_eq, e]
  exact got_iff (fun _ => neT_iff) fun _ _ => got_iff (fun _ => setWhen_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => setWhen_iff) fun _ _ => got_iff (fun _ => neI_iff) fun _ _ => got_iff (fun _ => setWhen_iff) fun _ _ =>
    fa_iff fun _ => got_iff (fun _ => goodTimeout_iff) fun _ _ => got_iff (fun _ => setWhen_iff) fun _ _ => fa_iff fun _ => fa_iff fun _ => on_iff fun _ _ => fa_iff fun _ => fa_iff fun _ => got_iff (fun _ => dial_iff) fun _ _ =>
    fa_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => newFile_iff) fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### sendport, sendeprt, makeport (:288-322) -/
def noDiv (p : V) : X := typeX (cs "unsupported operand type(s) for //: '" ++ (kindOf p ++ cs "' and 'int'"))
/-- `[repr(port//256), repr(port%256)]` -/
def halves (p : V) : M V := onSome (numOf p) (fun i => do let a ← reprN 9 (.int (i / 256)); let b ← reprN 9 (.int (i % 256)); return V.list [.str a, .str b])
  (if known p = true then raise (noDiv p) else do let q ← call "//" [p, .int 256]; let a ← reprN 9 q; let r ← call "%" [p, .int 256]; let b ← reprN 9 r; return V.list [.str a, .str b])
def Halves (p : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf p) (fun i => ∀ q r, i = 256 * q + r → 0 ≤ r → r < 256 → ReprN w y 9 (.int q) s fun a s => ReprN w y 9 (.int r) s fun b s => y = (.ok (V.list [.str a, .str b]), s))
  ((known p = true → y = (.error (noDiv p), s)) ∧ (¬known p = true → On (w.ask "//" [p, .int 256] s) y fun q s => ReprN w y 9 q s fun a s => On (w.ask "%" [p, .int 256] s) y fun r s => ReprN w y 9 r s fun b s => y = (.ok (V.list [.str a, .str b]), s)))
theorem halves_iff {p w s y} : Halves p w s y ↔ y = halves p w s := by
  refine onSome_iff (fun i => ?_) (by rw [ite_run]; refine if_iff Iff.rfl ?_; simp only [bind_run]; exact on_iff fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => on_iff fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl)
  refine Iff.trans (b := ReprN w y 9 (.int (i / 256)) s fun a s => ReprN w y 9 (.int (i % 256)) s fun b s => y = (.ok (V.list [.str a, .str b]), s)) ⟨fun h => h _ _ (by omega) (by omega) (by omega), fun h q r e h1 h2 => ?_⟩ ?_
  · have a : q = i / 256 := by omega
    have b : r = i % 256 := by omega
    subst a; subst b; exact h
  · simp only [bind_run]; exact reprN_iff _ _ _ _ _ fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl
def sendPort (host port : V) : M V := do
  let h ← splitDot host
  let p ← halves port
  let l ← addM h p
  let t ← joinM' [44] l
  call "self.voidcmd" [.str (cs "PORT " ++ t)]
/-- The parts of the host between its dots and the two bytes of the port, with a comma between two of them -/
def SendPortAt (host port : V) (w : World) (s : S) (y : R V) : Prop := Got (SplitDot host w s) y fun h s => Got (Halves port w s) y fun p s => Got (AddAt h p w s) y fun l s => Got (JoinAt' (cs ",") l w s) y fun t s => y = w.ask "self.voidcmd" [.str (cs "PORT " ++ t)] s
theorem sendPort_iff {h p w s y} : SendPortAt h p w s y ↔ y = sendPort h p w s := by
  unfold sendPort; simp only [bind_run]; exact got_iff (fun _ => splitDot_iff) fun _ _ => got_iff (fun _ => halves_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => joinM'_iff) fun _ _ => Iff.rfl
/-- `if self.af == c: a = i` -/
def famIs (c : Int) (i a : Nat) : M Nat := do let f ← fa "af"; let b ← eqRaw f (.int c); ifV b (return i) (return a)
def FamIs (c : Int) (i a : Nat) (w : World) (s : S) (y : R Nat) : Prop := Fa s "af" y fun f => Got (EqRaw f (.int c) w s) y fun b s => IfV b w s y (fun s => y = (.ok i, s)) fun s => y = (.ok a, s)
theorem famIs_iff {c i a w s y} : FamIs c i a w s y ↔ y = famIs c i a w s := by unfold famIs; simp only [bind_run]; exact fa_iff fun _ => got_iff (fun _ => eqRaw_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def noFamily : X := ftpX "error_proto" (cs "unsupported address family")
/-- AF_INET is 2 and AF_INET6 is 10. -/
def sendEprt (host port : V) : M V := do
  let a ← famIs 2 1 0
  let a ← famIs 10 2 a
  if a = 0 then raise noFamily else do
    let p ← reprN 9 port
    let t ← joinS [124] 0 [st "", .str (Bd.num a), host, .str p, st ""] []
    call "self.voidcmd" [.str (cs "EPRT " ++ t)]
/-- `EPRT |1|host|port|`, with 2 for IPv6 -/
def SendEprtAt (host port : V) (w : World) (s : S) (y : R V) : Prop := Got (FamIs 2 1 0 w s) y fun a s => Got (FamIs 10 2 a w s) y fun a s => (a = 0 → y = (.error noFamily, s)) ∧ (¬a = 0 → ReprN w y 9 port s fun p s =>
  Got (fun x => JoinS (cs "|") s x 0 [st "", .str (Bd.num a), host, .str p, st ""] []) y fun t s => y = w.ask "self.voidcmd" [.str (cs "EPRT " ++ t)] s)
theorem sendEprt_iff {h p w s y} : SendEprtAt h p w s y ↔ y = sendEprt h p w s := by
  unfold sendEprt; simp only [bind_run]
  exact got_iff (fun _ => famIs_iff) fun _ _ => got_iff (fun _ => famIs_iff) fun _ _ => by
    rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact reprN_iff _ _ _ _ _ fun _ _ => got_iff (fun _ => joinS_iff _ _ _) fun _ _ => Iff.rfl)
/-- `if self.timeout is not _GLOBAL_DEFAULT_TIMEOUT: k.settimeout(self.timeout)` -/
def waits (k : V) : M V := do
  let t ← fa "timeout"
  if t = anyTime then return .none else do let f ← method ".settimeout" k []; let t ← fa "timeout"; callK f [t] []
def Waits (k : V) (w : World) (s : S) (y : R V) : Prop := Fa s "timeout" y fun t => (t = anyTime → y = (.ok .none, s)) ∧ (¬t = anyTime → Got (Method ".settimeout" k [] [] w s) y fun f s => Fa s "timeout" y fun t => CallK f [t] [] w s y)
theorem waits_iff {k w s y} : Waits k w s y ↔ y = waits k w s := by
  unfold waits; simp only [bind_run]; exact fa_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => fa_iff fun _ => callK_iff)
def makePort : M V := do
  let a ← fa "af"
  let k ← call "socket.create_server" [Dt.tupleV [st "", .int 0]] [(cs "family", a), (cs "backlog", .int 1)]
  let q ← method "getsockname" k []
  let p ← Po.nth 1 q
  let m ← fa "sock"
  let q ← method "getsockname" m []
  let h ← Po.nth 0 q
  let a ← fa "af"
  let b ← eqRaw a (.int 2)
  let _ ← ifV b (call "self.sendport" [h, p]) (call "self.sendeprt" [h, p])
  let _ ← waits k
  return k
/-- The port is that of the new socket, the host that of the connection to the server. -/
def MakePortAt (w : World) (s : S) (y : R V) : Prop := Fa s "af" y fun a => On (w.ask "socket.create_server" [Dt.tupleV [st "", .int 0]] s [(cs "family", a), (cs "backlog", .int 1)]) y fun k s => Got (Method "getsockname" k [] [] w s) y fun q s => Got (Po.Nth 1 q w s) y fun p s =>
  Fa s "sock" y fun m => Got (Method "getsockname" m [] [] w s) y fun q s => Got (Po.Nth 0 q w s) y fun h s => Fa s "af" y fun a => Got (EqRaw a (.int 2) w s) y fun b s =>
  Got (fun x => IfV b w s x (fun s => x = w.ask "self.sendport" [h, p] s) fun s => x = w.ask "self.sendeprt" [h, p] s) y fun _ s => Got (Waits k w s) y fun _ s => y = (.ok k, s)
theorem makePort_iff {w s y} : MakePortAt w s y ↔ y = makePort w s := by
  unfold makePort; simp only [bind_run]
  exact fa_iff fun _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => Po.nth_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => Po.nth_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => eqRaw_iff) fun _ _ =>
    got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => waits_iff) fun _ _ => Iff.rfl

/-! ### ntransfercmd (:336-389) -/
/-- `if rest is not None: self.sendcmd("REST %s" % rest)` -/
def fromRest (rest : V) : M V := if rest = .none then return .none else withOne "self.sendcmd" "REST " rest
def FromRest (rest : V) (w : World) (s : S) (y : R V) : Prop := (rest = .none → y = (.ok .none, s)) ∧ (¬rest = .none → WithOne "self.sendcmd" "REST " rest w s y)
theorem fromRest_iff {r w s y} : FromRest r w s y ↔ y = fromRest r w s := by unfold fromRest; rw [ite_run]; exact if_iff Iff.rfl withOne_iff
/-- REST when it is asked for, then the command; an answer with 2 is passed over once, and the one behind it must begin with 1. -/
def asked (cmd rest : V) : M V := do
  let _ ← fromRest rest
  let r ← call "self.sendcmd" [cmd]
  let c ← Po.nth 0 r
  let b ← eqT c "2"
  let r ← ifV b (call "self.getresp") (return r)
  let c ← Po.nth 0 r
  let b ← neT c "1"
  ifV b (refuse "error_reply" r) (return r)
def Asked (cmd rest : V) (w : World) (s : S) (y : R V) : Prop := Got (FromRest rest w s) y fun _ s => On (w.ask "self.sendcmd" [cmd] s) y fun r s =>
  Got (Po.Nth 0 r w s) y fun c s => Got (EqT c "2" w s) y fun b s => Got (fun x => IfV b w s x (fun s => x = w.ask "self.getresp" [] s) fun s => x = (.ok r, s)) y fun r s =>
  Got (Po.Nth 0 r w s) y fun c s => Got (NeT c "1" w s) y fun b s => IfV b w s y (Refuse "error_reply" r · y) fun s => y = (.ok r, s)
theorem asked_iff {c r w s y} : Asked c r w s y ↔ y = asked c r w s := by
  unfold asked; simp only [bind_run]
  exact got_iff (fun _ => fromRest_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ =>
    got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => neT_iff) fun _ _ => ifV_iff (fun _ => refuse_iff) fun _ => Iff.rfl
/-- `(conn, size)`: the size is None but for an answer with 150. -/
def sized (conn resp : V) : M V := do
  let c ← three resp
  let b ← eqT c "150"
  let n ← ifV b (call "parse150" [resp]) (return .none)
  return Dt.tupleV [conn, n]
def Sized (conn resp : V) (w : World) (s : S) (y : R V) : Prop := Got (Three resp w s) y fun c s => Got (EqT c "150" w s) y fun b s => Got (fun x => IfV b w s x (fun s => x = w.ask "parse150" [resp] s) fun s => x = (.ok .none, s)) y fun n s => y = (.ok (Dt.tupleV [conn, n]), s)
theorem sized_iff {c r w s y} : Sized c r w s y ↔ y = sized c r w s := by
  unfold sized; simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `try: m except: conn.close(); raise` -/
def closing (conn : V) (m : M V) : M V := fun w s => match m w s with | (.error e, s) => (do let _ ← method "close" conn []; raise e : M V) w s | (.ok r, s) => (.ok r, s)
def Closing (conn : V) (P : R V → Prop) (w : World) (y : R V) : Prop := ∀ x, P x → (∀ e s, x = (.error e, s) → Got (Method "close" conn [] [] w s) y fun _ s => y = (.error e, s)) ∧ ∀ r s, x = (.ok r, s) → y = (.ok r, s)
theorem closing_iff {conn P m w s y} (h : ∀ x, P x ↔ x = m w s) : Closing conn P w y ↔ y = closing conn m w s := by
  unfold Closing closing; simp only [h, forall_eq]
  rcases m w s with ⟨e | r, s'⟩
  · refine Iff.trans ⟨fun q => q.1 e s' rfl, fun q => ⟨fun _ _ e => (by cases e; exact q), fun _ _ e => (by cases e)⟩⟩ ?_
    dsimp only; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
  · exact ⟨fun q => q.2 r s' rfl, fun q => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact q)⟩⟩
/-- The body of the with statement over the socket that listens -/
def accepted (cmd rest k : V) : M (V × V) := do
  let r ← asked cmd rest
  let q ← method "accept" k []
  let p ← unpack2 q
  let _ ← waits p.1
  return (r, p.1)
def Accepted (cmd rest k : V) (w : World) (s : S) (y : R (V × V)) : Prop := Got (Asked cmd rest w s) y fun r s => Got (Method "accept" k [] [] w s) y fun q s => Unpack2 q w s y fun conn _ s => Got (Waits conn w s) y fun _ s => y = (.ok (r, conn), s)
theorem accepted_iff {c r k w s y} : Accepted c r k w s y ↔ y = accepted c r k w s := by
  unfold accepted; simp only [bind_run]; exact got_iff (fun _ => asked_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => unpack2_iff fun _ _ _ => got_iff (fun _ => waits_iff) fun _ _ => Iff.rfl
def ntransfer (cmd rest : V) : M V := do
  let b ← fa "passiveserver"
  ifV b (do
      let q ← call "self.makepasv"
      let p ← unpack2 q
      let conn ← dial p.1 p.2
      let r ← closing conn (asked cmd rest)
      sized conn r)
    (do let k ← call "self.makeport"
        let p ← withM (raise badShape) k (accepted cmd rest)
        sized p.2 p.1)
/-- Passive: the connection to the address that makepasv gives, closed when the command fails. Else a connection that the socket of makeport accepts behind the command, with the timeout of self. -/
def NtransferAt (cmd rest : V) (w : World) (s : S) (y : R V) : Prop := Fa s "passiveserver" y fun b => IfV b w s y
  (fun s => On (w.ask "self.makepasv" [] s) y fun q s => Unpack2 q w s y fun h p s => Got (Dial h p w s) y fun conn s => Got (Closing conn (Asked cmd rest w s) w) y fun r s => Sized conn r w s y)
  fun s => On (w.ask "self.makeport" [] s) y fun k s => Got (WithM (fun s x => x = (.error badShape, s)) k (fun k => Accepted cmd rest k w) w s) y fun p s => Sized p.2 p.1 w s y
theorem ntransfer_iff {c r w s y} : NtransferAt c r w s y ↔ y = ntransfer c r w s := by
  unfold ntransfer; rw [bind_run]
  exact fa_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => unpack2_iff fun _ _ _ => got_iff (fun _ => dial_iff) fun _ _ => got_iff (fun _ => closing_iff fun _ => asked_iff) fun _ _ => sized_iff)
    fun _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => accepted_iff) fun _ _ => sized_iff

/-! ### retrbinary, retrlines, storbinary, storlines (:421-534) -/
/-- `if isinstance(conn, _SSLSocket): conn.unwrap()` -/
def unwrapS (conn : V) : M V := isA false conn (cls "SSLSocket") (method "unwrap" conn []) (return .none)
def UnwrapS (conn : V) (w : World) (s : S) (y : R V) : Prop := IsA false conn (cls "SSLSocket") w s y (Method "unwrap" conn [] [] w · y) fun s => y = (.ok .none, s)
theorem unwrapS_iff {c w s y} : UnwrapS c w s y ↔ y = unwrapS c w s := isA_iff (fun _ => method_iff) fun _ => Iff.rfl
/-- The type, the data connection of c, the turns and the end of TLS inside it, and the last answer -/
def carried (first ty : String) (c : List V) (n : Nat) (step : V → M Bool) : M V := do
  let _ ← call first [st ty]
  let k ← call "self.transfercmd" c
  let _ ← withM (return .none) k fun conn => do let _ ← turns (step conn) n; unwrapS conn
  call "self.voidresp"
def Carried (first ty : String) (c : List V) (n : Nat) (Step : V → S → R Bool → Prop) (w : World) (s : S) (y : R V) : Prop := On (w.ask first [st ty] s) y fun _ s => On (w.ask "self.transfercmd" c s) y fun k s =>
  Got (WithM (fun s x => x = (.ok .none, s)) k (fun conn s x => Got (fun z => Turns (Step conn) z n s) x fun _ s => UnwrapS conn w s x) w s) y fun _ s => y = w.ask "self.voidresp" [] s
theorem carried_iff {f t c n Step step w s y} (h : ∀ conn s x, Step conn s x ↔ x = step conn w s) : Carried f t c n Step w s y ↔ y = carried f t c n step w s := by
  unfold carried; simp only [bind_run]
  exact on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => by rw [bind_run]; exact got_iff (fun _ => turns_iff (h _) _ _) fun _ _ => unwrapS_iff) fun _ _ => Iff.rfl
theorem carried_settled (f t : String) (c) (step : V → M Bool) : Settled fun n => carried f t c n step :=
  settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (withM_le fun _ => le_bind (turns_le _ n) fun _ => le_refl _) fun _ => le_refl _
/-- `conn.sendall(b)`: the look-up and the call are two steps. -/
def sendAll (conn b : V) : M V := do let f ← method ".sendall" conn []; callK f [b] []
def SendAll (conn b : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".sendall" conn [] [] w s) y fun f s => CallK f [b] [] w s y
theorem sendAll_iff {c b w s y} : SendAll c b w s y ↔ y = sendAll c b w s := by unfold sendAll; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => callK_iff
def recvStep (cb size conn : V) : M Bool := do
  let d ← method "recv" conn [size]
  ifV d (do let _ ← callK cb [d] []; return true) (return false)
def RecvStep (cb size : V) (w : World) (conn : V) (s : S) (y : R Bool) : Prop := Got (Method "recv" conn [size] [] w s) y fun d s => IfV d w s y (fun s => Got (CallK cb [d] [] w s) y fun _ s => y = (.ok true, s)) fun s => y = (.ok false, s)
theorem recvStep_iff {b z c w s y} : RecvStep b z w c s y ↔ y = recvStep b z c w s := by
  unfold recvStep; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => callK_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
def retrBinary (n : Nat) (cmd cb size rest : V) : M V := carried "self.voidcmd" "TYPE I" [cmd, rest] n (recvStep cb size)
/-- Each piece that recv gives goes to the callback, until one is false. -/
def RetrBinaryAt (n : Nat) (cmd cb size rest : V) (w : World) (s : S) (y : R V) : Prop := Carried "self.voidcmd" "TYPE I" [cmd, rest] n (RecvStep cb size w) w s y
theorem retrBinary_iff {n c b z r w s y} : RetrBinaryAt n c b z r w s y ↔ y = retrBinary n c b z r w s := carried_iff fun _ _ _ => recvStep_iff
/-- `if callback: callback(b)` -/
def tellBack (cb b : V) : M V := ifV cb (callK cb [b] []) (return .none)
def TellBack (cb b : V) (w : World) (s : S) (y : R V) : Prop := IfV cb w s y (CallK cb [b] [] w · y) fun s => y = (.ok .none, s)
theorem tellBack_iff {c b w s y} : TellBack c b w s y ↔ y = tellBack c b w s := ifV_iff (fun _ => callK_iff) fun _ => Iff.rfl
def sendStep (fp size cb conn : V) : M Bool := do
  let d ← method "read" fp [size]
  ifV d (do let _ ← sendAll conn d; let _ ← tellBack cb d; return true) (return false)
def SendStep (fp size cb : V) (w : World) (conn : V) (s : S) (y : R Bool) : Prop := Got (Method "read" fp [size] [] w s) y fun d s => IfV d w s y (fun s => Got (SendAll conn d w s) y fun _ s => Got (TellBack cb d w s) y fun _ s => y = (.ok true, s)) fun s => y = (.ok false, s)
theorem sendStep_iff {f b z c w s y} : SendStep f z b w c s y ↔ y = sendStep f z b c w s := by
  unfold sendStep; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => sendAll_iff) fun _ _ => got_iff (fun _ => tellBack_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
def storBinary (n : Nat) (cmd fp size cb rest : V) : M V := carried "self.voidcmd" "TYPE I" [cmd, rest] n (sendStep fp size cb)
/-- Each piece that read gives is sent and then goes to the callback, when this is true. -/
def StorBinaryAt (n : Nat) (cmd fp size cb rest : V) (w : World) (s : S) (y : R V) : Prop := Carried "self.voidcmd" "TYPE I" [cmd, rest] n (SendStep fp size cb w) w s y
theorem storBinary_iff {n c f z b r w s y} : StorBinaryAt n c f z b r w s y ↔ y = storBinary n c f z b r w s := carried_iff fun _ _ _ => sendStep_iff
/-- `line = f.readline(self.maxline + 1)`, refused when it is longer than maxline -/
def lineOf (f : V) : M V := do
  let line ← readTo f
  let n ← lenM line
  let m ← fa "maxline"
  let b ← cmpM .gt n m
  ifV b tooMuch (return line)
def LineOf (f : V) (w : World) (s : S) (y : R V) : Prop := Got (ReadTo f w s) y fun line s => Got (LenAt line w s) y fun n s => Fa s "maxline" y fun m => Got (CmpAt .gt n m w s) y fun b s => IfV b w s y (TooMuch w · y) fun s => y = (.ok line, s)
theorem lineOf_iff {f w s y} : LineOf f w s y ↔ y = lineOf f w s := by
  unfold lineOf; simp only [bind_run]; exact got_iff (fun _ => readTo_iff) fun _ _ => got_iff (fun _ => len_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => tooMuch_iff) fun _ => Iff.rfl
/-- The line without CR LF or LF at its end -/
def cutNl (line : V) : M V := do
  let e ← sliceOf line "[-2:]" fun l => l.drop (l.length - 2)
  let b ← eqT e "\r\n"
  ifV b (sliceOf line "[:-2]" fun l => l.take (l.length - 2)) (do
    let e ← sliceOf line "[-1:]" fun l => l.drop (l.length - 1)
    let b ← eqT e "\n"
    ifV b (sliceOf line "[:-1]" List.dropLast) (return line))
def CutNl (line : V) (w : World) (s : S) (y : R V) : Prop := Got (SliceOf line "[-2:]" (fun l => l.drop (l.length - 2)) w s) y fun e s => Got (EqT e "\r\n" w s) y fun b s => IfV b w s y (SliceOf line "[:-2]" (fun l => l.take (l.length - 2)) w · y) fun s =>
  Got (SliceOf line "[-1:]" (fun l => l.drop (l.length - 1)) w s) y fun e s => Got (EqT e "\n" w s) y fun b s => IfV b w s y (SliceOf line "[:-1]" List.dropLast w · y) fun s => y = (.ok line, s)
theorem cutNl_iff {l w s y} : CutNl l w s y ↔ y = cutNl l w s := by
  unfold cutNl; simp only [bind_run]
  exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => sliceOf_iff) fun _ => by
    simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => sliceOf_iff) fun _ => Iff.rfl
/-- `callback(line)`, where None is print_line -/
def tellLine (cb line : V) : M V := if cb = .none then call "print_line" [line] else callK cb [line] []
def TellLine (cb line : V) (w : World) (s : S) (y : R V) : Prop := (cb = .none → y = w.ask "print_line" [line] s) ∧ (¬cb = .none → CallK cb [line] [] w s y)
theorem tellLine_iff {c l w s y} : TellLine c l w s y ↔ y = tellLine c l w s := by unfold tellLine; rw [ite_run]; exact if_iff Iff.rfl callK_iff
def lineStep (cb fp : V) : M Bool := do
  let line ← lineOf fp
  let b ← level (some 2)
  let _ ← ifV b (do let r ← reprN 9 line; call "print" [st "*retr*", .str r]) (return .none)
  ifV line (do let l ← cutNl line; let _ ← tellLine cb l; return true) (return false)
def LineStep (cb fp : V) (w : World) (s : S) (y : R Bool) : Prop := Got (LineOf fp w s) y fun line s => Got (Level (some 2) w s) y fun b s => Got (fun x => IfV b w s x (fun s => ReprN w x 9 line s fun r s => x = w.ask "print" [st "*retr*", .str r] s) fun s => x = (.ok .none, s)) y fun _ s =>
  IfV line w s y (fun s => Got (CutNl line w s) y fun l s => Got (TellLine cb l w s) y fun _ s => y = (.ok true, s)) fun s => y = (.ok false, s)
theorem lineStep_iff {b f w s y} : LineStep b f w s y ↔ y = lineStep b f w s := by
  unfold lineStep; simp only [bind_run]
  exact got_iff (fun _ => lineOf_iff) fun _ _ => got_iff (fun _ => level_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ =>
    ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => cutNl_iff) fun _ _ => got_iff (fun _ => tellLine_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- `conn.makefile('r', encoding=self.encoding)` -/
def fileOf (conn : V) : M V := do let f ← method ".makefile" conn []; let e ← fa "encoding"; callK f [st "r"] [(cs "encoding", e)]
def FileOf (conn : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".makefile" conn [] [] w s) y fun f s => Fa s "encoding" y fun e => CallK f [st "r"] [(cs "encoding", e)] w s y
theorem fileOf_iff {c w s y} : FileOf c w s y ↔ y = fileOf c w s := by unfold fileOf; simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => fa_iff fun _ => callK_iff
def retrLines (n : Nat) (cmd cb : V) : M V := do
  let _ ← call "self.sendcmd" [st "TYPE A"]
  let k ← call "self.transfercmd" [cmd]
  let _ ← withM (return .none) k fun conn => do
    let f ← fileOf conn
    withM (return .none) f fun fp => do let _ ← turns (lineStep cb fp) n; unwrapS conn
  call "self.voidresp"
/-- The file is made and closed inside the data connection; each line goes to the callback without its end, until the first empty one. -/
def RetrLinesAt (n : Nat) (cmd cb : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.sendcmd" [st "TYPE A"] s) y fun _ s => On (w.ask "self.transfercmd" [cmd] s) y fun k s =>
  Got (WithM (fun s x => x = (.ok .none, s)) k (fun conn s x => Got (FileOf conn w s) x fun f s => WithM (fun s x => x = (.ok .none, s)) f (fun fp s x => Got (fun z => Turns (LineStep cb fp w) z n s) x fun _ s => UnwrapS conn w s x) w s x) w s) y fun _ s => y = w.ask "self.voidresp" [] s
theorem retrLines_iff {n c b w s y} : RetrLinesAt n c b w s y ↔ y = retrLines n c b w s := by
  unfold retrLines; simp only [bind_run]
  exact on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => by
    rw [bind_run]; exact got_iff (fun _ => fileOf_iff) fun _ _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => by rw [bind_run]; exact got_iff (fun _ => turns_iff (fun _ _ => lineStep_iff) _ _) fun _ _ => unwrapS_iff) fun _ _ => Iff.rfl
theorem retrLines_settled (c b : V) : Settled fun n => retrLines n c b :=
  settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (withM_le fun _ => le_bind (le_refl _) fun _ => withM_le fun _ => le_bind (turns_le _ n) fun _ => le_refl _) fun _ => le_refl _
def crlfB : V := bytesV [13, 10]
/-- `v[-1]` of what has members -/
def lastOf (v : V) : M V := onSome (seqOf v) (fun l => onSome l.getLast? (fun x => return x) (raise badShape)) (if known v = true then raise badShape else call "[]" [v, .int (-1)])
def LastOf (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (seqOf v) (fun l => (∀ r x, l = r ++ [x] → y = (.ok x, s)) ∧ (l = [] → y = (.error badShape, s))) ((known v = true → y = (.error badShape, s)) ∧ (¬known v = true → y = w.ask "[]" [v, .int (-1)] s))
theorem lastOf_iff {v w s y} : LastOf v w s y ↔ y = lastOf v w s := onSome_iff (fun l => by
  rcases List.eq_nil_or_concat l with rfl | ⟨r, x, rfl⟩
  · exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ _ e => absurd e (by simp), fun _ => q⟩⟩
  · rw [List.concat_eq_append, List.getLast?_concat]
    exact ⟨fun q => q.1 r x rfl, fun q => ⟨fun _ _ e => (by have := (List.append_inj' e rfl).2; cases this; exact q), fun e => absurd e (by simp)⟩⟩) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
def noByte : X := valueX "byte must be in range(0, 256)"
def notBytes (c : T) : X := typeX (cs "a bytes-like object is required, not '" ++ (c ++ cs "'"))
/-- i as a byte is one of CR and LF -/
def byteCrlf (i : Int) : M V := if 0 ≤ i ∧ i < 256 then return .bool (decide (i = 13 ∨ i = 10)) else raise noByte
def ByteCrlf (i : Int) (s : S) (y : R V) : Prop := (0 ≤ i ∧ i < 256 → y = (.ok (.bool (decide (i = 13 ∨ i = 10))), s)) ∧ (¬(0 ≤ i ∧ i < 256) → y = (.error noByte, s))
theorem byteCrlf_iff {i w s y} : ByteCrlf i s y ↔ y = byteCrlf i w s := by unfold byteCrlf; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- The bytes t are a part of CR LF. -/
def partCrlf (t : T) : M V := return .bool (decide (t <:+: [13, 10]))
def PartCrlf (t : T) (s : S) (y : R V) : Prop := ((∃ a b, [13, 10] = a ++ (t ++ b)) → y = (.ok (.bool true), s)) ∧ (¬(∃ a b, [13, 10] = a ++ (t ++ b)) → y = (.ok (.bool false), s))
theorem partCrlf_iff {t} {w : World} {s y} : PartCrlf t s y ↔ y = partCrlf t w s := by
  have e : (∃ a b, [13, 10] = a ++ (t ++ b)) ↔ t <:+: [13, 10] := ⟨fun ⟨a, b, h⟩ => ⟨a, b, by rw [List.append_assoc]; exact h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, by rw [← h, List.append_assoc]⟩⟩
  show _ ↔ y = (.ok (.bool (decide (t <:+: [13, 10]))), s)
  unfold PartCrlf; rw [e]; by_cases h : t <:+: [13, 10] <;> simp [h]
/-- What an object is that gave no number: its bytes, or its exception -/
def heldCrlf (x : V) : M V := do onSome (rawOf (← call "__buffer__" [x])) partCrlf (raise badShape)
def HeldCrlf (x : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "__buffer__" [x] s) y fun b s => OnSome (rawOf b) (fun t => PartCrlf t s y) (y = (.error badShape, s))
theorem heldCrlf_iff {x w s y} : HeldCrlf x w s y ↔ y = heldCrlf x w s := by unfold heldCrlf; rw [bind_run]; exact on_iff fun _ _ => onSome_iff (fun _ => partCrlf_iff) Iff.rfl
/-- Every exception of `__index__` is passed over, and so is an answer that is no int (Objects/bytes_methods.c:488-511). -/
def objCrlf (x : V) : M V := fun w s => match w.ask "index" [x] s with
  | (.ok i, s) => onSome (numOf i) byteCrlf (heldCrlf x) w s
  | (.error _, s) => heldCrlf x w s
def ObjCrlf (x : V) (w : World) (s : S) (y : R V) : Prop := (∀ i s', w.ask "index" [x] s = (.ok i, s') → OnSome (numOf i) (fun i => ByteCrlf i s' y) (HeldCrlf x w s' y)) ∧ ∀ e s', w.ask "index" [x] s = (.error e, s') → HeldCrlf x w s' y
theorem objCrlf_iff {x w s y} : ObjCrlf x w s y ↔ y = objCrlf x w s := by
  unfold ObjCrlf objCrlf
  rcases w.ask "index" [x] s with ⟨e | i, s'⟩
  · exact ⟨fun q => heldCrlf_iff.1 (q.2 e s' rfl), fun q => ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e; exact heldCrlf_iff.2 q)⟩⟩
  · have k : OnSome (numOf i) (fun i => ByteCrlf i s' y) (HeldCrlf x w s' y) ↔ _ := onSome_iff (fun _ => byteCrlf_iff) heldCrlf_iff
    exact ⟨fun q => k.1 (q.1 i s' rfl), fun q => ⟨fun _ _ e => (by cases e; exact k.2 q), fun _ _ e => (by cases e)⟩⟩
/-- `x in b'\r\n'` -/
def inCrlf (x : V) : M V := onSome (numOf x) byteCrlf (onSome (rawOf x) partCrlf (if known x = true then raise (notBytes (kindOf x)) else fun w s => if subText x s = true then (.error (notBytes (objClass x s)), s) else objCrlf x w s))
/-- A number is a byte, and bytes are a part. An object is asked for its index, and when it gives no number, for its buffer. An instance of a subclass of str has neither. -/
def InCrlf (x : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf x) (fun i => ByteCrlf i s y) (OnSome (rawOf x) (fun t => PartCrlf t s y) ((known x = true → y = (.error (notBytes (kindOf x)), s)) ∧ (¬known x = true →
  (subText x s = true → y = (.error (notBytes (objClass x s)), s)) ∧ (¬subText x s = true → ObjCrlf x w s y))))
theorem inCrlf_iff {x w s y} : InCrlf x w s y ↔ y = inCrlf x w s := onSome_iff (fun _ => byteCrlf_iff) (onSome_iff (fun _ => partCrlf_iff) (by rw [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl objCrlf_iff)))
/-- The line with CR LF at its end; one CR or LF that stands there alone is taken away before. -/
def withCrlf (buf : V) : M V := do
  let e ← sliceOf buf "[-2:]" fun l => l.drop (l.length - 2)
  let b ← neRaw e [13, 10]
  ifV b (do
    let c ← lastOf buf
    let b ← inCrlf c
    let u ← ifV b (sliceOf buf "[:-1]" List.dropLast) (return buf)
    addM u crlfB) (return buf)
def WithCrlf (buf : V) (w : World) (s : S) (y : R V) : Prop := Got (SliceOf buf "[-2:]" (fun l => l.drop (l.length - 2)) w s) y fun e s => Got (NeRaw e [13, 10] w s) y fun b s => IfV b w s y
  (fun s => Got (LastOf buf w s) y fun c s => Got (InCrlf c w s) y fun b s => Got (fun x => IfV b w s x (SliceOf buf "[:-1]" List.dropLast w · x) fun s => x = (.ok buf, s)) y fun u s => AddAt u (bytesV [13, 10]) w s y) fun s => y = (.ok buf, s)
theorem withCrlf_iff {b w s y} : WithCrlf b w s y ↔ y = withCrlf b w s := by
  unfold withCrlf; simp only [bind_run]
  exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => neRaw_iff) fun _ _ => ifV_iff (fun _ => by
    simp only [bind_run]; exact got_iff (fun _ => lastOf_iff) fun _ _ => got_iff (fun _ => inCrlf_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => sliceOf_iff) fun _ => Iff.rfl) fun _ _ => add_iff) fun _ => Iff.rfl
def putStep (fp cb conn : V) : M Bool := do
  let buf ← lineOf fp
  ifV buf (do let b ← withCrlf buf; let _ ← sendAll conn b; let _ ← tellBack cb b; return true) (return false)
def PutStep (fp cb : V) (w : World) (conn : V) (s : S) (y : R Bool) : Prop := Got (LineOf fp w s) y fun buf s => IfV buf w s y (fun s => Got (WithCrlf buf w s) y fun b s => Got (SendAll conn b w s) y fun _ s => Got (TellBack cb b w s) y fun _ s => y = (.ok true, s)) fun s => y = (.ok false, s)
theorem putStep_iff {f b c w s y} : PutStep f b w c s y ↔ y = putStep f b c w s := by
  unfold putStep; rw [bind_run]; exact got_iff (fun _ => lineOf_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => withCrlf_iff) fun _ _ => got_iff (fun _ => sendAll_iff) fun _ _ => got_iff (fun _ => tellBack_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
def storLines (n : Nat) (cmd fp cb : V) : M V := carried "self.voidcmd" "TYPE A" [cmd] n (putStep fp cb)
/-- Each line of fp is sent with CR LF at its end, and in this form it goes to the callback. -/
def StorLinesAt (n : Nat) (cmd fp cb : V) (w : World) (s : S) (y : R V) : Prop := Carried "self.voidcmd" "TYPE A" [cmd] n (PutStep fp cb w) w s y
theorem storLines_iff {n c f b w s y} : StorLinesAt n c f b w s y ↔ y = storLines n c f b w s := carried_iff fun _ _ _ => putStep_iff

/-! ### nlst, dir, mlsd (:541-591) -/
/-- `cmd = cmd + (' ' + arg)` -/
def behind (arg cmd : V) : M V := do let a ← addM (st " ") arg; addM cmd a
def Behind (w : World) (arg cmd : V) (s : S) (y : R V) : Prop := Got (AddAt (st " ") arg w s) y fun a s => AddAt cmd a w s y
theorem behind_iff {a c w s y} : Behind w a c s y ↔ y = behind a c w s := by unfold behind; rw [bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => add_iff
/-- A list that the function has made, by its name -/
def listNow (n : String) : M V := fun _ s => (.ok ((s.attrs (cs n)).getD .nil), s)
def nlst (args : List V) : M V := do
  let c ← overA behind args (st "NLST")
  set "files" .nil
  let _ ← call "self.retrlines" [c, cls "files.append"]
  listNow "files"
/-- The list, empty before, is what the callback has made of it. -/
def NlstAt (args : List V) (w : World) (s : S) (y : R V) : Prop := Got (fun x => OverA (Behind w) x args (st "NLST") s) y fun c s => On (w.ask "self.retrlines" [c, cls "files.append"] (s.put [(cs "files", .nil)])) y fun _ s => ∀ l, l = (s.attrs (cs "files")).getD .nil → y = (.ok l, s)
theorem nlst_iff {a w s y} : NlstAt a w s y ↔ y = nlst a w s := by
  unfold nlst NlstAt; simp only [bind_run, set_run, then_ok, forall_eq]; exact got_iff (fun _ => overA_iff (body := behind) (fun _ _ _ _ => behind_iff) _ _ _) fun _ _ => on_iff fun _ _ => Iff.rfl
/-- The arguments of the command and the callback: the last argument is this when it is no text. -/
def lastFn (args : List V) : M (List V × V) := onSome args.getLast? (fun x => isA (isStr x) x (cls "str") (return (args, .none)) (return (args.dropLast, x))) (return ([], .none))
def LastFn (args : List V) (w : World) (s : S) (y : R (List V × V)) : Prop := (args = [] → y = (.ok ([], .none), s)) ∧ ∀ r x, args = r ++ [x] → IsA (isStr x) x (cls "str") w s y (fun s => y = (.ok (args, .none), s)) fun s => y = (.ok (r, x), s)
theorem lastFn_iff {a w s y} : LastFn a w s y ↔ y = lastFn a w s := by
  unfold LastFn lastFn
  rcases List.eq_nil_or_concat a with rfl | ⟨r, x, rfl⟩
  · exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ _ e => absurd e (by simp)⟩⟩
  · rw [List.concat_eq_append, List.getLast?_concat]
    refine Iff.trans ⟨fun q => q.2 r x rfl, fun q => ⟨fun e => absurd e (by simp), fun _ _ e => ?_⟩⟩ (isA_iff (a := pure (r ++ [x], .none)) (b := pure ((r ++ [x]).dropLast, x)) (fun _ => Iff.rfl) fun _ => by rw [List.dropLast_concat]; exact Iff.rfl)
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl; subst e1; cases e2; exact q
/-- `if arg: cmd = cmd + (' ' + arg)` -/
def behindIf (arg cmd : V) : M V := ifV arg (behind arg cmd) (return cmd)
def BehindIf (w : World) (arg cmd : V) (s : S) (y : R V) : Prop := IfV arg w s y (Behind w arg cmd · y) fun s => y = (.ok cmd, s)
theorem behindIf_iff {a c w s y} : BehindIf w a c s y ↔ y = behindIf a c w s := ifV_iff (fun _ => behind_iff) fun _ => Iff.rfl
def dirL (args : List V) : M V := do
  let p ← lastFn args
  let c ← overA behindIf p.1 (st "LIST")
  let _ ← call "self.retrlines" [c, p.2]
  return .none
def DirAt (args : List V) (w : World) (s : S) (y : R V) : Prop := Got (LastFn args w s) y fun p s => Got (fun x => OverA (BehindIf w) x p.1 (st "LIST") s) y fun c s => On (w.ask "self.retrlines" [c, p.2] s) y fun _ s => y = (.ok .none, s)
theorem dirL_iff {a w s y} : DirAt a w s y ↔ y = dirL a w s := by
  unfold dirL; simp only [bind_run]; exact got_iff (fun _ => lastFn_iff) fun _ _ => got_iff (fun _ => overA_iff (body := behindIf) (fun _ _ _ _ => behindIf_iff) _ _ _) fun _ _ => on_iff fun _ _ => Iff.rfl
/-- The member of l at the place n -/
theorem place_iff {α : Type} {l : List α} {n : Nat} {P : α → Prop} {Q : Prop} : ((∀ a x b, l = a ++ x :: b → a.length = n → P x) ∧ (l.length ≤ n → Q)) ↔ OnSome l[n]? P Q := by
  constructor
  · intro ⟨h, k⟩
    refine ⟨fun x e => ?_, fun e => k (List.getElem?_eq_none_iff.1 e)⟩
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    exact h (l.take n) x (l.drop (n + 1)) (by rw [← e, ← List.drop_eq_getElem_cons lt, List.take_append_drop]) (by rw [List.length_take]; omega)
  · intro ⟨h, k⟩
    exact ⟨fun a x b e q => h x (by rw [e, ← q]; simp), fun q => k (List.getElem?_eq_none_iff.2 q)⟩
/-- What stands before the first c and behind it; all and nothing without a c -/
def halved (c : Nat) (t : T) : T × T := (cutAt c t).getD (t, [])
def Halved (c : Nat) (t a b : T) : Prop := (t = a ++ c :: b ∧ c ∉ a) ∨ (c ∉ t ∧ a = t ∧ b = [])
theorem halved_iff {c t a b} : Halved c t a b ↔ (a, b) = halved c t := by
  unfold halved
  cases e : cutAt c t with
  | some x =>
    obtain ⟨p, q⟩ := x
    have h := cutAt_iff.1 e
    constructor
    · rintro (k | ⟨k, _, _⟩)
      · rw [cutAt_iff.2 k] at e; cases e; rfl
      · exact absurd (by rw [h.1]; simp) k
    · intro k; cases k; exact .inl h
  | none =>
    have n : c ∉ t := by
      obtain ⟨a, b, rfl, ha, hb⟩ := run_has (· != c) t
      cases b with
      | nil => intro m; have := ha c (by simpa using m); simp at this
      | cons d b =>
        have : d = c := by simpa using hb d rfl
        subst this; rw [cutAt_iff.2 ⟨rfl, fun m => by have := ha _ m; simp at this⟩] at e; cases e
    constructor
    · rintro (k | ⟨_, rfl, rfl⟩)
      · rw [cutAt_iff.2 k] at e; cases e
      · rfl
    · intro k; cases k; exact .inr ⟨n, rfl, rfl⟩
/-- `t.lower()` behind the characters b, of which the nearest is the first: each character by itself, but for the capital sigma, which is ς at the end of a word and σ elsewhere (`final_sigma`, UnicodeObj/TextCase.lean). -/
def loweredBehind : T → T → T
  | _, [] => []
  | b, c :: r => (if c = 0x3A3 then [if UnicodeObj.finalSigma b r = true then 0x3C2 else 0x3C3] else UnicodeObj.toLowerFull c) ++ loweredBehind (c :: b) r
def lowered (t : T) : T := loweredBehind [] t
/-- The name of a fact in small letters, and its value as it is -/
def factOf (f : T) : V × V := (.str (lowered (halved 61 f).1), .str (halved 61 f).2)
def FactOf (f : T) (p : V × V) : Prop := ∀ k v, Halved 61 f k v → p = (.str (lowered k), .str v)
theorem factOf_iff {f p} : FactOf f p ↔ p = factOf f := ⟨fun h => h _ _ (halved_iff.2 rfl), fun h k v e => by have := halved_iff.1 e; rw [h]; unfold factOf; rw [← this]⟩
def Facts : List T → List (V × V) → Prop | [], l => l = [] | f :: r, l => ∀ p, FactOf f p → ∃ m, l = p :: m ∧ Facts r m
theorem facts_iff : ∀ l m, Facts l m ↔ m = l.map factOf
  | [], _ => Iff.rfl
  | f :: r, m => by
    unfold Facts; simp only [factOf_iff, forall_eq, facts_iff r, List.map_cons]
    exact ⟨fun ⟨_, e, h⟩ => by rw [e, h], fun e => ⟨_, e, rfl⟩⟩
/-- `yield (name, entry)` -/
def entryOf (h : T × T) : M V := call "yield" [Dt.tupleV [.str h.2, dictV (((Dt.splitC 59 h.1.dropLast).map factOf).foldl (fun a p => store id p.1 p.2 a) [])]]
def oneEntry (line : T) : M V := entryOf (halved 32 (endless line))
/-- The name stands behind the first blank. What is before it, without its last character, are the facts, with ';' between two of them; a name that comes twice has its last value. The dict is a new one for each line. -/
def OneEntry (line : T) (w : World) (s : S) (y : R V) : Prop := ∀ t, Endless line t → ∀ a name, Halved 32 t a name → ∀ fs, Dt.Parts 59 a.dropLast fs → ∀ ps, Facts fs ps → ∀ d, Stored ps [] d → y = w.ask "yield" [Dt.tupleV [.str name, dictV d]] s
theorem oneEntry_iff {l w s y} : OneEntry l w s y ↔ y = oneEntry l w s := by
  unfold OneEntry oneEntry
  simp only [endless_iff, forall_eq, Dt.parts_iff, facts_iff, stored_iff]
  refine Iff.trans ⟨fun q => q (halved 32 (endless l)).1 (halved 32 (endless l)).2 (halved_iff.2 rfl), fun q a b h => ?_⟩ Iff.rfl
  have e := halved_iff.1 h; rw [← e] at q; exact q
/-- `for line in lines` from the place i on, n lines at most: the list is read again at each turn, as a yield can change it. -/
def entries : Nat → Nat → M V
  | 0, _ => raise fuelX
  | n + 1, i => do
    let l ← listNow "lines"
    onSome (listOf l) (fun l => onSome l[i]? (fun v => onSome (textOf v) (fun t => do let _ ← oneEntry t; entries n (i + 1)) (raise badShape)) (return .none)) (raise badShape)
def EntriesAt (w : World) (y : R V) : Nat → Nat → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, i, s => ∀ l, l = (s.attrs (cs "lines")).getD .nil → OnSome (listOf l) (fun l => (∀ a v b, l = a ++ v :: b → a.length = i → OnSome (textOf v) (fun t => Got (OneEntry t w s) y fun _ s => EntriesAt w y n (i + 1) s) (y = (.error badShape, s))) ∧
    (l.length ≤ i → y = (.ok .none, s))) (y = (.error badShape, s))
theorem entries_iff {w y} : ∀ n i s, EntriesAt w y n i s ↔ y = entries n i w s
  | 0, _, _ => Iff.rfl
  | n + 1, i, s => by
    unfold EntriesAt entries; simp only [forall_eq]
    exact onSome_iff (fun _ => place_iff.trans (onSome_iff (fun _ => onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => oneEntry_iff) fun _ _ => entries_iff n _ _) Iff.rfl) Iff.rfl)) Iff.rfl
theorem le_some {α β : Type} {o : Option α} {p p' : α → M β} {q q' : M β} (h1 : ∀ a, Le (p a) (p' a)) (h2 : Le q q') : Le (onSome o p q) (onSome o p' q') := by cases o; exact h2; exact h1 _
theorem entries_le : ∀ n i, Le (entries n i) (entries (n + 1) i)
  | 0, _ => le_none _
  | n + 1, i => le_bind (le_refl _) fun _ => le_some (fun _ => le_some (fun _ => le_some (fun _ => le_bind (le_refl _) fun _ => entries_le n _) (le_refl _)) (le_refl _)) (le_refl _)
def mlsd (n : Nat) (path facts : V) : M V := inGen do
  let _ ← ifV facts (do let t ← joinM' [59] facts; call "self.sendcmd" [.str (cs "OPTS MLST " ++ (t ++ [59]))]) (return .none)
  let c ← ifV path (do let t ← pctOne strN path; return .str (cs "MLSD " ++ t)) (return st "MLSD")
  set "lines" .nil
  let _ ← call "self.retrlines" [c, cls "lines.append"]
  entries n 0
/-- All that a loop over the generator does; each yield is a call, which may raise. -/
def MlsdAt (n : Nat) (path facts : V) (w : World) (s : S) (y : R V) : Prop := InGen (fun y => Got (fun x => IfV facts w s x (fun s => Got (JoinAt' (cs ";") facts w s) x fun t s => x = w.ask "self.sendcmd" [.str (cs "OPTS MLST " ++ (t ++ cs ";"))] s) fun s => x = (.ok .none, s)) y fun _ s =>
  Got (fun x => IfV path w s x (fun s => PctOne (fun v K => StrN v w s x K) path s x fun t s => x = (.ok (.str (cs "MLSD " ++ t)), s)) fun s => x = (.ok (st "MLSD"), s)) y fun c s => On (w.ask "self.retrlines" [c, cls "lines.append"] (s.put [(cs "lines", .nil)])) y fun _ s =>
  EntriesAt w y n 0 s) y
theorem mlsd_iff {n p f w s y} : MlsdAt n p f w s y ↔ y = mlsd n p f w s := by
  refine inGen_iff fun y => ?_
  simp only [bind_run, set_run, then_ok, forall_eq]
  exact got_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => joinM'_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ =>
    got_iff (fun x => ifV_iff (fun s => by rw [bind_run]; exact pctOne_iff (w := w) (f := strN) (F := fun v K => StrN v w s x K) (fun _ _ _ h => strN_iff h) fun _ _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => on_iff fun _ _ => entries_iff _ _ _
theorem mlsd_settled (p f : V) : Settled fun n => mlsd n p f :=
  settled fun n => le_try (by decide) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => entries_le n 0) fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
