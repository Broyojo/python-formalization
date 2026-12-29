import PyLean.TextLibs.Ft.Data

/-! Lib/ftplib.py: FTP_TLS, ftpcp and test (:711-784, :879-971), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-! ### FTP_TLS (:711-784) -/
def tlsInit (host user pw acct ctx timeout source enc : V) : M V := do
  let c ← context ctx
  set "self.context" c
  set "self._prot_p" (.bool false)
  ftpInit host user pw acct timeout source enc
/-- The context is there before FTP.__init__ connects. -/
def TlsInitAt (host user pw acct ctx timeout source enc : V) (w : World) (s : S) (y : R V) : Prop := Got (Context ctx w s) y fun c s => FtpInitAt host user pw acct timeout source enc w (s.put [(cs "self.context", c), (cs "self._prot_p", .bool false)]) y
theorem tlsInit_iff {h u p a x t c e w s y} : TlsInitAt h u p a x t c e w s y ↔ y = tlsInit h u p a x t c e w s := by
  unfold tlsInit; simp only [bind_run, set_run, then_ok, put_put, List.cons_append, List.nil_append]; exact got_iff (fun _ => context_iff) fun _ _ => ftpInit_iff
/-- `isinstance(self.sock, ssl.SSLSocket)` -/
def isTls {β : Type} (a b : M β) : M β := do let k ← fa "sock"; isA false k (cls "SSLSocket") a b
def IsTls {β : Type} (w : World) (s : S) (y : R β) (A B : S → Prop) : Prop := Fa s "sock" y fun k => IsA false k (cls "SSLSocket") w s y A B
theorem isTls_iff {β : Type} {w s} {y : R β} {A B : S → Prop} {a b : M β} (h1 : ∀ s, A s ↔ y = a w s) (h2 : ∀ s, B s ↔ y = b w s) : IsTls w s y A B ↔ y = isTls a b w s := by unfold isTls; rw [bind_run]; exact fa_iff fun _ => isA_iff h1 h2
def tlsLogin (user pw acct secure : V) : M V := do
  let _ ← ifV secure (isTls (return .none) (call "self.auth")) (return .none)
  login user pw acct
/-- The control connection is made secure first, when this is wanted and it is not. -/
def TlsLoginAt (user pw acct secure : V) (w : World) (s : S) (y : R V) : Prop := Got (fun x => IfV secure w s x (fun s => IsTls w s x (fun s => x = (.ok .none, s)) fun s => x = w.ask "self.auth" [] s) fun s => x = (.ok .none, s)) y fun _ s => LoginAt user pw acct w s y
theorem tlsLogin_iff {u p a c w s y} : TlsLoginAt u p a c w s y ↔ y = tlsLogin u p a c w s := by
  unfold tlsLogin; rw [bind_run]; exact got_iff (fun _ => ifV_iff (fun _ => isTls_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => login_iff
def noMethod (p : V) : X := typeX (cs "'>=' not supported between instances of '" ++ (kindOf p ++ cs "' and '_SSLMethod'"))
/-- `p >= ssl.PROTOCOL_TLS`, which is 2 -/
def newer (p : V) : M V := onSome (numOf p) (fun i => return .bool (decide (2 ≤ i))) (if known p = true then raise (noMethod p) else call ">=" [p, .int 2])
def Newer (p : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf p) (fun i => (2 ≤ i → y = (.ok (.bool true), s)) ∧ (i < 2 → y = (.ok (.bool false), s))) ((known p = true → y = (.error (noMethod p), s)) ∧ (¬known p = true → y = w.ask ">=" [p, .int 2] s))
theorem newer_iff {p w s y} : Newer p w s y ↔ y = newer p w s := onSome_iff (fun i => by
  show _ ↔ y = (.ok (.bool (decide (2 ≤ i))), s)
  by_cases h : 2 ≤ i
  · simp [h, show ¬i < 2 by omega]
  · simp [h, show i < 2 by omega]) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- `self.context.wrap_socket(k, server_hostname=self.host)`; without a k it is the socket of self, which is read behind the look-up of wrap_socket. -/
def wrapped (k : Option V) : M V := do
  let c ← fa "context"
  let f ← method ".wrap_socket" c []
  let k ← onSome k (fun k => return k) (fa "sock")
  let h ← fa "host"
  callK f [k] [(cs "server_hostname", h)]
def Wrapped (k : Option V) (w : World) (s : S) (y : R V) : Prop := Fa s "context" y fun c => Got (Method ".wrap_socket" c [] [] w s) y fun f s => Got (fun x => OnSome k (fun k => x = (.ok k, s)) (Fa s "sock" x fun k => x = (.ok k, s))) y fun k s => Fa s "host" y fun h => CallK f [k] [(cs "server_hostname", h)] w s y
theorem wrapped_iff {k w s y} : Wrapped k w s y ↔ y = wrapped k w s := by
  unfold wrapped; simp only [bind_run]
  refine fa_iff fun _ => got_iff (fun _ => method_iff) fun _ s => got_iff (fun x => onSome_iff (fun _ => Iff.rfl) ?_) fun _ _ => fa_iff fun _ => callK_iff
  refine (fa_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (x = ·) ?_))
  rcases fa "sock" w s with ⟨_ | _, _⟩ <;> rfl
def tlsAuth : M V := isTls (raise (valueX "Already using TLS")) do
  let c ← fa "context"
  let p ← method ".protocol" c []
  let b ← newer p
  let r ← ifV b (call "self.voidcmd" [st "AUTH TLS"]) (call "self.voidcmd" [st "AUTH SSL"])
  let k ← wrapped none
  set "self.sock" k
  let _ ← newFile [] [(cs "mode", st "r")]
  return r
/-- A new socket and a new file; the answer to AUTH is the result. -/
def TlsAuthAt (w : World) (s : S) (y : R V) : Prop := IsTls w s y (fun s => y = (.error (valueX "Already using TLS"), s)) fun s => Fa s "context" y fun c => Got (Method ".protocol" c [] [] w s) y fun p s => Got (Newer p w s) y fun b s =>
  Got (fun x => IfV b w s x (fun s => x = w.ask "self.voidcmd" [st "AUTH TLS"] s) fun s => x = w.ask "self.voidcmd" [st "AUTH SSL"] s) y fun r s => Got (Wrapped none w s) y fun k s => Got (NewFile [] [(cs "mode", st "r")] w (s.put [(cs "self.sock", k)])) y fun _ s => y = (.ok r, s)
theorem tlsAuth_iff {w s y} : TlsAuthAt w s y ↔ y = tlsAuth w s := isTls_iff (fun _ => Iff.rfl) fun _ => by
  simp only [bind_run, set_run, then_ok]
  exact fa_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => newer_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => wrapped_iff) fun _ _ => got_iff (fun _ => newFile_iff) fun _ _ => Iff.rfl
def tlsCcc : M V := isTls (do
  let r ← call "self.voidcmd" [st "CCC"]
  let k ← fa "sock"
  let k ← method "unwrap" k []
  set "self.sock" k
  return r) (raise (valueX "not using TLS"))
def TlsCccAt (w : World) (s : S) (y : R V) : Prop := IsTls w s y (fun s => On (w.ask "self.voidcmd" [st "CCC"] s) y fun r s => Fa s "sock" y fun k => Got (Method "unwrap" k [] [] w s) y fun k s => y = (.ok r, s.put [(cs "self.sock", k)])) fun s => y = (.error (valueX "not using TLS"), s)
theorem tlsCcc_iff {w s y} : TlsCccAt w s y ↔ y = tlsCcc w s := isTls_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => fa_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
def protP : M V := do let _ ← call "self.voidcmd" [st "PBSZ 0"]; let r ← call "self.voidcmd" [st "PROT P"]; set "self._prot_p" (.bool true); return r
def ProtPAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.voidcmd" [st "PBSZ 0"] s) y fun _ s => On (w.ask "self.voidcmd" [st "PROT P"] s) y fun r s => y = (.ok r, s.put [(cs "self._prot_p", .bool true)])
theorem protP_iff {w s y} : ProtPAt w s y ↔ y = protP w s := by unfold protP; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
def protC : M V := do let r ← call "self.voidcmd" [st "PROT C"]; set "self._prot_p" (.bool false); return r
def ProtCAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.voidcmd" [st "PROT C"] s) y fun r s => y = (.ok r, s.put [(cs "self._prot_p", .bool false)])
theorem protC_iff {w s y} : ProtCAt w s y ↔ y = protC w s := by unfold protC; simp only [bind_run]; exact on_iff fun _ _ => Iff.rfl
def tlsNtransfer (cmd rest : V) : M V := do
  let q ← ntransfer cmd rest
  let p ← unpack2 q
  let b ← fa "_prot_p"
  let c ← ifV b (wrapped (some p.1)) (return p.1)
  return Dt.tupleV [c, p.2]
/-- The connection of FTP.ntransfercmd, with TLS over it when prot_p has asked for it -/
def TlsNtransferAt (cmd rest : V) (w : World) (s : S) (y : R V) : Prop := Got (NtransferAt cmd rest w s) y fun q s => Unpack2 q w s y fun conn n s => Fa s "_prot_p" y fun b => Got (fun x => IfV b w s x (Wrapped (some conn) w · x) fun s => x = (.ok conn, s)) y fun c s => y = (.ok (Dt.tupleV [c, n]), s)
theorem tlsNtransfer_iff {c r w s y} : TlsNtransferAt c r w s y ↔ y = tlsNtransfer c r w s := by
  unfold tlsNtransfer; simp only [bind_run]; exact got_iff (fun _ => ntransfer_iff) fun _ _ => unpack2_iff fun _ _ _ => fa_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => wrapped_iff) fun _ => Iff.rfl) fun _ _ => Iff.rfl
def tlsAbort : M V := do
  let k ← fa "sock"
  let _ ← sendAll k (bytesV (cs "ABOR\r\n"))
  let r ← call "self.getmultiline"
  let c ← three r
  let b ← inSet ["426", "225", "226"] c
  ifV b (return r) (refuse "error_proto" r)
/-- ABOR goes out as every other line, without the flag for urgent data. -/
def TlsAbortAt (w : World) (s : S) (y : R V) : Prop := Fa s "sock" y fun k => Got (SendAll k (bytesV (cs "ABOR\r\n")) w s) y fun _ s => On (w.ask "self.getmultiline" [] s) y fun r s => Got (Three r w s) y fun c s => Got (InSet ["426", "225", "226"] c w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok r, s)) (Refuse "error_proto" r · y)
theorem tlsAbort_iff {w s y} : TlsAbortAt w s y ↔ y = tlsAbort w s := by
  unfold tlsAbort; simp only [bind_run]; exact fa_iff fun _ => got_iff (fun _ => sendAll_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => inSet_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => refuse_iff

/-! ### ftpcp (:879-907) -/
/-- `o.sendcmd(lead + name)`, whose answer must have the code 125 or 150 -/
def started (o : V) (lead : String) (name : V) : M V := do
  let f ← method ".sendcmd" o []
  let c ← addM (st lead) name
  let r ← callK f [c] []
  let c ← three r
  let b ← inSet ["125", "150"] c
  ifV b (return .none) (raise (ftpX "error_proto" []))
def Started (o : V) (lead : String) (name : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".sendcmd" o [] [] w s) y fun f s => Got (AddAt (st lead) name w s) y fun c s => Got (CallK f [c] [] w s) y fun r s => Got (Three r w s) y fun c s => Got (InSet ["125", "150"] c w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok .none, s)) fun s => y = (.error (ftpX "error_proto" []), s)
theorem started_iff {o l n w s y} : Started o l n w s y ↔ y = started o l n w s := by
  unfold started; simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => inSet_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- The host that the source is asked for: the one of its answer h only when it trusts this -/
def sourceHost (source h : V) : M V := do
  let b ← method ".trust_server_pasv_ipv4_address" source []
  ifV b (return h) (do let k ← method ".sock" source []; let q ← method "getpeername" k []; Po.nth 0 q)
def SourceHost (source h : V) (w : World) (s : S) (y : R V) : Prop := Got (Method ".trust_server_pasv_ipv4_address" source [] [] w s) y fun b s => IfV b w s y (fun s => y = (.ok h, s)) fun s => Got (Method ".sock" source [] [] w s) y fun k s => Got (Method "getpeername" k [] [] w s) y fun q s => Po.Nth 0 q w s y
theorem sourceHost_iff {o h w s y} : SourceHost o h w s y ↔ y = sourceHost o h w s := by
  unfold sourceHost; rw [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Po.nth_iff
def ftpcp (source sourcename target targetname type : V) : M V := do
  let n ← ifV targetname (return targetname) (return sourcename)
  let t ← addM (st "TYPE ") type
  let _ ← method "voidcmd" source [t]
  let _ ← method "voidcmd" target [t]
  let f ← method ".sendcmd" source []
  let r ← callK f [st "PASV"] []
  let q ← call "parse227" [r]
  let p ← unpack2 q
  let h ← sourceHost source p.1
  let _ ← method "sendport" target [h, p.2]
  let _ ← started target "STOR " n
  let _ ← started source "RETR " sourcename
  let _ ← method "voidresp" source []
  let _ ← method "voidresp" target []
  return .none
/-- STOR goes to the target before RETR goes to the source. -/
def FtpcpAt (source sourcename target targetname type : V) (w : World) (s : S) (y : R V) : Prop := Got (fun x => IfV targetname w s x (fun s => x = (.ok targetname, s)) fun s => x = (.ok sourcename, s)) y fun n s => Got (AddAt (st "TYPE ") type w s) y fun t s =>
  Got (Method "voidcmd" source [t] [] w s) y fun _ s => Got (Method "voidcmd" target [t] [] w s) y fun _ s => Got (Method ".sendcmd" source [] [] w s) y fun f s => Got (CallK f [st "PASV"] [] w s) y fun r s => On (w.ask "parse227" [r] s) y fun q s => Unpack2 q w s y fun h p s =>
  Got (SourceHost source h w s) y fun h s => Got (Method "sendport" target [h, p] [] w s) y fun _ s => Got (Started target "STOR " n w s) y fun _ s => Got (Started source "RETR " sourcename w s) y fun _ s =>
  Got (Method "voidresp" source [] [] w s) y fun _ s => Got (Method "voidresp" target [] [] w s) y fun _ s => y = (.ok .none, s)
theorem ftpcp_iff {a b c d e w s y} : FtpcpAt a b c d e w s y ↔ y = ftpcp a b c d e w s := by
  unfold ftpcp; simp only [bind_run]
  exact got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => callK_iff) fun _ _ =>
    on_iff fun _ _ => unpack2_iff fun _ _ _ => got_iff (fun _ => sourceHost_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => started_iff) fun _ _ => got_iff (fun _ => started_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl

/-! ### test (:910-971) -/
/-- The words of the command line, from sys.argv -/
def argv : M (List T) := fun _ s => match (s.attrs (cs "sys.argv")).bind fun v => (listOf v).bind (·.mapM textOf) with | some l => (.ok l, s) | none => (.error badShape, s)
def Argv {β : Type} (s : S) (y : R β) (K : List T → Prop) : Prop := OnSome ((s.attrs (cs "sys.argv")).bind fun v => (listOf v).bind (·.mapM textOf)) K (y = (.error badShape, s))
theorem argv_iff {β : Type} {w s} {y : R β} {K : List T → Prop} {k : List T → S → R β} (h : ∀ l, K l ↔ y = k l s) : Argv s y K ↔ y = Then (argv w s) k := by
  unfold Argv argv
  cases (s.attrs (cs "sys.argv")).bind fun v => (listOf v).bind (·.mapM textOf) with
  | some l => exact Iff.trans ⟨fun q => q.1 l rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩ (h l)
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
def wordsV (l : List T) : V := V.list (l.map .str)
def shortList : X := builtinX "IndexError" ["LookupError"] (cs "list index out of range")
def usage : T := cs "Test program.\nUsage: ftplib [-d] [-r[file]] host [-l[dir]] [-d[dir]] [-p] [file] ...\n\nOptions:\n  -d        increase debugging level\n  -r[file]  set alternate ~/.netrc file\n\nCommands:\n  -l[dir]   list directory\n  -d[dir]   change the current directory\n  -p        toggle passive and active mode\n  file      retrieve the file and write it to stdout\n"
theorem runs_split {A : Type} (p : A → Bool) : ∀ {a b : List A}, (∀ d ∈ a, p d = true) → (∀ d, b.head? = some d → p d = false) → (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b
  | [], b, _, h => by cases b with
    | nil => exact ⟨rfl, rfl⟩
    | cons d b => have := h d rfl; exact ⟨by simp [this], by simp [this]⟩
  | d :: a, b, h, k => by
    have := runs_split p (a := a) (fun d m => h d (by simp [m])) k
    have e := h d (by simp)
    exact ⟨by rw [List.cons_append, List.takeWhile_cons_of_pos e, this.1], by rw [List.cons_append, List.dropWhile_cons_of_pos e, this.2]⟩
theorem runs_has {A : Type} (p : A → Bool) (t : List A) : ∃ a b, t = a ++ b ∧ (∀ d ∈ a, p d = true) ∧ ∀ d, b.head? = some d → p d = false := by
  refine ⟨t.takeWhile p, t.dropWhile p, List.takeWhile_append_dropWhile.symm, fun d m => List.all_eq_true.1 List.all_takeWhile d m, fun d e => ?_⟩
  have := List.head?_dropWhile_not p t; rw [e] at this; simpa using this
/-- The options at the front, which leave sys.argv: the number of `-d`, the file of `-r`, the host -/
def options : M (Nat × V × T) := do
  let a ← argv
  set "sys.argv" (wordsV (a.take 1 ++ (a.drop 1).dropWhile fun x => decide (x = cs "-d")))
  match (a.drop 1).dropWhile fun x => decide (x = cs "-d") with
  | [] => raise shortList
  | x :: r => if x.take 2 = cs "-r" then (do
      set "sys.argv" (wordsV (a.take 1 ++ r))
      match r with
      | [] => raise shortList
      | h :: _ => return (((a.drop 1).takeWhile fun x => decide (x = cs "-d")).length, .str (x.drop 2), h)) else return (((a.drop 1).takeWhile fun x => decide (x = cs "-d")).length, .none, x)
def Options (s : S) (y : R (Nat × V × T)) : Prop := Argv s y fun a => ∀ n r, a.drop 1 = List.replicate n (cs "-d") ++ r → r.head? ≠ some (cs "-d") → ∀ s1, s1 = s.put [(cs "sys.argv", wordsV (a.take 1 ++ r))] →
  (r = [] → y = (.error shortList, s1)) ∧ ∀ x q, r = x :: q → (¬x.take 2 = cs "-r" → y = (.ok (n, .none, x), s1)) ∧ (x.take 2 = cs "-r" → ∀ s2, s2 = s1.put [(cs "sys.argv", wordsV (a.take 1 ++ q))] →
    (q = [] → y = (.error shortList, s2)) ∧ ∀ h t, q = h :: t → y = (.ok (n, .str (x.drop 2), h), s2))
theorem options_iff {w s y} : Options s y ↔ y = options w s := by
  unfold options; rw [bind_run]
  refine argv_iff fun a => ?_
  have cut : ∀ n r, a.drop 1 = List.replicate n (cs "-d") ++ r → r.head? ≠ some (cs "-d") → n = ((a.drop 1).takeWhile fun x => decide (x = cs "-d")).length ∧ r = (a.drop 1).dropWhile fun x => decide (x = cs "-d") := fun n r e h => by
    have k := runs_split (fun x => decide (x = cs "-d")) (a := List.replicate n (cs "-d")) (b := r) (fun c m => decide_eq_true (List.eq_of_mem_replicate m)) (fun c m => decide_eq_false fun q => h (by rw [m, q]))
    rw [e, k.1, k.2]; exact ⟨(List.length_replicate).symm, rfl⟩
  have there : ∃ n r, a.drop 1 = List.replicate n (cs "-d") ++ r ∧ r.head? ≠ some (cs "-d") := by
    obtain ⟨b, r, e, hb, hr⟩ := runs_has (fun x => decide (x = cs "-d")) (a.drop 1)
    exact ⟨b.length, r, by rw [e, ← List.eq_replicate_of_mem fun x m => of_decide_eq_true (hb x m)], fun q => of_decide_eq_false (hr _ q) rfl⟩
  obtain ⟨n, r, e, h⟩ := there
  obtain ⟨e1, e2⟩ := cut n r e h
  rw [← e1, ← e2]
  refine Iff.trans (b := ∀ s1, s1 = s.put [(cs "sys.argv", wordsV (a.take 1 ++ r))] → (r = [] → y = (.error shortList, s1)) ∧ ∀ x q, r = x :: q → (¬x.take 2 = cs "-r" → y = (.ok (n, .none, x), s1)) ∧ (x.take 2 = cs "-r" → ∀ s2, s2 = s1.put [(cs "sys.argv", wordsV (a.take 1 ++ q))] →
    (q = [] → y = (.error shortList, s2)) ∧ ∀ h t, q = h :: t → y = (.ok (n, .str (x.drop 2), h), s2)))
    ⟨fun k => k n r e h, fun k m q e' h' => by obtain ⟨a1, a2⟩ := cut m q e' h'; rw [← e1] at a1; rw [← e2] at a2; subst a1; subst a2; exact k⟩ ?_
  simp only [forall_eq, bind_run, set_run, then_ok]
  cases r with
  | nil => exact ⟨fun k => k.1 rfl, fun k => ⟨fun _ => k, fun _ _ e => by cases e⟩⟩
  | cons x q =>
    refine Iff.trans ⟨fun k => k.2 x q rfl, fun k => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact k)⟩⟩ ?_
    dsimp only
    rw [ite_run]
    by_cases c : x.take 2 = cs "-r"
    · rw [if_pos c]
      cases q with
      | nil => exact ⟨fun k => (k.2 c).1 rfl, fun k => ⟨fun n => absurd c n, fun _ => ⟨fun _ => k, fun _ _ e => by cases e⟩⟩⟩
      | cons h' t => exact ⟨fun k => (k.2 c).2 h' t rfl, fun k => ⟨fun n => absurd c n, fun _ => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact k)⟩⟩⟩
    · rw [if_neg c]; exact ⟨fun k => k.1 c, fun k => ⟨fun _ => k, fun n => absurd n c⟩⟩
/-- `print(t, file=sys.stderr)` -/
def warn (t : String) : M V := do let e ← Dt.modA "sys" "stderr"; call "print" [st t] [(cs "file", e)]
def Warn (t : String) (w : World) (s : S) (y : R V) : Prop := Dt.OfMod s "sys" "stderr" y fun e => y = w.ask "print" [st t] s [(cs "file", e)]
theorem warn_iff {t w s y} : Warn t w s y ↔ y = warn t w s := by unfold warn; rw [bind_run]; exact Dt.ofMod_iff fun _ => Iff.rfl
def nobody : V × V × V := (st "", st "", st "")
/-- The user, the password and the account of the host in the file rc -/
def account (rc : V) (host : T) : M (V × V × V) := fun w s => Else (w.ask "netrc.netrc" [rc] s) ["OSError"]
  (fun _ s => (if rc = .none then return nobody else do let _ ← warn "Could not open account file -- using anonymous login."; return nobody : M (V × V × V)) w s)
  fun o s => (tryX (do let q ← method "authenticators" o [.str host]; let p ← unpack3 q; return (p.1, p.2.2, p.2.1)) ["KeyError", "TypeError"] fun _ => do let _ ← warn "No account -- using anonymous login."; return nobody) w s
/-- authenticators gives the user, the account and the password in this order. An OSError of the file is told only when a file was named; what cannot be unpacked, as the None for a host without an account, is told as well. -/
def Account (rc : V) (host : T) (w : World) (s : S) (y : R (V × V × V)) : Prop := Or (w.ask "netrc.netrc" [rc] s) ["OSError"] y
  (fun _ s => (rc = .none → y = (.ok nobody, s)) ∧ (¬rc = .none → Got (Warn "Could not open account file -- using anonymous login." w s) y fun _ s => y = (.ok nobody, s)))
  fun o s => Tried (fun x => Got (Method "authenticators" o [.str host] [] w s) x fun q s => Unpack3 q w s x fun user acct pw s => x = (.ok (user, pw, acct), s)) ["KeyError", "TypeError"] y
    (fun _ s => Got (Warn "No account -- using anonymous login." w s) y fun _ s => y = (.ok nobody, s)) fun p s => y = (.ok p, s)
theorem account_iff {rc h w s y} : Account rc h w s y ↔ y = account rc h w s :=
  or_iff (fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => warn_iff) fun _ _ => Iff.rfl))
    fun _ _ => by rw [try_run]; exact tried_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => unpack3_iff fun _ _ _ _ => Iff.rfl) (fun _ _ => by rw [bind_run]; exact got_iff (fun _ => warn_iff) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `sys.stdout.f()`, and `sys.stdout.buffer.f` -/
def flushOut : M V := do let o ← stdout; method "flush" o []
def FlushOut (w : World) (s : S) (y : R V) : Prop := Dt.OfMod s "sys" "stdout" y fun o => Method "flush" o [] [] w s y
theorem flushOut_iff {w s y} : FlushOut w s y ↔ y = flushOut w s := by unfold flushOut stdout; rw [bind_run]; exact Dt.ofMod_iff fun _ => method_iff
def ofBuffer (f : String) : M V := do let o ← stdout; let b ← method ".buffer" o []; method f b []
def OfBuffer (f : String) (w : World) (s : S) (y : R V) : Prop := Dt.OfMod s "sys" "stdout" y fun o => Got (Method ".buffer" o [] [] w s) y fun b s => Method f b [] [] w s y
theorem ofBuffer_iff {f w s y} : OfBuffer f w s y ↔ y = ofBuffer f w s := by unfold ofBuffer stdout; simp only [bind_run]; exact Dt.ofMod_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => method_iff
/-- What a word behind the host asks for -/
def asksFor (ftp : V) (file : T) : M V := if file.take 2 = cs "-l" then method "dir" ftp [.str (file.drop 2)]
  else if file.take 2 = cs "-d" then method "sendcmd" ftp [.str (if file.drop 2 = [] then cs "CWD" else cs "CWD " ++ file.drop 2)]
  else if file = cs "-p" then do
    let f ← method ".set_pasv" ftp []
    let b ← method ".passiveserver" ftp []
    let b ← ifV b (return .bool false) (return .bool true)
    callK f [b] []
  else do
    let f ← method ".retrbinary" ftp []
    let g ← ofBuffer ".write"
    let _ ← callK f [.str (cs "RETR " ++ file), g, .int 1024] []
    ofBuffer "flush"
def AsksFor (ftp : V) (file : T) (w : World) (s : S) (y : R V) : Prop := (file.take 2 = cs "-l" → Method "dir" ftp [.str (file.drop 2)] [] w s y) ∧ (¬file.take 2 = cs "-l" →
  (file.take 2 = cs "-d" → Method "sendcmd" ftp [.str (if file.drop 2 = [] then cs "CWD" else cs "CWD " ++ file.drop 2)] [] w s y) ∧ (¬file.take 2 = cs "-d" →
  (file = cs "-p" → Got (Method ".set_pasv" ftp [] [] w s) y fun f s => Got (Method ".passiveserver" ftp [] [] w s) y fun b s => Got (fun x => IfV b w s x (fun s => x = (.ok (.bool false), s)) fun s => x = (.ok (.bool true), s)) y fun b s => CallK f [b] [] w s y) ∧
  (¬file = cs "-p" → Got (Method ".retrbinary" ftp [] [] w s) y fun f s => Got (OfBuffer ".write" w s) y fun g s => Got (CallK f [.str (cs "RETR " ++ file), g, .int 1024] [] w s) y fun _ s => OfBuffer "flush" w s y)))
theorem asksFor_iff {o f w s y} : AsksFor o f w s y ↔ y = asksFor o f w s := by
  unfold asksFor; simp only [ite_run]
  exact if_iff method_iff (if_iff method_iff (if_iff (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => callK_iff)
    (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => ofBuffer_iff) fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => ofBuffer_iff)))
def eachWord (ftp : V) : List T → M V | [] => return .none | f :: l => do let _ ← asksFor ftp f; let _ ← flushOut; eachWord ftp l
def EachWord (ftp : V) (w : World) (y : R V) : List T → S → Prop | [], s => y = (.ok .none, s) | f :: l, s => Got (AsksFor ftp f w s) y fun _ s => Got (FlushOut w s) y fun _ s => EachWord ftp w y l s
theorem eachWord_iff {o w y} : ∀ l s, EachWord o w y l s ↔ y = eachWord o l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by unfold EachWord eachWord; simp only [bind_run]; exact got_iff (fun _ => asksFor_iff) fun _ _ => got_iff (fun _ => flushOut_iff) fun _ _ => eachWord_iff l _
/-- Without a word the docstring is printed and sys.exit(0) is called; when this gives something, the function goes on. -/
def helped (a : List T) : M V := if a.length < 2 then (do let _ ← call "print" [.str usage]; call "sys.exit" [.int 0]) else return .none
def Helped (a : List T) (w : World) (s : S) (y : R V) : Prop := (a.length < 2 → On (w.ask "print" [.str usage] s) y fun _ s => y = w.ask "sys.exit" [.int 0] s) ∧ (¬a.length < 2 → y = (.ok .none, s))
theorem helped_iff {a w s y} : Helped a w s y ↔ y = helped a w s := by unfold helped; rw [ite_run]; exact if_iff (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) Iff.rfl
def testMain : M V := do
  let a ← argv
  let _ ← helped a
  let p ← options
  let ftp ← call "FTP" [.str p.2.2]
  let _ ← method "set_debuglevel" ftp [.int p.1]
  let u ← account p.2.1 p.2.2
  let _ ← method "login" ftp [u.1, u.2.1, u.2.2]
  let a ← argv
  let _ ← eachWord ftp (a.drop 2)
  let _ ← method "quit" ftp []
  return .none
def TestMainAt (w : World) (s : S) (y : R V) : Prop := Argv s y fun a => Got (Helped a w s) y fun _ s =>
  Got (Options s) y fun p s => On (w.ask "FTP" [.str p.2.2] s) y fun ftp s => Got (Method "set_debuglevel" ftp [.int p.1] [] w s) y fun _ s => Got (Account p.2.1 p.2.2 w s) y fun u s => Got (Method "login" ftp [u.1, u.2.1, u.2.2] [] w s) y fun _ s =>
  Argv s y fun a => Got (fun x => EachWord ftp w x (a.drop 2) s) y fun _ s => Got (Method "quit" ftp [] [] w s) y fun _ s => y = (.ok .none, s)
theorem testMain_iff {w s y} : TestMainAt w s y ↔ y = testMain w s := by
  unfold testMain; simp only [bind_run]
  exact argv_iff fun _ => got_iff (fun _ => helped_iff) fun _ _ => got_iff (fun _ => options_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ =>
    got_iff (fun _ => account_iff) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => argv_iff fun _ => got_iff (fun _ => eachWord_iff _ _) fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
