import PyLean.TextLibs.Ft.Talk

/-! Lib/ftplib.py: login, the passive address and transfercmd (:324-334, :391-419), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-- `if not v: v = d` -/
def orS (v : V) (d : String) : M V := do ifV v (return v) (return st d)
def OrS (v : V) (d : String) (w : World) (s : S) (y : R V) : Prop := IfV v w s y (fun s => y = (.ok v, s)) fun s => y = (.ok (st d), s)
theorem orS_iff {v d w s y} : OrS v d w s y ↔ y = orS v d w s := ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `if resp[0] == '3': resp = self.sendcmd(f + v)` -/
def goOn (f : String) (v resp : V) : M V := do ifV (← eqT (← Po.nth 0 resp) "3") (plus "self.sendcmd" f v) (return resp)
def GoOn (f : String) (v resp : V) (w : World) (s : S) (y : R V) : Prop := Got (Po.Nth 0 resp w s) y fun c s => Got (EqT c "3" w s) y fun b s => IfV b w s y (Plus "self.sendcmd" f v w · y) fun s => y = (.ok resp, s)
theorem goOn_iff {f v r w s y} : GoOn f v r w s y ↔ y = goOn f v r w s := by
  unfold goOn; simp only [bind_run]; exact got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => plus_iff) fun _ => Iff.rfl
/-- The password of an anonymous user -/
def anonPass (user pw : V) : M V := do ifV (← eqT user "anonymous") (do ifV (← inSet ["", "-"] pw) (addM pw (st "anonymous@")) (return pw)) (return pw)
def AnonPass (user pw : V) (w : World) (s : S) (y : R V) : Prop := Got (EqT user "anonymous" w s) y fun b s => IfV b w s y (fun s => Got (InSet ["", "-"] pw w s) y fun b s => IfV b w s y (AddAt pw (st "anonymous@") w · y) fun s => y = (.ok pw, s)) fun s => y = (.ok pw, s)
theorem anonPass_iff {u p w s y} : AnonPass u p w s y ↔ y = anonPass u p w s := by
  unfold anonPass; rw [bind_run]; exact got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => inSet_iff) fun _ _ => ifV_iff (fun _ => add_iff) fun _ => Iff.rfl) fun _ => Iff.rfl
def login (user pw acct : V) : M V := do
  let user ← orS user "anonymous"
  let pw ← orS pw ""
  let acct ← orS acct ""
  let pw ← anonPass user pw
  let resp ← plus "self.sendcmd" "USER " user
  let resp ← goOn "PASS " pw resp
  let resp ← goOn "ACCT " acct resp
  ifV (← neT (← Po.nth 0 resp) "2") (refuse "error_reply" resp) (return resp)
/-- PASS is sent after an answer with 3, and so is ACCT after the answer that is then the last one; that has to begin with 2. -/
def LoginAt (user pw acct : V) (w : World) (s : S) (y : R V) : Prop := Got (OrS user "anonymous" w s) y fun user s => Got (OrS pw "" w s) y fun pw s => Got (OrS acct "" w s) y fun acct s => Got (AnonPass user pw w s) y fun pw s =>
  Got (Plus "self.sendcmd" "USER " user w s) y fun resp s => Got (GoOn "PASS " pw resp w s) y fun resp s => Got (GoOn "ACCT " acct resp w s) y fun resp s =>
  Got (Po.Nth 0 resp w s) y fun c s => Got (NeT c "2" w s) y fun b s => IfV b w s y (Refuse "error_reply" resp · y) fun s => y = (.ok resp, s)
theorem login_iff {u p a w s y} : LoginAt u p a w s y ↔ y = login u p a w s := by
  unfold login; simp only [bind_run]
  exact got_iff (fun _ => orS_iff) fun _ _ => got_iff (fun _ => orS_iff) fun _ _ => got_iff (fun _ => orS_iff) fun _ _ => got_iff (fun _ => anonPass_iff) fun _ _ => got_iff (fun _ => plus_iff) fun _ _ => got_iff (fun _ => goOn_iff) fun _ _ =>
    got_iff (fun _ => goOn_iff) fun _ _ => got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => neT_iff) fun _ _ => ifV_iff (fun _ => refuse_iff) fun _ => Iff.rfl
/-- `self.sock.getpeername()` -/
def peerOf : M V := do method "getpeername" (← fa "sock") []
def PeerOf (w : World) (s : S) (y : R V) : Prop := Fa s "sock" y fun k => Method "getpeername" k [] [] w s y
theorem peerOf_iff {w s y} : PeerOf w s y ↔ y = peerOf w s := by unfold peerOf; rw [bind_run]; exact fa_iff fun _ => method_iff
/-- AF_INET is 2. -/
def makePasv : M V := do
  ifV (← eqRaw (← fa "af") (.int 2))
    (do let (h, p) ← unpack2 (← call "parse227" [← call "self.sendcmd" [st "PASV"]])
        let h ← ifV (← fa "trust_server_pasv_ipv4_address") (return h) (do Po.nth 0 (← peerOf))
        return Dt.tupleV [h, p])
    (do let r ← call "self.sendcmd" [st "EPSV"]
        let (h, p) ← unpack2 (← call "parse229" [r, ← peerOf])
        return Dt.tupleV [h, p])
/-- For IPv4 the host of the answer is taken only when it is trusted, else that of the peer. -/
def MakePasvAt (w : World) (s : S) (y : R V) : Prop := Fa s "af" y fun f => Got (EqRaw f (.int 2) w s) y fun b s => IfV b w s y
  (fun s => On (w.ask "self.sendcmd" [st "PASV"] s) y fun r s => On (w.ask "parse227" [r] s) y fun q s => Unpack2 q w s y fun h p s => Fa s "trust_server_pasv_ipv4_address" y fun t =>
    Got (fun x => IfV t w s x (fun s => x = (.ok h, s)) fun s => Got (PeerOf w s) x fun q s => Po.Nth 0 q w s x) y fun h s => y = (.ok (Dt.tupleV [h, p]), s))
  fun s => On (w.ask "self.sendcmd" [st "EPSV"] s) y fun r s => Got (PeerOf w s) y fun q s => On (w.ask "parse229" [r, q] s) y fun q s => Unpack2 q w s y fun h p s => y = (.ok (Dt.tupleV [h, p]), s)
theorem makePasv_iff {w s y} : MakePasvAt w s y ↔ y = makePasv w s := by
  unfold makePasv; simp only [bind_run]
  exact fa_iff fun _ => got_iff (fun _ => eqRaw_iff) fun _ _ => ifV_iff
    (fun _ => by
      simp only [bind_run]
      exact on_iff fun _ _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => by
        simp only [bind_run]; exact fa_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => peerOf_iff) fun _ _ => Po.nth_iff) fun _ _ => Iff.rfl)
    fun _ => by
      simp only [bind_run]
      exact on_iff fun _ _ => got_iff (fun _ => peerOf_iff) fun _ _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => Iff.rfl
def transferCmd (c rest : V) : M V := do Po.nth 0 (← call "self.ntransfercmd" [c, rest])
def TransferCmdAt (c rest : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.ntransfercmd" [c, rest] s) y fun r s => Po.Nth 0 r w s y
theorem transferCmd_iff {c r w s y} : TransferCmdAt c r w s y ↔ y = transferCmd c r w s := by unfold transferCmd; rw [bind_run]; exact on_iff fun _ _ => Po.nth_iff
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
