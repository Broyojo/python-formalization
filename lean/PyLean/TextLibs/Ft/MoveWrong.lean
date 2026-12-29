import PyLean.TextLibs.Ft.TalkWrong
import PyLean.TextLibs.Ft.Move

/-! The laws of Ft/Move.lean (Lib/ftplib.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-- login(user='', passwd='', acct=''), where None is an argument that is left out -/
def LoginLaw (p : O → O → O → M V) : Prop := ∀ a b c u v x w s, Arg a (st "") u → Arg b (st "") v → Arg c (st "") x → LoginAt u v x w s (p a b c w s)
def loginA (a b c : O) : M V := login (dflt a (st "")) (dflt b (st "")) (dflt c (st ""))
/-- transfercmd(cmd, rest=None) -/
def TransferLaw (p : V → O → M V) : Prop := ∀ c a r w s, Arg a V.none r → TransferCmdAt c r w s (p c a w s)
def transferA (c : V) (a : O) : M V := transferCmd c (dflt a .none)
def MoveHere : Prop := LoginLaw loginA ∧ L0 MakePasvAt makePasv ∧ TransferLaw transferA
theorem moveHere : MoveHere := ⟨fun _ _ _ _ _ _ _ _ h1 h2 h3 => by rw [arg_iff.1 h1, arg_iff.1 h2, arg_iff.1 h3]; exact login_iff.2 rfl, fun _ _ => makePasv_iff.2 rfl, fun _ _ _ _ _ h => by rw [arg_iff.1 h]; exact transferCmd_iff.2 rfl⟩

theorem lgi_wrong {p : O → O → O → M V} (a b c l) (d : look attrsF (p a b c (tell l) e0) ≠ look attrsF (loginA a b c (tell l) e0)) : ¬LoginLaw p := fun L => off attrsF (login_iff.1 (L a b c _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl))) d
/-- The user is '' when it is left out. -/
theorem lgi_wrong1 : ¬LoginLaw (fun a b c => match a with | none => plus "self.sendcmd" "USER " (st "") | a => loginA a b c) := lgi_wrong none none none [say_ "230 x"] (by decide +kernel)
/-- The password of an anonymous user stays ''. -/
theorem lgi_wrong2 : ¬LoginLaw (fun a b c => without "+" (do let r ← plus "self.sendcmd" "USER " (dflt a (st "anonymous")); let r ← goOn "PASS " (dflt b (st "")) r; goOn "ACCT " (dflt c (st "")) r)) := lgi_wrong none none none [say_ "331 x", say_ "230 x"] (by decide +kernel)
/-- '-' is a password as every other one. -/
theorem lgi_wrong3 : ¬LoginLaw (fun a b c => if b = some (st "-") then loginA a (some (st "-anonymous")) c else loginA a b c) := lgi_wrong none (some (st "-")) none [say_ "331 x", say_ "230 x"] (by decide +kernel)
/-- PASS is always sent. -/
theorem lgi_wrong4 : ¬LoginLaw (fun a b c => do let r ← loginA a b c; let _ ← call "self.sendcmd" [st "PASS "]; return r) := lgi_wrong (some (st "u")) none none [say_ "230 x"] (by decide +kernel)
/-- ACCT is never sent. -/
theorem lgi_wrong5 : ¬LoginLaw (fun a b _ => do let r ← plus "self.sendcmd" "USER " (dflt a (st "")); let r ← goOn "PASS " (dflt b (st "")) r; ifV (← neT (← Po.nth 0 r) "2") (refuse "error_reply" r) (return r)) := lgi_wrong (some (st "u")) (some (st "p")) (some (st "x")) [say_ "331 x", say_ "332 x", say_ "230 x"] (by decide +kernel)
/-- An answer that is no 2 at the end is given. -/
theorem lgi_wrong6 : ¬LoginLaw (fun a b c => tryX (loginA a b c) ["error_reply"] fun e => return .str e.text) := lgi_wrong (some (st "u")) none none [say_ "125 x"] (by decide +kernel)
def four (trust : Bool) : S := have_ [("self.af", .int 2), ("self.sock", .obj 1), ("self.trust_server_pasv_ipv4_address", .bool trust)]
def six6 : S := have_ [("self.af", .int 10), ("self.sock", .obj 1)]
theorem mpv_wrong {p : M V} (l s) (d : look attrsF (p (tell l) s) ≠ look attrsF (makePasv (tell l) s)) : ¬L0 MakePasvAt p := no0 makePasv_iff attrsF _ _ d
/-- The host of the answer is always taken. -/
theorem mpv_wrong1 : ¬L0 MakePasvAt (seen "self.trust_server_pasv_ipv4_address" (.bool true) makePasv) := mpv_wrong [say_ "227 x", .ok (addr "g" 5), .ok (addr "h" 6)] (have_ [("self.af", .int 2), ("self.sock", .obj 1)]) (by decide +kernel)
/-- The host of the answer is never taken. -/
theorem mpv_wrong2 : ¬L0 MakePasvAt (unseen "self.trust_server_pasv_ipv4_address" makePasv) := mpv_wrong [say_ "227 x", .ok (addr "g" 5), .ok (addr "h" 6)] (four true) (by decide +kernel)
/-- The port of the peer is taken too. -/
theorem mpv_wrong3 : ¬L0 MakePasvAt (do let _ ← call "parse227" [← call "self.sendcmd" [st "PASV"]]; peerOf) := mpv_wrong [say_ "227 x", .ok (addr "g" 5), .ok (addr "h" 6)] (four false) (by decide +kernel)
/-- PASV is sent for IPv6 too. -/
theorem mpv_wrong4 : ¬L0 MakePasvAt (seen "self.af" (.int 2) makePasv) := mpv_wrong [say_ "229 x"] six6 (by decide +kernel)
/-- The peer is asked before EPSV is sent. -/
theorem mpv_wrong5 : ¬L0 MakePasvAt (do let q ← peerOf; let r ← call "self.sendcmd" [st "EPSV"]; call "parse229" [r, q]) := mpv_wrong [say_ "229 x"] six6 (by decide +kernel)
theorem tcm_wrong {p : V → O → M V} (a l) (d : look attrsF (p (st "c") a (tell l) e0) ≠ look attrsF (transferA (st "c") a (tell l) e0)) : ¬TransferLaw p := fun L => off attrsF (transferCmd_iff.1 (L _ a _ _ _ (arg_iff.2 rfl))) d
/-- rest is dropped. -/
theorem tcm_wrong1 : ¬TransferLaw (fun c _ => transferCmd c .none) := tcm_wrong (some (.int 5)) [] (by decide +kernel)
/-- rest is 0 when it is left out. -/
theorem tcm_wrong2 : ¬TransferLaw (fun c a => transferCmd c (dflt a (.int 0))) := tcm_wrong none [] (by decide +kernel)
/-- The size is given with the socket. -/
theorem tcm_wrong3 : ¬TransferLaw (fun c a => call "self.ntransfercmd" [c, dflt a .none]) := tcm_wrong none [.ok (Dt.tupleV [.obj 1, .int 5])] (by decide +kernel)
/-- The size is given alone. -/
theorem tcm_wrong4 : ¬TransferLaw (fun c a => do Po.nth 1 (← call "self.ntransfercmd" [c, dflt a .none])) := tcm_wrong none [.ok (Dt.tupleV [.obj 1, .int 5])] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
