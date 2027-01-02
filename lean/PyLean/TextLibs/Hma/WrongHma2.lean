import PyLean.TextLibs.Hma.WrongHma

/-! Lib/hmac.py: wrong functions that the laws of Hma/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem hmaPriv_wrong1 : ¬Law (HmaPriv ⟨true, true⟩) (fun a => hmaPriv ⟨false, true⟩ a) := refutedBy hmaPriv_iff (hmA (st "md5")) hmW
/-- _hmac is not tried. -/
theorem hmaPriv_wrong2 : ¬Law (HmaPriv ⟨true, true⟩) (fun a => hmaPriv ⟨true, false⟩ a) := refutedBy hmaPriv_iff (hmA (st "md5")) (hmW [("_init_openssl_hmac", [err "UnsupportedDigestmodError"])])
theorem hmaPriv_wrong3 : ¬Law (HmaPriv ⟨true, true⟩) (fun a => hmaLast a) := refutedBy hmaPriv_iff (hmA (st "md5")) hmW
/-- Another exception is handled. -/
theorem hmaPriv_wrong4 : ¬Law (HmaPriv ⟨true, true⟩) (fun a => passL "ValueError" (hmaPriv ⟨true, true⟩ a)) := refutedBy hmaPriv_iff (hmA (st "md5")) (hmW [("_init_openssl_hmac", [err "ValueError"])])
theorem hmaInner_wrong1 : ¬Law (HmaInner "_hmac.new") (fun a => hmaInner "_hashopenssl.hmac_new" a) := refutedBy hmaInner_iff (hmA (st "md5")) hmW
theorem hmaInner_wrong2 : ¬Law (HmaInner "_hmac.new") (fun a => ns "_inner" (hmaInner "_hmac.new" a)) := refutedBy hmaInner_iff (hmA (st "md5")) hmW
theorem hmaInner_wrong3 : ¬Law (HmaInner "_hmac.new") (fun a => ns "block_size" (hmaInner "_hmac.new" a)) := refutedBy hmaInner_iff (hmA (st "md5")) hmW
theorem hmaInner_wrong4 : ¬Law (HmaInner "_hmac.new") (fun a => argK "_hmac.new" (fun _ => []) (hmaInner "_hmac.new" a)) := refutedBy hmaInner_iff (hmA (st "md5")) hmW
theorem hmaInner_wrong5 : ¬Law (HmaInner "_hmac.new") (fun a => setTo "digest_size" (.int 64) (hmaInner "_hmac.new" a)) := refutedBy hmaInner_iff (hmA (st "md5")) hmW
/-- msg is not hashed. -/
theorem hmaOld_wrong1 : ¬Law (HmaOld) (fun a => hmaOld { a with msg := .none }) := refutedBy hmaOld_iff (hmA) hmW
/-- Another key -/
theorem hmaOld_wrong2 : ¬Law (HmaOld) (fun a => hmaOld { a with key := (bz "kex") }) := refutedBy hmaOld_iff (hmA) hmW
theorem hmaOld_wrong3 : ¬Law (HmaOld) (fun a => ns "block_size" (hmaOld a)) := refutedBy hmaOld_iff (hmA) hmW
theorem hmaOld_wrong4 : ¬Law (HmaOld) (fun a => setTo "_hmac" (.obj 9) (hmaOld a)) := refutedBy hmaOld_iff (hmA) hmW
/-- The key is not filled up with zeros. -/
theorem hmaOld_wrong5 : ¬Law (HmaOld) (fun a => argM "update" (fun l => match l with | [.dict (.cons m (.cons (.str t) .nil))] => [.dict (.cons m (.cons (.str (t.take 3)) .nil))] | l => l) (hmaOld a)) := refutedBy hmaOld_iff (hmA) hmW
theorem hmaTitle_wrong1 : ¬Law (HmaTitle) (fun a => (do let h ← rd a "_inner"; rd h "name")) := refutedBy hmaTitle_iff me1 hmW
theorem hmaTitle_wrong2 : ¬Law (HmaTitle) (fun a => return st "hmac-sha256") := refutedBy hmaTitle_iff me1 hmW
theorem hmaTitle_wrong3 : ¬Law (HmaTitle) (fun a => (do let h ← rd a "_hmac"; rd h "name")) := refutedBy hmaTitle_iff me1 (hmW [] [("_hmac", .ok .none)])
theorem hmaUpdate_wrong1 : ¬Law (HmaUpdate) (fun a => sk "update" (hmaUpdate a)) := refutedBy hmaUpdate_iff (me1, bz "msg") hmW
theorem hmaUpdate_wrong2 : ¬Law (HmaUpdate) (fun a => (do let h ← rd a.1 "_inner"; let _ ← me h "update" [a.2] []; return .none)) := refutedBy hmaUpdate_iff (me1, bz "msg") hmW
theorem hmaUpdate_wrong3 : ¬Law (HmaUpdate) (fun a => argM "update" (fun _ => [bz ""]) (hmaUpdate a)) := refutedBy hmaUpdate_iff (me1, bz "msg") hmW
theorem hmaUpdate_wrong4 : ¬Law (HmaUpdate) (fun a => andV me1 (hmaUpdate a)) := refutedBy hmaUpdate_iff (me1, bz "msg") hmW
/-- self itself -/
theorem hmaCopy_wrong1 : ¬Law (HmaCopy) (fun a => return a) := refutedBy hmaCopy_iff me1 (hmW [] [("_hmac", .ok .none)])
theorem hmaCopy_wrong2 : ¬Law (HmaCopy) (fun a => sk "copy" (hmaCopy a)) := refutedBy hmaCopy_iff me1 (hmW [] [("_hmac", .ok .none)])
/-- The inner hash is shared. -/
theorem hmaCopy_wrong3 : ¬Law (HmaCopy) (fun a => (do let p ← hmaCopy a; let h ← rd a "_inner"; let _ ← sets p "_inner" h; return p)) := refutedBy hmaCopy_iff me1 (hmW [] [("_hmac", .ok .none)])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
