import PyLean.TextLibs.Hma.WrongHma

/-! Lib/hmac.py: wrong functions that the laws of Hma/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem hmaCopy_wrong4 : ¬Law (HmaCopy) (fun a => ns "_outer" (hmaCopy a)) := refutedBy hmaCopy_iff me1 (hmW [] [("_hmac", .ok .none)])
theorem hmaCopy_wrong5 : ¬Law (HmaCopy) (fun a => ns "digest_size" (hmaCopy a)) := refutedBy hmaCopy_iff me1 (hmW [] [("_hmac", .ok .none)])
theorem hmaCurrent_wrong1 : ¬Law (HmaCurrent) (fun a => rd a "_outer") := refutedBy hmaCurrent_iff me1 (hmW [] [("_hmac", .ok .none)])
/-- _outer itself is changed. -/
theorem hmaCurrent_wrong2 : ¬Law (HmaCurrent) (fun a => sk "copy" (hmaCurrent a)) := refutedBy hmaCurrent_iff me1 (hmW [] [("_hmac", .ok .none)])
theorem hmaCurrent_wrong3 : ¬Law (HmaCurrent) (fun a => sk "update" (hmaCurrent a)) := refutedBy hmaCurrent_iff me1 (hmW [] [("_hmac", .ok .none)])
theorem hmaCurrent_wrong4 : ¬Law (HmaCurrent) (fun a => hear "copy" (o 31) (hmaCurrent a)) := refutedBy hmaCurrent_iff me1 (hmW [] [("_hmac", .ok .none)])
theorem hmaDigest_wrong1 : ¬Law (HmaDigest "digest") (fun a => hmaDigest "hexdigest" a) := refutedBy hmaDigest_iff me1 hmW
theorem hmaDigest_wrong2 : ¬Law (HmaDigest "digest") (fun a => me a "_current" [] []) := refutedBy hmaDigest_iff me1 hmW
/-- _current() is passed over. -/
theorem hmaDigest_wrong3 : ¬Law (HmaDigest "digest") (fun a => (do let h ← rd a "_hmac"; me h "digest" [] [])) := refutedBy hmaDigest_iff me1 hmW
theorem hmaNew_wrong1 : ¬Law (HmaNew) (fun a => argF "HMAC" (fun _ => [bz "key", .none, .none]) (hmaNew a)) := refutedBy hmaNew_iff (⟨bz "key", none, none⟩) hmW
theorem hmaNew_wrong2 : ¬Law (HmaNew) (fun a => argF "HMAC" (fun _ => [bz "key", bz "", st ""]) (hmaNew a)) := refutedBy hmaNew_iff (⟨bz "key", none, none⟩) hmW
theorem hmaNew_wrong3 : ¬Law (HmaNew) (fun a => hmaNew { a with msg := none }) := refutedBy hmaNew_iff ⟨bz "key", some (bz "m"), some hmD⟩ hmW
theorem hmaNew_wrong4 : ¬Law (HmaNew) (fun a => andV .none (hmaNew a)) := refutedBy hmaNew_iff (⟨bz "key", none, none⟩) hmW
theorem hmaOne_wrong1 : ¬Law (HmaOne ⟨true, true⟩) (fun a => hmaOne ⟨false, true⟩ a) := refutedBy hmaOne_iff (bz "key", bz "msg", st "md5") hmW
theorem hmaOne_wrong2 : ¬Law (HmaOne ⟨true, true⟩) (fun a => hmaFall a.1 a.2.1 a.2.2 []) := refutedBy hmaOne_iff (bz "key", bz "msg", st "md5") hmW
/-- Behind an OverflowError _hmac is tried. -/
theorem hmaOne_wrong3 : ¬Law (HmaOne ⟨true, true⟩) (fun a => hmaOne2 ⟨true, true⟩ a.1 a.2.1 a.2.2) := refutedBy hmaOne_iff (bz "key", bz "msg", st "md5") (hmW [("_hashopenssl.hmac_digest", [err "OverflowError"])])
theorem hmaOne_wrong4 : ¬Law (HmaOne ⟨true, true⟩) (fun a => hmaFall a.1 a.2.1 a.2.2 []) := refutedBy hmaOne_iff (bz "key", bz "msg", st "md5") (hmW [("_hashopenssl.hmac_digest", [err "UnsupportedDigestmodError"])])
theorem hmaOne_wrong5 : ¬Law (HmaOne ⟨true, true⟩) (fun a => passL "ValueError" (hmaOne ⟨true, true⟩ a)) := refutedBy hmaOne_iff (bz "key", bz "msg", st "md5") (hmW [("_hashopenssl.hmac_digest", [err "ValueError"])])
theorem hmaWhole_wrong1 : ¬Law (HmaWhole hmKind) (fun a => hmaWhole hmKind (a.1, bz "", a.2.2)) := no_lawG hmaWhole_iff [] 60 (bz "key", bz "msg", hmD) hmW s0 (by decide +kernel)
theorem hmaWhole_wrong2 : ¬Law (HmaWhole hmKind) (fun a => hmaWhole hmKind (bz "kex", a.2.1, a.2.2)) := no_lawG hmaWhole_iff [] 60 (bz "key", bz "msg", hmD) hmW s0 (by decide +kernel)
theorem hmaWhole_wrong3 : ¬Law (HmaWhole hmKind) (fun a => hear "digest" (.ok (bz "x")) (hmaWhole hmKind a)) := no_lawG hmaWhole_iff [] 60 (bz "key", bz "msg", hmD) hmW s0 (by decide +kernel)
/-- A text is taken as a key. -/
theorem hmaWhole_wrong4 : ¬Law (HmaWhole hmKind) (fun a => hmaWhole hmKind (bz "key", a.2.1, a.2.2)) := no_lawG hmaWhole_iff [] 60 (st "key", bz "msg", hmD) hmW s0 (by decide +kernel)
/-- The key is neither filled up nor changed. -/
theorem hmaWhole_wrong5 : ¬Law (HmaWhole hmKind) (fun a => argM "update" (fun _ => [bz "key"]) (hmaWhole hmKind a)) := no_lawG hmaWhole_iff [] 60 (bz "key", bz "msg", hmD) hmW s0 (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
