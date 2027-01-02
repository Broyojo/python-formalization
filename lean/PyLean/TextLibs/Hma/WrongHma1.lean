import PyLean.TextLibs.Hma.WrongHma

/-! Lib/hmac.py: wrong functions that the laws of Hma/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem hmaShake_wrong1 : ¬Law (HmaShake) (fun a => return false) := refutedBy hmaShake_iff (HmaFn.named (cs "shake_128")) (hmW [] [("name", .ok (st "shake_128"))])
theorem hmaShake_wrong2 : ¬Law (HmaShake) (fun a => (do let b ← hmaShake a; return !b)) := refutedBy hmaShake_iff (HmaFn.named (cs "shake_128")) (hmW [] [("name", .ok (st "shake_128"))])
/-- The name is taken without a call of the constructor. -/
theorem hmaShake_wrong3 : ¬Law (HmaShake) (fun a => (match a with | .named t => return hmaSh t | c => hmaShake c)) := refutedBy hmaShake_iff (HmaFn.named (cs "shake_128")) (hmW [] [("name", .ok (st "shake_128"))])
/-- Each constructor is one of shake. -/
theorem hmaShake_wrong4 : ¬Law (HmaShake) (fun a => (do let _ ← hmaShake a; return true)) := refutedBy hmaShake_iff (HmaFn.given hmD) hmW
/-- callable() is not asked, and new() not used. -/
theorem hmaShake_wrong5 : ¬Law (HmaShake) (fun a => hmaShakeF a) := refutedBy hmaShake_iff (HmaFn.given hmD) (hmW [("callable", [no])])
theorem hmaCons_wrong1 : ¬Law (HmaCons) (fun a => return .given a) := refutedBy hmaCons_iff (st "md5") hmW
theorem hmaCons_wrong2 : ¬Law (HmaCons) (fun a => return .module a) := refutedBy hmaCons_iff (st "md5") hmW
/-- What can be called is wrapped. -/
theorem hmaCons_wrong3 : ¬Law (HmaCons) (fun a => (do let _ ← hmaCons a; return .module a)) := refutedBy hmaCons_iff hmD hmW
theorem hmaCons_wrong4 : ¬Law (HmaCons) (fun a => return .given a) := refutedBy hmaCons_iff hmD (hmW [("callable", [no])])
/-- The data is not given. -/
theorem hmaMake_wrong1 : ¬Law ((fun a : HmaFn × Option V => HmaMake a.1 a.2)) (fun a => argF "hashlib.new" (·.take 1) (hmaMake a.1 a.2)) := refutedBy hmaMake_iff (HmaFn.named (cs "md5"), none) hmW
theorem hmaMake_wrong2 : ¬Law ((fun a : HmaFn × Option V => HmaMake a.1 a.2)) (fun a => hmaMake a.1 (some .none)) := refutedBy hmaMake_iff (HmaFn.named (cs "md5"), none) hmW
theorem hmaMake_wrong3 : ¬Law ((fun a : HmaFn × Option V => HmaMake a.1 a.2)) (fun a => hmaMake a.1 none) := refutedBy hmaMake_iff (HmaFn.named (cs "md5"), some (bz "x")) hmW
theorem hmaMake_wrong4 : ¬Law ((fun a : HmaFn × Option V => HmaMake a.1 a.2)) (fun a => argM "new" (·.take 0) (hmaMake a.1 a.2)) := refutedBy hmaMake_iff (HmaFn.module hmD, none) hmW
/-- An object that can be called gets the default too. -/
theorem hmaMake_wrong5 : ¬Law ((fun a : HmaFn × Option V => HmaMake a.1 a.2)) (fun a => hmaMake a.1 (some (bz ""))) := refutedBy hmaMake_iff (HmaFn.given hmD, none) hmW
/-- A small size is taken. -/
theorem hmaSize_wrong1 : ¬Law (HmaSize) (fun a => rd a.obj "block_size") := refutedBy hmaSize_iff (⟨hmD, .int 64, none⟩) (hmW [] [("block_size", .ok (.int 15))])
/-- Without a warning -/
theorem hmaSize_wrong2 : ¬Law (HmaSize) (fun a => sk "warnings.warn" (hmaSize a)) := refutedBy hmaSize_iff (⟨hmD, .int 64, none⟩) (hmW [] [("block_size", .ok (.int 15))])
/-- Another default of stacklevel -/
theorem hmaSize_wrong3 : ¬Law (HmaSize) (fun a => argK "warnings.warn" (fun _ => [(cs "stacklevel", .int 2)]) (hmaSize a)) := refutedBy hmaSize_iff (⟨hmD, .int 64, none⟩) (hmW [] [("block_size", .ok (.int 15))])
/-- The default always -/
theorem hmaSize_wrong4 : ¬Law (HmaSize) (fun a => return a.dflt) := refutedBy hmaSize_iff (⟨hmD, .int 64, none⟩) hmW
/-- What has no block_size raises. -/
theorem hmaSize_wrong5 : ¬Law (HmaSize) (fun a => rd a.obj "block_size") := refutedBy hmaSize_iff (⟨hmD, .int 64, none⟩) (hmW [] [("block_size", oops "AttributeError")])
theorem hmaSize_wrong6 : ¬Law (HmaSize) (fun a => passL "ValueError" (hmaSize a)) := refutedBy hmaSize_iff (⟨hmD, .int 64, none⟩) (hmW [] [("block_size", err "ValueError")])
/-- A text is taken as a key. -/
theorem hmaInit_wrong1 : ¬Law (HmaInit hmKind) (fun a => hmaInit hmKind { a with key := bz "k" }) := refutedBy hmaInit_iff ⟨me1, st "key", none, some hmD⟩ hmW
/-- There is a default of digestmod. -/
theorem hmaInit_wrong2 : ¬Law (HmaInit hmKind) (fun a => hmaInit hmKind { a with mod := some (st "md5") }) := refutedBy hmaInit_iff ⟨me1, bz "key", none, none⟩ hmW
/-- msg is b'' when it is left out. -/
theorem hmaInit_wrong3 : ¬Law (HmaInit hmKind) (fun a => argM "_HMAC__init" (fun _ => [bz "key", bz "", hmD]) (hmaInit hmKind a)) := refutedBy hmaInit_iff (⟨me1, bz "key", none, some hmD⟩) hmW
theorem hmaInit_wrong4 : ¬Law (HmaInit hmKind) (fun a => andV me1 (hmaInit hmKind a)) := refutedBy hmaInit_iff (⟨me1, bz "key", none, some hmD⟩) hmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
