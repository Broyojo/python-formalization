import PyLean.TextLibs.Hst.WrongHst

/-! Lib/http/__init__.py: wrong functions that the laws of Hst/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The default is None. -/
theorem hstStatus_wrong1 : ¬Law (HstStatus) (fun a => hstStatus { a with text := some .none }) := refutedBy hstStatus_iff (⟨cls "C", .int 200, st "OK", none⟩) hstW
theorem hstStatus_wrong2 : ¬Law (HstStatus) (fun a => hstStatus { a with text := some a.phrase }) := refutedBy hstStatus_iff (⟨cls "C", .int 200, st "OK", none⟩) hstW
theorem hstStatus_wrong3 : ¬Law (HstStatus) (fun a => hstStatus { a with phrase := .str [] }) := refutedBy hstStatus_iff (⟨cls "C", .int 200, st "OK", none⟩) hstW
/-- The int is given, and no member. -/
theorem hstStatus_wrong4 : ¬Law (HstStatus) (fun a => (do let _ ← hstStatus a; return a.value)) := refutedBy hstStatus_iff (⟨cls "C", .int 200, st "OK", none⟩) hstW
theorem hstInformational_wrong1 : ¬Law (HstInformational) (fun a => return .bool (decide (100 ≤ a ∧ a < 199))) := refutedBy hstInformational_iff (199) hstW
theorem hstInformational_wrong2 : ¬Law (HstInformational) (fun a => return .bool (decide (100 < a))) := refutedBy hstInformational_iff 100 hstW
theorem hstInformational_wrong3 : ¬Law (HstInformational) (fun a => return .bool (decide (100 ≤ a))) := refutedBy hstInformational_iff 200 hstW
theorem hstSuccess_wrong1 : ¬Law (HstSuccess) (fun a => return .bool (decide (200 ≤ a ∧ a < 299))) := refutedBy hstSuccess_iff (299) hstW
/-- Only OK is a success. -/
theorem hstSuccess_wrong2 : ¬Law (HstSuccess) (fun a => return .bool (decide (a = 200))) := refutedBy hstSuccess_iff (299) hstW
theorem hstSuccess_wrong3 : ¬Law (HstSuccess) (fun a => return .bool (decide (200 ≤ a))) := refutedBy hstSuccess_iff 300 hstW
theorem hstRedirection_wrong1 : ¬Law (HstRedirection) (fun a => return .bool (decide (300 ≤ a ∧ a < 399))) := refutedBy hstRedirection_iff (399) hstW
theorem hstRedirection_wrong2 : ¬Law (HstRedirection) (fun a => return .bool (decide (301 ≤ a ∧ a ≤ 399))) := refutedBy hstRedirection_iff 300 hstW
theorem hstRedirection_wrong3 : ¬Law (HstRedirection) (fun a => return .bool (decide (300 ≤ a))) := refutedBy hstRedirection_iff 400 hstW
theorem hstClient_wrong1 : ¬Law (HstClient) (fun a => return .bool (decide (400 ≤ a ∧ a < 499))) := refutedBy hstClient_iff (499) hstW
theorem hstClient_wrong2 : ¬Law (HstClient) (fun a => return .bool (decide (400 ≤ a))) := refutedBy hstClient_iff 500 hstW
theorem hstClient_wrong3 : ¬Law (HstClient) (fun a => hstServer a) := refutedBy hstClient_iff (499) hstW
theorem hstServer_wrong1 : ¬Law (HstServer) (fun a => return .bool (decide (500 ≤ a ∧ a < 599))) := refutedBy hstServer_iff (599) hstW
theorem hstServer_wrong2 : ¬Law (HstServer) (fun a => return .bool (decide (500 ≤ a))) := refutedBy hstServer_iff 600 hstW
theorem hstServer_wrong3 : ¬Law (HstServer) (fun a => hstClient a) := refutedBy hstServer_iff (599) hstW
theorem hstMethod_wrong1 : ¬Law (HstMethod) (fun a => hstMethod (a.1, a.2.2, a.2.1)) := refutedBy hstMethod_iff (cls "C", st "GET", st "d") hstW
theorem hstMethod_wrong2 : ¬Law (HstMethod) (fun a => sk "setattr" (hstMethod a)) := refutedBy hstMethod_iff (cls "C", st "GET", st "d") hstW
theorem hstMethod_wrong3 : ¬Law (HstMethod) (fun a => (do let _ ← hstMethod a; return a.2.1)) := refutedBy hstMethod_iff (cls "C", st "GET", st "d") hstW
/-- The text is made without a look at self. -/
theorem hstRepr_wrong1 : ¬Law (HstRepr) (fun a => return st "<HTTPMethod.GET>") := refutedBy hstRepr_iff (.obj 5) hstW
/-- The text of an enum -/
theorem hstRepr_wrong2 : ¬Law (HstRepr) (fun a => (do let _ ← hstRepr a; return st "<HTTPMethod.GET: 'GET'>")) := refutedBy hstRepr_iff (.obj 5) hstW
theorem hstRepr_wrong3 : ¬Law (HstRepr) (fun a => (do let n ← rd a "_name_"; let n ← lift (strA n); return .str (cs "HTTPMethod." ++ n))) := refutedBy hstRepr_iff (.obj 5) hstW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
