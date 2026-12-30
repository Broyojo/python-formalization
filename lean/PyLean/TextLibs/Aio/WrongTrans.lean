import PyLean.TextLibs.Aio.Trans
import PyLean.TextLibs.Pr.WrongProc

/-! Lib/asyncio/transports.py: wrong functions that the laws of Aio/Trans.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

theorem notImpl_iff {α : Type} {f : α → L V} (e : ∀ a, f a = fail notImplX) {a w s y} : NotImplAt a w s y ↔ Gives (f a) w s y := by rw [e]; exact gives_raise
/-- None -/
theorem stub_wrong1 : ¬Law (NotImplAt (α := V)) (fun _ => return .none) := refutedBy (notImpl_iff (f := isClosing) fun _ => rfl) me1 w0
/-- With a text -/
theorem stub_wrong2 : ¬Law (NotImplAt (α := V × V)) (fun _ => fail (builtinX "NotImplementedError" ["RuntimeError"] (cs "write"))) := refutedBy (notImpl_iff (f := writeW) fun _ => rfl) (me1, .obj 2) w0
/-- NotImplemented is given, not raised. -/
theorem stub_wrong3 : ¬Law (NotImplAt (α := V)) (fun _ => return cls "NotImplemented") := refutedBy (notImpl_iff (f := getPid) fun _ => rfl) me1 w0
/-- The argument is looked at. -/
theorem stub_wrong4 : ¬Law (NotImplAt (α := V × V × Option V)) (fun a => do let _ ← me a.1 "write" [a.2.1]; fail notImplX) := refutedBy (notImpl_iff (f := sendtoD) fun _ => rfl) (me1, .obj 2, none) w0
/-- A missing argument is a TypeError. -/
theorem stub_wrong5 : ¬Law (NotImplAt (α := V × Option V × Option V)) (fun a => if a.2.1 = none then fail (typeX []) else fail notImplX) := refutedBy (notImpl_iff (f := setLimitsW) fun _ => rfl) (me1, none, none) w0

/-- None is stored. -/
theorem transInit_wrong1 : ¬Law TransInitAt (fun a => do let _ ← sets a.1 "_extra" (dflt a.2 .none); return .none) := refutedBy transInit_iff (me1, none) w0
/-- A falsy one is replaced. -/
theorem transInit_wrong2 : ¬Law TransInitAt (fun a => transInit (a.1, if a.2 = some (.int 0) then none else a.2)) := refutedBy transInit_iff (me1, some (.int 0)) w0
/-- What is given is dropped. -/
theorem transInit_wrong3 : ¬Law TransInitAt (fun a => transInit (a.1, none)) := refutedBy transInit_iff (me1, some (.obj 2)) w0
/-- A list in the place of the dict -/
theorem transInit_wrong4 : ¬Law TransInitAt (fun a => do let d ← lift (newM 0 (V.list [])); let _ ← sets a.1 "_extra" (if dflt a.2 .none = .none then d else dflt a.2 .none); return .none) := refutedBy transInit_iff (me1, none) w0
def exW (d : V) : World := slW [("_extra", .ok d), ("get", o 9)] [("get", [o 7])]
def aDict : V := .dict (.dict (V.list [V.list [st "peer", .int 5], V.list [.int 1, .int 6]]))
def bDict : V := .dict (V.list [V.list [st "peer", .int 5], V.list [.int 1, .int 6]])
/-- The default is dropped. -/
theorem getExtra_wrong1 : ¬Law GetExtraAt (fun a => getExtra (a.1, a.2.1, none)) := refutedBy getExtra_iff (me1, st "x", some (.int 3)) (exW bDict)
/-- A KeyError for a name that is not there -/
theorem getExtra_wrong2 : ¬Law GetExtraAt (fun a => do let v ← getExtra a; if v = .none then fail (builtinX "KeyError" ["LookupError"] (cs "'x'")) else return v) := refutedBy getExtra_iff (me1, st "x", none) (exW bDict)
/-- True is no 1. -/
theorem getExtra_wrong3 : ¬Law GetExtraAt (fun a => if a.2.1 = .bool true then return .none else getExtra a) := refutedBy getExtra_iff (me1, .bool true, none) (exW bDict)
/-- A key that cannot be hashed is only not found. -/
theorem getExtra_wrong4 : ¬Law GetExtraAt (fun a => passL "TypeError" (getExtra a)) := refutedBy getExtra_iff (me1, listV [], none) (exW bDict)
/-- The default always -/
theorem getExtra_wrong5 : ¬Law GetExtraAt (fun a => do let _ ← rd a.1 "_extra"; return dflt a.2.2 .none) := refutedBy getExtra_iff (me1, st "peer", none) (exW bDict)
/-- An object is asked without the default. -/
theorem getExtra_wrong6 : ¬Law GetExtraAt (fun a => do let v ← me (← rd a.1 "_extra") "get" [a.2.1]; return v) := refutedBy getExtra_iff (me1, st "peer", none) (exW (.obj 4))
def liA (l : V) : LinesArgs := ⟨me1, l, fun _ => cs "Data"⟩
def liW (b : A := .ok (bytesV (cs "q"))) (r : A := ok) : World := slW [] [("buffer", [b]), ("write", [r]), ("iter", [o 5]), ("next", [.ok (bytesV (cs "n")), err "StopIteration"])]
/-- Each is written by itself. -/
theorem writeLines_wrong1 : ¬Law WriteLinesAt (fun a => do let l ← joinL a.data; for x in l do { let _ ← me a.self "write" [x] }; return .none) := refutedBy writeLines_iff (liA (listV [bytesV (cs "a"), bytesV (cs "b")])) liW
/-- With a line end between them -/
theorem writeLines_wrong2 : ¬Law WriteLinesAt (fun a => do let l ← joinL a.data; let t ← lift (bufsM a.name 0 l); let _ ← me a.self "write" [bytesV (List.intercalate (cs "\n") t)]; return .none) := refutedBy writeLines_iff (liA (listV [bytesV (cs "a"), bytesV (cs "b")])) liW
/-- What write() gives is given. -/
theorem writeLines_wrong3 : ¬Law WriteLinesAt (fun a => do let l ← joinL a.data; let t ← lift (bufsM a.name 0 l); let v ← me a.self "write" [bytesV t.flatten]; return v) := refutedBy writeLines_iff (liA (listV [])) (liW ok (o 3))
/-- Nothing is written when there is nothing. -/
theorem writeLines_wrong4 : ¬Law WriteLinesAt (fun a => if a.data = listV [] then return .none else writeLines a) := refutedBy writeLines_iff (liA (listV [])) liW
/-- The exception of __buffer__() goes on. -/
theorem writeLines_wrong5 : ¬Law WriteLinesAt (fun a => do let v ← fn "buffer" [.obj 6]; let _ ← me a.self "write" [v]; return .none) := refutedBy writeLines_iff (liA (listV [.obj 6])) (liW ose)
/-- A member that is no bytes is left out. -/
theorem writeLines_wrong6 : ¬Law WriteLinesAt (fun a => passL "TypeError" (writeLines a)) := refutedBy writeLines_iff (liA (listV [st "a"])) liW

/-! ### _FlowControlMixin -/
def fiA (l : Option V := some (.obj 3)) : V × Option V × Option V := (me1, some (.obj 2), l)
def fiW : World := slW [("_set_write_buffer_limits", o 8)]
/-- No loop is no error. -/
theorem flowInit_wrong1 : ¬Law FlowInitAt (fun a => passL "AssertionError" (flowInit a)) := refutedBy flowInit_iff (fiA none) fiW
/-- The loop is looked at before extra is stored. -/
theorem flowInit_wrong2 : ¬Law FlowInitAt (fun a => if dflt a.2.2 .none = .none then fail (builtinX "AssertionError" [] []) else flowInit a) := refutedBy flowInit_iff (fiA none) fiW
/-- extra is dropped. -/
theorem flowInit_wrong3 : ¬Law FlowInitAt (fun a => flowInit (a.1, none, a.2.2)) := refutedBy flowInit_iff fiA fiW
/-- The limits are not set. -/
theorem flowInit_wrong4 : ¬Law FlowInitAt (fun a => sk "_set_write_buffer_limits" (flowInit a)) := refutedBy flowInit_iff fiA fiW
/-- It begins as paused. -/
theorem flowInit_wrong5 : ¬Law FlowInitAt (fun a => setTo "_protocol_paused" (.bool true) (flowInit a)) := refutedBy flowInit_iff fiA fiW
def paW (size high : V) (paused : A := no) (r : A := ok) : World := slW [("_high_water", .ok high), ("_low_water", .ok high), ("_protocol_paused", paused), ("_protocol", o 4), ("_loop", o 5), ("pause_writing", .ok (mth "pause_writing")), ("resume_writing", .ok (mth "resume_writing")), ("call_exception_handler", .ok (mth "call_exception_handler")), ("get_write_buffer_size", .ok (mth "get_write_buffer_size"))]
  [("get_write_buffer_size", [.ok size]), ("pause_writing", [r]), ("resume_writing", [r]), ("call_exception_handler", [ok])]
/-- At the mark itself it is paused. -/
theorem pauseMaybe_wrong1 : ¬Law PauseMaybeAt (fun a => hear "get_write_buffer_size" (int 66) (pauseMaybe a)) := refutedBy pauseMaybe_iff me1 (paW (.int 65) (.int 65))
/-- It is paused again. -/
theorem pauseMaybe_wrong2 : ¬Law PauseMaybeAt (fun a => seeA "_protocol_paused" no (pauseMaybe a)) := refutedBy pauseMaybe_iff me1 (paW (.int 66) (.int 65) yes)
/-- The state is not kept. -/
theorem pauseMaybe_wrong3 : ¬Law PauseMaybeAt (fun a => ns "_protocol_paused" (pauseMaybe a)) := refutedBy pauseMaybe_iff me1 (paW (.int 66) (.int 65))
/-- The loop is not told of the exception. -/
theorem pauseMaybe_wrong4 : ¬Law PauseMaybeAt (fun a => hear "pause_writing" ok (pauseMaybe a)) := refutedBy pauseMaybe_iff me1 (paW (.int 66) (.int 65) no ose)
/-- Each exception goes on. -/
theorem pauseMaybe_wrong5 : ¬Law PauseMaybeAt (fun a => do let _ ← pauseMaybe a; fail (builtinX "OSError" [] (cs "x"))) := refutedBy pauseMaybe_iff me1 (paW (.int 66) (.int 65) no ose)
/-- A KeyboardInterrupt is told to the loop. -/
theorem pauseMaybe_wrong6 : ¬Law PauseMaybeAt (fun a => passL "KeyboardInterrupt" (pauseMaybe a)) := refutedBy pauseMaybe_iff me1 (paW (.int 66) (.int 65) no brk)
/-- The text of the other one of the two -/
theorem pauseMaybe_wrong7 : ¬Law PauseMaybeAt (fun a => argF "()" (fun l => match l with | [f, .dict (.cons i (.cons k (.cons (.dict (.cons _ d)) .nil)))] => [f, .dict (.cons i (.cons k (.cons (.dict (.cons (V.list [st "message", st "protocol.resume_writing() failed"]) d)) .nil)))] | l => l) (pauseMaybe a)) := refutedBy pauseMaybe_iff me1 (paW (.int 66) (.int 65) no ose)
/-- The handled exception is not there when the handler of the loop runs. -/
theorem pauseMaybe_wrong8 : ¬Law PauseMaybeAt (fun a => argK "call_exception_handler" (fun _ => []) (pauseMaybe a)) := refutedBy pauseMaybe_iff me1 (paW (.int 66) (.int 65) no ose)
/-- It goes on only below the mark. -/
theorem resumeMaybe_wrong1 : ¬Law ResumeMaybeAt (fun a => hear "get_write_buffer_size" (int 66) (resumeMaybe a)) := refutedBy resumeMaybe_iff me1 (paW (.int 65) (.int 65) yes)
/-- It goes on without a pause. -/
theorem resumeMaybe_wrong2 : ¬Law ResumeMaybeAt (fun a => seeA "_protocol_paused" yes (resumeMaybe a)) := refutedBy resumeMaybe_iff me1 (paW (.int 0) (.int 65))
/-- The state stays True. -/
theorem resumeMaybe_wrong3 : ¬Law ResumeMaybeAt (fun a => setTo "_protocol_paused" (.bool true) (resumeMaybe a)) := refutedBy resumeMaybe_iff me1 (paW (.int 0) (.int 65) yes)
/-- The high mark -/
theorem resumeMaybe_wrong4 : ¬Law ResumeMaybeAt (fun a => asA "_low_water" "_high_water" (resumeMaybe a)) := refutedBy resumeMaybe_iff me1 (paW (.int 0) (.int 65) yes)
/-- The loop is not told of the exception. -/
theorem resumeMaybe_wrong5 : ¬Law ResumeMaybeAt (fun a => hear "resume_writing" ok (resumeMaybe a)) := refutedBy resumeMaybe_iff me1 (paW (.int 0) (.int 65) yes ose)
/-- A SystemExit goes no further. -/
theorem resumeMaybe_wrong6 : ¬Law ResumeMaybeAt (fun a => passL "SystemExit" (resumeMaybe a)) := refutedBy resumeMaybe_iff me1 (paW (.int 0) (.int 65) yes (oops "SystemExit"))
def glW : World := slW [("_high_water", int 9), ("_low_water", int 2)]
/-- The high mark first -/
theorem getLimits_wrong1 : ¬Law GetLimitsAt (fun a => do let h ← rd a "_high_water"; let l ← rd a "_low_water"; return V.list [h, l]) := refutedBy getLimits_iff me1 glW
/-- A list -/
theorem getLimits_wrong2 : ¬Law GetLimitsAt (fun a => do let v ← getLimits a; return .dict (.dict v)) := refutedBy getLimits_iff me1 glW
/-- The high mark alone -/
theorem getLimits_wrong3 : ¬Law GetLimitsAt (fun a => do let h ← rd a "_high_water"; return h) := refutedBy getLimits_iff me1 glW
def lim (h l : Option V) : V × Option V × Option V := (me1, h, l)
/-- 64000 -/
theorem setLimits_wrong1 : ¬Law SetLimitsAt (fun a => setLimits (a.1, some (dflt a.2.1 (.int 64000)), a.2.2)) := refutedBy setLimits_iff (lim none none) w0
/-- low is given and high is not: the default for high stays. -/
theorem setLimits_wrong2 : ¬Law SetLimitsAt (fun a => setLimits (a.1, some (dflt a.2.1 (.int 65536)), a.2.2)) := refutedBy setLimits_iff (lim none (some (.int 10))) w0
/-- The low mark is half of the high one. -/
theorem setLimits_wrong3 : ¬Law SetLimitsAt (fun a => match a.2 with | (some (.int h), none) => setLimits (a.1, some (.int h), some (.int (h / 2))) | _ => setLimits a) := refutedBy setLimits_iff (lim (some (.int 100)) none) w0
/-- -1 // 4 is 0. -/
theorem setLimits_wrong4 : ¬Law SetLimitsAt (fun a => match a.2 with | (some (.int h), none) => setLimits (a.1, some (.int h), some (.int (h.tdiv 4))) | _ => setLimits a) := refutedBy setLimits_iff (lim (some (.int (-1))) none) w0
/-- The marks are not looked at. -/
theorem setLimits_wrong5 : ¬Law SetLimitsAt (fun a => passL "ValueError" (setLimits a)) := refutedBy setLimits_iff (lim (some (.int 1)) (some (.int 2))) w0
/-- Two that are the same are refused. -/
theorem setLimits_wrong6 : ¬Law SetLimitsAt (fun a => if a.2.1 = a.2.2 then fail (builtinX "ValueError" [] (cs "high (5) must be >= low (5) must be >= 0")) else setLimits a) := refutedBy setLimits_iff (lim (some (.int 5)) (some (.int 5))) w0
/-- A negative low mark is taken. -/
theorem setLimits_wrong7 : ¬Law SetLimitsAt (fun a => do let _ ← sets a.1 "_high_water" (dflt a.2.1 .none); let _ ← sets a.1 "_low_water" (dflt a.2.2 .none); return .none) := refutedBy setLimits_iff (lim (some (.int 5)) (some (.int (-5)))) w0
/-- `low or high // 4`: 0 is taken for None. -/
theorem setLimits_wrong8 : ¬Law SetLimitsAt (fun a => setLimits (a.1, a.2.1, if a.2.2 = some (.int 0) then none else a.2.2)) := refutedBy setLimits_iff (lim (some (.int 8)) (some (.int 0))) w0
/-- (1,) as the low mark alone is a ValueError. -/
theorem setLimits_wrong9 : ¬Law SetLimitsAt (fun a => if a.2.2 = some (V.list [.int 1]) then fail (builtinX "ValueError" [] (cs "high ((1, 1, 1, 1)) must be >= low ((1,)) must be >= 0")) else setLimits a) := refutedBy setLimits_iff (lim none (some (V.list [.int 1]))) w0
/-- `4 * low` of a tuple is refused at once. -/
theorem setLimits_wrong10 : ¬Law SetLimitsAt (fun a => if a.2.2 = some (V.list []) then fail (typeX (cs "unsupported operand type(s) for *: 'int' and 'tuple'")) else setLimits a) := refutedBy setLimits_iff (lim none (some (V.list []))) w0
def slfW (r : A := ok) : World := slW [] [("_set_write_buffer_limits", [r])]
/-- The protocol is not paused. -/
theorem setLimitsF_wrong1 : ¬Law SetLimitsFAt (fun a => do let _ ← me a.1 "_set_write_buffer_limits" [] [(cs "high", dflt a.2.1 .none), (cs "low", dflt a.2.2 .none)]; return .none) := refutedBy setLimitsF_iff (lim (some (.int 8)) none) slfW
/-- high and low change places. -/
theorem setLimitsF_wrong2 : ¬Law SetLimitsFAt (fun a => setLimitsF (a.1, a.2.2, a.2.1)) := refutedBy setLimitsF_iff (lim (some (.int 8)) none) slfW
/-- They are given by their places. -/
theorem setLimitsF_wrong3 : ¬Law SetLimitsFAt (fun a => do let _ ← me a.1 "_set_write_buffer_limits" [dflt a.2.1 .none, dflt a.2.2 .none]; let _ ← me a.1 "_maybe_pause_protocol"; return .none) := refutedBy setLimitsF_iff (lim (some (.int 8)) none) slfW
/-- The ValueError is not reported. -/
theorem setLimitsF_wrong4 : ¬Law SetLimitsFAt (fun a => passL "ValueError" (setLimitsF a)) := refutedBy setLimitsF_iff (lim none none) (slfW (oops "ValueError"))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
