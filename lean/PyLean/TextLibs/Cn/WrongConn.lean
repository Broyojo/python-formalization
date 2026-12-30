import PyLean.TextLibs.Cn.Conn
import PyLean.TextLibs.Cn.Wrong

/-! Lib/multiprocessing/connection.py: wrong functions that the laws of Cn/Conn.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def by5 : V := bytesV [1, 2, 3, 4, 5]
/-- os.write takes 2 bytes, then the other 3; os.read gives 2, 3 and then nothing. -/
def cnW : World := slW [("_handle", int 7)] [("os.write", [int 2, int 3]), ("os.read", [.ok (bytesV [1, 2]), .ok (bytesV [3, 4, 5]), .ok (bytesV [])]), ("io.BytesIO", [o 8]), ("wait", [.ok (listV [me1])])]
def shutW : World := slW [("_handle", int 7)] [("os.close", [ose])]
theorem shutC_wrong1 : ¬Law (ShutCAt "os.close") (fun a => shutC "os.close" (a.1, none)) := refutedBy shutC_iff (me1, some (.obj 9)) cnW
theorem shutC_wrong2 : ¬Law (ShutCAt "os.close") (fun a => passL "OSError" (shutC "os.close" a)) := refutedBy shutC_iff (me1, none) shutW
/-- The handle is None afterwards; that is the part of close(). -/
theorem shutC_wrong3 : ¬Law (ShutCAt "os.close") (fun a => do let _ ← shutC "os.close" a; let _ ← sets a.1 "_handle" .none; return .none) := refutedBy shutC_iff (me1, none) cnW
theorem shutW_wrong1 : ¬Law (ShutCAt "_multiprocessing.closesocket") (fun a => shutC "os.close" a) := refutedBy shutC_iff (me1, none) cnW
theorem shutW_wrong2 : ¬Law (ShutCAt "_multiprocessing.closesocket") (fun a => shutC "_multiprocessing.closesocket" (a.1, none)) := refutedBy shutC_iff (me1, some (.obj 9)) cnW
theorem shutW_wrong3 : ¬Law (ShutCAt "_multiprocessing.closesocket") (fun a => do let h ← rd a.1 "_handle"; if (← is h) = true then shutC "_multiprocessing.closesocket" a else return .none) := refutedBy shutC_iff (me1, none) cnW
/-- One call of write, as if it took all. -/
theorem sendAll_wrong1 : ¬Law SendAllAt (fun a => do let _ ← lift (lenZ a.buf); let h ← rd a.self "_handle"; let _ ← useOr "os.write" a.write [h, a.buf]; return .none) := refutedBy sendAll_iff ⟨me1, by5, none⟩ cnW
/-- The same bytes are written again. -/
theorem sendAll_wrong2 : ¬Law SendAllAt (fun a => argF "os.write" (fun l => [l.headD .none, a.buf]) (sendAll a)) := refutedBy sendAll_iff ⟨me1, by5, none⟩ cnW
/-- Nothing is written for an empty buffer. -/
theorem sendAll_wrong3 : ¬Law SendAllAt (fun a => do if (← lift (lenZ a.buf)) = 0 then return .none else sendAll a) := refutedBy sendAll_iff ⟨me1, bytesV [], none⟩ (slW [("_handle", int 7)] [("os.write", [int 0])])
/-- The number of the bytes is given. -/
theorem sendAll_wrong4 : ¬Law SendAllAt (fun a => andV (.int 5) (sendAll a)) := refutedBy sendAll_iff ⟨me1, by5, none⟩ cnW
theorem sendAll_wrong5 : ¬Law SendAllAt (fun a => sendAll { a with write := none }) := refutedBy sendAll_iff ⟨me1, by5, some (.obj 9)⟩ cnW
theorem recvAll_wrong1 : ¬Law RecvAllAt (fun a => recvAll { a with size := a.size - 1 }) := refutedBy recvAll_iff ⟨me1, 5, none⟩ cnW
/-- At the end of the file it gives what there is. -/
theorem recvAll_wrong2 : ¬Law RecvAllAt (fun a => passL "OSError" (recvAll a)) := refutedBy recvAll_iff ⟨me1, 9, none⟩ cnW
/-- EOFError in the midst of a message too -/
theorem recvAll_wrong3 : ¬Law RecvAllAt (fun a => do
    match ← tryL (recvAll a) ["OSError"] with | .inl _ => fail (builtinX "EOFError" [] []) | .inr v => return v) := refutedBy recvAll_iff ⟨me1, 9, none⟩ cnW
/-- More than BUFSIZE is asked for at a time. -/
theorem recvAll_wrong4 : ¬Law RecvAllAt (fun a => argF "os.read" (fun l => [l.headD .none, .int a.size]) (recvAll a)) := refutedBy recvAll_iff ⟨me1, 70000, none⟩ cnW
/-- For no bytes it reads once and takes nothing for the end. -/
theorem recvAll_wrong5 : ¬Law RecvAllAt (fun a => if a.size = 0 then fail (builtinX "EOFError" [] []) else recvAll a) := refutedBy recvAll_iff ⟨me1, 0, none⟩ cnW
theorem recvAll_wrong6 : ¬Law RecvAllAt (fun a => sk "write" (recvAll a)) := refutedBy recvAll_iff ⟨me1, 5, none⟩ cnW
def lnW (n : Int) : World := slW [] [("len", [int n]), ("+", [o 9])]
def loA : V × V := (me1, .obj 2)
/-- The first byte is the smallest. -/
theorem frameOut_wrong1 : ¬Law FrameOutAt (fun a => argM "_send" (fun _ => [bytesV [1, 0, 0, 0, 9]]) (frameOut a)) := refutedBy frameOut_iff (me1, bytesV [9]) w0
/-- The limit itself is sent in two parts. -/
theorem frameOut_wrong2 : ¬Law FrameOutAt (fun a => do
    let n ← lift (lenZ a.2)
    if n = 16384 then do let _ ← me a.1 "_send" [bytesV (be 4 n.toNat)]; let _ ← me a.1 "_send" [a.2]; return .none else frameOut a) := refutedBy frameOut_iff loA (lnW 16384)
/-- 0x7fffffff has the long head. -/
theorem frameOut_wrong3 : ¬Law FrameOutAt (fun a => do
    let n ← lift (lenZ a.2)
    if n = 0x7fffffff then do let _ ← me a.1 "_send" [bytesV [255, 255, 255, 255]]; let _ ← me a.1 "_send" [bytesV (be 8 n.toNat)]; let _ ← me a.1 "_send" [a.2]; return .none else frameOut a) := refutedBy frameOut_iff loA (lnW 0x7fffffff)
/-- The long head without -1 before it -/
theorem frameOut_wrong4 : ¬Law FrameOutAt (fun a => do let n ← lift (lenZ a.2); let _ ← me a.1 "_send" [bytesV (be 8 n.toNat)]; let _ ← me a.1 "_send" [a.2]; return .none) := refutedBy frameOut_iff loA (lnW 0x80000000)
/-- A short message in two parts too -/
theorem frameOut_wrong5 : ¬Law FrameOutAt (fun a => do let n ← lift (lenZ a.2); let _ ← me a.1 "_send" [bytesV (be 4 n.toNat)]; let _ ← me a.1 "_send" [a.2]; return .none) := refutedBy frameOut_iff (me1, bytesV [9]) w0
def hdW (l m : T) : World := slW [] [("_recv", [o 5, o 6, o 7]), ("getvalue", [.ok (bytesV l), .ok (bytesV m)])]
/-- The first byte is the smallest. -/
theorem frameIn_wrong1 : ¬Law FrameInAt (fun a => hear "getvalue" (.ok (bytesV [5, 0, 0, 0])) (frameIn a)) := refutedBy frameIn_iff (me1, none) (hdW [0, 0, 0, 5] [])
/-- -1 is not looked at. -/
theorem frameIn_wrong2 : ¬Law FrameInAt (fun a => do let z ← lift (headM 4 (← me (← me a.1 "_recv" [.int 4]) "getvalue")); frameRest a.1 (dflt a.2 .none) z) := refutedBy frameIn_iff (me1, none) (hdW [255, 255, 255, 255] [0, 0, 0, 0, 128, 0, 0, 0])
/-- A message of maxsize bytes itself is too long. -/
theorem frameIn_wrong3 : ¬Law FrameInAt (fun a => frameIn (a.1, if a.2 = some (.int 5) then some (.int 4) else a.2)) := refutedBy frameIn_iff (me1, some (.int 5)) (hdW [0, 0, 0, 5] [])
theorem frameIn_wrong4 : ¬Law FrameInAt (fun a => frameIn (a.1, none)) := refutedBy frameIn_iff (me1, some (.int 4)) (hdW [0, 0, 0, 5] [])
/-- The head is a number without a sign. -/
theorem frameIn_wrong5 : ¬Law FrameInAt (fun a => argM "_recv" (fun l => if l = [.int (-2)] then [.int 4294967294] else l) (frameIn a)) := refutedBy frameIn_iff (me1, none) (hdW [255, 255, 255, 254] [])
/-- A limit 0 is none. -/
theorem frameIn_wrong6 : ¬Law FrameInAt (fun a => frameIn (a.1, if a.2 = some (.int 0) then none else a.2)) := refutedBy frameIn_iff (me1, some (.int 0)) (hdW [0, 0, 0, 5] [])
/-- The list of wait() is given. -/
theorem pollW_wrong1 : ¬Law PollWAt (fun a => do let l ← lift (newOf [a.1]); let r ← fn "wait" [l, a.2]; return r) := refutedBy pollW_iff (me1, .int 0) cnW
theorem pollW_wrong2 : ¬Law PollWAt (fun a => pollW (a.1, .none)) := refutedBy pollW_iff (me1, .int 0) cnW
theorem pollW_wrong3 : ¬Law PollWAt (fun a => andV (.bool false) (pollW a)) := refutedBy pollW_iff (me1, .int 0) cnW
theorem pollW_wrong4 : ¬Law PollWAt (fun a => passL "OSError" (pollW a)) := refutedBy pollW_iff (me1, .int 0) (slW [] [("wait", [ose])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
