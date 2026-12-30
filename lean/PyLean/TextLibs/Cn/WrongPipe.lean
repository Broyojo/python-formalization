import PyLean.TextLibs.Cn.PipeConn
import PyLean.TextLibs.Cn.Wrong

/-! Lib/multiprocessing/connection.py: wrong functions that the laws of Cn/PipeConn.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def pcW (v : A := o 5) (c : A := ok) : World := slW [("_send_ov", v), ("_handle", int 7)] [("cancel", [c]), ("_winapi.CloseHandle", [c])]
theorem pipeClose_wrong1 : ¬Law PipeCloseAt (fun a => sk "cancel" (pipeClose a)) := refutedBy pipeClose_iff (me1, none) pcW
theorem pipeClose_wrong2 : ¬Law PipeCloseAt (fun a => pipeClose (a.1, none)) := refutedBy pipeClose_iff (me1, some (.obj 9)) pcW
theorem pipeClose_wrong3 : ¬Law PipeCloseAt (fun a => passL "OSError" (pipeClose a)) := refutedBy pipeClose_iff (me1, none) (pcW (c := ose))
theorem pipeClose_wrong4 : ¬Law PipeCloseAt (fun a => seeA "_send_ov" (o 5) (pipeClose a)) := refutedBy pipeClose_iff (me1, none) (pcW ok)
/-- WriteFile() or ReadFile() begins with the error e; the wait gives r; the end has n bytes and the error f. -/
def pdW (e : Int := 997) (r : A := int 0) (n : Int := 3) (f : Int := 0) (v : A := ok) (g : A := no) (we : A := int 109) : World := slW [("_send_ov", v), ("_handle", int 7), ("event", int 9), ("_got_empty_message", g), ("ERROR_IO_PENDING", int 997), ("ERROR_OPERATION_ABORTED", int 995), ("ERROR_MORE_DATA", int 234), ("ERROR_BROKEN_PIPE", int 109)]
  [("WriteFile", [tuple [.obj 5, .int e]]), ("ReadFile", [tuple [.obj 5, .int e]]), ("WaitForMultipleObjects", [r]), ("GetOverlappedResult", [tuple [.int n, .int f]]), ("io.BytesIO", [o 8]), ("getbuffer", [.ok (bytesV (cs "abc"))]), ("_get_more_data", [o 6]), ("exc.winerror", [we]),
   ("PeekNamedPipe", [tuple [.int 0, .int 3]]), ("wait", [lst []])]
def psA : V × V := (me1, bytesV (cs "abc"))
theorem pipeSend_wrong1 : ¬Law PipeSendAt (fun a => sk "WaitForMultipleObjects" (pipeSend a)) := refutedBy pipeSend_iff psA pdW
/-- The wait is broken off, and the operation goes on. -/
theorem pipeSend_wrong2 : ¬Law PipeSendAt (fun a => sk "cancel" (pipeSend a)) := refutedBy pipeSend_iff psA (pdW (r := brk))
theorem pipeSend_wrong3 : ¬Law PipeSendAt (fun a => passL "KeyboardInterrupt" (pipeSend a)) := refutedBy pipeSend_iff psA (pdW (r := brk))
/-- That the other thread closed the connection is not seen. -/
theorem pipeSend_wrong4 : ¬Law PipeSendAt (fun a => passL "OSError" (pipeSend a)) := refutedBy pipeSend_iff psA (pdW (f := 995))
theorem pipeSend_wrong5 : ¬Law PipeSendAt (fun a => seeA "_send_ov" ok (pipeSend a)) := refutedBy pipeSend_iff psA (pdW (v := o 9))
/-- Fewer bytes than those of the message are enough. -/
theorem pipeSend_wrong6 : ¬Law PipeSendAt (fun a => passL "AssertionError" (pipeSend a)) := refutedBy pipeSend_iff psA (pdW (n := 2))
theorem pipeSend_wrong7 : ¬Law PipeSendAt (fun a => ns "_send_ov" (pipeSend a)) := refutedBy pipeSend_iff psA pdW
theorem pipeSend_wrong8 : ¬Law PipeSendAt (fun a => nk "GetOverlappedResult" (pipeSend a)) := refutedBy pipeSend_iff psA (pdW (r := brk))
theorem pipeRecv_wrong1 : ¬Law PipeRecvAt (fun a => pipeRecv (a.1, none)) := refutedBy pipeRecv_iff (me1, some (.int 5)) pdW
/-- More than maxsize is asked for. -/
theorem pipeRecv_wrong2 : ¬Law PipeRecvAt (fun a => argM "ReadFile" (fun l => [l.headD .none, .int 128]) (pipeRecv a)) := refutedBy pipeRecv_iff (me1, some (.int 5)) pdW
/-- All of maxsize is asked for at once. -/
theorem pipeRecv_wrong3 : ¬Law PipeRecvAt (fun a => argM "ReadFile" (fun l => [l.headD .none, .int 500]) (pipeRecv a)) := refutedBy pipeRecv_iff (me1, some (.int 500)) pdW
/-- The empty message comes again and again. -/
theorem pipeRecv_wrong4 : ¬Law PipeRecvAt (fun a => ns "_got_empty_message" (pipeRecv a)) := refutedBy pipeRecv_iff (me1, none) (pdW (g := yes))
/-- A broken pipe is the end of the file; it is an OSError here. -/
theorem pipeRecv_wrong5 : ¬Law PipeRecvAt (fun a => hear "exc.winerror" (int 5) (pipeRecv a)) := refutedBy pipeRecv_iff (me1, none) (pdW (r := ose) (f := 1))
/-- Every OSError is the end of the file. -/
theorem pipeRecv_wrong6 : ¬Law PipeRecvAt (fun a => hear "exc.winerror" (int 109) (pipeRecv a)) := refutedBy pipeRecv_iff (me1, none) (pdW (r := ose) (f := 1) (we := int 5))
/-- A message that was read is lost when the wait is broken off. -/
theorem pipeRecv_wrong7 : ¬Law PipeRecvAt (fun a => do let v ← pipeRecv a; fail (builtinX "KeyboardInterrupt" [] (cs "x" ++ v.members.elim [] fun _ => []))) := refutedBy pipeRecv_iff (me1, none) (pdW (r := brk))
/-- The rest of a long message is not read. -/
theorem pipeRecv_wrong8 : ¬Law PipeRecvAt (fun a => sk "_get_more_data" (pipeRecv a)) := refutedBy pipeRecv_iff (me1, none) (pdW (f := 234))
theorem pipePoll_wrong1 : ¬Law PipePollAt (fun a => seeA "_got_empty_message" no (pipePoll a)) := refutedBy pipePoll_iff (me1, .int 5) (pdW (g := yes))
/-- The timeout is not looked at. -/
theorem pipePoll_wrong2 : ¬Law PipePollAt (fun a => pipePoll (a.1, .int 0)) := refutedBy pipePoll_iff (me1, .int 5) pdW
/-- The list is given, not whether it is empty. -/
theorem pipePoll_wrong3 : ¬Law PipePollAt (fun a => andV (listV []) (pipePoll a)) := refutedBy pipePoll_iff (me1, .int 5) pdW
theorem pipePoll_wrong4 : ¬Law PipePollAt (fun a => sk "PeekNamedPipe" (pipePoll a)) := refutedBy pipePoll_iff (me1, .int 5) pdW
def mdA (m : V := .none) : V × V × V := (me1, .obj 4, m)
theorem moreData_wrong1 : ¬Law MoreDataAt (fun a => moreData (a.1, a.2.1, .none)) := refutedBy moreData_iff (mdA (.int 5)) pdW
/-- The limit is for the rest alone. -/
theorem moreData_wrong2 : ¬Law MoreDataAt (fun a => moreData (a.1, a.2.1, if a.2.2 = .int 5 then .int 8 else a.2.2)) := refutedBy moreData_iff (mdA (.int 5)) pdW
/-- The limit itself is too long. -/
theorem moreData_wrong3 : ¬Law MoreDataAt (fun a => moreData (a.1, a.2.1, if a.2.2 = .int 6 then .int 5 else a.2.2)) := refutedBy moreData_iff (mdA (.int 6)) pdW
theorem moreData_wrong4 : ¬Law MoreDataAt (fun a => passL "AssertionError" (moreData a)) := refutedBy moreData_iff mdA (pdW (n := 2))
theorem moreData_wrong5 : ¬Law MoreDataAt (fun a => sk "write" (moreData a)) := refutedBy moreData_iff mdA pdW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
