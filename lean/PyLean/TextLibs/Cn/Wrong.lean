import PyLean.TextLibs.Cn.Base
import PyLean.TextLibs.Cp.Wrong

/-! Lib/multiprocessing/connection.py: wrong functions that the laws of Cn/Base.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### The time limit and the families of addresses -/
def fl (i : Int) : V := fltV (F64.ofInt i)
def moW (n : Int := 100) : World := slW [] [("time.monotonic", [.ok (fl n)])]
theorem initTimeout_wrong1 : ¬Law InitTimeoutAt (fun a => initTimeout (some (dflt a (fl 10)))) := refutedBy initTimeout_iff none moW
/-- A time limit 0 is taken for none. -/
theorem initTimeout_wrong2 : ¬Law InitTimeoutAt (fun a => initTimeout (if a = some (.int 0) then none else a)) := refutedBy initTimeout_iff (some (.int 0)) moW
theorem initTimeout_wrong3 : ¬Law InitTimeoutAt (fun a => do let _ ← fn "time.monotonic"; return dflt a (fl 20)) := refutedBy initTimeout_iff none moW
theorem checkTimeout_wrong1 : ¬Law CheckTimeoutAt (fun t => do let n ← fn "time.monotonic"; let v ← lift (gtM t n); return v) := refutedBy checkTimeout_iff (.int 5) moW
/-- `>=`: at the moment itself -/
theorem checkTimeout_wrong2 : ¬Law CheckTimeoutAt (fun t => andV (.bool true) (checkTimeout t)) := refutedBy checkTimeout_iff (.int 100) moW
theorem checkTimeout_wrong3 : ¬Law CheckTimeoutAt (fun t => hear "time.monotonic" (int 0) (checkTimeout t)) := refutedBy checkTimeout_iff (.int 5) moW
/-- A time that is no number is no error. -/
theorem checkTimeout_wrong4 : ¬Law CheckTimeoutAt (fun t => passL "TypeError" (checkTimeout t)) := refutedBy checkTimeout_iff .none moW
def adW : World := slW [("hex", .ok (mth "hex"))] [("os.urandom", [o 5]), ("hex", [txt "0123456789ab"]), ("util.get_temp_dir", [txt "/t"]), ("os.path.join", [txt "/t/sock-0123456789ab"]), ("os.getpid", [int 77]), ("next", [int 3])]
theorem anyAddress_wrong1 : ¬Law AnyAddressAt (fun f => do if (← lift (isTxt f "AF_INET")) = true then return V.list [st "127.0.0.1", .int 0] else anyAddress f) := refutedBy anyAddress_iff (st "AF_INET") adW
/-- 12 bytes are 24 digits. -/
theorem anyAddress_wrong2 : ¬Law AnyAddressAt (fun f => argF "os.urandom" (fun _ => [.int 12]) (anyAddress f)) := refutedBy anyAddress_iff (st "AF_UNIX") adW
theorem anyAddress_wrong3 : ¬Law AnyAddressAt (fun f => argF "os.path.join" (fun l => [l.headD .none, st "listener-0123456789ab"]) (anyAddress f)) := refutedBy anyAddress_iff (st "AF_UNIX") adW
theorem anyAddress_wrong4 : ¬Law AnyAddressAt (fun f => passL "ValueError" (anyAddress f)) := refutedBy anyAddress_iff (st "AF_INET6") adW
/-- The number of the process and the counter change places. -/
theorem anyAddress_wrong5 : ¬Law AnyAddressAt (fun f => andV (st "\\\\.\\pipe\\pyc-3-77-0123456789ab") (anyAddress f)) := refutedBy anyAddress_iff (st "AF_PIPE") adW
def plW (p : String) (h : A := yes) : World := slW [("platform", txt p)] [("hasattr", [h])]
theorem checkFamily_wrong1 : ¬Law CheckFamilyAt (fun f => seeA "platform" (txt "win32") (checkFamily f)) := refutedBy checkFamily_iff (st "AF_PIPE") (plW "linux")
theorem checkFamily_wrong2 : ¬Law CheckFamilyAt (fun f => hear "hasattr" yes (checkFamily f)) := refutedBy checkFamily_iff (st "AF_UNIX") (plW "win32" no)
/-- AF_UNIX is refused on Windows in each case. -/
theorem checkFamily_wrong3 : ¬Law CheckFamilyAt (fun f => hear "hasattr" no (checkFamily f)) := refutedBy checkFamily_iff (st "AF_UNIX") (plW "win32")
theorem checkFamily_wrong4 : ¬Law CheckFamilyAt (fun f => seeA "platform" (txt "linux") (checkFamily f)) := refutedBy checkFamily_iff (st "AF_PIPE") (plW "win32")
def abW (b : A := no) : World := slW [] [("util.is_abstract_socket_namespace", [b])]
theorem addressType_wrong1 : ¬Law AddressTypeAt (fun a => if a.1 = .str [] then abstractL a.1 else addressType a) := refutedBy addressType_iff (.str [], true) abW
/-- One backslash is enough for a pipe. -/
theorem addressType_wrong2 : ¬Law AddressTypeAt (fun a => match a.1 with | .str (92 :: _) => return st "AF_PIPE" | _ => addressType a) := refutedBy addressType_iff (st "\\x", true) abW
/-- A list is an address of AF_INET. -/
theorem addressType_wrong3 : ¬Law AddressTypeAt (fun a => match kdOf a.1 with | .lst _ => return st "AF_INET" | _ => addressType a) := refutedBy addressType_iff (listV [st "h", .int 1], true) abW
theorem addressType_wrong4 : ¬Law AddressTypeAt (fun a => hear "util.is_abstract_socket_namespace" no (addressType a)) := refutedBy addressType_iff (bytesV [0, 97], true) (abW yes)
/-- A subclass counts as its base. -/
theorem addressType_wrong5 : ¬Law AddressTypeAt (fun a => addressType (a.1, true)) := refutedBy addressType_iff (st "/tmp/s", false) (abW (err "TypeError"))
/-- The whole address is shown, also when it is of a subclass of tuple. -/
theorem addressType_wrong6 : ¬Law AddressTypeAt (fun a => if a.2 = true then addressType a else do if (← is (← fn "util.is_abstract_socket_namespace" [a.1])) = true then return st "AF_UNIX" else do let t ← lift (repA a.1); fail (builtinX "ValueError" [] (cs "address type of " ++ (t ++ cs " unrecognized")))) := refutedBy addressType_iff (V.list [], false) abW
/-- Only the first member of it is shown. -/
theorem addressType_wrong7 : ¬Law AddressTypeAt (fun a => match a.2, kdOf a.1 with | false, .tup (v :: _ :: _) => addressType (V.list [v], false) | _, _ => addressType a) := refutedBy addressType_iff (V.list [st "h", .int 1], false) abW

/-! ### _ConnectionBase: the state -/
def ciA (h : V := .int 7) (r x : Option V := none) : ConnArgs := ⟨me1, h, r, x⟩
theorem connInit_wrong1 : ¬Law ConnInitAt (fun a => connInit { a with readable := some (dflt a.readable (.bool false)) }) := refutedBy connInit_iff ciA w0
/-- The descriptor 0 is refused. -/
theorem connInit_wrong2 : ¬Law ConnInitAt (fun a => connInit { a with handle := if a.handle = .int 0 then .int (-1) else a.handle }) := refutedBy connInit_iff (ciA (.int 0)) w0
theorem connInit_wrong3 : ¬Law ConnInitAt (fun a => connInit { a with readable := none }) := refutedBy connInit_iff (ciA (.int 7) (some (.bool false)) (some (.bool false))) w0
/-- The handle is kept as it came, not as an int. -/
theorem connInit_wrong4 : ¬Law ConnInitAt (fun a => setTo "_handle" a.handle (connInit a)) := refutedBy connInit_iff (ciA (.bool true)) w0
theorem connInit_wrong5 : ¬Law ConnInitAt (fun a => connInit { a with writable := a.readable, readable := a.writable }) := refutedBy connInit_iff (ciA (.int 7) (some (.bool false))) w0
def hW (h : A := int 7) (r : A := yes) (x : A := yes) (e : A := ok) : World := slW [("_handle", h), ("_readable", r), ("_writable", x)] [("_close", [e]), ("close", [e])]
theorem connDel_wrong1 : ¬Law ConnDelAt (fun a => sk "_close" (connDel a)) := refutedBy connDel_iff me1 hW
theorem connDel_wrong2 : ¬Law ConnDelAt (fun a => seeA "_handle" (int 7) (connDel a)) := refutedBy connDel_iff me1 (hW ok)
/-- The descriptor 0 is taken for no handle. -/
theorem connDel_wrong3 : ¬Law ConnDelAt (fun o => do if (← is (← rd o "_handle")) = true then do let _ ← me o "_close"; return .none else return .none) := refutedBy connDel_iff me1 (hW (int 0))
theorem checkClosed_wrong1 : ¬Law CheckClosedAt (fun o => do if (← is (← rd o "_handle")) = true then return .none else fail (osErr "handle is closed")) := refutedBy checkClosed_iff me1 (hW (int 0))
theorem checkClosed_wrong2 : ¬Law CheckClosedAt (fun a => passL "OSError" (checkClosed a)) := refutedBy checkClosed_iff me1 (hW ok)
theorem checkClosed_wrong3 : ¬Law CheckClosedAt (fun o => do if (← rd o "_handle") = .none then fail (osErr "connection is closed") else return .none) := refutedBy checkClosed_iff me1 (hW ok)
theorem checkReadable_wrong1 : ¬Law CheckReadableAt (fun a => asA "_readable" "_writable" (checkReadable a)) := refutedBy checkReadable_iff me1 (hW (r := no))
theorem checkReadable_wrong2 : ¬Law CheckReadableAt (fun a => passL "OSError" (checkReadable a)) := refutedBy checkReadable_iff me1 (hW (r := no))
/-- The text of the other check -/
theorem checkReadable_wrong3 : ¬Law CheckReadableAt (fun o => do if (← is (← rd o "_readable")) = true then return .none else fail (osErr "connection is read-only")) := refutedBy checkReadable_iff me1 (hW (r := no))
theorem checkWritable_wrong1 : ¬Law CheckWritableAt (fun a => asA "_writable" "_readable" (checkWritable a)) := refutedBy checkWritable_iff me1 (hW (x := no))
theorem checkWritable_wrong2 : ¬Law CheckWritableAt (fun a => passL "OSError" (checkWritable a)) := refutedBy checkWritable_iff me1 (hW (x := no))
theorem checkWritable_wrong3 : ¬Law CheckWritableAt (fun o => do if (← is (← rd o "_writable")) = true then return .none else fail (osErr "connection is write-only")) := refutedBy checkWritable_iff me1 (hW (x := no))
/-- A connection that can be written to is closed too. -/
theorem badLength_wrong1 : ¬Law BadLengthAt (fun a => seeA "_writable" no (badLength a)) := refutedBy badLength_iff me1 hW
theorem badLength_wrong2 : ¬Law BadLengthAt (fun a => ns "_readable" (badLength a)) := refutedBy badLength_iff me1 hW
theorem badLength_wrong3 : ¬Law BadLengthAt (fun a => passL "OSError" (badLength a)) := refutedBy badLength_iff me1 (hW (x := no))
theorem badLength_wrong4 : ¬Law BadLengthAt (fun a => sk "close" (badLength a)) := refutedBy badLength_iff me1 (hW (x := no))
theorem closedP_wrong1 : ¬Law ClosedAt (fun o => do if (← is (← rd o "_handle")) = true then return .bool false else return .bool true) := refutedBy closedP_iff me1 (hW (int 0))
theorem closedP_wrong2 : ¬Law ClosedAt (fun o => do if (← rd o "_handle") = .none then return .bool false else return .bool true) := refutedBy closedP_iff me1 hW
theorem closedP_wrong3 : ¬Law ClosedAt (fun o => do let v ← rd o "_handle"; return v) := refutedBy closedP_iff me1 hW
theorem readable_wrong1 : ¬Law (FlagAt "_readable") (fun o => flagP "_writable" o) := refutedBy flagP_iff me1 hW
/-- A bool is made of it. -/
theorem readable_wrong2 : ¬Law (FlagAt "_readable") (fun o => do if (← is (← rd o "_readable")) = true then return .bool true else return .bool false) := refutedBy flagP_iff me1 (hW (r := int 1))
theorem readable_wrong3 : ¬Law (FlagAt "_readable") (fun o => andV (.bool true) (flagP "_readable" o)) := refutedBy flagP_iff me1 (hW (r := no))
theorem writable_wrong1 : ¬Law (FlagAt "_writable") (fun o => flagP "_readable" o) := refutedBy flagP_iff me1 hW
theorem writable_wrong2 : ¬Law (FlagAt "_writable") (fun o => do if (← is (← rd o "_writable")) = true then return .bool true else return .bool false) := refutedBy flagP_iff me1 (hW (x := int 1))
theorem writable_wrong3 : ¬Law (FlagAt "_writable") (fun o => andV (.bool true) (flagP "_writable" o)) := refutedBy flagP_iff me1 (hW (x := no))
theorem filenoM_wrong1 : ¬Law FilenoAt (fun a => sk "_check_closed" (filenoM a)) := refutedBy filenoM_iff me1 hW
theorem filenoM_wrong2 : ¬Law FilenoAt (fun a => andV .none (filenoM a)) := refutedBy filenoM_iff me1 hW
theorem filenoM_wrong3 : ¬Law FilenoAt (fun a => passL "OSError" (filenoM a)) := refutedBy filenoM_iff me1 (slW [] [("_check_closed", [ose])])
/-- After an exception the handle stays: a second close() would close the number of another file. -/
theorem closeC_wrong1 : ¬Law CloseCAt (fun o => do if (← rd o "_handle") = .none then return .none else do let _ ← me o "_close"; let _ ← sets o "_handle" .none; return .none) := refutedBy closeC_iff me1 (hW (e := ose))
theorem closeC_wrong2 : ¬Law CloseCAt (fun a => passL "OSError" (closeC a)) := refutedBy closeC_iff me1 (hW (e := ose))
theorem closeC_wrong3 : ¬Law CloseCAt (fun a => ns "_handle" (closeC a)) := refutedBy closeC_iff me1 hW
theorem closeC_wrong4 : ¬Law CloseCAt (fun a => seeA "_handle" (int 7) (closeC a)) := refutedBy closeC_iff me1 (hW ok)
/-- The descriptor is closed. -/
theorem detachC_wrong1 : ¬Law DetachCAt (fun o => do let _ ← me o "_close"; detachC o) := refutedBy detachC_iff me1 hW
theorem detachC_wrong2 : ¬Law DetachCAt (fun o => do let v ← rd o "_handle"; let _ ← detachC o; return v) := refutedBy detachC_iff me1 hW
theorem detachC_wrong3 : ¬Law DetachCAt (fun a => setTo "_handle" (.int (-1)) (detachC a)) := refutedBy detachC_iff me1 hW

/-! ### _ConnectionBase: sending and receiving -/
def byA (f z : Option V := none) : BytesArgs := ⟨me1, .obj 2, f, z⟩
def meW (item : Int := 1) (nb : Int := 8) : World := slW [("itemsize", int item), ("nbytes", int nb)] [("memoryview", [o 5]), ("cast", [o 6]), ("[]", [o 9]), ("len", [int 8])]
theorem sendBytes_wrong1 : ¬Law SendBytesAt (fun a => sk "_check_writable" (sendBytes a)) := refutedBy sendBytes_iff byA meW
theorem sendBytes_wrong2 : ¬Law SendBytesAt (fun a => sendBytes { a with offset := none }) := refutedBy sendBytes_iff (byA (some (.int 3))) meW
/-- A size 0 is taken for none. -/
theorem sendBytes_wrong3 : ¬Law SendBytesAt (fun a => sendBytes { a with size := if a.size = some (.int 0) then none else a.size }) := refutedBy sendBytes_iff (byA none (some (.int 0))) meW
/-- Items, not bytes, are counted. -/
theorem sendBytes_wrong4 : ¬Law SendBytesAt (fun a => seeA "itemsize" (int 1) (sendBytes a)) := refutedBy sendBytes_iff byA (meW 4)
/-- An offset at the end is refused. -/
theorem sendBytes_wrong5 : ¬Law SendBytesAt (fun a => sendBytes { a with offset := a.offset.map fun v => if v = .int 8 then .int 9 else v }) := refutedBy sendBytes_iff (byA (some (.int 8))) meW
theorem sendBytes_wrong6 : ¬Law SendBytesAt (fun a => sendBytes { a with size := none }) := refutedBy sendBytes_iff (byA (some (.int 3)) (some (.int 6))) meW
theorem sendBytes_wrong7 : ¬Law SendBytesAt (fun a => passL "ValueError" (sendBytes a)) := refutedBy sendBytes_iff (byA (some (.int (-1)))) meW
/-- The slice ends at size. -/
theorem sendBytes_wrong8 : ¬Law SendBytesAt (fun a => argF "[]" (fun l => [l.headD .none, V.list [cls "slice", .int 2, .int 3, .none]]) (sendBytes a)) := refutedBy sendBytes_iff (byA (some (.int 2)) (some (.int 3))) meW
def piW2 (b : A := o 9) : World := slW [] [("_ForkingPickler.dumps", [o 5]), ("_ForkingPickler.loads", [o 6]), ("_recv_bytes", [b]), ("getvalue", [o 7]), ("getbuffer", [o 8])]
theorem sendC_wrong1 : ¬Law SendCAt (fun a => sk "_check_writable" (sendC a)) := refutedBy sendC_iff (me1, .obj 2) piW2
theorem sendC_wrong2 : ¬Law SendCAt (fun a => hear "_ForkingPickler.dumps" (.ok a.2) (sendC a)) := refutedBy sendC_iff (me1, .obj 2) piW2
theorem sendC_wrong3 : ¬Law SendCAt (fun a => passL "TypeError" (sendC a)) := refutedBy sendC_iff (me1, .obj 2) (slW [] [("_ForkingPickler.dumps", [err "TypeError"])])
theorem sendC_wrong4 : ¬Law SendCAt (fun a => do let b ← fn "_ForkingPickler.dumps" [a.2]; let _ ← me a.1 "_check_closed"; let _ ← me a.1 "_check_writable"; let _ ← me a.1 "_send_bytes" [b]; return .none) := refutedBy sendC_iff (me1, .obj 2) piW2
theorem recvBytes_wrong1 : ¬Law RecvBytesAt (fun a => recvBytes (a.1, none)) := refutedBy recvBytes_iff (me1, some (.int 5)) piW2
theorem recvBytes_wrong2 : ¬Law RecvBytesAt (fun a => recvBytes (a.1, if a.2 = some (.int (-1)) then none else a.2)) := refutedBy recvBytes_iff (me1, some (.int (-1))) piW2
/-- What is too long gives None. -/
theorem recvBytes_wrong3 : ¬Law RecvBytesAt (fun a => do let b ← me a.1 "_recv_bytes" [dflt a.2 .none]; if b = .none then return .none else do let v ← me b "getvalue"; return v) := refutedBy recvBytes_iff (me1, some (.int 5)) (piW2 ok)
theorem recvBytes_wrong4 : ¬Law RecvBytesAt (fun a => sk "_check_readable" (recvBytes a)) := refutedBy recvBytes_iff (me1, none) piW2
theorem recvBytes_wrong5 : ¬Law RecvBytesAt (fun a => asA "getvalue" "getbuffer" (recvBytes a)) := refutedBy recvBytes_iff (me1, none) piW2
def riA (f : Option V := none) : V × V × Option V := (me1, .obj 2, f)
/-- Two bytes for each item, 8 items; z bytes come. -/
def riW (z : Int := 4) (item : Int := 2) : World := slW [("itemsize", int item)] [("memoryview", [o 5]), ("len", [int 8]), ("_recv_bytes", [o 7]), ("tell", [int z]), ("getvalue", [.ok (bytesV [97])]), ("[]", [o 9])]
theorem recvInto_wrong1 : ¬Law RecvIntoAt (fun a => recvInto (a.1, a.2.1, none)) := refutedBy recvInto_iff (riA (some (.int 2))) riW
/-- A message that is too long is cut. -/
theorem recvInto_wrong2 : ¬Law RecvIntoAt (fun a => passL "BufferTooShort" (recvInto a)) := refutedBy recvInto_iff riA (riW 17)
/-- The number of the items is given. -/
theorem recvInto_wrong3 : ¬Law RecvIntoAt (fun a => andV (.int 2) (recvInto a)) := refutedBy recvInto_iff riA riW
/-- The offset is counted in items. -/
theorem recvInto_wrong4 : ¬Law RecvIntoAt (fun a => argF "[]" (fun l => [l.headD .none, V.list [cls "slice", .int 2, .int 6, .none]]) (recvInto a)) := refutedBy recvInto_iff (riA (some (.int 2))) riW
/-- The message is not read from its beginning. -/
theorem recvInto_wrong5 : ¬Law RecvIntoAt (fun a => sk "seek" (recvInto a)) := refutedBy recvInto_iff riA riW
/-- The bytes of the buffer are its items. -/
theorem recvInto_wrong6 : ¬Law RecvIntoAt (fun a => seeA "itemsize" (int 1) (recvInto a)) := refutedBy recvInto_iff riA (riW 12)
/-- The memoryview is not given back, so a bytearray could not change its size. -/
theorem recvInto_wrong7 : ¬Law RecvIntoAt (fun a => sk "with end" (recvInto a)) := refutedBy recvInto_iff riA riW
theorem recvInto_wrong8 : ¬Law RecvIntoAt (fun a => recvInto (a.1, a.2.1, a.2.2.map fun v => if v = .int 16 then .int 17 else v)) := refutedBy recvInto_iff (riA (some (.int 16))) (riW 0)
/-- A float is cut to an int, where m[...] is to refuse it. -/
theorem recvInto_wrong9 : ¬Law RecvIntoAt (fun a => recvInto (a.1, a.2.1, a.2.2.map fun v => match fltOf v with | some x => .int x.truncInt | none => v)) := refutedBy recvInto_iff (riA (some (fltV (F64.ofInt 2)))) riW
/-- A float is refused before the message is read. -/
theorem recvInto_wrong10 : ¬Law RecvIntoAt (fun a => match a.2.2.bind fltOf with | some _ => fail (typeX (cs "slice indices must be integers or have an __index__ method")) | none => recvInto a) := refutedBy recvInto_iff (riA (some (fltV (F64.ofInt 2)))) riW
theorem recvC_wrong1 : ¬Law RecvCAt (fun a => sk "_check_readable" (recvC a)) := refutedBy recvC_iff me1 piW2
theorem recvC_wrong2 : ¬Law RecvCAt (fun a => sk "_ForkingPickler.loads" (andV (.obj 8) (recvC a))) := refutedBy recvC_iff me1 piW2
theorem recvC_wrong3 : ¬Law RecvCAt (fun a => passL "EOFError" (recvC a)) := refutedBy recvC_iff me1 (piW2 (err "EOFError"))
theorem recvC_wrong4 : ¬Law RecvCAt (fun a => asA "getbuffer" "getvalue" (recvC a)) := refutedBy recvC_iff me1 piW2
/-- Without a time limit it waits for ever. -/
theorem pollC_wrong1 : ¬Law PollCAt (fun a => pollC (a.1, some (dflt a.2 .none))) := refutedBy pollC_iff (me1, none) piW2
theorem pollC_wrong2 : ¬Law PollCAt (fun a => pollC (a.1, none)) := refutedBy pollC_iff (me1, some (.int 5)) piW2
theorem pollC_wrong3 : ¬Law PollCAt (fun a => sk "_check_readable" (pollC a)) := refutedBy pollC_iff (me1, none) piW2
theorem pollC_wrong4 : ¬Law PollCAt (fun a => andV (.bool true) (pollC a)) := refutedBy pollC_iff (me1, none) piW2
theorem enterC_wrong1 : ¬Law EnterCAt (fun _ => return .none) := refutedBy enterC_iff me1 w0
theorem enterC_wrong2 : ¬Law EnterCAt (fun o => do let _ ← me o "_check_closed"; return o) := refutedBy enterC_iff me1 w0
theorem enterC_wrong3 : ¬Law EnterCAt (fun o => do let v ← rd o "_handle"; return v) := refutedBy enterC_iff me1 w0
def exA : V × V × V × V := (me1, .obj 2, .obj 3, .obj 4)
theorem exitC_wrong1 : ¬Law ExitCAt (fun a => sk "close" (exitC a)) := refutedBy exitC_iff exA w0
/-- The exception is swallowed. -/
theorem exitC_wrong2 : ¬Law ExitCAt (fun a => andV (.bool true) (exitC a)) := refutedBy exitC_iff exA w0
/-- It is closed only after an exception. -/
theorem exitC_wrong3 : ¬Law ExitCAt (fun a => if a.2.1 = .none then return .none else exitC a) := refutedBy exitC_iff (me1, .none, .none, .none) w0
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
