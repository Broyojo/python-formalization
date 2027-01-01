import PyLean.TextLibs.Aio.WrongTrSock
import PyLean.TextLibs.Aio.StagEntries

/-! Lib/asyncio/trsock.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def TsAsksHere : Prop := Law TsInit tsInit ∧ Law (TsRead "family") (tsRead "family") ∧ Law (TsRead "type") (tsRead "type") ∧ Law (TsRead "proto") (tsRead "proto") ∧ Law (TsAsk "fileno") (tsAsk "fileno") ∧ Law (TsAsk "dup") (tsAsk "dup") ∧ Law (TsAsk "get_inheritable") (tsAsk "get_inheritable") ∧ Law (TsAsk "getpeername") (tsAsk "getpeername") ∧ Law (TsAsk "getsockname") (tsAsk "getsockname") ∧ Law (TsAsk "getsockbyname") (tsAsk "getsockbyname") ∧ Law TsShut tsShut ∧ Law TsGetOpt tsGetOpt ∧ Law TsSetOpt tsSetOpt
theorem tsAsksHere : TsAsksHere := ⟨law tsInit_iff, fun _ _ _ _ => tsRead_iff, fun _ _ _ _ => tsRead_iff, fun _ _ _ _ => tsRead_iff, fun _ _ _ _ => tsAsk_iff, fun _ _ _ _ => tsAsk_iff, fun _ _ _ _ => tsAsk_iff, fun _ _ _ _ => tsAsk_iff, fun _ _ _ _ => tsAsk_iff, fun _ _ _ _ => tsAsk_iff, law tsShut_iff, law tsGetOpt_iff, law tsSetOpt_iff⟩
def TsFixedHere : Prop := Law TsState tsState ∧ Law TsSetTime tsSetTime ∧ Law TsGetTime tsGetTime ∧ Law TsBlock tsBlock
theorem tsFixedHere : TsFixedHere := ⟨law tsState_iff, law tsSetTime_iff, law tsGetTime_iff, law tsBlock_iff⟩
def TsReprHere : Prop := Law TsRepr tsRepr
theorem tsReprHere : TsReprHere := law tsRepr_iff

def aioTrSockFrame : String := " Limits that all entries of this file share: self and the socket are objects of the outside, whose attributes and methods may give or raise anything, each time that they are read; a value that is no object has the attributes of its type only. What a body reads of self, or calls on self, is asked of self, for a subclass may have its own. An IntEnum member (AddressFamily, SocketKind) counts as its number, which is also its str() and its format()."
def aioTrSockTest : String := " Difftest: difftest/textlibs_aiostag.py (the cases trs...): the real function runs with self (an instance of a subclass) and its arguments as objects that write down each call and give or raise something made at random. No socket is opened. The model gets the same answers and must make the same calls and give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def aioTrSockEntries : List Entry := [
  { id := "aiotrsock-asks", pyFile := "Lib/asyncio/trsock.py", pyFns := ["TransportSocket.__init__", "TransportSocket.family", "TransportSocket.type", "TransportSocket.proto", "TransportSocket.fileno", "TransportSocket.dup", "TransportSocket.get_inheritable", "TransportSocket.getpeername", "TransportSocket.getsockname", "TransportSocket.getsockbyname", "TransportSocket.shutdown", "TransportSocket.getsockopt", "TransportSocket.setsockopt"]
    statement := "What a TransportSocket passes on to its socket. TransportSocket(sock) stores sock itself as _sock. The properties family, type and proto give self._sock.family, .type and .proto; fileno(), dup(), get_inheritable(), getpeername(), getsockname() and getsockbyname() give the answer of self._sock.NAME(), called without arguments, itself (so dup() gives the plain duplicate, no TransportSocket; and getsockbyname() is an AttributeError for a real socket, which has no such method); getsockopt(*args, **kwargs) gives that of self._sock.getsockopt(*args, **kwargs). shutdown(how) and setsockopt(*args, **kwargs) call the method of the socket with these arguments and give None, whatever it gives. _sock is read anew each time, and an exception of the socket goes on."
    source := "Lib/asyncio/trsock.py:15-28, 56-83", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TsAsksHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.tsAsksHere
    notes := "Aio/TrSock.lean. tsRead and tsAsk take the name as an argument, and each name has its own conjunct and its own wrong functions. Wrong functions refuted (Aio/WrongTrSock.lean): tsInit_wrong1 to 3, tsRead_wrong1 to 12, tsAsk_wrong1 to 24, tsShut_wrong1 to 4, tsGetOpt_wrong1 to 4, tsSetOpt_wrong1 to 4." ++ utFrame ++ whFrame ++ aioTrSockFrame ++ aioTrSockTest },
  { id := "aiotrsock-fixed", pyFile := "Lib/asyncio/trsock.py", pyFns := ["TransportSocket.__getstate__", "TransportSocket.settimeout", "TransportSocket.gettimeout", "TransportSocket.setblocking"]
    statement := "None of these asks the socket. __getstate__() raises TypeError('Cannot serialize asyncio.TransportSocket object') and gettimeout() gives the int 0: the two bodies are constant, self is not looked at, and nothing changes. settimeout(value) gives None when `value == 0` is true (0, 0.0, -0.0, False, or an object that says so), else it raises ValueError('settimeout(): only 0 timeout is allowed on transport sockets'), for None and a NaN too. setblocking(flag) gives None when flag is not true (None, 0 and an empty text too), else ValueError('setblocking(): transport sockets cannot be blocking')."
    source := "Lib/asyncio/trsock.py:53-54, 85-98", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TsFixedHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.tsFixedHere
    notes := "Aio/TrSock.lean. Wrong functions refuted (Aio/WrongTrSock.lean): tsState_wrong1 to 3, tsSetTime_wrong1 to 5, tsGetTime_wrong1 to 3, tsBlock_wrong1 to 4." ++ utFrame ++ whFrame ++ aioTrSockFrame ++ aioTrSockTest },
  { id := "aiotrsock-repr", pyFile := "Lib/asyncio/trsock.py", pyFns := ["TransportSocket.__repr__"]
    statement := "repr(): '<asyncio.TransportSocket fd=F, family=A, type=T, proto=P', with format() of self.fileno(), str() of self.family, str() of self.type and format() of self.proto, asked in this order. self.fileno() is asked a second time, and when this is not equal to -1, ', laddr=ADDRESS' follows with format() of self.getsockname() when that is true, and then ', raddr=ADDRESS' with self.getpeername() in the same way; then '>'. An OSError of getsockname(), or of the truth or the format() of its answer, leaves only that part out, and the same holds for getpeername(); any other exception goes on, and so does an OSError of all that stands before. An address that is '', None or () is left out."
    source := "Lib/asyncio/trsock.py:30-51", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.TsReprHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.tsReprHere
    notes := "Aio/TrSock.lean. Wrong functions refuted (Aio/WrongTrSock.lean): tsRepr_wrong1 to 9." ++ utFrame ++ whFrame ++ aioTrSockFrame ++ aioTrSockTest }
]
end PyLean.TextLibs
