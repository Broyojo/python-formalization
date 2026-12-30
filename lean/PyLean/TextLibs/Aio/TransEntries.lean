import PyLean.TextLibs.Aio.WrongTrans
import PyLean.TextLibs.Cn.Entries

/-! Lib/asyncio/transports.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def StubsHere : Prop := Law (NotImplAt (α := V)) isClosing ∧
  Law (NotImplAt (α := V)) closeT ∧
  Law (NotImplAt (α := V × V)) setProtocol ∧
  Law (NotImplAt (α := V)) getProtocol ∧
  Law (NotImplAt (α := V)) isReading ∧
  Law (NotImplAt (α := V)) pauseReading ∧
  Law (NotImplAt (α := V)) resumeReading ∧
  Law (NotImplAt (α := V × Option V × Option V)) setLimitsW ∧
  Law (NotImplAt (α := V)) bufferSizeW ∧
  Law (NotImplAt (α := V)) getLimitsW ∧
  Law (NotImplAt (α := V × V)) writeW ∧
  Law (NotImplAt (α := V)) writeEof ∧
  Law (NotImplAt (α := V)) canWriteEof ∧
  Law (NotImplAt (α := V)) abortW ∧
  Law (NotImplAt (α := V × V × Option V)) sendtoD ∧
  Law (NotImplAt (α := V)) abortD ∧
  Law (NotImplAt (α := V)) getPid ∧
  Law (NotImplAt (α := V)) getReturncode ∧
  Law (NotImplAt (α := V × V)) getPipe ∧
  Law (NotImplAt (α := V × V)) sendSignal ∧
  Law (NotImplAt (α := V)) terminateS ∧
  Law (NotImplAt (α := V)) killS ∧
  Law (NotImplAt (α := V)) bufferSizeF
theorem stubsHere : StubsHere := by unfold StubsHere; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ _ _ _ => gives_raise
def BaseHere : Prop := Law TransInitAt transInit ∧
  Law GetExtraAt getExtra ∧
  Law WriteLinesAt writeLines
theorem baseHere : BaseHere := ⟨law transInit_iff, law getExtra_iff, law writeLines_iff⟩
def FlowHere : Prop := Law FlowInitAt flowInit ∧
  Law PauseMaybeAt pauseMaybe ∧
  Law ResumeMaybeAt resumeMaybe ∧
  Law GetLimitsAt getLimits ∧
  Law SetLimitsAt setLimits ∧
  Law SetLimitsFAt setLimitsF
theorem flowHere : FlowHere := ⟨law flowInit_iff, law pauseMaybe_iff, law resumeMaybe_iff, law getLimits_iff, law setLimits_iff, law setLimitsF_iff⟩
def aioTransFrame : String := " Limits that all entries of this file share: self, the loop and the protocol are objects of the outside, whose attributes and methods may give or raise anything, each time that they are read. A method that a body calls on self is asked of self, for a subclass has its own. The assert statement is that of an interpreter without -O. A call that is made in an except clause has the handled exception, by class and text, in the log (sys.exception()); an attribute that is read there has it not. A dict or list that a body makes is a new object. An iterator is asked for its members one after the other and not for its __len__() or __length_hint__(). An object is asked for its operators: one on the left of *, //, <= or >=, and one on the right by the operation that Python then takes (__rmul__, or the comparison turned round). The repr() of a float is asked of the outside. A tuple compared with a tuple, a list with a list, and two of bytes and bytearray are left out where both are given: high and low that a caller gives, and `size <= mark`; the answer is NOT THE SHAPE there. A __buffer__() that gives no bytes is NOT THE SHAPE too. The sign of the nan that `inf // 4` gives is left out."
def aioTransTest : String := " Difftest: difftest/textlibs_aiotransports.py, 100% on seeds 130011 to 130014 with 100000 cases each: the real function runs with self and its arguments as objects that write down each call and give or raise something made at random; self is an instance of a subclass of _FlowControlMixin. There is no event loop and no socket. The model gets the same answers and must make the same calls and give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def aioTransEntries : List Entry := [
  { id := "aiotrans-stubs", pyFile := "Lib/asyncio/transports.py", pyFns := ["BaseTransport.is_closing", "BaseTransport.close", "BaseTransport.set_protocol", "BaseTransport.get_protocol", "ReadTransport.is_reading", "ReadTransport.pause_reading", "ReadTransport.resume_reading", "WriteTransport.set_write_buffer_limits", "WriteTransport.get_write_buffer_size", "WriteTransport.get_write_buffer_limits", "WriteTransport.write", "WriteTransport.write_eof", "WriteTransport.can_write_eof", "WriteTransport.abort", "DatagramTransport.sendto", "DatagramTransport.abort", "SubprocessTransport.get_pid", "SubprocessTransport.get_returncode", "SubprocessTransport.get_pipe_transport", "SubprocessTransport.send_signal", "SubprocessTransport.terminate", "SubprocessTransport.kill", "_FlowControlMixin.get_write_buffer_size"]
    statement := "The body of each of these 23 methods is `raise NotImplementedError`, a constant body: for all arguments the call is a NotImplementedError without a text. The arguments are not looked at, nothing is asked of self or of another object, and no state changes. high and low of set_write_buffer_limits() and addr of sendto() may be left out."
    source := "Lib/asyncio/transports.py:23-250, 336-337", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.StubsHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.stubsHere
    notes := "Aio/Trans.lean. The body is constant; the entry has a conjunct for each method, with the arguments that it has. Wrong functions refuted (Aio/WrongTrans.lean): stub_wrong1 to 5 (None, a text, NotImplemented as an answer, an argument that is looked at, a TypeError for the short call)." ++ aioTransFrame ++ aioTransTest },
  { id := "aiotrans-base", pyFile := "Lib/asyncio/transports.py", pyFns := ["BaseTransport.__init__", "BaseTransport.get_extra_info", "WriteTransport.writelines"]
    statement := "BaseTransport(extra=None): self._extra is extra itself, or a new empty dict when it is None or left out; only None is replaced. get_extra_info(name, default=None): self._extra is read; of a dict the value of the key that is the same as name (1, 1.0 and True are one key), or default; a name that has no hash is a TypeError \"cannot use '...' as a dict key (unhashable type: '...')\"; an object is asked for get and called with (name, default); another value has no get, an AttributeError. writelines(list_of_data): the bytes of all members of list_of_data, one after the other and with nothing between them, are one bytes object, with which self.write is called once, also when there are none; None is given. What cannot be iterated is a TypeError 'can only join an iterable', and so is a TypeError that iter() raises; another exception of iter() and each one of a member goes on. All members are fetched first. Then each, in order, has to be bytes, a bytearray or an object that gives a buffer: for the first that is none, and for each exception of __buffer__(), the error is a TypeError 'sequence item I: expected a bytes-like object, NAME found' with the name of its type cut to 80 bytes, and nothing is written."
    source := "Lib/asyncio/transports.py:14-21, 116-123; Objects/stringlib/join.h", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.BaseHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.baseHere
    notes := "Aio/Trans.lean. A key or a name of a class with an __eq__ or __hash__ of its own is outside, and so is a list that a __buffer__() changes while it is joined. The name of the type of an object is a parameter of the law. Wrong functions refuted (Aio/WrongTrans.lean): transInit_wrong1 to 4, getExtra_wrong1 to 6, writeLines_wrong1 to 6." ++ utFrame ++ whFrame ++ aioTransFrame ++ aioTransTest },
  { id := "aiotrans-flow", pyFile := "Lib/asyncio/transports.py", pyFns := ["_FlowControlMixin.__init__", "_FlowControlMixin._maybe_pause_protocol", "_FlowControlMixin._maybe_resume_protocol", "_FlowControlMixin.get_write_buffer_limits", "_FlowControlMixin._set_write_buffer_limits", "_FlowControlMixin.set_write_buffer_limits"]
    statement := "_FlowControlMixin(extra=None, loop=None): what BaseTransport.__init__(extra) does; then an AssertionError when loop is None; self._loop = loop, self._protocol_paused = False, self._set_write_buffer_limits(). _maybe_pause_protocol(): nothing when self.get_write_buffer_size() <= self._high_water, or when self._protocol_paused is true; else self._protocol_paused = True, and then self._protocol.pause_writing(). _maybe_resume_protocol(): only when self._protocol_paused is true and self.get_write_buffer_size() <= self._low_water: self._protocol_paused = False, and then self._protocol.resume_writing(). In both a SystemExit or KeyboardInterrupt of the call goes on; for any other exception self._loop.call_exception_handler is called, while the exception is handled, with one new dict: message ('protocol.pause_writing() failed' or 'protocol.resume_writing() failed'), exception, transport (self) and protocol (self._protocol, read once more); the state that was set stays. All give None. get_write_buffer_limits(): the tuple (self._low_water, self._high_water), read in this order. _set_write_buffer_limits(high=None, low=None): without both high is 65536; with low alone high is 4 * low; without low it is high // 4, rounded down. Unless high >= low and low >= 0 (the second is not asked when the first is false) a ValueError 'high (H) must be >= low (L) must be >= 0' with the repr() of both, and nothing is set; else self._high_water = high and then self._low_water = low. A value that has no such operator is a TypeError with the text of Python; numbers, floats and texts are computed. A tuple, a list, bytes or a bytearray as low alone is repeated four times, is not above that, and is then refused by low >= 0: a TypeError \"'>=' not supported between instances of 'tuple' and 'int'\". set_write_buffer_limits(high=None, low=None): self._set_write_buffer_limits(high=high, low=low), then self._maybe_pause_protocol(); None."
    source := "Lib/asyncio/transports.py:272-334; Objects/tupleobject.c:737-788; Objects/listobject.c:3458-3519", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.FlowHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.flowHere
    notes := "Aio/Trans.lean. super().__init__() is taken for that of BaseTransport, which it is for each class of asyncio. LimitsEnd is the test and the two assignments, LimitsLow what comes before when low is None. Wrong functions refuted (Aio/WrongTrans.lean): flowInit_wrong1 to 5, pauseMaybe_wrong1 to 8, resumeMaybe_wrong1 to 6, getLimits_wrong1 to 3, setLimits_wrong1 to 10, setLimitsF_wrong1 to 4." ++ utFrame ++ whFrame ++ aioTransFrame ++ aioTransTest }
]
end PyLean.TextLibs
