import PyLean.TextLibs.Aio.WrongEvents
import PyLean.TextLibs.Aio.TransEntries

/-! Lib/asyncio/events.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
/-- The law for each function of the table, and what the table is -/
def EvStubsHere : Prop := (∀ f ∈ stubTable, Law (StubAt f) (stub f)) ∧ stubTable = [
  ⟨"AbstractServer.close", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.close_clients", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.abort_clients", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.get_loop", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.is_serving", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.start_serving", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.serve_forever", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractServer.wait_closed", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.run_forever", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.run_until_complete", false, ["self", "future"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.stop", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.is_running", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.is_closed", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.close", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.shutdown_asyncgens", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.shutdown_default_executor", true, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop._timer_handle_cancelled", false, ["self", "handle"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.call_later", false, ["self", "delay", "callback"], 3, true, ["context"], false⟩,
  ⟨"AbstractEventLoop.call_at", false, ["self", "when", "callback"], 3, true, ["context"], false⟩,
  ⟨"AbstractEventLoop.time", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.create_future", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.create_task", false, ["self", "coro"], 2, false, [], true⟩,
  ⟨"AbstractEventLoop.call_soon_threadsafe", false, ["self", "callback"], 2, true, ["context"], false⟩,
  ⟨"AbstractEventLoop.run_in_executor", false, ["self", "executor", "func"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.set_default_executor", false, ["self", "executor"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.getaddrinfo", true, ["self", "host", "port"], 3, false, ["family", "type", "proto", "flags"], false⟩,
  ⟨"AbstractEventLoop.getnameinfo", true, ["self", "sockaddr", "flags"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.create_connection", true, ["self", "protocol_factory", "host", "port"], 2, false, ["ssl", "family", "proto", "flags", "sock", "local_addr", "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout", "happy_eyeballs_delay", "interleave"], false⟩,
  ⟨"AbstractEventLoop.create_server", true, ["self", "protocol_factory", "host", "port"], 2, false, ["family", "flags", "sock", "backlog", "ssl", "reuse_address", "reuse_port", "keep_alive", "ssl_handshake_timeout", "ssl_shutdown_timeout", "start_serving"], false⟩,
  ⟨"AbstractEventLoop.sendfile", true, ["self", "transport", "file", "offset", "count"], 3, false, ["fallback"], false⟩,
  ⟨"AbstractEventLoop.start_tls", true, ["self", "transport", "protocol", "sslcontext"], 4, false, ["server_side", "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout"], false⟩,
  ⟨"AbstractEventLoop.create_unix_connection", true, ["self", "protocol_factory", "path"], 2, false, ["ssl", "sock", "server_hostname", "ssl_handshake_timeout", "ssl_shutdown_timeout"], false⟩,
  ⟨"AbstractEventLoop.create_unix_server", true, ["self", "protocol_factory", "path"], 2, false, ["sock", "backlog", "ssl", "ssl_handshake_timeout", "ssl_shutdown_timeout", "start_serving"], false⟩,
  ⟨"AbstractEventLoop.connect_accepted_socket", true, ["self", "protocol_factory", "sock"], 3, false, ["ssl", "ssl_handshake_timeout", "ssl_shutdown_timeout"], false⟩,
  ⟨"AbstractEventLoop.create_datagram_endpoint", true, ["self", "protocol_factory", "local_addr", "remote_addr"], 2, false, ["family", "proto", "flags", "reuse_address", "reuse_port", "allow_broadcast", "sock"], false⟩,
  ⟨"AbstractEventLoop.connect_read_pipe", true, ["self", "protocol_factory", "pipe"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.connect_write_pipe", true, ["self", "protocol_factory", "pipe"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.subprocess_shell", true, ["self", "protocol_factory", "cmd"], 3, false, ["stdin", "stdout", "stderr"], true⟩,
  ⟨"AbstractEventLoop.subprocess_exec", true, ["self", "protocol_factory"], 2, true, ["stdin", "stdout", "stderr"], true⟩,
  ⟨"AbstractEventLoop.add_reader", false, ["self", "fd", "callback"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.remove_reader", false, ["self", "fd"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.add_writer", false, ["self", "fd", "callback"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.remove_writer", false, ["self", "fd"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recv", true, ["self", "sock", "nbytes"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recv_into", true, ["self", "sock", "buf"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recvfrom", true, ["self", "sock", "bufsize"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_recvfrom_into", true, ["self", "sock", "buf", "nbytes"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_sendall", true, ["self", "sock", "data"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_sendto", true, ["self", "sock", "data", "address"], 4, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_connect", true, ["self", "sock", "address"], 3, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_accept", true, ["self", "sock"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.sock_sendfile", true, ["self", "sock", "file", "offset", "count"], 3, false, ["fallback"], false⟩,
  ⟨"AbstractEventLoop.add_signal_handler", false, ["self", "sig", "callback"], 3, true, [], false⟩,
  ⟨"AbstractEventLoop.remove_signal_handler", false, ["self", "sig"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.set_task_factory", false, ["self", "factory"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.get_task_factory", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.get_exception_handler", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.set_exception_handler", false, ["self", "handler"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.default_exception_handler", false, ["self", "context"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.call_exception_handler", false, ["self", "context"], 2, false, [], false⟩,
  ⟨"AbstractEventLoop.get_debug", false, ["self"], 1, false, [], false⟩,
  ⟨"AbstractEventLoop.set_debug", false, ["self", "enabled"], 2, false, [], false⟩,
  ⟨"_AbstractEventLoopPolicy.get_event_loop", false, ["self"], 1, false, [], false⟩,
  ⟨"_AbstractEventLoopPolicy.set_event_loop", false, ["self", "loop"], 2, false, [], false⟩,
  ⟨"_AbstractEventLoopPolicy.new_event_loop", false, ["self"], 1, false, [], false⟩]
theorem evStubsHere : EvStubsHere := ⟨fun _ _ => law stub_iff, rfl⟩
def EvServerHere : Prop := Law EnterSAt enterS ∧
  Law ExitSAt exitS ∧
  Law CallSoonAt callSoon
theorem evServerHere : EvServerHere := ⟨law enterS_iff, law exitS_iff, law callSoon_iff⟩
def EvPolicyHere : Prop := Law PolicyInitAt policyInit ∧
  Law PolicyGetAt policyGet ∧
  Law PolicySetAt policySet ∧
  Law PolicyNewAt policyNew ∧
  Law InitPolicyAt initPolicy ∧
  Law GetPolicyAt getPolicy ∧
  Law GetPolicyOldAt getPolicyOld ∧
  Law SetPolicyAt setPolicy ∧
  Law SetPolicyOldAt setPolicyOld
theorem evPolicyHere : EvPolicyHere := ⟨law policyInit_iff, law policyGet_iff, law policySet_iff, law policyNew_iff, law initPolicy_iff, law getPolicy_iff, law getPolicyOld_iff, law setPolicy_iff, law setPolicyOld_iff⟩
def EvLoopHere : Prop := Law RunningLoopAt runningLoop ∧
  Law GetRunningAt getRunning ∧
  Law SetRunningAt setRunning ∧
  Law GetLoopAt getLoop ∧
  Law SetLoopAt setLoop ∧
  Law NewLoopAt newLoop ∧
  Law OnForkAt onFork
theorem evLoopHere : EvLoopHere := ⟨law runningLoop_iff, law getRunning_iff, law setRunning_iff, law getLoop_iff, law setLoop_iff, law newLoop_iff, law onFork_iff⟩
def EvHandleHere : Prop := Law HandleInitAt handleInit ∧
  Law HandleInfoAt handleInfo ∧
  Law HandleReprAt handleRepr ∧
  Law (ReadOfAt "_context") (readOf "_context") ∧
  Law HandleCancelAt handleCancel ∧
  Law (ReadOfAt "_cancelled") (readOf "_cancelled") ∧
  Law HandleRunAt handleRun
theorem evHandleHere : EvHandleHere := ⟨law handleInit_iff, law handleInfo_iff, law handleRepr_iff, law readOf_iff, law handleCancel_iff, law readOf_iff, law handleRun_iff⟩
def EvSafeHere : Prop := Law SafeInitHAt safeInitH ∧
  Law (LockedAt HandleCancelAt) (lockedH handleCancel) ∧
  Law (LockedAt (ReadOfAt "_cancelled")) (lockedH (readOf "_cancelled")) ∧
  Law (LockedAt RunLocked) (lockedH runLocked)
theorem evSafeHere : EvSafeHere := ⟨law safeInitH_iff, law (locked_iff handleCancel_iff), law (locked_iff readOf_iff), law (locked_iff runLocked_iff)⟩
def EvTimerHere : Prop := Law TimerInitAt timerInit ∧
  Law TimerInfoAt timerInfo ∧
  Law TimerHashAt timerHash ∧
  Law (TimerOrdAt false) (timerOrd false) ∧
  Law (TimerOrdEqAt false) (timerOrdEq false) ∧
  Law (TimerOrdAt true) (timerOrd true) ∧
  Law (TimerOrdEqAt true) (timerOrdEq true) ∧
  Law TimerEqAt timerEq ∧
  Law TimerCancelAt timerCancel ∧
  Law (ReadOfAt "_when") (readOf "_when")
theorem evTimerHere : EvTimerHere := ⟨law timerInit_iff, law timerInfo_iff, law timerHash_iff, law timerOrd_iff, law timerOrdEq_iff, law timerOrd_iff, law timerOrdEq_iff, law timerEq_iff, law timerCancel_iff, law readOf_iff⟩
def aioEventsFrame : String := " Limits that all entries of this file share: self, the loop, the context, the policy, the lock and the module of the default policy are objects of the outside, whose attributes and methods may give or raise anything, each time that they are read; a value that is no object has the attributes of its type only. A method that a body calls on self is asked of self, for a subclass has its own; super() is Handle, whose bodies are run on the same self. isinstance(), type(), hash() of a value that has a hash, repr() and the names that a body takes from other modules (contextvars, threading, os, signal, sys, warnings, format_helpers) are calls of the outside with their arguments. A name of the module itself that a body calls is one too: _get_running_loop is the C function when it is there. A call that is made in an except clause has the handled exception, by class and text, in the log (sys.exception()); an attribute that is read there has it not. `await v` for an object v is one call of the outside, which ends with a value or an exception that is no StopIteration, a CancelledError among them; what happens in the loop while it waits is a change of attributes in that call. A dict or list that a body makes is a new object. An iterator is asked for its members one after the other and not for its __len__() or __length_hint__(). Compared are numbers, floats, texts, None, bytes and tuples; an object is asked for its operator, the one on the left first, and the one on the right for the operation turned round. A list or dict as a time or an argument of a handle is an object, known by identity, when it is compared with another one; two such values that are no objects are NOT THE SHAPE, and so are two tuples, two lists or two of bytes and bytearray under < and >. Two nans with the same bits are one object. _source_traceback is None or another false value, an object with [] and del [] (the StackSummary of a debug run), or a tuple; a list with members, a dict and a bytearray by value are NOT THE SHAPE for `del`. _running_loop.loop_pid is a tuple, a list, a text or a value without members, no iterable of a class of its own. The members that self._repr_info() gives are texts of str itself or values that are no object: an object among them is NOT THE SHAPE for the join of __repr__(). The import of the default policy is written down with the name of the module and the class; that it is relative (one dot) is said in English and tested, not in the law."
def aioEventsTest : String := " Difftest: difftest/textlibs_aioevents.py, 100% on seeds 130021 to 130024 with 100000 cases each: the real function, in its Python version, runs with self (an instance of a subclass) and its arguments as objects that write down each call and give or raise something made at random. There is no event loop, no lock, no thread and no fork. The model gets the same answers and must make the same calls and give the same outcome."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def aioEventsEntries : List Entry := [
  { id := "aioev-stubs", pyFile := "Lib/asyncio/events.py", pyFns := ["AbstractServer.close", "AbstractServer.close_clients", "AbstractServer.abort_clients", "AbstractServer.get_loop", "AbstractServer.is_serving", "AbstractServer.start_serving", "AbstractServer.serve_forever", "AbstractServer.wait_closed", "AbstractEventLoop.run_forever", "AbstractEventLoop.run_until_complete", "AbstractEventLoop.stop", "AbstractEventLoop.is_running", "AbstractEventLoop.is_closed", "AbstractEventLoop.close", "AbstractEventLoop.shutdown_asyncgens", "AbstractEventLoop.shutdown_default_executor", "AbstractEventLoop._timer_handle_cancelled", "AbstractEventLoop.call_later", "AbstractEventLoop.call_at", "AbstractEventLoop.time", "AbstractEventLoop.create_future", "AbstractEventLoop.create_task", "AbstractEventLoop.call_soon_threadsafe", "AbstractEventLoop.run_in_executor", "AbstractEventLoop.set_default_executor", "AbstractEventLoop.getaddrinfo", "AbstractEventLoop.getnameinfo", "AbstractEventLoop.create_connection", "AbstractEventLoop.create_server", "AbstractEventLoop.sendfile", "AbstractEventLoop.start_tls", "AbstractEventLoop.create_unix_connection", "AbstractEventLoop.create_unix_server", "AbstractEventLoop.connect_accepted_socket", "AbstractEventLoop.create_datagram_endpoint", "AbstractEventLoop.connect_read_pipe", "AbstractEventLoop.connect_write_pipe", "AbstractEventLoop.subprocess_shell", "AbstractEventLoop.subprocess_exec", "AbstractEventLoop.add_reader", "AbstractEventLoop.remove_reader", "AbstractEventLoop.add_writer", "AbstractEventLoop.remove_writer", "AbstractEventLoop.sock_recv", "AbstractEventLoop.sock_recv_into", "AbstractEventLoop.sock_recvfrom", "AbstractEventLoop.sock_recvfrom_into", "AbstractEventLoop.sock_sendall", "AbstractEventLoop.sock_sendto", "AbstractEventLoop.sock_connect", "AbstractEventLoop.sock_accept", "AbstractEventLoop.sock_sendfile", "AbstractEventLoop.add_signal_handler", "AbstractEventLoop.remove_signal_handler", "AbstractEventLoop.set_task_factory", "AbstractEventLoop.get_task_factory", "AbstractEventLoop.get_exception_handler", "AbstractEventLoop.set_exception_handler", "AbstractEventLoop.default_exception_handler", "AbstractEventLoop.call_exception_handler", "AbstractEventLoop.get_debug", "AbstractEventLoop.set_debug", "_AbstractEventLoopPolicy.get_event_loop", "_AbstractEventLoopPolicy.set_event_loop", "_AbstractEventLoopPolicy.new_event_loop"]
    statement := "The body of each of these 65 methods is `raise NotImplementedError`, a constant body. For all arguments that its parameters take (by place or by name, those with a default left out or not, more ones where it has *args or **kwargs) the call of one that is no `async def` is a NotImplementedError without a text. The call of an `async def` only makes a coroutine of that name; when this is awaited, it is the same NotImplementedError. The arguments are not looked at, nothing is asked of self or of another object, and no state changes. The parameters of each one are part of the statement."
    source := "Lib/asyncio/events.py:207-244, 259-689", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EvStubsHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.evStubsHere
    notes := "Aio/Policy.lean. The body is constant. Which values the defaults of the parameters have (AF_UNSPEC, PIPE and the like) is not in the law, for the body does not look at them. A call that the parameters do not take is a TypeError of Python before the body, outside of the law. The difftest reads the parameters with inspect.signature(). Wrong functions refuted (Aio/WrongEvents.lean): evStub_wrong1 to 5." ++ aioEventsFrame ++ aioEventsTest },
  { id := "aioev-server", pyFile := "Lib/asyncio/events.py", pyFns := ["AbstractServer.__aenter__", "AbstractServer.__aexit__", "AbstractEventLoop.call_soon"]
    statement := "`async with server`: __aenter__() gives a coroutine, which gives self when it is awaited, and asks nothing. __aexit__(*exc) gives a coroutine; awaited, it calls self.close(), then self.wait_closed(), and awaits what this gives; then None, whatever exc is, so an exception of the block goes on. An exception of one of the three goes on and nothing after it is done; a StopIteration becomes a RuntimeError 'coroutine raised StopIteration'; what is no awaitable is a TypeError \"'NAME' object can't be awaited\". call_soon(callback, *args, context=None) gives what self.call_later(0, callback, *args, context=context) gives; context is passed as None when it is left out."
    source := "Lib/asyncio/events.py:246-251, 311-312", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EvServerHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.evServerHere
    notes := "Aio/Policy.lean. Wrong functions refuted (Aio/WrongEvents.lean): enterS_wrong1 to 3, exitS_wrong1 to 5, callSoon_wrong1 to 5." ++ utFrame ++ whFrame ++ aioEventsFrame ++ aioEventsTest },
  { id := "aioev-policy", pyFile := "Lib/asyncio/events.py", pyFns := ["_BaseDefaultEventLoopPolicy.__init__", "_BaseDefaultEventLoopPolicy.get_event_loop", "_BaseDefaultEventLoopPolicy.set_event_loop", "_BaseDefaultEventLoopPolicy.new_event_loop", "_init_event_loop_policy", "_get_event_loop_policy", "get_event_loop_policy", "_set_event_loop_policy", "set_event_loop_policy"]
    statement := "The policy: it makes self._local = self._Local(). get_event_loop() gives self._local._loop, read once more, or raises a RuntimeError 'There is no current event loop in thread %r.' with the name of threading.current_thread() when that is None (only None). set_event_loop(loop): None, or a loop for which isinstance(loop, AbstractEventLoop) is true, is stored in self._local._loop; for another one a TypeError \"loop must be an instance of AbstractEventLoop or None, not 'NAME'\" with type(loop).__name__, and nothing is stored. new_event_loop() gives what self._loop_factory() gives and stores nothing. _init_event_loop_policy(): with _lock held, and only when _event_loop_policy is None: _DefaultEventLoopPolicy is imported from .windows_events when sys.platform is 'win32' and else from .unix_events, and the global becomes a new instance; the lock is given back also after an exception. _get_event_loop_policy() calls it when the global is None, and gives the global. get_event_loop_policy() and set_event_loop_policy(policy) call warnings._deprecated('asyncio.NAME', remove=(3, 16)), whose exception goes on, and then the function with _ in front. _set_event_loop_policy(policy) stores None or what is an _AbstractEventLoopPolicy, and for another one raises a TypeError \"policy must be an instance of AbstractEventLoopPolicy or None, not 'NAME'\"."
    source := "Lib/asyncio/events.py:709-735, 790-822", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EvPolicyHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.evPolicyHere
    notes := "Aio/Policy.lean. The global _event_loop_policy is a part of the state, and may be changed by each call of the outside. Wrong functions refuted (Aio/WrongEvents.lean): policyInit_wrong1 to 3, policyGet_wrong1 to 5, policySet_wrong1 to 5, policyNew_wrong1 to 3, initPolicy_wrong1 to 5, getPolicy_wrong1 to 3, getPolicyOld_wrong1 to 4, setPolicy_wrong1 to 4, setPolicyOld_wrong1 to 3." ++ utFrame ++ whFrame ++ aioEventsFrame ++ aioEventsTest },
  { id := "aioev-loop", pyFile := "Lib/asyncio/events.py", pyFns := ["get_running_loop", "_get_running_loop", "_set_running_loop", "get_event_loop", "set_event_loop", "new_event_loop", "on_fork"]
    statement := "The Python versions. _get_running_loop(): _running_loop.loop_pid is taken apart into two (a ValueError or TypeError of Python when it has not two members); the first one is given when it is not None and the second one is equal to os.getpid(), which is asked only then; else None. _set_running_loop(loop): _running_loop.loop_pid = (loop, os.getpid()), also for None. get_running_loop() gives what _get_running_loop() gives, or raises a RuntimeError 'no running event loop' for None. get_event_loop() gives what _get_running_loop() gives, and for None what _get_event_loop_policy().get_event_loop() gives. set_event_loop(loop) calls _get_event_loop_policy().set_event_loop(loop) and gives None; new_event_loop() gives what _get_event_loop_policy().new_event_loop() gives and sets nothing. on_fork(), in the child: when there is a policy, its _local becomes a new _BaseDefaultEventLoopPolicy._Local(); then _set_running_loop(None) and signal.set_wakeup_fd(-1), in every case."
    source := "Lib/asyncio/events.py:756-787, 824-847, 874-879", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EvLoopHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.evLoopHere
    notes := "Aio/Policy.lean, and for _get_running_loop() Aio/Handle.lean. The functions of _asyncio that replace four of these are not in this entry. Wrong functions refuted (Aio/WrongEvents.lean): runningLoop_wrong1 to 3, getRunning_wrong1 to 4, setRunning_wrong1 to 3, getLoop_wrong1 to 3, setLoop_wrong1 to 3, newLoop_wrong1 to 3, onFork_wrong1 to 4." ++ utFrame ++ whFrame ++ aioEventsFrame ++ aioEventsTest },
  { id := "aioev-handle", pyFile := "Lib/asyncio/events.py", pyFns := ["Handle.__init__", "Handle._repr_info", "Handle.__repr__", "Handle.get_context", "Handle.cancel", "Handle.cancelled", "Handle._run"]
    statement := "Handle(callback, args, loop, context=None): the context is contextvars.copy_context() when it is None or left out; _context, _loop, _callback, _args, _cancelled = False and _repr = None are set in this order; _source_traceback is format_helpers.extract_stack(sys._getframe(1)) when self._loop.get_debug() is true, else None. _repr_info() is a new list: self.__class__.__name__; 'cancelled' when self._cancelled is true; when self._callback is not None what format_helpers._format_callback_source(self._callback, self._args, debug=self._loop.get_debug()) gives; and 'created at FILE:LINE' with [0] and [1] of the last frame when self._source_traceback is true. repr(): self._repr when it is not None, else '<...>' with the members of self._repr_info() and a blank between each two; one that is no text is a TypeError. cancel(): nothing when self._cancelled is true; else _cancelled = True, in a debug run _repr = repr(self), made while _callback and _args are still there, and then _callback = _args = None. get_context() and cancelled() give the attribute as it is. _run(): self._context.run(self._callback, *self._args), whose value is dropped. A SystemExit or KeyboardInterrupt goes on; for any other exception, a CancelledError or a TypeError for an _args that is None too, self._loop.call_exception_handler is called with one new dict: message ('Exception in callback ' and what _format_callback_source gives), exception, handle (self), and source_traceback when self._source_traceback is true; an exception of these calls goes on. All give None."
    source := "Lib/asyncio/events.py:41-111", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EvHandleHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.evHandleHere
    notes := "Aio/Handle.lean. Wrong functions refuted (Aio/WrongEvents.lean): handleInit_wrong1 to 6, handleInfo_wrong1 to 5, handleRepr_wrong1 to 4, readOf_wrong1 to 4, handleCancel_wrong1 to 5, handleRun_wrong1 to 9." ++ utFrame ++ whFrame ++ aioEventsFrame ++ aioEventsTest },
  { id := "aioev-threadsafe", pyFile := "Lib/asyncio/events.py", pyFns := ["_ThreadSafeHandle.__init__", "_ThreadSafeHandle.cancel", "_ThreadSafeHandle.cancelled", "_ThreadSafeHandle._run"]
    statement := "_ThreadSafeHandle does what Handle does, each time with self._lock held: __init__(callback, args, loop, context=None) is that of Handle, and then self._lock = threading.RLock(). cancel(), cancelled() and _run() enter self._lock, do what the method of Handle does and give what it gives, and leave the lock also after an exception, which goes on. _run() looks at self._cancelled once more when it has the lock, and when it is true the callback is not called and nothing else is done."
    source := "Lib/asyncio/events.py:118-139", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EvSafeHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.evSafeHere
    notes := "Aio/Handle.lean. The lock is that of threading, whose __exit__() swallows no exception. Wrong functions refuted (Aio/WrongEvents.lean): safeInitH_wrong1 to 3, lockedCancel_wrong1 to 3, lockedRead_wrong1 to 3, lockedRun_wrong1 to 3." ++ utFrame ++ whFrame ++ aioEventsFrame ++ aioEventsTest },
  { id := "aioev-timer", pyFile := "Lib/asyncio/events.py", pyFns := ["TimerHandle.__init__", "TimerHandle._repr_info", "TimerHandle.__hash__", "TimerHandle.__lt__", "TimerHandle.__le__", "TimerHandle.__gt__", "TimerHandle.__ge__", "TimerHandle.__eq__", "TimerHandle.cancel", "TimerHandle.when"]
    statement := "TimerHandle(when, callback, args, loop, context=None): what Handle does; the last frame of self._source_traceback is deleted when that is true; _when = when, _scheduled = False. _repr_info(): the list of Handle with 'when=T' put in at place 2 when self._cancelled is true, read once more, and else at place 1. hash() is that of self._when; a time without a hash is a TypeError. Each comparison gives NotImplemented when isinstance(other, TimerHandle) is not true. < and > give what self._when < other._when and > give; <= and >= give this answer when it is true, and else what self.__eq__(other) gives. == compares _when, _callback, _args and _cancelled of both, in this order, and gives the first answer that is not true, without a look at the rest, or that of _cancelled. Two tuples of arguments are equal when they have the same length and each two members are one object or equal; so a nan as the time makes a handle unequal to itself, and as an argument it does not. cancel(): self._loop._timer_handle_cancelled(self) unless self._cancelled is true, and then what Handle.cancel() does, which reads self._cancelled for itself; None. when() gives self._when."
    source := "Lib/asyncio/events.py:146-201; Objects/tupleobject.c:738-800", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.EvTimerHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.evTimerHere
    notes := "Aio/Handle.lean. Wrong functions refuted (Aio/WrongEvents.lean): timerInit_wrong1 to 4, timerInfo_wrong1 to 4, timerHash_wrong1 to 3, timerLt_wrong1 to 4, timerLe_wrong1 to 3, timerGt_wrong1 to 3, timerGe_wrong1 to 3, timerEq_wrong1 to 5, timerCancel_wrong1 to 4, readOf_wrong3." ++ utFrame ++ whFrame ++ aioEventsFrame ++ aioEventsTest }
]
end PyLean.TextLibs
