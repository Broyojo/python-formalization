import PyLean.TextLibs.Du.Wrong
import PyLean.TextLibs.Cn.Entries

/-! Lib/multiprocessing/dummy: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du

open PyLean PyLean.CoreLibs.Cli Pr
def ProcessHere : Prop := Law DummyInitAt dummyInit ∧
  Law DummyStartAt dummyStart ∧
  Law DummyExitAt dummyExit ∧
  Law LiveKidsAt liveKids ∧
  Law PassesAt passes ∧
  Law PassesAt passes
theorem processHere : ProcessHere := ⟨law dummyInit_iff, law dummyStart_iff, law dummyExit_iff, law liveKids_iff, law passes_iff, law passes_iff⟩
def PartsHere : Prop := Law SpaceInitAt spaceInit ∧
  Law SpaceReprAt spaceRepr ∧
  Law ArrayNewAt arrayNew ∧
  Law ValueInitAt valueInit ∧
  Law (OwnFieldAt "_value") (ownField "_value") ∧
  Law ValueSetAt valueSet ∧
  Law ValueReprAt valueRepr ∧
  Law TheManagerAt theManager ∧
  Law ThreadPoolAt threadPool
theorem partsHere : PartsHere := ⟨law spaceInit_iff, law spaceRepr_iff, law arrayNew_iff, law valueInit_iff, law ownField_iff, law valueSet_iff, law valueRepr_iff, law theManager_iff, law threadPool_iff⟩
def ListenerHere : Prop := Law ListInitAt listInit ∧
  Law AcceptDAt acceptD ∧
  Law ListCloseAt listClose ∧
  Law (OwnFieldAt "_backlog_queue") (ownField "_backlog_queue") ∧
  Law ItselfAt itself ∧
  Law LeavesAt leaves ∧
  Law ClientDAt clientD ∧
  Law PipeDAt pipeD
theorem listenerHere : ListenerHere := ⟨law listInit_iff, law acceptD_iff, law listClose_iff, law ownField_iff, law itself_iff, law leaves_iff, law clientD_iff, law pipeD_iff⟩
def ConnHere : Prop := Law ConnInitAt connInit ∧
  Law PollDAt pollD ∧
  Law MainCloseAt mainClose ∧
  Law ItselfAt itself ∧
  Law LeavesAt leaves
theorem connHere : ConnHere := ⟨law connInit_iff, law pollD_iff, law mainClose_iff, law itself_iff, law leaves_iff⟩
def duFrame : String := " Limits that all entries of these two files share: self, the threads, the queues, the connections, self.__dict__, self.__class__ and the dict of the children are objects of the outside, whose methods and attributes may give or raise anything; what a thread or a queue does is not in the laws, only what is asked, with which arguments and in which order. threading.Thread, current_process() (which is threading.current_thread), Queue(), Connection(), weakref.WeakKeyDictionary(), array.array(), sys.modules, type() and the import of ThreadPool are the outside too. A method that a body calls on self is asked of self, for a subclass may have its own. Two threads are the same when they are the same object. An object that is gone through by list() is not asked for its length (CPython asks __len__() too, behind __iter__()). The items of self.__dict__ are gone through one by one, and a name may be any object; a name of bytes stands for each value that begins as bytes do."
def duTest : String := " Difftest: difftest/textlibs_mpdummy.py, 100% on seeds 141 to 144 with 100000 cases each: the real function runs with self, its arguments and all that is named in the frame as objects that write down each call and give or raise something made at random. No thread is started and nothing waits. The model gets the same answers and must make the same calls and give the same outcome."

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du

def duEntries : List Entry := [
  { id := "mpdummy-process", pyFile := "Lib/multiprocessing/dummy/__init__.py", pyFns := ["DummyProcess.__init__", "DummyProcess.start", "DummyProcess.exitcode", "active_children", "freeze_support", "shutdown"]
    statement := "DummyProcess(group=None, target=None, name=None, args=(), kwargs=None): threading.Thread.__init__(self, group, target, name, args, kwargs), then _pid = None, _children = weakref.WeakKeyDictionary(), _start_called = False and _parent = current_process(). start(): when self._parent is current_process(), _start_called = True; when hasattr(self._parent, '_children'), where only an AttributeError means no, self._parent._children[self] = None; threading.Thread.start(self); None. When it is another one, both are asked for again and it is RuntimeError('Parent is {0!r} but current_process is {1!r}') with their repr(). When Thread.start() raises, _start_called stays True and self stays among the children. exitcode: 0 when _start_called is true and self.is_alive() is false, else None, and is_alive() is asked only after a start. active_children(): children = current_process()._children; for each p of a list of it, made before the loop, children.pop(p, None) when p.is_alive() is false; then a new list of what is left. freeze_support() and shutdown() give None and do nothing."
    source := "Lib/multiprocessing/dummy/__init__.py:36-120", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.ProcessHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.processHere
    notes := "Du/Model.lean; ListOf is in Cp/Base.lean. DropDead is the loop. The bodies of freeze_support() and shutdown() are constant and have a conjunct each. Wrong functions refuted (Du/Wrong.lean): init_wrong1 to 8, start_wrong1 to 5, exitcode_wrong1 to 4, children_wrong1 to 4, passes_wrong1 to 3." ++ utFrame ++ whFrame ++ duFrame ++ duTest },
  { id := "mpdummy-parts", pyFile := "Lib/multiprocessing/dummy/__init__.py", pyFns := ["Namespace.__init__", "Namespace.__repr__", "Array", "Value.__init__", "Value.value", "Value.__repr__", "Manager", "Pool"]
    statement := "Namespace(**kwds): self.__dict__.update(kwds) with a dict that is made for the call; None. Its __repr__(): a list of self.__dict__.items() is made; each item is taken apart into name and value; when name.startswith('_') is false, the text '%s=%r' is kept; the texts are sorted by their code points, and the answer is self.__class__.__name__ + '(' + the texts with ', ' between them + ')'. A name that is no text is AttributeError or, for bytes, a TypeError. Array(typecode, sequence, lock=True): array.array(typecode, sequence), and the lock is not looked at. Value(typecode, value, lock=True): _typecode = typecode, _value = value, the objects themselves, and the lock is not looked at. value gives self._value; to set it stores the object. Value.__repr__(): '<%s(%r, %r)>' of type(self).__name__, _typecode and _value, each made a text before the next is read. Manager(): sys.modules['multiprocessing.dummy'], the module itself. Pool(processes=None, initializer=None, initargs=()): ..pool.ThreadPool is imported in the call, and the answer is ThreadPool(processes, initializer, initargs)."
    source := "Lib/multiprocessing/dummy/__init__.py:83-124", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.PartsHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.partsHere
    notes := "Du/Model.lean. Sorted is in Ut/Loader.lean, UnpackS in Sy/Cond.lean. Joined says what join() gives. Value.value has a law for the getter and one for the setter. Wrong functions refuted (Du/Wrong.lean): space_wrong1 to 3, spaceRepr_wrong1 to 6, array_wrong1 to 4, value_wrong1 to 4, valueGet_wrong1 to 3, valueSet_wrong1 to 3, valueRepr_wrong1 to 4, manager_wrong1 to 3, pool_wrong1 to 5." ++ utFrame ++ whFrame ++ duFrame ++ duTest },
  { id := "mpdummy-listener", pyFile := "Lib/multiprocessing/dummy/connection.py", pyFns := ["Listener.__init__", "Listener.accept", "Listener.close", "Listener.address", "Listener.__enter__", "Listener.__exit__", "Client", "Pipe"]
    statement := "Listener(address=None, family=None, backlog=1): _backlog_queue = Queue(backlog); address and family are not looked at. accept(): Connection(*self._backlog_queue.get()), whose members are fetched one after the other. close(): _backlog_queue = None. address: self._backlog_queue. __enter__() gives self and asks for nothing. __exit__() calls self.close(), whatever its three arguments are, and gives None, so that an exception goes on. Client(address): two new queues _in and _out, address.put((_out, _in)), then Connection(_in, _out). Pipe(duplex=True): two new queues a and b, and the pair Connection(a, b), Connection(b, a); duplex is not looked at."
    source := "Lib/multiprocessing/dummy/connection.py:20-48", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.ListenerHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.listenerHere
    notes := "Du/Model.lean. Wrong functions refuted (Du/Wrong.lean): listener_wrong1 to 4, accept_wrong1 to 4, listClose_wrong1 to 3, address_wrong1 to 3, enter_wrong1 to 3, leave_wrong1 to 4, client_wrong1 to 3, pipe_wrong1 to 4." ++ utFrame ++ whFrame ++ duFrame ++ duTest },
  { id := "mpdummy-connection", pyFile := "Lib/multiprocessing/dummy/connection.py", pyFns := ["Connection.__init__", "Connection.poll", "Connection.close", "Connection.__enter__", "Connection.__exit__"]
    statement := "Connection(_in, _out): _out and _in are stored; send and send_bytes are the one object _out.put, recv and recv_bytes the one object _in.get, each read once. poll(timeout=0.0): True when self._in.qsize() > 0; else False when timeout <= 0.0; else self._in.not_empty.wait(timeout) inside `with self._in.not_empty`, and then what self._in.qsize() > 0 gives. A timeout that cannot be compared with a float, None too, is a TypeError, but only when nothing is there. close() gives None and does nothing. __enter__() gives self. __exit__() calls self.close() and gives None."
    source := "Lib/multiprocessing/dummy/connection.py:53-75", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.ConnHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.connHere
    notes := "Du/Model.lean; WithA is in Cn/Sock.lean. MoreIn is the question about qsize(). The body of close() is constant. What poll(None) should do is mpdummy-poll-none. Wrong functions refuted (Du/Wrong.lean): conn_wrong1 to 4, poll_wrong1 to 6, connClose_wrong1 to 3, enter_wrong1 to 3, leave_wrong1 to 4." ++ utFrame ++ whFrame ++ duFrame ++ duTest },
  { id := "mpdummy-poll-none", pyFile := "Lib/multiprocessing/dummy/connection.py", pyFns := ["Connection.poll"]
    statement := "Refuted: when every call of the outside gives an answer, poll(None) does not end with the TypeError \"'<=' not supported between instances of 'NoneType' and 'float'\". It does when the queue is empty, although None is documented as a timeout without a limit."
    source := "Lib/multiprocessing/dummy/connection.py:59-66", status := .refuted, bug := some "textlibs-mpdummy-poll-none", prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.PollForever, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Du.pollForever_refuted
    notes := "Du/Wrong.lean. The counterexample is one poll(None) whose qsize() gives 0. The law of poll() (mpdummy-connection) states the true behaviour." ++ utFrame ++ whFrame ++ duFrame ++ duTest }]

end PyLean.TextLibs
