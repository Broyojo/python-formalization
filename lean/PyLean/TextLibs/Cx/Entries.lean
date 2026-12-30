import PyLean.TextLibs.Cx.WrongStart
import PyLean.TextLibs.Cn.Entries

/-! Lib/multiprocessing/context.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx

open PyLean PyLean.CoreLibs.Cli
def MakersHere : Prop := Law CpuCountAt cpuCount ∧
  Law ManagerAt managerM ∧
  Law PipeCAt pipeC ∧
  Law (BareAt "synchronize" "Lock") (bare "synchronize" "Lock") ∧
  Law (BareAt "synchronize" "RLock") (bare "synchronize" "RLock") ∧
  Law (BareAt "synchronize" "Event") (bare "synchronize" "Event") ∧
  Law (BareAt "queues" "SimpleQueue") (bare "queues" "SimpleQueue") ∧
  Law (WithOneAt "synchronize" "Condition" .none) (withOne "synchronize" "Condition" .none) ∧
  Law (WithOneAt "synchronize" "Semaphore" (.int 1)) (withOne "synchronize" "Semaphore" (.int 1)) ∧
  Law (WithOneAt "synchronize" "BoundedSemaphore" (.int 1)) (withOne "synchronize" "BoundedSemaphore" (.int 1)) ∧
  Law (WithOneAt "queues" "Queue" (.int 0)) (withOne "queues" "Queue" (.int 0)) ∧
  Law (WithOneAt "queues" "JoinableQueue" (.int 0)) (withOne "queues" "JoinableQueue" (.int 0)) ∧
  Law BarrierMAt barrierM ∧
  Law PoolAt poolM ∧
  Law RawValueAt rawValue ∧
  Law RawArrayAt rawArray ∧
  Law ValueAt valueM ∧
  Law ArrayAt arrayM
theorem makersHere : MakersHere := ⟨law cpuCount_iff, law managerM_iff, law pipeC_iff, law bare_iff, law bare_iff, law bare_iff, law bare_iff, law withOne_iff, law withOne_iff, law withOne_iff, law withOne_iff, law withOne_iff, law barrierM_iff, law poolM_iff, law rawValue_iff, law rawArray_iff, law valueM_iff, law arrayM_iff⟩
def BaseRestHere : Prop := Law FreezeAt freezeM ∧
  Law GetLogAt getLog ∧
  Law LogErrAt logErr ∧
  Law AllowPicklingAt allowPickling ∧
  Law SetExeAt setExe ∧
  Law SetPreloadAt setPreload ∧
  (∀ win, Law (GetCtxAt win) (getCtx win)) ∧
  Law GetNameAt getName ∧
  Law SetFixedAt setFixed ∧
  Law ReducerGetAt reducerGet ∧
  Law ReducerSetAt reducerSet ∧
  Law (NothingAt (α := V)) nothing
theorem baseRestHere : BaseRestHere := ⟨law freezeM_iff, law getLog_iff, law logErr_iff, law allowPickling_iff, law setExe_iff, law setPreload_iff, fun _ => law getCtx_iff, law getName_iff, law setFixed_iff, law reducerGet_iff, law reducerSet_iff, law nothing_iff⟩
def DefaultsHere : Prop := Law (fun x => OfDefaultAt "_Popen" [x]) (fun x => ofDefault "_Popen" [x]) ∧
  Law (fun _ : Unit => OfDefaultAt "_after_fork" []) (fun _ => ofDefault "_after_fork" []) ∧
  Law DefaultInitAt defaultInit ∧
  Law PlatformCtxAt platformCtx ∧
  (∀ win, Law (GetDefaultAt win) (getDefault win)) ∧
  Law SetDefaultAt setDefault ∧
  Law StartNameAt startName ∧
  (∀ win, Law (AllNamesAt win) (allNames win))
theorem defaultsHere : DefaultsHere := ⟨law ofDefault_iff, law ofDefault_iff, law defaultInit_iff, law platformCtx_iff, fun _ => law getDefault_iff, law setDefault_iff, law startName_iff, fun _ => law allNames_iff⟩
def MethodsHere : Prop := Law (PopenOfAt "popen_fork") (popenOf "popen_fork") ∧
  Law (PopenOfAt "popen_spawn_posix") (popenOf "popen_spawn_posix") ∧
  Law (PopenOfAt "popen_spawn_win32") (popenOf "popen_spawn_win32") ∧
  Law (PopenOfAt "popen_forkserver") (popenOf "popen_forkserver") ∧
  Law (NothingAt (α := Bool)) nothing ∧
  Law ForkserverThereAt forkserverThere ∧
  Law PlatformDefaultAt platformDefault ∧
  Law WindowsDefaultAt windowsDefault ∧
  (∀ win, Law (ForceStartAt win) (forceStart win)) ∧
  Law GetPopenAt getPopen ∧
  Law SetPopenAt setPopen ∧
  Law MustSpawnAt mustSpawn
theorem methodsHere : MethodsHere := ⟨law popenOf_iff, law popenOf_iff, law popenOf_iff, law popenOf_iff, law nothing_iff, law forkserverThere_iff, law platformDefault_iff, law windowsDefault_iff, fun _ => law forceStart_iff, law getPopen_iff, law setPopen_iff, law mustSpawn_iff⟩
def cxFrame : String := " Limits that all entries of this file share: self, the contexts, the classes and functions that a body imports and what they give are objects of the outside, whose methods and attributes may give or raise anything; what a lock, a queue or a process does is not in the laws, only what is made, with which arguments and in which order. os.cpu_count(), sys, getattr() with a default (sys.frozen, _tls.spawning_popen), type(), _tls and _default_context are the outside too, and so is a call of _get_platform_default_context() and of get_spawning_popen() from another function of the file: these have laws of their own here. An import in a body is one call; a second import of the same module is asked again. The dict _concrete_contexts is that of the module: nobody has changed it, and win says whether the classes and functions are those made for sys.platform == 'win32'. The contexts in it are written _concrete_contexts['fork'] and so on, and are asked for _check_available(), whose bodies have laws of their own. A start method that is an object is no key of it: its __hash__() is that of object and it is equal to none of the names; one of a subclass of str counts by its text. A set as start method, which is a TypeError because it has no hash, is left out; a list, a dict and a bytearray are in the laws. The names of parameters by which a caller may give them are not in the law, only which are left out."
def cxTest : String := " Difftest: difftest/textlibs_mpcontext.py, 100% on seeds 121 to 124 with 100000 cases each: the real function runs with self, its arguments and all that is named in the frame as objects that write down each call and give or raise something made at random; the functions of Windows are those of a second copy of the module, made with sys.platform == 'win32'. No process, semaphore, pipe or manager is made. The model gets the same answers and must make the same calls and give the same outcome."

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx

def cxEntries : List Entry := [
  { id := "mpctx-makers", pyFile := "Lib/multiprocessing/context.py", pyFns := ["BaseContext.cpu_count", "BaseContext.Manager", "BaseContext.Pipe", "BaseContext.Lock", "BaseContext.RLock", "BaseContext.Condition", "BaseContext.Semaphore", "BaseContext.BoundedSemaphore", "BaseContext.Event", "BaseContext.Barrier", "BaseContext.Queue", "BaseContext.JoinableQueue", "BaseContext.SimpleQueue", "BaseContext.Pool", "BaseContext.RawValue", "BaseContext.RawArray", "BaseContext.Value", "BaseContext.Array"]
    statement := "cpu_count(): what os.cpu_count() gives, but for None a NotImplementedError('cannot determine number of cpus'). Each other method imports the class or function of its name first, then asks self.get_context(), and gives what the call gives, a new object of the outside; an exception of each step goes on. Lock(), RLock() and Event() are those of .synchronize with ctx=self.get_context() only, SimpleQueue() is that of .queues. Condition(lock=None), Semaphore(value=1) and BoundedSemaphore(value=1) of .synchronize, Queue(maxsize=0) and JoinableQueue(maxsize=0) of .queues get their one argument by its place, and ctx. Barrier(parties, action=None, timeout=None) gets the three by their places, and ctx. Pool(processes=None, initializer=None, initargs=(), maxtasksperchild=None) is .pool.Pool with the four by their places and context=self.get_context(). Value(typecode_or_type, *args, lock=True) and Array(typecode_or_type, size_or_initializer, *, lock=True) of .sharedctypes get their arguments by their places, lock=lock and ctx. Without a context: Pipe(duplex=True) is .connection.Pipe(duplex), RawValue(typecode_or_type, *args) and RawArray(typecode_or_type, size_or_initializer) those of .sharedctypes with the same arguments. Manager(): m = .managers.SyncManager(ctx=self.get_context()), m.start(), and m itself, not the answer of start()."
    source := "Lib/multiprocessing/context.py:42-143", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.MakersHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.makersHere
    notes := "Cx/Base.lean. Factory is the common form of the methods with a context, Plainly that of those without one; each row has its conjunct with the names of its module and class and its defaults. Wrong functions refuted (Cx/WrongBase.lean): cpuCount_wrong1 to 4, manager_wrong1 to 4, pipe_wrong1 to 4, lock_wrong1 to 4, rlock_wrong1 to 4, condition_wrong1 to 6, semaphore_wrong1 to 6, bounded_wrong1 to 6, event_wrong1 to 4, barrier_wrong1 to 5, queue_wrong1 to 6, joinable_wrong1 to 6, simpleQueue_wrong1 to 4, pool_wrong1 to 5, rawValue_wrong1 to 3, rawArray_wrong1 to 4, value_wrong1 to 5, array_wrong1 to 5." ++ utFrame ++ whFrame ++ cxFrame ++ cxTest },
  { id := "mpctx-base", pyFile := "Lib/multiprocessing/context.py", pyFns := ["BaseContext.freeze_support", "BaseContext.get_logger", "BaseContext.log_to_stderr", "BaseContext.allow_connection_pickling", "BaseContext.set_executable", "BaseContext.set_forkserver_preload", "BaseContext.get_context", "BaseContext.get_start_method", "BaseContext.set_start_method", "BaseContext.reducer", "BaseContext._check_available"]
    statement := "freeze_support(): only when getattr(sys, 'frozen', False) is true, self.get_start_method(allow_none=True) is asked, and when this is 'spawn' or None, which are compared one behind the other, .spawn.freeze_support is imported and called; None. get_logger() and log_to_stderr(level=None) give what the functions of .util give, the second with level by its place. allow_connection_pickling() imports .connection and gives None. set_executable(executable) and set_forkserver_preload(module_names, *, on_error='ignore') call those of .spawn and .forkserver, the second with on_error=on_error, and give None. get_context(method=None): self itself for None; else the context of _concrete_contexts[method], after its _check_available(), whose exceptions go on; for another name a ValueError('cannot find context for %r' % method), where % takes a tuple for its arguments; for a list, a dict, a bytearray, or a tuple with one in it, the TypeError of the lookup. The names are 'fork', 'spawn' and 'forkserver', on Windows only 'spawn'. get_start_method(allow_none=False): self._name; allow_none is not looked at. set_start_method(method, force=False): always ValueError('cannot set start method of concrete context'); no argument is looked at and nothing changes. reducer: the global reduction of the module, or None without one; to set it sets this global, for all contexts. _check_available(): None for each self; nothing changes."
    source := "Lib/multiprocessing/context.py:145-224", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.BaseRestHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.baseRestHere
    notes := "Cx/Base.lean. The bodies of set_start_method() and _check_available() are constant. ctxAt is the lookup in _concrete_contexts. Wrong functions refuted (Cx/WrongBase.lean): freeze_wrong1 to 5, getLog_wrong1 to 3, logErr_wrong1 to 4, allowPickling_wrong1 to 4, setExe_wrong1 to 4, setPreload_wrong1 to 5, getCtx_wrong1 to 7, getName_wrong1 to 3, setFixed_wrong1 to 3, reducerGet_wrong1 to 3, reducerSet_wrong1 to 3, baseThere_wrong1 to 3." ++ utFrame ++ whFrame ++ cxFrame ++ cxTest },
  { id := "mpctx-default", pyFile := "Lib/multiprocessing/context.py", pyFns := ["Process._Popen", "Process._after_fork", "DefaultContext.__init__", "DefaultContext._default_context", "DefaultContext.get_context", "DefaultContext.set_start_method", "DefaultContext.get_start_method", "DefaultContext.get_all_start_methods"]
    statement := "Process._Popen(process_obj) and Process._after_fork() give what _default_context.get_context().Process._Popen(process_obj) and ._after_fork() give. DefaultContext(context=None): self._default_context = context only when it is not None, so that else the cached property stays to be seen, and then self._actual_context = None. The function in the cached property _default_context gives _get_platform_default_context(); that it is kept is the work of functools.cached_property and not in this law. get_context(method=None): for None self._actual_context, which is first set to self._default_context when it is None; for a method BaseContext.get_context(method), which does not touch _actual_context. set_start_method(method, force=False): RuntimeError('context has already been set') when _actual_context is not None and force is false; for a method of None with a true force _actual_context = None; else _actual_context = self.get_context(method), so that None without force fixes the default. get_start_method(allow_none=False): when _actual_context is None, None for a true allow_none, with nothing changed, else _actual_context = self._default_context first; then self._actual_context._name. get_all_start_methods(): a new list of default = self._default_context.get_start_method() and behind it the names of _concrete_contexts in their order for which name != default is true; a StopIteration of a comparison is RuntimeError('generator raised StopIteration')."
    source := "Lib/multiprocessing/context.py:233-286", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.DefaultsHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.defaultsHere
    notes := "Cx/Start.lean. Others is the generator expression of get_all_start_methods(). Wrong functions refuted (Cx/WrongStart.lean): procPopen_wrong1 to 4, procFork_wrong1 to 4, defaultInit_wrong1 to 4, platformCtx_wrong1 to 3, getDefault_wrong1 to 5, setDefault_wrong1 to 6, startName_wrong1 to 4, allNames_wrong1 to 5." ++ utFrame ++ whFrame ++ cxFrame ++ cxTest },
  { id := "mpctx-methods", pyFile := "Lib/multiprocessing/context.py", pyFns := ["ForkProcess._Popen", "SpawnProcess._Popen", "SpawnProcess._after_fork", "ForkServerProcess._Popen", "ForkServerContext._check_available", "_get_platform_default_context", "_force_start_method", "get_spawning_popen", "set_spawning_popen", "assert_spawning"]
    statement := "_Popen(process_obj) of ForkProcess, SpawnProcess, SpawnProcess of Windows and ForkServerProcess: Popen(process_obj) of .popen_fork, .popen_spawn_posix, .popen_spawn_win32 and .popen_forkserver, which is imported in the call. SpawnProcess._after_fork(), on Windows too, gives None and does nothing. ForkServerContext._check_available(): ValueError('forkserver start method not available') when reduction.HAVE_SEND_HANDLE is false, else None; reduction is the global that the property reducer sets, and without it there is a NameError. _get_platform_default_context(): _concrete_contexts['forkserver'] when reduction.HAVE_SEND_HANDLE is true, sys.platform != 'darwin' and util._has_writeable_tempdir() is true, asked in this order and only as far as needed, with util imported for the last; else _concrete_contexts['spawn']; on Windows always this one. _force_start_method(method): _default_context._actual_context = _concrete_contexts[method], without _check_available(); a name that is not there is a KeyError with method as its argument, the object itself: the function does not ask for its repr(), so that nothing is called and no other exception comes, also for an int of more than 4300 digits, whose repr() is a ValueError. The text of the exception is repr(method) for None, a bool, an int, a text, bytes and a tuple of these; for a method that is or holds an object, a function, a float or an int of more than 4300 digits the law writes it as ~. A list, a dict, a bytearray, or a tuple with one in it is a TypeError. get_spawning_popen(): getattr(_tls, 'spawning_popen', None). set_spawning_popen(popen): _tls.spawning_popen = popen; None. assert_spawning(obj): None when get_spawning_popen() is not None; else a RuntimeError of the text of type(obj).__name__ and ' objects should only be shared between processes through inheritance', where % takes a tuple for its arguments."
    source := "Lib/multiprocessing/context.py:297-408", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.MethodsHere, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Cx.methodsHere
    notes := "Cx/Start.lean. The rows of the two SpawnProcess classes and of the two _get_platform_default_context() have a conjunct each, but for _after_fork(), where the argument of NothingAt says which. This body is constant, and so is _get_platform_default_context() of Windows. Wrong functions refuted (Cx/WrongStart.lean): forkPopen_wrong1 to 4, spawnPopen_wrong1 to 4, winPopen_wrong1 to 4, serverPopen_wrong1 to 4, spawnFork_wrong1 to 3, forkserverThere_wrong1 to 4, platformDefault_wrong1 to 5, windowsDefault_wrong1 to 3, forceStart_wrong1 to 9, getPopen_wrong1 to 3, setPopen_wrong1 to 4, mustSpawn_wrong1 to 4." ++ utFrame ++ whFrame ++ cxFrame ++ cxTest }]

end PyLean.TextLibs
