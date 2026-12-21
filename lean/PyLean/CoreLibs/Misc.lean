import PyLean.Registry
import PyLean.CoreLibs.Misc.Diff
import PyLean.CoreLibs.Misc.Graphlib.Props
import PyLean.CoreLibs.Misc.Graphlib.Total
import PyLean.CoreLibs.Misc.Sched.Props
import PyLean.CoreLibs.Misc.Queue.SimpleLaws
import PyLean.CoreLibs.Misc.Numbers.Props
import PyLean.CoreLibs.Misc.Types.Props
import PyLean.CoreLibs.Misc.Contextlib.Props
import PyLean.CoreLibs.Misc.Contextlib.StackProps
import PyLean.CoreLibs.Misc.Contextlib.SuppressNested
import PyLean.CoreLibs.Misc.Contextlib.DecoProps
import PyLean.CoreLibs.Misc.Weakref.PropsWkd2
import PyLean.CoreLibs.Misc.Weakref.PropsDeep
import PyLean.CoreLibs.Misc.Weakref.PropsFin
import PyLean.CoreLibs.Misc.Getopt.Props
import PyLean.CoreLibs.Misc.Getopt.RoundTrip
import PyLean.CoreLibs.Misc.Getopt.GnuRoundTrip
import PyLean.CoreLibs.Misc.Getopt.InOrder
import PyLean.CoreLibs.Misc.Getopt.Raises

/-! Registry for the `Misc` area of CoreLibs: Lib/contextlib.py, Lib/numbers.py, Lib/keyword.py, Lib/types.py, Lib/weakref.py, Lib/graphlib.py, Lib/sched.py, Lib/queue.py, Lib/getopt.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.Misc

open PyLean.Registry

def graphlibEntries : List Entry := [
  { id := "misc-graphlib-add-invariant", pyFile := "Lib/graphlib.py"
    pyFns := ["_NodeInfo.__init__", "TopologicalSorter.__init__", "TopologicalSorter._get_nodeinfo",
              "TopologicalSorter.add"]
    statement := "For every sorter built by __init__ and add, node keys are distinct, every successor is a node, and npredecessors is the number of occurrences of the node in the successor lists."
    source := "comment Lib/graphlib.py:16-22"
    status := .proven, prop := ``Graphlib.AddInvariant, thm := some ``Graphlib.addInvariant_proven },
  { id := "misc-graphlib-prepare-guards", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter.get_ready", "TopologicalSorter.is_active",
              "TopologicalSorter.__bool__", "TopologicalSorter.done", "TopologicalSorter.add"]
    statement := "Before prepare, get_ready, is_active, __bool__ and done raise ValueError and change nothing; after prepare, add raises ValueError."
    source := "docstrings of TopologicalSorter"
    status := .proven, prop := ``Graphlib.PrepareGuards, thm := some ``Graphlib.prepareGuards_proven },
  { id := "misc-graphlib-prepare-cases", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter.prepare"]
    statement := "prepare raises ValueError once nodes are passed out, succeeds with nothing changed when repeated, and with a cycle raises CycleError with _ready_nodes already set."
    source := "docstring of prepare, comment Lib/graphlib.py:104-107"
    status := .proven, prop := ``Graphlib.PrepareCases, thm := some ``Graphlib.prepareCases_proven },
  { id := "misc-graphlib-done-validation", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter.done"]
    statement := "done raises the documented ValueError for a node not added, one not passed out, and one already done, and the state invariant leaves no other status, so the assert cannot fire."
    source := "docstring of done"
    status := .proven, prop := ``Graphlib.DoneValidation, thm := some ``Graphlib.doneValidation_proven },
  { id := "misc-graphlib-active-ready", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter.is_active", "TopologicalSorter.__bool__", "TopologicalSorter.get_ready"]
    statement := "is_active is true exactly when a passed-out node is not done or a node is ready; __bool__ equals it; get_ready hands out each ready node once."
    source := "docstrings of is_active, get_ready"
    status := .proven, prop := ``Graphlib.ActiveReady, thm := some ``Graphlib.activeReady_proven },
  { id := "misc-graphlib-find-cycle-sound", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter._find_cycle"]
    statement := "A list returned by _find_cycle has length >= 2, equal first and last elements, and each element is an immediate predecessor of the next."
    source := "docstring of CycleError"
    status := .proven, prop := ``Graphlib.FindCycleSound, thm := some ``Graphlib.findCycleSound_proven },
  { id := "misc-graphlib-no-report-no-cycle", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter._find_cycle"]
    statement := "When _find_cycle returns None the graph has no closed path."
    source := "docstring of prepare"
    status := .proven, prop := ``Graphlib.NoReportNoCycle, thm := some ``Graphlib.noReportNoCycle_proven },
  { id := "misc-graphlib-find-cycle-total", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter._find_cycle"]
    statement := "_find_cycle ends on every graph built by __init__ and add."
    source := "invariant: no hang"
    status := .proven, prop := ``Graphlib.FindCycleTotal, thm := some ``Graphlib.findCycleTotal_proven },
  { id := "misc-graphlib-static-order", pyFile := "Lib/graphlib.py"
    pyFns := ["TopologicalSorter.static_order", "TopologicalSorter.prepare",
              "TopologicalSorter.get_ready", "TopologicalSorter.done",
              "TopologicalSorter.is_active", "TopologicalSorter._find_cycle"]
    statement := "For every graph built with __init__ and add: without a cycle static_order lists every node exactly once with each predecessor first, and the loop cannot fail; with a cycle it raises CycleError."
    source := "docstring of static_order"
    status := .proven, prop := ``Graphlib.StaticOrderTopological,
    thm := some ``Graphlib.staticOrderTopological_proven }
]

def schedEntries : List Entry := [
  { id := "misc-sched-queue-ordered", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.__init__", "scheduler.enterabs", "scheduler.enter", "scheduler.cancel",
              "scheduler.queue"]
    statement := "With totally ordered times and priorities, for every state reached through enterabs, enter and cancel, queue lists each queued event once in (time, priority, sequence) order."
    source := "docstrings of scheduler.queue, Event.priority, Event.sequence"
    status := .proven, prop := ``Sched.QueueOrdered, thm := some ``Sched.queueOrdered_proven },
  { id := "misc-sched-enter-relative", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.enter"]
    statement := "enter reads the clock once and is enterabs at timefunc() + delay; a failure of the clock or of + leaves the queue."
    source := "docstring of enter"
    status := .refuted, prop := ``Sched.EnterRelative, thm := some ``Sched.enterRelative_refuted
    bug := some "misc-sched-enter-reentrant-clock"
    notes := "timefunc is any callable and + any __add__ (Lib/sched.py:84). The model's clock could only reach the world, so the last clause held by construction. With a clock that can call the scheduler it is false: a timefunc that calls enterabs and then raises leaves its event queued after the failed enter. misc-sched-enter-relative-state is what holds." },
  { id := "misc-sched-enter-relative-state", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.enter"]
    statement := "For any callable clock and any +, enter calls the clock once, then +, and is enterabs at that time on the scheduler as those calls left it; when the clock or + raises, enter changes nothing more, so the scheduler is exactly as the failing call left it. For a clock and a + that do not touch the scheduler, a failure leaves the queue as it was."
    source := "docstring of enter; Lib/sched.py:84-85"
    status := .proven, prop := ``Sched.EnterRelativeState, thm := some ``Sched.enterRelativeState_proven
    notes := "The clock and + may call enterabs, enter and cancel and may raise. Rebinding attributes of the scheduler object (s.enterabs = ...) or subclassing it is out of scope: self.enterabs is the method of the class. The comparisons inside enterabs can raise but not re-enter, as in the other sched entries." },
  { id := "misc-sched-enterabs-id", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.enterabs"]
    statement := "enterabs returns the event with its arguments and the old counter as sequence, kwargs defaults to {}, the counter advances, and the queue gains exactly that event."
    source := "docstring of enterabs"
    status := .proven, prop := ``Sched.EnterabsId, thm := some ``Sched.enterabsId_proven },
  { id := "misc-sched-empty", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.empty"]
    statement := "empty() is True exactly when queue is []."
    source := "docstring of empty"
    status := .proven, prop := ``Sched.EmptyQueue, thm := some ``Sched.emptyQueue_proven },
  { id := "misc-sched-cancel-absent", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.cancel"]
    statement := "cancel of an event not in the queue raises ValueError and changes nothing."
    source := "docstring of cancel"
    status := .proven, prop := ``Sched.CancelAbsent, thm := some ``Sched.cancelAbsent_proven },
  { id := "misc-sched-cancel-present", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.cancel"]
    statement := "cancel of a queued event, with sequence numbers distinct as enterabs makes them, removes it and only it and leaves a heap."
    source := "docstring of cancel"
    status := .proven, prop := ``Sched.CancelPresent, thm := some ``Sched.cancelPresent_proven },
  { id := "misc-sched-run-basics", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.run"]
    statement := "run on an empty queue returns None without reading the clock; with blocking false and the first event in the future it returns the delay and leaves the queue."
    source := "docstring of run"
    status := .proven, prop := ``Sched.RunBasics, thm := some ``Sched.runBasics_proven },
  { id := "misc-sched-run-action-raises", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.run"]
    statement := "An action that raises propagates; its event has left the queue and the others remain, so run may be called again."
    source := "docstring of run"
    status := .proven, prop := ``Sched.RunActionRaises, thm := some ``Sched.runActionRaises_proven },
  { id := "misc-sched-run-order", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.run"]
    statement := "With every event due and actions that only record themselves, run empties the queue, calls the actions in the order queue lists them, and returns None."
    source := "docstring of run"
    status := .proven, prop := ``Sched.RunOrder, thm := some ``Sched.runOrder_proven }
]

def queueEntries : List Entry := [
  { id := "misc-queue-fifo", pyFile := "Lib/queue.py"
    pyFns := ["Queue.__init__", "Queue._init", "Queue._qsize", "Queue._put", "Queue._get",
              "Queue.put", "Queue.get", "Queue.put_nowait", "Queue.get_nowait"]
    statement := "From a new Queue, put_nowait of items that fit succeeds, unfinished_tasks counts them, and get_nowait returns them in the same order."
    source := "docstring of Queue, Doc/library/queue.rst"
    status := .proven, prop := ``Queue.QueueFifoOrder, thm := some ``Queue.queueFifoOrder_proven },
  { id := "misc-queue-lifo", pyFile := "Lib/queue.py"
    pyFns := ["LifoQueue._init", "LifoQueue._qsize", "LifoQueue._put", "LifoQueue._get"]
    statement := "LifoQueue returns the items reversed."
    source := "docstring of LifoQueue"
    status := .proven, prop := ``Queue.LifoQueueOrder, thm := some ``Queue.lifoQueueOrder_proven },
  { id := "misc-queue-priority", pyFile := "Lib/queue.py"
    pyFns := ["PriorityQueue._init", "PriorityQueue._qsize", "PriorityQueue._put", "PriorityQueue._get"]
    statement := "When < on the items is a strict weak order that raises nothing, PriorityQueue returns a permutation of the items, lowest first."
    source := "docstring of PriorityQueue"
    status := .proven, prop := ``Queue.PriorityQueueOrder, thm := some ``Queue.priorityQueueOrder_proven },
  { id := "misc-queue-failed-put", pyFile := "Lib/queue.py"
    pyFns := ["PriorityQueue._put", "Queue.put"]
    statement := "A put whose heappush raises does not count in unfinished_tasks, and the item stays at the end of queue, as heappush appends first."
    source := "invariant; rollback declined in python/cpython#100968, so the behaviour is stated"
    status := .proven, prop := ``Queue.FailedPutKeepsItem, thm := some ``Queue.failedPutKeepsItem_proven },
  { id := "misc-queue-nowait-boundary", pyFile := "Lib/queue.py"
    pyFns := ["Queue.put_nowait", "Queue.get_nowait", "Queue.put", "Queue.get"]
    statement := "For every queue organization: ShutDown first, Full exactly when 0 < maxsize <= qsize(), Empty exactly when qsize() == 0, leaving the queue unchanged."
    source := "docstrings of put, get"
    status := .proven, prop := ``Queue.NowaitBoundary, thm := some ``Queue.nowaitBoundary_proven },
  { id := "misc-queue-size-predicates", pyFile := "Lib/queue.py"
    pyFns := ["Queue.qsize", "Queue.empty", "Queue.full"]
    statement := "empty() is qsize() == 0 and full() is 0 < maxsize <= qsize()."
    source := "docstrings of empty, full"
    status := .proven, prop := ``Queue.SizePredicates, thm := some ``Queue.sizePredicates_proven },
  { id := "misc-queue-task-accounting", pyFile := "Lib/queue.py"
    pyFns := ["Queue.task_done", "Queue.join"]
    statement := "task_done decrements while the count is positive and raises ValueError at 0; join returns exactly when the count is 0; put raises the count and get leaves it."
    source := "docstrings of task_done, join"
    status := .proven, prop := ``Queue.TaskAccounting, thm := some ``Queue.taskAccounting_proven },
  { id := "misc-queue-timeout-validation", pyFile := "Lib/queue.py"
    pyFns := ["Queue.put", "Queue.get"]
    statement := "A negative timeout with block raises ValueError on a bounded put and on any get; an unbounded put ignores it, and block=False ignores it."
    source := "docstrings of put, get"
    status := .proven, prop := ``Queue.TimeoutValidation, thm := some ``Queue.timeoutValidation_proven },
  { id := "misc-queue-timed-outcome", pyFile := "Lib/queue.py"
    pyFns := ["Queue.put", "Queue.get"]
    statement := "With no other thread, a timed put on a full queue or get on an empty one leaves the state exactly as it was and raises: Full/Empty once a clock reading passes the deadline, the negative-timeout ValueError, OverflowError from time() + timeout, wait(remaining)'s OverflowError or ValueError (huge, infinite or NaN timeouts), or the clock running out; never ShutDown, never a success."
    source := "docstrings of put, get"
    status := .proven, prop := ``Queue.TimedOutcome, thm := some ``Queue.timedOutcome_proven
    notes := "Replaces the earlier statement that the result is Full/Empty for every timeout >= 0, which is false on 3.15.2: Queue(1) holding one item, put(1, True, 10**10) raises OverflowError('timestamp out of range for C PyTime_t') from Condition.wait(1e10)." },
  { id := "misc-queue-put-law", pyFile := "Lib/queue.py", pyFns := ["Queue.put"]
    statement := "For every queue organization, world (clock readings, states other threads leave at each wait), state, bool(block) outcome and int/float timeout: ShutDown first; maxsize <= 0 stores without evaluating block or timeout; bool(block)'s exception; block false: Full exactly when qsize() >= maxsize; block true: timeout None waits until a wake leaves room (ShutDown after a wake that shut down, forever once no thread acts), a negative timeout raises ValueError before time() is read, else endtime = time() + timeout (OverflowError for an int past the doubles) and each pass remaining = endtime - time(), Full when remaining <= 0.0, else wait(remaining) (OverflowError/ValueError from the lock's timeout conversion after the other threads ran) and ShutDown; then _put on the state the wait left and unfinished_tasks + 1, or _put's exception with the count unchanged. Witnesses (decide +kernel) run on 3.15.2."
    source := "docstring of put; Lib/queue.py:137-175; Lib/threading.py:331-378; Modules/_threadmodule.c:780-814"
    status := .proven, prop := ``Queue.QueuePutLaw, thm := some ``Queue.queuePutLaw_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of Lib/queue.py run in a subprocess with a timeout, same scripted clock and wakes; the unmutated copy gives the law's outcome): remaining < 0.0 (Full replaced by another wait: clock exhausted), no ShutDown check after the timed wait, unfinished_tasks not counted, remaining = timeout not re-read (never returns), bool(block) evaluated before the maxsize test (unbounded put with a raising __bool__ raises). Scope: the mutex and notify have no effect beyond letting the world's threads run; a signal handler raising inside a wait, timeouts other than int/float, and a __bool__ whose answer changes are out of scope. The 'timeout value is too large' branch is mirrored but unreachable for a float or int timeout on POSIX (no double in nanoseconds lies between PY_TIMEOUT_MAX * 1000 and 2**63)." },
  { id := "misc-queue-get-law", pyFile := "Lib/queue.py", pyFns := ["Queue.get"]
    statement := "For every queue organization, world, state, bool(block) outcome and int/float timeout: ShutDown first when shut down and empty; bool(block)'s exception; block false: Empty exactly when qsize() == 0, else _get; block true: the wait of put with the test not qsize() and ShutDown after a wait that left the queue shut down and empty, a negative timeout raising before time() is read even with items, Empty when endtime - time() <= 0.0; then _get on the state the wait left (its exception included), unfinished_tasks untouched. Witnesses (decide +kernel) run on 3.15.2."
    source := "docstring of get; Lib/queue.py:177-215; Lib/threading.py:331-378; Modules/_threadmodule.c:780-814"
    status := .proven, prop := ``Queue.QueueGetLaw, thm := some ``Queue.queueGetLaw_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of Lib/queue.py run in a subprocess with a timeout, same scripted clock and wakes; the unmutated copy gives the law's outcome): remaining < 0.0, ShutDown after a wait without the empty test (raises with an item queued by the waking thread), negative timeout only checked on an empty queue, endtime = timeout without reading the clock (Empty instead of the item a wake brings with clock [100.0, 100.25]). Scope as misc-queue-put-law." },
  { id := "misc-queue-shutdown", pyFile := "Lib/queue.py"
    pyFns := ["Queue.shutdown"]
    statement := "After shutdown put raises ShutDown; get drains what is queued and then raises ShutDown; immediate=True empties the queue and lowers unfinished_tasks by the number removed, not below 0."
    source := "docstring of shutdown"
    status := .proven, prop := ``Queue.ShutdownSemantics, thm := some ``Queue.shutdownSemantics_proven },
  { id := "misc-simplequeue-twins-blocking", pyFile := "Lib/queue.py"
    pyFns := ["_PySimpleQueue.empty", "_PySimpleQueue.qsize"]
    statement := "Where neither a timeout nor another thread is involved, _PySimpleQueue and _queue.SimpleQueue give the same results and contents: put with a block whose truth does not raise, put_nowait, get_nowait, get without a timeout with no other thread; empty() and qsize() read the same contents."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .proven, prop := ``Queue.SimpleQueueTwinsBlocking,
    thm := some ``Queue.simpleQueueTwinsBlocking_proven },
  { id := "misc-simplequeue-twins", pyFile := "Lib/queue.py"
    pyFns := ["_PySimpleQueue.get"]
    statement := "_PySimpleQueue.get and _queue.SimpleQueue.get agree for all arguments on a consistent queue with no other thread. False: with an item queued, get(True, float('inf')) raises OverflowError in C (the timeout is converted before the buffer is looked at) and returns the item in the twin."
    source := "invariant: C accelerator vs pure-Python twin; shared docstring"
    status := .refuted, prop := ``Queue.SimpleQueueGetTwins, thm := some ``Queue.simpleQueueGetTwins_refuted
    bug := some "textlibs-simplequeue-get-timeout"
    notes := "Earlier stated as proven over an Int timeout that skipped C's _PyTime_FromSecondsObject. python/cpython#156476 (block=False with a timeout) is fixed in 3.15.2; the old record is corelibs-pysimplequeue-nonblocking-timeout." },
  { id := "misc-simplequeue-get-twins-narrow", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.get"]
    statement := "With no other thread, on a consistent queue, the twins' get give the same result and contents (the twin's semaphore value the new length) whenever bool(block) raises, block is false (any timeout), there is no timeout and an item is queued, or the timeout is an int whose nanoseconds fit PyTime_t and an item is queued or it is negative."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .proven, prop := ``Queue.SimpleQueueGetTwinsNarrow, thm := some ``Queue.simpleQueueGetTwinsNarrow_proven
    notes := "Excluded cases are refutations: misc-simplequeue-twins (inf), textlibs-simplequeue-get-twins, -tiny-negative, -finite." },
  { id := "misc-simplequeue-get-twins-deadline", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.get"]
    statement := "With no other thread, an empty queue and an int timeout 0 <= n < 9223372037: C raises Empty, and so does the twin, with nothing changed, when its clock reading after the first wait has passed time() + n."
    source := "docstring of get; invariant: twins"
    status := .proven, prop := ``Queue.SimpleQueueGetTwinsDeadline, thm := some ``Queue.simpleQueueGetTwinsDeadline_proven },
  { id := "misc-simplequeue-put-twins", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.put"]
    statement := "_queue.SimpleQueue.put and _PySimpleQueue.put store the same item and return the same outcome for every block. False: the C clinic wrapper evaluates bool(block), so a raising __bool__ raises in C and stores nothing, while the twin ignores block."
    source := "docstrings of put: 'The optional block and timeout arguments are ignored'"
    status := .refuted, prop := ``Queue.SimpleQueuePutTwins, thm := some ``Queue.simpleQueuePutTwins_refuted
    bug := some "corelibs-queue-simplequeue-put-block" },
  { id := "misc-simplequeue-put-twins-narrow", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.put"]
    statement := "Whenever bool(block) does not raise, both put the item at the right of the same contents and return None, and the twin's semaphore value is the new length."
    source := "invariant: C accelerator vs pure-Python twin"
    status := .proven, prop := ``Queue.SimpleQueuePutTwinsNarrow, thm := some ``Queue.simpleQueuePutTwinsNarrow_proven },
  { id := "misc-pysimplequeue-init-law", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.__init__"]
    statement := "__init__ makes an empty deque and Semaphore(0) (its value < 0 test passes); from it get_nowait raises Empty and changes nothing, qsize() is 0, empty() is true, and put of any items then get_nowait returns them in order and returns to the new state."
    source := "docstring of _PySimpleQueue ('Simple, unbounded FIFO queue'); Lib/queue.py:325-327; Lib/threading.py:466-470"
    status := .proven, prop := ``Queue.PySimpleQueueInitLaw, thm := some ``Queue.pySimpleQueueInitLaw_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of Lib/queue.py run in a subprocess with a timeout, same scripted clock and wakes; the unmutated copy gives the law's outcome): Semaphore(1) (get_nowait on a new queue raises IndexError), deque([None]) (the first get returns None), deque(maxlen=1) (put 1, 2 then get returns 2 then IndexError)." },
  { id := "misc-pysimplequeue-put-law", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.put"]
    statement := "On every state, for every block (never evaluated, even a raising __bool__) and every timeout, put appends the item at the right and raises the semaphore value by one, returning None."
    source := "docstring of put; Lib/queue.py:329-336; Lib/threading.py:524-535"
    status := .proven, prop := ``Queue.PySimpleQueuePutLaw, thm := some ``Queue.pySimpleQueuePutLaw_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of Lib/queue.py run in a subprocess with a timeout, same scripted clock and wakes; the unmutated copy gives the law's outcome): no release (value stays 1), appendleft ([2, 1]), bool(block) evaluated (a raising __bool__ raises and stores nothing)." },
  { id := "misc-pysimplequeue-get-law", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.get"]
    statement := "For every world, state, bool(block) outcome and int/float timeout: bool(block)'s exception; block false drops the timeout and tries the semaphore once (Empty at 0, else value - 1 and popleft); block true: a negative timeout raises ValueError; at a positive value the item is taken without reading the clock (inf and NaN return it); at 0 without timeout it waits for a wake (get on the state it left) or forever; with a timeout endtime = time() + timeout, wait(timeout) (OverflowError/ValueError after the other threads ran), then each pass Empty once endtime - time() <= 0 or wait(endtime - time()); popleft of an empty deque is the IndexError after the value was taken. Witnesses (decide +kernel) run on 3.15.2."
    source := "docstring of get; Lib/queue.py:338-355; Lib/threading.py:477-520, :331-378; Modules/_threadmodule.c:780-814"
    status := .proven, prop := ``Queue.PySimpleQueueGetLaw, thm := some ``Queue.pySimpleQueueGetLaw_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of Lib/queue.py run in a subprocess with a timeout, same scripted clock and wakes; the unmutated copy gives the law's outcome): timeout kept when block is false (get(False, -1) with an item raises ValueError, the bug of python/cpython#156476), pop instead of popleft, timeout <= 0 rejected (get(True, 0) with an item raises), acquire(True, timeout) (get(False) on an empty queue blocks). Scope as misc-queue-put-law; the semaphore's notify and the condition's mutex have no effect beyond the world." },
  { id := "misc-pysimplequeue-put-nowait-law", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.put_nowait"]
    statement := "On every state put_nowait appends the item and raises the semaphore value by one, exactly as put with any arguments; the C twin's put_nowait appends the same item to the same contents."
    source := "docstring of put_nowait; Lib/queue.py:357-363"
    status := .proven, prop := ``Queue.PySimpleQueuePutNowaitLaw, thm := some ``Queue.pySimpleQueuePutNowaitLaw_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of Lib/queue.py run in a subprocess with a timeout, same scripted clock and wakes; the unmutated copy gives the law's outcome): append without release (value stays 1), appendleft plus release ([2, 1]), release without append ([1], value 2)." },
  { id := "misc-pysimplequeue-get-nowait-law", pyFile := "Lib/queue.py", pyFns := ["_PySimpleQueue.get_nowait"]
    statement := "On every state and in every world get_nowait is get(block=False): Empty with nothing changed at semaphore value 0; otherwise value - 1 and the head removed and returned, or popleft's IndexError when the deque is empty; on a consistent state the C twin's get_nowait gives the same result and contents."
    source := "docstring of get_nowait; Lib/queue.py:365-371"
    status := .proven, prop := ``Queue.PySimpleQueueGetNowaitLaw, thm := some ``Queue.pySimpleQueueGetNowaitLaw_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of Lib/queue.py run in a subprocess with a timeout, same scripted clock and wakes; the unmutated copy gives the law's outcome): popleft without acquire (value not taken; IndexError instead of Empty on an empty queue), the head returned without popping, get(block=True) (blocks on an empty queue)." }
]

def numbersEntries : List Entry := [
  { id := "misc-numbers-sub-rsub", pyFile := "Lib/numbers.py"
    pyFns := ["Complex.__sub__", "Complex.__rsub__"]
    statement := "For every subclass whose + and unary - implement an abelian group, __sub__ is x + (-y) and __rsub__ is y + (-x)."
    source := "docstrings of __sub__, __rsub__"
    status := .proven, prop := ``Numbers.ComplexSubRsub, thm := some ``Numbers.complexSubRsub_proven },
  { id := "misc-numbers-sub-neg-first", pyFile := "Lib/numbers.py"
    pyFns := ["Complex.__sub__", "Complex.__rsub__"]
    statement := "__sub__ and __rsub__ evaluate unary - first: its exception is the result."
    source := "invariant"
    status := .proven, prop := ``Numbers.ComplexSubNegFirst, thm := some ``Numbers.complexSubNegFirst_proven },
  { id := "misc-numbers-bool", pyFile := "Lib/numbers.py"
    pyFns := ["Complex.__bool__"]
    statement := "When == is equality of values, bool(x) is x != 0."
    source := "docstring of __bool__"
    status := .proven, prop := ``Numbers.ComplexBool, thm := some ``Numbers.complexBool_proven },
  { id := "misc-numbers-divmod", pyFile := "Lib/numbers.py"
    pyFns := ["Real.__divmod__", "Real.__rdivmod__"]
    statement := "__rdivmod__(self, other) is __divmod__(other, self), and // is evaluated before %."
    source := "docstrings of __divmod__, __rdivmod__"
    status := .proven, prop := ``Numbers.RealDivmod, thm := some ``Numbers.realDivmod_proven },
  { id := "misc-numbers-divmod-euclid", pyFile := "Lib/numbers.py"
    pyFns := ["Real.__divmod__"]
    statement := "Over the ints with Python's // and %, the pair from __divmod__ satisfies q * b + r = a for b != 0."
    source := "docstring of __divmod__"
    status := .proven, prop := ``Numbers.RealDivmodEuclid, thm := some ``Numbers.realDivmodEuclid_proven },
  { id := "misc-numbers-real-components", pyFile := "Lib/numbers.py"
    pyFns := ["Real.real", "Real.imag", "Real.conjugate", "Real.__complex__"]
    statement := "real and conjugate agree and are the number when + is the identity, imag is 0, and complex(x) is (float(x), 0)."
    source := "docstrings of Real.real, imag, conjugate, __complex__"
    status := .proven, prop := ``Numbers.RealComponents, thm := some ``Numbers.realComponents_proven },
  { id := "misc-numbers-integral-rational", pyFile := "Lib/numbers.py"
    pyFns := ["Integral.__float__", "Integral.numerator", "Integral.denominator", "Integral.__index__",
              "Rational.__float__"]
    statement := "Rational.__float__ on the Integral properties gives Integral.__float__ whenever n / 1 is float(n), and __index__ is int(self)."
    source := "docstrings of Integral, Rational.__float__"
    status := .proven, prop := ``Numbers.IntegralRationalAgree, thm := some ``Numbers.integralRationalAgree_proven },
  { id := "misc-numbers-abstract-stubs", pyFile := "Lib/numbers.py"
    pyFns := []
    statement := "Every abstract method raises NotImplementedError for every argument, except Complex.__complex__, which returns None."
    source := "bodies of the abstract methods"
    status := .proven, prop := ``Numbers.AbstractStubs, thm := some ``Numbers.abstractStubs_proven },
  { id := "misc-numbers-mixin-over-stub", pyFile := "Lib/numbers.py"
    pyFns := ["Complex.__sub__", "Complex.__rsub__"]
    statement := "A mixin over a primitive that is still abstract raises NotImplementedError; it cannot return a wrong number."
    source := "invariant"
    status := .proven, prop := ``Numbers.MixinOverStub, thm := some ``Numbers.mixinOverStub_proven }
]

def keywordEntries : List Entry := [
  { id := "misc-keyword-lists", pyFile := "Lib/keyword.py"
    pyFns := ["iskeyword", "issoftkeyword"]
    statement := "kwlist and softkwlist are duplicate-free and disjoint, and iskeyword, issoftkeyword decide membership."
    source := "Lib/keyword.py, generated from Grammar/python.gram"
    status := .proven, prop := ``Keyword.KeywordLists, thm := some ``Keyword.keywordLists_proven }
]

def typesEntries : List Entry := [
  { id := "misc-types-resolve-bases-twin", pyFile := "Lib/types.py"
    pyFns := ["resolve_bases"]
    statement := "types.resolve_bases and update_bases in bltinmodule.c give the same result, exception and identity of the tuple, for every object model."
    source := "PEP 560, Doc/library/types.rst"
    status := .proven, prop := ``Types.ResolveBasesTwin, thm := some ``Types.resolveBasesTwin_proven },
  { id := "misc-types-resolve-bases-flat", pyFile := "Lib/types.py"
    pyFns := ["resolve_bases"]
    statement := "resolve_bases replaces each base with __mro_entries__ in place by the tuple it returns, keeps the others in order, and returns the original object exactly when no base has the method."
    source := "docstring of resolve_bases, PEP 560"
    status := .proven, prop := ``Types.ResolveBasesFlat, thm := some ``Types.resolveBasesFlat_proven },
  { id := "misc-types-calculate-meta", pyFile := "Lib/types.py"
    pyFns := ["_calculate_meta"]
    statement := "When issubclass is a preorder, _calculate_meta returns a subclass of the candidate and of every base's metaclass, or raises the metaclass conflict TypeError."
    source := "docstring of _calculate_meta"
    status := .proven, prop := ``Types.CalculateMetaWinner, thm := some ``Types.calculateMetaWinner_proven },
  { id := "misc-types-prepare-class-meta", pyFile := "Lib/types.py"
    pyFns := ["prepare_class"]
    statement := "A metaclass entry of kwds is removed and the other keywords stay in order."
    source := "docstring of prepare_class"
    status := .proven, prop := ``Types.PrepareClassMeta, thm := some ``Types.prepareClassMeta_proven },
  { id := "misc-types-prepare-class-default", pyFile := "Lib/types.py"
    pyFns := ["prepare_class"]
    statement := "Without metaclass and bases the candidate is type; a candidate that is no class skips _calculate_meta; __prepare__ is called with the remaining keywords."
    source := "docstring of prepare_class"
    status := .proven, prop := ``Types.PrepareClassDefault, thm := some ``Types.prepareClassDefault_proven },
  { id := "misc-types-new-class-orig-bases", pyFile := "Lib/types.py"
    pyFns := ["new_class"]
    statement := "__orig_bases__ is written, with the original bases, exactly when resolution changed the bases; the metaclass gets the resolved tuple and runs after exec_body."
    source := "docstring of new_class, PEP 560"
    status := .proven, prop := ``Types.NewClassOrigBases, thm := some ``Types.newClassOrigBases_proven },
  { id := "misc-types-get-original-bases", pyFile := "Lib/types.py"
    pyFns := ["get_original_bases"]
    statement := "get_original_bases returns __orig_bases__ from the class's own __dict__, else __bases__, and raises TypeError on anything else."
    source := "docstring of get_original_bases"
    status := .proven, prop := ``Types.GetOriginalBases, thm := some ``Types.getOriginalBases_proven },
  { id := "misc-types-dca-accessors", pyFile := "Lib/types.py"
    pyFns := ["DynamicClassAttribute.__init__", "DynamicClassAttribute.getter",
              "DynamicClassAttribute.setter", "DynamicClassAttribute.deleter"]
    statement := "getter, setter and deleter each replace one function and keep the others and overwrite_doc."
    source := "comment Lib/types.py:217"
    status := .proven, prop := ``Types.DcaAccessors, thm := some ``Types.dcaAccessors_proven },
  { id := "misc-types-dca-doc", pyFile := "Lib/types.py"
    pyFns := ["DynamicClassAttribute.__init__", "DynamicClassAttribute.getter"]
    statement := "An explicit truthy doc stays through getter; otherwise __doc__ is fget's and getter takes the new fget's."
    source := "comment Lib/types.py:217"
    status := .proven, prop := ``Types.DcaDoc, thm := some ``Types.dcaDoc_proven },
  { id := "misc-types-dca-descriptor", pyFile := "Lib/types.py"
    pyFns := ["DynamicClassAttribute.__get__", "DynamicClassAttribute.__set__",
              "DynamicClassAttribute.__delete__"]
    statement := "Class access raises AttributeError unless fget is abstract; instance access calls fget; a missing function raises AttributeError with the source's message."
    source := "docstring of DynamicClassAttribute"
    status := .proven, prop := ``Types.DcaDescriptor, thm := some ``Types.dcaDescriptor_proven },
  { id := "misc-types-generator-wrapper", pyFile := "Lib/types.py"
    pyFns := ["_GeneratorWrapper.__init__", "_GeneratorWrapper.send", "_GeneratorWrapper.throw",
              "_GeneratorWrapper.close", "_GeneratorWrapper.gi_code", "_GeneratorWrapper.gi_frame",
              "_GeneratorWrapper.gi_running", "_GeneratorWrapper.gi_yieldfrom",
              "_GeneratorWrapper.gi_suspended", "_GeneratorWrapper.__next__",
              "_GeneratorWrapper.__iter__"]
    statement := "For every wrapped object and operation sequence, results through _GeneratorWrapper are those of the object; __iter__ returns the generator exactly when it is a native one."
    source := "invariant"
    status := .proven, prop := ``Types.WrapperTransparent, thm := some ``Types.wrapperTransparent_proven },
  { id := "misc-types-generator-states", pyFile := "Lib/types.py"
    pyFns := ["_GeneratorWrapper.gi_state", "_GeneratorWrapper.cr_state"]
    statement := "gi_state is the state of the wrapped object and cr_state the same state in a coroutine's names, and a read that raises raises through both."
    source := "Lib/types.py:286-291"
    status := .proven, prop := ``Types.WrapperStates, thm := some ``Types.wrapperStates_proven },
  { id := "misc-types-coroutine", pyFile := "Lib/types.py"
    pyFns := ["coroutine"]
    statement := "coroutine rejects non-callables, returns coroutine functions as they are, adds CO_ITERABLE_COROUTINE to generator functions, and wraps the rest."
    source := "Doc/library/types.rst"
    status := .proven, prop := ``Types.CoroutineCases, thm := some ``Types.coroutineCases_proven },
  { id := "misc-types-coroutine-wrapped", pyFile := "Lib/types.py"
    pyFns := ["coroutine"]
    statement := "wrapped wraps exactly generators in the collections.abc sense that are no coroutines and no iterable coroutines."
    source := "comments Lib/types.py:341-351"
    status := .proven, prop := ``Types.WrappedDecision, thm := some ``Types.wrappedDecision_proven }
]

def contextlibEntries : List Entry := [
  { id := "misc-ctx-abstract-bases", pyFile := "Lib/contextlib.py"
    pyFns := ["AbstractContextManager.__subclasshook__", "AbstractAsyncContextManager.__subclasshook__"]
    statement := "__subclasshook__ is True exactly when all methods are found with a non-None nearest definition, NotImplemented otherwise and on a subclass."
    source := "docstrings of the ABCs"
    status := .proven, prop := ``Contextlib.AbstractBases, thm := some ``Contextlib.abstractBases_proven },
  { id := "misc-ctx-subclasshook-none", pyFile := "Lib/contextlib.py"
    pyFns := ["AbstractContextManager.__subclasshook__", "AbstractAsyncContextManager.__subclasshook__"]
    statement := "A None in the class body hides an inherited method from __subclasshook__."
    source := "Lib/_collections_abc.py:108-118"
    status := .proven, prop := ``Contextlib.SubclassHookNone, thm := some ``Contextlib.subclassHookNone_proven },
  { id := "misc-ctx-decorator", pyFile := "Lib/contextlib.py"
    pyFns := []
    statement := "A decorated plain function is its body inside with self._recreate_cm(); a failing recreation does not run the function."
    source := "docstring of ContextDecorator"
    status := .proven, prop := ``Contextlib.DecoratorIsWith, thm := some ``Contextlib.decoratorIsWith_proven
    notes := "The plain-function branch of ContextDecorator.__call__, including a failing recreation; misc-ctx-decorator-call covers the whole method." },
  { id := "misc-ctx-decorator-call", pyFile := "Lib/contextlib.py"
    pyFns := ["ContextDecorator.__call__"]
    statement := "ContextDecorator.__call__ tests isasyncgenfunction, iscoroutinefunction, isgeneratorfunction in that order, any of which may raise, then update_wrapper on the inner function of the first kind that matched; the plain inner runs func inside with self._recreate_cm(); the generator, coroutine and async generator inners, driven by any send/throw/close requests, keep the with (and closing/aclosing of the generator) open across every suspension and exit only when the frame returns or raises, with that outcome; yield from and await forward every request to the delegate; the async generator re-yield loop forwards nothing."
    source := "docs of ContextDecorator (3.15)"
    status := .proven, prop := ``Contextlib.ContextDecoratorCall, thm := some ``Contextlib.contextDecoratorCall_proven },
  { id := "misc-actx-decorator-call", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncContextDecorator.__call__"]
    statement := "AsyncContextDecorator.__call__ dispatches like ContextDecorator.__call__; every inner is a coroutine or async generator: the plain one runs func inside async with self._recreate_cm() when awaited, the generator one re-yields a synchronous generator's items inside async with and closing, the coroutine one keeps async with open across await func(...), the async generator one keeps async with and aclosing open across the re-yield loop, which forwards nothing."
    source := "docs of AsyncContextDecorator (3.15)"
    status := .proven, prop := ``Contextlib.AsyncContextDecoratorCall, thm := some ``Contextlib.asyncContextDecoratorCall_proven },
  { id := "misc-actx-decorator-unawaited", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncContextDecorator.__call__"]
    statement := "When the decorated callable's call returns an awaitable but inspect does not call it a coroutine function (an object with an async __call__, a functools.wraps wrapper returning a coroutine), awaiting the wrapper runs that awaitable inside async with, as 3.14 did and as the 3.15 coroutine branch does."
    source := "Lib/contextlib.py@3.14 inner (return await func(...)); Doc/whatsnew/3.15.rst: keep the context manager open across await"
    status := .refuted, prop := ``Contextlib.AsyncPlainAwaitsAwaitable, thm := some ``Contextlib.asyncPlainAwaitsAwaitable_refuted
    bug := some "corelibs-asyncctxdecorator-unawaited" },
  { id := "misc-ctx-gcm-init", pyFile := "Lib/contextlib.py"
    pyFns := ["_GeneratorContextManagerBase.__init__"]
    statement := "__init__ calls func first and fails with it; __doc__ is func.__doc__ unless None or missing (AttributeError), then the class's; another exception from the lookup propagates."
    source := "Lib/contextlib.py:170-177, comment :173"
    status := .proven, prop := ``Contextlib.GcmInitCases, thm := some ``Contextlib.gcmInitCases_proven },
  { id := "misc-ctx-recreate", pyFile := "Lib/contextlib.py"
    pyFns := ["_GeneratorContextManagerBase._recreate_cm"]
    statement := "_recreate_cm is __init__ with the stored arguments while they are there, and after any __enter__ the AttributeError for func."
    source := "comment Lib/contextlib.py:185-187"
    status := .proven, prop := ``Contextlib.RecreateFresh, thm := some ``Contextlib.recreateFresh_proven },
  { id := "misc-ctx-enter", pyFile := "Lib/contextlib.py"
    pyFns := ["_GeneratorContextManager.__enter__"]
    statement := "__enter__ returns the yielded value, turns a stop into RuntimeError(\"generator didn't yield\"), lets other exceptions through, and is one-shot."
    source := "Lib/contextlib.py:198-205"
    status := .proven, prop := ``Contextlib.EnterCases, thm := some ``Contextlib.enterCases_proven },
  { id := "misc-ctx-exit-no-exception", pyFile := "Lib/contextlib.py"
    pyFns := ["_GeneratorContextManager.__exit__"]
    statement := "__exit__(None, None, None) gives False for a generator that ends, RuntimeError after close for one that yields, and passes other exceptions."
    source := "Lib/contextlib.py:208-217"
    status := .proven, prop := ``Contextlib.ExitNoException, thm := some ``Contextlib.exitNoException_proven },
  { id := "misc-ctx-exit-throw-cases", pyFile := "Lib/contextlib.py"
    pyFns := ["_GeneratorContextManager.__exit__"]
    statement := "For every generator, __exit__ with an exception does what the comments of the source say in each branch of throw: yield, stop, value back, wrapped value, other exception."
    source := "comments Lib/contextlib.py:226-254"
    status := .proven, prop := ``Contextlib.ExitThrowCases, thm := some ``Contextlib.exitThrowCases_proven },
  { id := "misc-ctx-exit-value-none", pyFile := "Lib/contextlib.py"
    pyFns := ["_GeneratorContextManager.__exit__"]
    statement := "__exit__(typ, None, tb) instantiates typ first: its exception is the result with the generator untouched, else it is __exit__ with the new instance."
    source := "comment Lib/contextlib.py:220-221"
    status := .proven, prop := ``Contextlib.ExitValueNone, thm := some ``Contextlib.exitValueNone_proven },
  { id := "misc-ctx-exit-never-raises-value", pyFile := "Lib/contextlib.py"
    pyFns := ["_GeneratorContextManager.__exit__"]
    statement := "On every generator whose close() does not raise value, __exit__ never raises the exception passed in."
    source := "comment Lib/contextlib.py:249-254"
    status := .proven, prop := ``Contextlib.ExitNeverRaisesValue, thm := some ``Contextlib.exitNeverRaisesValue_proven },
  { id := "misc-ctx-try-finally", pyFile := "Lib/contextlib.py"
    pyFns := ["contextmanager", "_GeneratorContextManagerBase.__init__", "_GeneratorContextManager.__enter__",
              "_GeneratorContextManager.__exit__"]
    statement := "Calling a @contextmanager function calls func at once; with a generator that yields once and finishes, the with statement is the try/finally of the docstring: the body's value, or the same exception object."
    source := "docstring of contextmanager"
    status := .proven, prop := ``Contextlib.ContextmanagerTryFinally,
    thm := some ``Contextlib.contextmanagerTryFinally_proven
    notes := "The decoration, @wraps(func), is misc-ctx-wraps." },
  { id := "misc-ctx-wraps", pyFile := "Lib/contextlib.py"
    pyFns := ["contextmanager", "asynccontextmanager"]
    statement := "@wraps(func) on helper: Placeholder is refused; func's attributes are read in WRAPPER_ASSIGNMENTS order and copied, helper keeps its own where AttributeError is raised, the first setter refusal (non-str __name__/__qualname__, bad __annotate__, non-tuple __type_params__) or other exception stops it, func.__dict__ is merged and __wrapped__ is func last."
    source := "Lib/contextlib.py:365, :398; Lib/functools.py:35-77; Objects/funcobject.c setters"
    status := .proven, prop := ``Contextlib.ContextmanagerWraps, thm := some ``Contextlib.contextmanagerWraps_proven },
  { id := "misc-ctx-async-twin", pyFile := "Lib/contextlib.py"
    pyFns := ["_AsyncGeneratorContextManager.__aexit__", "_GeneratorContextManager.__exit__"]
    statement := "When neither value nor the raised exception is a stop exception, __aexit__ and __exit__ give the same result on the same generator behaviour."
    source := "invariant: sync and async siblings"
    status := .proven, prop := ``Contextlib.AsyncTwinExit, thm := some ``Contextlib.asyncTwinExit_proven },
  { id := "misc-ctx-aenter", pyFile := "Lib/contextlib.py"
    pyFns := ["_AsyncGeneratorContextManager.__aenter__"]
    statement := "__aenter__ returns the value, turns StopAsyncIteration into RuntimeError(\"generator didn't yield\"), a StopIteration into RuntimeError(\"coroutine raised StopIteration\") with it as cause and context, lets others through, and is one-shot."
    source := "Lib/contextlib.py:271-278; Python/intrinsics.c:141-182"
    status := .proven, prop := ``Contextlib.AEnterCases, thm := some ``Contextlib.aEnterCases_proven },
  { id := "misc-ctx-aexit-no-exception", pyFile := "Lib/contextlib.py"
    pyFns := ["_AsyncGeneratorContextManager.__aexit__"]
    statement := "__aexit__(None, None, None) gives False for an async generator that ends, RuntimeError after aclose for one that yields, the coroutine's RuntimeError for a StopIteration, and passes other exceptions."
    source := "Lib/contextlib.py:281-290; Python/intrinsics.c:141-182"
    status := .proven, prop := ``Contextlib.AExitNoException, thm := some ``Contextlib.aExitNoException_proven },
  { id := "misc-ctx-aexit-throw-cases", pyFile := "Lib/contextlib.py"
    pyFns := ["_AsyncGeneratorContextManager.__aexit__"]
    statement := "For every async generator, __aexit__ with an exception does what the comments say in each branch of athrow, and a StopIteration it raises leaves as the coroutine's RuntimeError."
    source := "comments Lib/contextlib.py:299-327; Python/intrinsics.c:141-182"
    status := .proven, prop := ``Contextlib.AExitThrowCases, thm := some ``Contextlib.aExitThrowCases_proven },
  { id := "misc-ctx-aexit-value-none", pyFile := "Lib/contextlib.py"
    pyFns := ["_AsyncGeneratorContextManager.__aexit__"]
    statement := "__aexit__(typ, None, tb) instantiates typ first: its exception is the result (a StopIteration as the coroutine's RuntimeError) with the generator untouched, else it is __aexit__ with the new instance."
    source := "comment Lib/contextlib.py:293-294"
    status := .proven, prop := ``Contextlib.AExitValueNone, thm := some ``Contextlib.aExitValueNone_proven },
  { id := "misc-ctx-async-try-finally", pyFile := "Lib/contextlib.py"
    pyFns := ["asynccontextmanager", "_GeneratorContextManagerBase.__init__",
              "_AsyncGeneratorContextManager.__aenter__", "_AsyncGeneratorContextManager.__aexit__"]
    statement := "Calling an @asynccontextmanager function calls func at once; with an async generator that yields once and finishes, async with is the try/finally of the docstring."
    source := "docstring of asynccontextmanager"
    status := .proven, prop := ``Contextlib.AContextmanagerTryFinally,
    thm := some ``Contextlib.aContextmanagerTryFinally_proven
    notes := "The decoration, @wraps(func), is misc-ctx-wraps." },
  { id := "misc-ctx-closing", pyFile := "Lib/contextlib.py"
    pyFns := ["closing.__exit__"]
    statement := "For every close(), with closing(x) binds x and is try/finally x.close(): close runs once after the block, its exception replaces the outcome, and nothing is suppressed."
    source := "docstring of closing"
    status := .proven, prop := ``Contextlib.ClosingTryFinally, thm := some ``Contextlib.closingTryFinally_proven },
  { id := "misc-ctx-aclosing", pyFile := "Lib/contextlib.py"
    pyFns := ["aclosing.__aexit__"]
    statement := "For every aclose(), async with aclosing(x) is try/finally await x.aclose(); a StopIteration from aclose leaves __aexit__ as the coroutine's RuntimeError."
    source := "docstring of aclosing; Python/intrinsics.c:141-182"
    status := .proven, prop := ``Contextlib.AClosingTryFinally, thm := some ``Contextlib.aClosingTryFinally_proven },
  { id := "misc-ctx-redirect", pyFile := "Lib/contextlib.py"
    pyFns := ["_RedirectStream.__init__", "_RedirectStream.__enter__", "_RedirectStream.__exit__"]
    statement := "__enter__ installs and returns the target and the matching __exit__ restores the stream and the object's state, re-entrantly; a missing sys stream raises in __enter__ with nothing appended; a new object saves nothing, so __exit__ alone is IndexError, and its first enter/exit pair returns it to its initial state."
    source := "comment Lib/contextlib.py:461"
    status := .proven, prop := ``Contextlib.RedirectRestores, thm := some ``Contextlib.redirectRestores_proven },
  { id := "misc-ctx-chdir", pyFile := "Lib/contextlib.py"
    pyFns := ["chdir.__init__", "chdir.__enter__", "chdir.__exit__"]
    statement := "The matching __exit__ returns to the directory __enter__ found; a failing os.getcwd pushes nothing; a failing os.chdir propagates, in __enter__ with the directory saved, in __exit__ with it popped; a new chdir(p) has an empty stack, so __exit__ alone is IndexError, and its first __enter__ goes to p."
    source := "docstring of chdir"
    status := .proven, prop := ``Contextlib.ChdirRestores, thm := some ``Contextlib.chdirRestores_proven },
  { id := "misc-ctx-suppress-issubclass", pyFile := "Lib/contextlib.py"
    pyFns := ["suppress.__exit__"]
    statement := "suppress.__exit__ tests exctype: None gives None; issubclass(exctype, self._exceptions) true gives True, its exception comes through, false gives False for a non-group class and the TypeError for a non-class."
    source := "docstring of suppress; comment Lib/contextlib.py:513-521"
    status := .proven, prop := ``Contextlib.SuppressIssubclass, thm := some ``Contextlib.suppressIssubclass_proven },
  { id := "misc-ctx-suppress-issubtuple", pyFile := "Lib/contextlib.py"
    pyFns := ["suppress.__exit__"]
    statement := "issubclass over the items: the concrete test for plain classes, a __subclasscheck__ that answers True or raises decides and stops, False passes on; a non-class exctype or item is a TypeError when reached."
    source := "comment Lib/contextlib.py:513-521; Objects/abstract.c:2732-2789"
    status := .proven, prop := ``Contextlib.IssubTupleCases, thm := some ``Contextlib.issubTupleCases_proven },
  { id := "misc-ctx-suppress-derive", pyFile := "Lib/contextlib.py"
    pyFns := ["suppress.__exit__"]
    statement := "For a group of unmatched leaves the rest is what the group class's derive makes: its exception comes through, a non-group is TypeError, a group is raised with the original's cause and traceback and the handled exception as context; an item that is no exception class is get_matcher_type's TypeError before derive. For a flat group with some leaves matched and some not, for every derive: derive runs on the matched leaves first, and its exception or non-group result is raised though the match is discarded; then derive on the rest decides the outcome as above."
    source := "Doc/library/contextlib.rst: re-raised in a new group created using the original group's derive(); Objects/exceptions.c:1151-1196, :1374-1420"
    status := .proven, prop := ``Contextlib.SuppressGroupDerive, thm := some ``Contextlib.suppressGroupDerive_proven },
  { id := "misc-ctx-suppress-group-consistent", pyFile := "Lib/contextlib.py"
    pyFns := ["suppress.__exit__"]
    statement := "A group of leaves each of which suppress suppresses alone is suppressed."
    source := "Doc/library/contextlib.rst: suppressed exceptions are removed from the group; comment Lib/contextlib.py:513-521"
    status := .refuted, prop := ``Contextlib.SuppressGroupConsistent,
    thm := some ``Contextlib.suppressGroupConsistent_refuted
    bug := some "corelibs-suppress-group-virtual-subclass"
    notes := "issubclass honours __subclasscheck__, ExceptionGroup.split matches concretely." },
  { id := "misc-ctx-suppress-split-refusals", pyFile := "Lib/contextlib.py"
    pyFns := ["suppress.__exit__"]
    statement := "For a group class that issubclass did not match, split fails: AttributeError for a None or non-group excinst, get_matcher_type's TypeError for an item issubclass accepted that is no exception class (ABC, nested tuple, union), each chained to the handled exception."
    source := "Lib/contextlib.py:526-527; Objects/exceptions.c:1245-1276"
    status := .proven, prop := ``Contextlib.SuppressSplitRefusals,
    thm := some ``Contextlib.suppressSplitRefusals_proven },
  { id := "misc-ctx-suppress-nested", pyFile := "Lib/contextlib.py"
    pyFns := ["suppress.__exit__"]
    statement := "For plain classes and the builtin derive, a group not suppressed whole is get_matcher_type's TypeError if a class is no exception class; else it is suppressed when every leaf is under a matching node, and otherwise a new group with exactly the other leaves in order and the original's message, cause and traceback is raised; existing objects keep their data."
    source := "Doc/library/contextlib.rst: suppressed exceptions are removed from the group, the rest re-raised in a new group"
    status := .proven, prop := ``Contextlib.SuppressNested, thm := some ``Contextlib.suppressNested_proven },
  { id := "misc-ctx-lookup-special-is-special", pyFile := "Lib/contextlib.py"
    pyFns := ["_lookup_special"]
    statement := "getattr_static(type(obj), name) finds what the interpreter's special-method lookup on type(obj) finds."
    source := "comment Lib/contextlib.py:535; Objects/typeobject.c:2990-3002"
    status := .refuted, prop := ``Contextlib.LookupSpecialIsSpecial,
    thm := some ``Contextlib.lookupSpecialIsSpecial_refuted
    bug := some "corelibs-exitstack-lookup-special-metaclass"
    notes := "getattr_static also searches the metaclass of a type (Lib/inspect.py:1796-1803)." },
  { id := "misc-ctx-exit-matches-nested", pyFile := "Lib/contextlib.py"
    pyFns := ["ExitStack.__exit__"]
    statement := "For every stack and behaviour of the callbacks, the exception leaving a with ExitStack() block is the one leaving the equivalent nested with statements; with no exception passed in __exit__ never returns True."
    source := "comment Lib/contextlib.py:634-635, :651-652"
    status := .proven, prop := ``Contextlib.ExitMatchesNested, thm := some ``Contextlib.exitMatchesNested_proven
    notes := "__context__ is outside the statement: it differs in the open python/cpython#102201." },
  { id := "misc-ctx-exit-lifo", pyFile := "Lib/contextlib.py"
    pyFns := ["ExitStack.__exit__"]
    statement := "Callbacks run from the last pushed to the first, each once, and the stack ends empty, when the walk of _fix_exception_context ends."
    source := "comment Lib/contextlib.py:651"
    status := .proven, prop := ``Contextlib.ExitLifo, thm := some ``Contextlib.exitLifo_proven },
  { id := "misc-ctx-exit-runs-lifo", pyFile := "Lib/contextlib.py"
    pyFns := ["_BaseExitStack._push_exit_callback", "ExitStack.__exit__"]
    statement := "After any sequence of registrations, ExitStack.__exit__ calls the entries from the last registered to the first, each once, and leaves the stack empty, when the walk of _fix_exception_context ends."
    source := "comment Lib/contextlib.py:651-652"
    status := .proven, prop := ``Contextlib.ExitRunsLifo, thm := some ``Contextlib.exitRunsLifo_proven },
  { id := "misc-ctx-exit-terminates", pyFile := "Lib/contextlib.py"
    pyFns := ["ExitStack.__exit__"]
    statement := "ExitStack.__exit__ terminates for every exception a callback raises."
    source := "invariant: no hang; Python/errors.c:203-205 guards the same walk against pre-existing cycles"
    status := .refuted, prop := ``Contextlib.ExitStackTerminates,
    thm := some ``Contextlib.exitStackTerminates_refuted
    bug := some "corelibs-exitstack-context-cycle-hang"
    notes := "A cycle in __context__ that contains neither None, old_exc nor frame_exc keeps the while 1 of _fix_exception_context running." },
  { id := "misc-ctx-exit-keeps-context-acyclic", pyFile := "Lib/contextlib.py"
    pyFns := ["ExitStack.__exit__"]
    statement := "ExitStack.__exit__ does not create a cycle in __context__ when the callbacks do not."
    source := "comment Lib/contextlib.py:634-635; Python/errors.c:203-208 keeps nested with statements acyclic"
    status := .refuted, prop := ``Contextlib.ExitKeepsContextAcyclic,
    thm := some ``Contextlib.exitKeepsContextAcyclic_refuted
    bug := some "corelibs-exitstack-context-cycle-hang"
    notes := "A callback re-raising an exception that is in the chain of the current one: new_exc.__context__ = old_exc closes a cycle." },
  { id := "misc-ctx-aexit-terminates", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncExitStack.__aexit__"]
    statement := "AsyncExitStack.__aexit__ terminates for every exception an awaited callback raises."
    source := "invariant: no hang; Python/errors.c:203-205 guards the same walk against pre-existing cycles"
    status := .refuted, prop := ``Contextlib.AExitTerminates,
    thm := some ``Contextlib.aExitTerminates_refuted
    bug := some "corelibs-exitstack-context-cycle-hang"
    notes := "The copy of _fix_exception_context at Lib/contextlib.py:768-780 has the same while 1." },
  { id := "misc-ctx-aexit-keeps-context-acyclic", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncExitStack.__aexit__"]
    statement := "AsyncExitStack.__aexit__ does not create a cycle in __context__ when the callbacks do not."
    source := "comment Lib/contextlib.py:765-766; Python/errors.c:203-208 keeps nested with statements acyclic"
    status := .refuted, prop := ``Contextlib.AExitKeepsContextAcyclic,
    thm := some ``Contextlib.aExitKeepsContextAcyclic_refuted
    bug := some "corelibs-exitstack-context-cycle-hang"
    notes := "Two awaited callbacks, the second re-raising an exception in the chain of the first's: :780 closes a cycle." },
  { id := "misc-ctx-stack-registration", pyFile := "Lib/contextlib.py"
    pyFns := ["_BaseExitStack.push", "_BaseExitStack.enter_context", "_BaseExitStack.callback",
              "_BaseExitStack._push_exit_callback", "AsyncExitStack.push_async_exit",
              "AsyncExitStack.push_async_callback"]
    statement := "push registers what _lookup_special gives or the callable, registers nothing if __get__ raises, and returns its argument; callback registers a wrapper with __wrapped__ and returns the callable; enter_context looks up __enter__ then __exit__ before running anything and pushes only after __enter__ succeeded; async entries carry is_sync False."
    source := "docstrings of _BaseExitStack; comments Lib/contextlib.py:576, :609, :739, :752"
    status := .proven, prop := ``Contextlib.StackRegistration, thm := some ``Contextlib.stackRegistration_proven },
  { id := "misc-ctx-pop-all", pyFile := "Lib/contextlib.py"
    pyFns := ["_BaseExitStack.pop_all"]
    statement := "pop_all makes the new instance first; if that raises, self keeps every callback; otherwise the new instance gets the deque and self is empty."
    source := "docstring of pop_all"
    status := .proven, prop := ``Contextlib.PopAllMoves, thm := some ``Contextlib.popAllMoves_proven },
  { id := "misc-ctx-lookup-special", pyFile := "Lib/contextlib.py"
    pyFns := ["_lookup_special"]
    statement := "_lookup_special gives the default when the type has no such attribute, the object itself for a class or an object with no __get__, and otherwise what __get__ gave, including its exception."
    source := "Lib/contextlib.py:534-542; Lib/inspect.py:2420-2426"
    status := .proven, prop := ``Contextlib.LookupSpecialFollowsDescriptor,
    thm := some ``Contextlib.lookupSpecialFollowsDescriptor_proven },
  { id := "misc-ctx-callback-cannot-suppress", pyFile := "Lib/contextlib.py"
    pyFns := ["_BaseExitStack._create_cb_wrapper", "_BaseExitStack.callback"]
    statement := "The wrapper of callback ignores the exception details and returns false, so it cannot suppress: a stack of one callback exits with false."
    source := "docstring of callback"
    status := .proven, prop := ``Contextlib.CallbackCannotSuppress, thm := some ``Contextlib.callbackCannotSuppress_proven },
  { id := "misc-ctx-async-callback-cannot-suppress", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncExitStack._create_async_cb_wrapper", "AsyncExitStack.push_async_callback"]
    statement := "The async wrapper ignores the details and gives None; an exception comes through, a StopIteration as the coroutine's RuntimeError; a stack of one async callback exits with false."
    source := "docstring of push_async_callback; Python/intrinsics.c:141-182"
    status := .proven, prop := ``Contextlib.AsyncCallbackCannotSuppress,
    thm := some ``Contextlib.asyncCallbackCannotSuppress_proven },
  { id := "misc-ctx-aenter-context", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncExitStack.enter_async_context"]
    statement := "enter_async_context returns the awaited __aenter__ result and pushes __aexit__ after it with is_sync False; a failing lookup or __aenter__ pushes nothing and comes through, a StopIteration as the coroutine's RuntimeError; a missing method is the TypeError."
    source := "docstring of enter_async_context; Python/intrinsics.c:141-182"
    status := .proven, prop := ``Contextlib.AEnterContextCases, thm := some ``Contextlib.aEnterContextCases_proven },
  { id := "misc-ctx-enter-context-refusals", pyFile := "Lib/contextlib.py"
    pyFns := ["_BaseExitStack.enter_context", "AsyncExitStack.enter_async_context"]
    statement := "A missing enter method, or a missing exit method after a found enter method, is TypeError(msg) before anything runs, with the stack unchanged and the exception being handled at the call (where the coroutine is awaited) as __context__."
    source := "Lib/contextlib.py:584-593, :715-724"
    status := .proven, prop := ``Contextlib.EnterContextRefusals,
    thm := some ``Contextlib.enterContextRefusals_proven },
  { id := "misc-ctx-close-matches-nested", pyFile := "Lib/contextlib.py"
    pyFns := ["ExitStack.close"]
    statement := "close() raises what nested with statements with no exception raise, and otherwise returns None, also when a callback returns true."
    source := "docstring of close"
    status := .proven, prop := ``Contextlib.CloseMatchesNested, thm := some ``Contextlib.closeMatchesNested_proven },
  { id := "misc-ctx-aexit-matches-nested", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncExitStack.__aexit__"]
    statement := "For every stack of sync and async entries, AsyncExitStack.__aexit__ runs the callbacks as nested async with and with statements do and gives what leaves them, a raised StopIteration as the coroutine's RuntimeError; with no exception passed in it never returns True."
    source := "comment Lib/contextlib.py:765-766, :782-783"
    status := .proven, prop := ``Contextlib.AExitMatchesNested, thm := some ``Contextlib.aExitMatchesNested_proven },
  { id := "misc-ctx-aclose-matches-nested", pyFile := "Lib/contextlib.py"
    pyFns := ["AsyncExitStack.aclose"]
    statement := "aclose() raises what nested async with statements with no exception raise, after the coroutine boundary, and otherwise returns None."
    source := "docstring of aclose"
    status := .proven, prop := ``Contextlib.ACloseMatchesNested, thm := some ``Contextlib.aCloseMatchesNested_proven }
]

def weakrefEntries : List Entry := [
  { id := "misc-wvd-iters", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.items", "WeakValueDictionary.keys", "WeakValueDictionary.itervaluerefs", "WeakValueDictionary.values", "WeakValueDictionary.valuerefs"]
    statement := "The generators take the snapshot at the first next(), ignore later changes, and read each reference in the world of that call; drained they give the live items, keys, values and every reference; valuerefs lists the stored references."
    source := "Lib/weakref.py:173-202, 245-255"
    status := .proven, prop := ``Weakref.WVD.WvdIters, thm := some ``Weakref.WVD.wvdIters_proven },
  { id := "misc-wvd-popitem", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.popitem"]
    statement := "popitem returns the last live item, dropping dead entries behind it, and raises KeyError when none is left."
    source := "collections.abc.MutableMapping"
    status := .proven, prop := ``Weakref.WVD.WvdPopitem, thm := some ``Weakref.WVD.wvdPopitem_proven },
  { id := "misc-wvd-copy", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.copy"]
    statement := "For identity keys copy gives a new dictionary with the removing callback and the same live items in order."
    source := "Doc/library/weakref.rst"
    status := .proven, prop := ``Weakref.WVD.WvdCopy, thm := some ``Weakref.WVD.wvdCopy_proven },
  { id := "misc-wvd-or", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.__or__", "WeakValueDictionary.__ror__", "WeakValueDictionary.__ior__"]
    statement := "In d | other other's value wins, in other | d a live value of d wins, a non-Mapping gives NotImplemented; |= stores dict(pairs) of an iterable and leaves d on failure."
    source := "PEP 584"
    status := .proven, prop := ``Weakref.WVD.WvdOr, thm := some ``Weakref.WVD.wvdOr_proven },
  { id := "misc-wvd-update", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.update"]
    statement := "A failing hasattr, items() or dict() changes nothing; items are stored in turn, keywords after, and the first failure stops there with the earlier items kept."
    source := "Lib/weakref.py:235-243"
    status := .proven, prop := ``Weakref.WVD.WvdUpdate, thm := some ``Weakref.WVD.wvdUpdate_proven },
  { id := "misc-wvd-init", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.__init__"]
    statement := "WeakValueDictionary() is empty, a failing other raises, and a list of pairs gives the items of dict(pairs) and then the keywords."
    source := "Lib/weakref.py:104-113"
    status := .proven, prop := ``Weakref.WVD.WvdInit, thm := some ``Weakref.WVD.wvdInit_proven },
  { id := "misc-wkd-iters", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.items", "WeakKeyDictionary.keys", "WeakKeyDictionary.values", "WeakKeyDictionary.keyrefs"]
    statement := "The generators take the snapshot at the first next(), ignore later changes, and read each key in the world of that call; drained they give the live items, keys and values; keyrefs lists the stored refs."
    source := "Lib/weakref.py:366-395"
    status := .proven, prop := ``Weakref.WKD.WkdIters, thm := some ``Weakref.WKD.wkdIters_proven },
  { id := "misc-wkd-copy-or", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.copy", "WeakKeyDictionary.__or__", "WeakKeyDictionary.__ror__"]
    statement := "For hashable keys a copy maps every live key to its value; in d | other a key of other takes its value, in other | d a live key of d keeps its value; a non-Mapping gives NotImplemented."
    source := "PEP 584"
    status := .proven, prop := ``Weakref.WKD.WkdCopyOr, thm := some ``Weakref.WKD.wkdCopyOr_proven },
  { id := "misc-wkd-update", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.update", "WeakKeyDictionary.__ior__", "WeakKeyDictionary.__init__"]
    statement := "Keywords are refused before dict is applied; a failing hasattr, items(), iter() or dict() changes nothing; items are stored in turn and the first failure stops with the earlier ones kept; |= is update; __init__ holds dict's items."
    source := "Lib/weakref.py:309-320, 410-424"
    status := .proven, prop := ``Weakref.WKD.WkdUpdate, thm := some ``Weakref.WKD.wkdUpdate_proven },
  { id := "misc-wvd-lookup", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.__getitem__", "WeakValueDictionary.__contains__", "WeakValueDictionary.get"]
    statement := "in and get are d[key] with any KeyError caught; a raising __hash__ or same-hash __eq__ ends the read (TypeError renamed); for identity keys d[key] is the live value in items()."
    source := "Lib/weakref.py:115-171"
    status := .proven, prop := ``Weakref.WVD.WvdLookup, thm := some ``Weakref.WVD.wvdLookup_proven },
  { id := "misc-wvd-writes", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.__setitem__", "WeakValueDictionary.__delitem__"]
    statement := "KeyedRef refuses an int before the key is hashed; a raising hash ends the store; a store reads back for any keys; del removes the found entry; for identity keys other keys are unchanged."
    source := "collections.abc.MutableMapping"
    status := .proven, prop := ``Weakref.WVD.WvdWrites, thm := some ``Weakref.WVD.wvdWrites_proven },
  { id := "misc-wvd-pop", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.pop"]
    statement := "pop answers an empty dict without hashing, catches only KeyError from the lookup, removes the found entry live or dead, and for identity keys leaves the key absent."
    source := "Lib/weakref.py:211-222"
    status := .proven, prop := ``Weakref.WVD.WvdPop, thm := some ``Weakref.WVD.wvdPop_proven },
  { id := "misc-wvd-pop-arity", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.pop"]
    statement := "WeakValueDictionary.pop with two or more defaults raises TypeError, as dict.pop and WeakKeyDictionary.pop do."
    source := "twin: WeakKeyDictionary.pop, dict.pop"
    status := .refuted, prop := ``Weakref.WVD.WvdPopArity, thm := some ``Weakref.WVD.wvdPopArity_refuted
    bug := some "corelibs-weakref-wvd-pop-arity" },
  { id := "misc-wvd-setdefault", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.setdefault"]
    statement := "The read catches KeyError and the store does not; for identity keys a live value is kept and a missing or dead one replaced by the default."
    source := "Lib/weakref.py:224-233"
    status := .proven, prop := ``Weakref.WVD.WvdSetdefault, thm := some ``Weakref.WVD.wvdSetdefault_proven },
  { id := "misc-wvd-death", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.__init__"]
    statement := "A death removes the object from the live items for any keys; for identity keys every entry with the removing callback leaves data and the others stay."
    source := "docstring of WeakValueDictionary"
    status := .proven, prop := ``Weakref.WVD.WvdDeath, thm := some ``Weakref.WVD.wvdDeath_proven },
  { id := "misc-keyedref-callback", pyFile := "Lib/weakref.py"
    pyFns := ["KeyedRef.__new__"]
    statement := "KeyedRef keeps the referent, the key and the callback it was made with: an entry stored with the removing callback leaves on death even after _remove is replaced, one stored with a no-op stays."
    source := "docstring of KeyedRef"
    status := .proven, prop := ``Weakref.WVD.KeyedRefCallback, thm := some ``Weakref.WVD.keyedRefCallback_proven },
  { id := "misc-wkd-lookup", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.__getitem__", "WeakKeyDictionary.get", "WeakKeyDictionary.__contains__"]
    statement := "An int key: in is False and the rest raise ref()'s TypeError; a raising referent __hash__ makes every read raise, in included; a raising __eq__ ends the read; hashable keys read the entry that compares equal."
    source := "Lib/weakref.py:322-364"
    status := .proven, prop := ``Weakref.WKD.WkdLookup, thm := some ``Weakref.WKD.wkdLookup_proven },
  { id := "misc-wkd-writes", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.__setitem__"]
    statement := "For hashable keys d[k] = v reads back, keeps the hash invariant and leaves unequal keys; a key never equal to itself adds an entry each time and reads KeyError."
    source := "collections.abc.MutableMapping"
    status := .proven, prop := ``Weakref.WKD.WkdWrites, thm := some ``Weakref.WKD.wkdWrites_proven },
  { id := "misc-wkd-pop-setdefault", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.__delitem__", "WeakKeyDictionary.pop", "WeakKeyDictionary.setdefault"]
    statement := "pop takes at most one default and answers an empty dict without hashing; del and pop remove the equal key's entry, after which it reads KeyError; setdefault keeps or stores."
    source := "collections.abc.MutableMapping"
    status := .proven, prop := ``Weakref.WKD.WkdPopSetdefault, thm := some ``Weakref.WKD.wkdPopSetdefault_proven },
  { id := "misc-wkd-death", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.__init__"]
    statement := "When a key dies the live items lose it whatever the keys do, every entry with the removing callback leaves data, and the others stay."
    source := "docstring of WeakKeyDictionary"
    status := .proven, prop := ``Weakref.WKD.WkdDeath, thm := some ``Weakref.WKD.wkdDeath_proven },
  { id := "misc-wkd-popitem", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.popitem"]
    statement := "popitem returns the last entry with a live key and raises KeyError when none is left."
    source := "collections.abc.MutableMapping"
    status := .proven, prop := ``Weakref.WKD.WkdPopitem, thm := some ``Weakref.WKD.wkdPopitem_proven },
  { id := "misc-wvd-deepcopy-sharing", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.__deepcopy__"]
    statement := "deepcopy keeps references consistent with memo: a key that refers back to the dictionary refers to its copy."
    source := "Doc/library/copy.rst:62-65"
    status := .refuted, prop := ``Weakref.DeepcopyKeepsSharing, thm := some ``Weakref.deepcopyKeepsSharing_wvd_refuted
    bug := some "corelibs-weakref-deepcopy-memo" },
  { id := "misc-wkd-deepcopy-sharing", pyFile := "Lib/weakref.py"
    pyFns := ["WeakKeyDictionary.__deepcopy__"]
    statement := "deepcopy keeps references consistent with memo: a value that refers back to the dictionary refers to its copy."
    source := "Doc/library/copy.rst:62-65"
    status := .refuted, prop := ``Weakref.DeepcopyKeepsSharing, thm := some ``Weakref.deepcopyKeepsSharing_wkd_refuted
    bug := some "corelibs-weakref-deepcopy-memo" },
  { id := "misc-deepcopy-loops", pyFile := "Lib/weakref.py"
    pyFns := ["WeakValueDictionary.__deepcopy__", "WeakKeyDictionary.__deepcopy__"]
    statement := "A raising self.__class__() or a raising deepcopy of a key or value ends __deepcopy__; with items that copy as themselves it gives the items of copy()."
    source := "Lib/weakref.py:151-158, 347-354"
    status := .proven, prop := ``Weakref.DeepcopyLoops, thm := some ``Weakref.deepcopyLoops_proven },
  { id := "misc-weakmethod-new", pyFile := "Lib/weakref.py"
    pyFns := ["WeakMethod.__new__", "WeakMethod.__call__"]
    statement := "__new__ turns an AttributeError into the bound-method TypeError, passes other errors, refuses an object or function ref() refuses; __call__ rebuilds the method while both live."
    source := "Lib/weakref.py:46-73"
    status := .proven, prop := ``Weakref.WeakMethodNew, thm := some ``Weakref.weakMethodNew_proven },
  { id := "misc-weakmethod-callback-once", pyFile := "Lib/weakref.py"
    pyFns := ["WeakMethod.__new__"]
    statement := "The callback of a WeakMethod runs at most once, at the first death of the object or the function."
    source := "Lib/weakref.py:53-60"
    status := .proven, prop := ``Weakref.WeakMethodCallbackOnce, thm := some ``Weakref.weakMethodCallbackOnce_proven },
  { id := "misc-weakmethod-compare", pyFile := "Lib/weakref.py"
    pyFns := ["WeakMethod.__eq__", "WeakMethod.__ne__"]
    statement := "__eq__ and __ne__ return the referents' own results (a false object as is, exceptions through); __ne__ uses the objects' __ne__; with the default __ne__ it is the negated truth of __eq__."
    source := "Lib/weakref.py:75-87"
    status := .proven, prop := ``Weakref.WeakMethodCompare, thm := some ``Weakref.weakMethodCompare_proven },
  { id := "misc-finalize-once", pyFile := "Lib/weakref.py"
    pyFns := ["finalize.__call__", "finalize.detach", "finalize.peek", "finalize.alive"]
    statement := "The first call runs the function and later ones return None; detach kills and peek keeps; shutdown stops the call."
    source := "docstring of finalize"
    status := .proven, prop := ``Weakref.Fin.FinalizeOnce, thm := some ``Weakref.Fin.finalizeOnce_proven },
  { id := "misc-finalize-atexit", pyFile := "Lib/weakref.py"
    pyFns := ["finalize.atexit"]
    statement := "The getter is False for a dead finalizer; the setter evaluates bool(value) only for a live one, passes its exception, and changes only that finalizer."
    source := "Lib/weakref.py:515-525"
    status := .proven, prop := ``Weakref.Fin.FinalizeAtexit, thm := some ``Weakref.Fin.finalizeAtexit_proven },
  { id := "misc-finalize-init", pyFile := "Lib/weakref.py"
    pyFns := ["finalize.__init__", "finalize.__repr__"]
    statement := "__init__ stores the _Info (object, function, atexit True, next index) and leaves the others; an int target registers nothing; __repr__ names type(self) and says dead for an unregistered or dead target."
    source := "docstring of finalize"
    status := .proven, prop := ``Weakref.Fin.FinalizeInit, thm := some ``Weakref.Fin.finalizeInit_proven },
  { id := "misc-finalize-select", pyFile := "Lib/weakref.py"
    pyFns := ["finalize._select_for_exit"]
    statement := "_select_for_exit is a permutation of the finalizers with atexit true, by ascending index."
    source := "comment Lib/weakref.py:538"
    status := .proven, prop := ``Weakref.Fin.SelectForExit, thm := some ``Weakref.Fin.selectForExit_proven },
  { id := "misc-finalize-exitfunc", pyFile := "Lib/weakref.py"
    pyFns := ["finalize._exitfunc"]
    statement := "With functions that neither fail nor create finalizers, _exitfunc runs each selected finalizer once, newest first, with gc disabled, then sets _shutdown and restores gc."
    source := "docstring of finalize"
    status := .proven, prop := ``Weakref.Fin.ExitfuncOrder, thm := some ``Weakref.Fin.exitfuncOrder_proven },
  { id := "misc-finalize-exitfunc-paths", pyFile := "Lib/weakref.py"
    pyFns := ["finalize._exitfunc"]
    statement := "An Exception goes to the hook and the loop goes on; a raising hook or a BaseException ends it; re-registering fails the assert; a dirty registry re-selects; _shutdown and gc are restored on every path."
    source := "Lib/weakref.py:543-576"
    status := .proven, prop := ``Weakref.Fin.ExitfuncPaths, thm := some ``Weakref.Fin.exitfuncPaths_proven }
]

def getoptScope : String := "Scope: Lib/getopt.py, 3.15.2. A str is its code points (lone surrogates included). args is a list of str, shortopts a str; longopts a str or any other object, which list() turns into str items and then returns or raises after any of them (iter() with the TypeError of a non-iterable, __next__, __len__ or __length_hint__), or whose __class__, which isinstance looks up first, raises an exception other than AttributeError before any item (isinstance ignores an AttributeError, and list() then runs); os.environ.get(\"POSIXLY_CORRECT\") is an input; args and POSIXLY_CORRECT are their values when getopt or gnu_getopt reads them, after list(longopts) has run (Lib/getopt.py:79-83, 111-130), since a longopts whose iteration runs code can change either, and args is then still a list of str; isinstance(longopts, str) is true exactly for a str (an object whose __class__ claims str, Lib/getopt.py:79, 111, is out of scope); the twin statements compare two calls that start from the same args and POSIXLY_CORRECT and whose list(longopts) gives the same items, then returns or raises the same exception, and leaves the same state (a one-shot iterator passed to both calls does not); gettext is the identity (no messages catalog for the locale); Lib/getopt.py's globals (GetoptError, _, os, its functions), the builtins it uses (isinstance, str, list, len, range, ValueError, Exception) and os.environ itself are those a fresh import gives, also after list(longopts) has run (an iteration that rebinds one or changes a class or function among them, as getopt.GetoptError = KeyError or a new GetoptError.__init__ does, is out of scope; one that changes what os.environ holds is not). A GetoptError is its msg, opt and args, and str() of it is msg (GetoptError.__str__ returns self.msg); each one Lib/getopt.py raises is as __init__ leaves it, and GetoptError(msg[, opt]) called directly takes a str msg and opt (docs: \"The argument to the exception is a string\"; str() of GetoptError(5) raises TypeError). One that longopts raises (from list() or __class__) reaches the caller unchanged, with whatever msg, opt and args it has then (reassigned, deleted so that the class's '' shows, or never set because __init__ never ran); it is in scope when its class is GetoptError itself, not a subclass, and its msg, opt and every item of its args are str. Any other exception longopts raises is its class name and str() (a PyExc), and is in scope when its str() returns and holds no lone surrogate. do_shorts appends to the caller's opts in place, so the list's contents are part of its outcome, also when it raises. do_shorts and do_longs called directly take opts and args as two different lists, as getopt and gnu_getopt always pass them (args is a new slice there): a call that passes one list as both is out of scope, since an append to opts then also lands in args (with xs = [], do_shorts(xs, 'ab', 'ab:', xs) appends ('-a', '') to xs and then takes that tuple as -b's argument). Subclasses of str and list that override methods are out of scope, and so are running out of memory or recursion depth and exceptions from signal handlers, which any call can raise. Difftest (difftest/corelibs_diff.py, misc area, misc.getopt): every module-level function called directly, getopt and gnu_getopt on random command lines over edge characters (':', '-', '+', '=', '?', non-ASCII, a surrogate) and on command lines built from declared options (clusters, attached and separate values, long names and their prefixes, '=' values, '--', '-'), longopts as str, list, tuple, a generator raising ValueError, an int, and a generator (after its items), a __len__ or a __class__ property raising a GetoptError made by GetoptError(msg[, opt]), then with msg, opt and args reassigned or msg and opt deleted, or by GetoptError.__new__ without __init__, POSIXLY_CORRECT unset, empty or non-empty, shortopts with a leading '-' or '+', GetoptError(msg[, opt]); compared: options, remaining arguments, whether getopt's remaining list is args itself, the caller's opts after do_longs/do_shorts, and every exception's class and message, with msg, opt, args and str() of a GetoptError: 50000/50000 on seeds 1, 2, 3, 81, 82."

def getoptEntries : List Entry := [
  { id := "misc-getopt-posix-twin", pyFile := "Lib/getopt.py"
    pyFns := ["getopt", "gnu_getopt"]
    statement := "gnu_getopt(args, '+' + s, l) in every environment and, with POSIXLY_CORRECT set to a non-empty string and s not starting with '-' or '+', gnu_getopt(args, s, l) give what getopt(args, s, l) gives: the same options, remaining arguments and exceptions, for every args, s, l, with args and POSIXLY_CORRECT as they stand after list(l) has run."
    source := "docs: gnu_getopt (\"If the first character of the option string is '+', or if the environment variable POSIXLY_CORRECT is set, then option processing stops as soon as a non-option argument is encountered.\")"
    status := .proven, prop := ``Getopt.GnuPosixTwin, thm := some ``Getopt.gnuPosixTwin_proven
    notes := getoptScope ++ " Only the identity of the remaining list differs: getopt returns args itself when it stops before reading any argument (args empty, or an operand or '-' first), and a new list after '--'. An empty POSIXLY_CORRECT counts as unset (Lib/getopt.py:125 tests its truth; python/cpython#159352, \"Honor empty POSIXLY_CORRECT in gnu_getopt\", was closed as not planned on 2026-10-14); misc-getopt-gnu-round-trip and misc-getopt-in-order-twin state gnu_getopt's GNU mode for that case." },
  { id := "misc-getopt-short-has-arg", pyFile := "Lib/getopt.py"
    pyFns := ["short_has_arg", "GetoptError.__init__"]
    statement := "short_has_arg(opt, shortopts): a one-letter opt other than ':' that occurs in shortopts gets False, True or '?' by the colons after its first occurrence (none, one, two or more); any other opt raises GetoptError with msg 'option -<opt> not recognized', opt and args (msg, opt)."
    source := "docs: getopt (\"options that require an argument followed by a colon (':') and options that accept an optional argument followed by two colons ('::')\"), docs: GetoptError"
    status := .proven, prop := ``Getopt.ShortHasArgSpec, thm := some ``Getopt.shortHasArgSpec_proven
    notes := getoptScope },
  { id := "misc-getopt-long-has-args", pyFile := "Lib/getopt.py"
    pyFns := ["long_has_args", "GetoptError.__init__"]
    statement := "long_has_args(opt, longopts): an exact entry wins in the order opt, opt=, opt=?; otherwise a prefix of exactly one entry gets that entry's name and kind; a prefix of none raises GetoptError 'option --<opt> not recognized', of two or more GetoptError naming them all in order; every GetoptError has args (msg, opt), and the assert never fails."
    source := "docs: getopt (\"Long options on the command line can be recognized so long as they provide a prefix of the option name that matches exactly one of the accepted options.\"), docs: GetoptError"
    status := .proven, prop := ``Getopt.LongHasArgsSpec, thm := some ``Getopt.longHasArgsSpec_proven
    notes := getoptScope },
  { id := "misc-getopt-round-trip", pyFile := "Lib/getopt.py"
    pyFns := ["getopt", "do_shorts", "short_has_arg", "do_longs", "long_has_args",
      "GetoptError.__init__"]
    statement := "For every shortopts, longopts (a list of str, or a str, which counts as a list of that one name) and list of declared options written as the docs describe (short clusters; a required value attached, as in -cfoo, or as the next argument; an optional value attached; long options by their name or by a prefix of it that matches exactly one entry, as --fo for foo; a required value after '=', as in --condition=foo, or as the next argument; an optional one after '=', as in --color=off, or left out, as in --color, giving ''), followed by '--' and any arguments, getopt returns exactly those (option, value) pairs in order, each long option under its full name, and the arguments after '--'; with nothing after the options, those pairs and []; followed by an operand ('-' or an argument not starting with '-') and any arguments, those pairs and the operand followed by those arguments unchanged, the remaining list being args itself exactly when there are no options; followed instead by an argument the docs say raises GetoptError, getopt raises that error, its msg written out: '-' and declared letters without an argument then a letter that requires one, with nothing after it ('option -<d> requires argument'); then an undeclared letter ('option -<c> not recognized'); '--p' for a long option n that requires a value, with nothing after it ('option --<n> requires argument'); '--p=v' for one that takes none ('option --<n> must not have an argument'); '--p' or '--p=v' for p a prefix of no entry ('option --<p> not recognized') or, with no entry exactly p, p= or p=?, of two or more ('option --<p> not a unique prefix; possible options: ' and those entries joined by ', '); opt the option's full name (the typed name for the last two) and args (msg, opt)."
    source := "docs: getopt (\"Each option-and-value pair returned has the option as its first element, prefixed with a hyphen for short options ... or two hyphens for long options ..., and the option argument as its second element, or an empty string if the option has no argument. The options occur in the list in the same order in which they were found\"; \"Long options on the command line can be recognized so long as they provide a prefix of the option name that matches exactly one of the accepted options. For example, if longopts is ['foo', 'frob'], the option --fo will match as --foo\"; \"after a non-option argument, all further arguments are considered also non-options\"; \"the second is the list of program arguments left after the option list was stripped (this is a trailing slice of args)\"; the examples -a -b -cfoo -d bar a1 a2, --condition=foo --testing --output-file abc.def -x a1 a2 and -Con -C --color=off --color a1 a2; \"If longopts is a string it gets treated as a list of a single element.\"), docs: gnu_getopt (\"The getopt() function stops processing options as soon as a non-option argument is encountered.\"), docs: GetoptError (\"raised when an unrecognized option is found in the argument list or when an option requiring an argument is given none ... For long options, an argument given to an option which does not require one will also cause this exception to be raised.\"; \"--f will not match uniquely, so GetoptError will be raised\")"
    status := .proven, prop := ``Getopt.GetoptRoundTrip, thm := some ``Getopt.getoptRoundTrip_proven
    notes := getoptScope ++ " Clusters put the options without an argument first; the first letter after '-' is not '-', a required value attached to its letter is not empty, and typed long names have no '=' (do_longs splits at the first '=') and are non-empty: '--' alone ends the options, and the success path of an empty name with a value ('--=v', which matches by the same prefix rule, since '' is a prefix of every entry) is not stated here, though its errors are. The identity of the remaining list is CPython's (Lib/getopt.py:85-90 rebind args to a slice for each option argument), not a documented promise." },
  { id := "misc-getopt-gnu-round-trip", pyFile := "Lib/getopt.py"
    pyFns := ["gnu_getopt", "do_shorts", "short_has_arg", "do_longs", "long_has_args",
      "GetoptError.__init__"]
    statement := "The declared options of misc-getopt-round-trip with operands ('-' or not starting with '-') between them, for every longopts (a list of str, or a str, which counts as a list of that one name). Default mode (shortopts without a leading '-' or '+', POSIXLY_CORRECT unset or empty; options and operands intermixed in any order): gnu_getopt returns the options' (option, value) pairs in order, each long option under its full name, and the operands in order; with '--' and any arguments after them, the operands followed by those arguments. Leading '-' (every environment; runs of operands each followed by options, then trailing operands): gnu_getopt returns, for each run in order, a (None, run) entry when the run is non-empty followed by its options' pairs, and the trailing operands; with '--' and any arguments after them, the trailing operands followed by those arguments. In both modes, an argument after such a command line that the docs say raises GetoptError raises that error, with the msg, opt and args misc-getopt-round-trip writes out."
    source := "docs: gnu_getopt (\"This function works like getopt(), except that GNU style scanning mode is used by default. This means that option and non-option arguments may be intermixed.\"; \"If the first character of the option string is '-', non-option arguments that are followed by options are added to the list of option-and-value pairs as a pair that has None as its first element and the list of non-option arguments as its second element. The second element of the gnu_getopt() result is a list of program arguments after the last option.\"; the example a1 -x a2 a3 a4 --long a5 a6), docs: getopt (\"If longopts is a string it gets treated as a list of a single element.\"), docs: GetoptError (\"raised when an unrecognized option is found in the argument list or when an option requiring an argument is given none ... For long options, an argument given to an option which does not require one will also cause this exception to be raised.\")"
    status := .proven, prop := ``Getopt.GnuRoundTrip, thm := some ``Getopt.gnuRoundTrip_proven
    notes := getoptScope ++ " In the leading '-' clause each run is all the operands between one option's arguments and the next option, so runs are maximal, which is how gnu_getopt groups them; operands after the last option are never put in a (None, [...]) entry." },
  { id := "misc-getopt-missing-arg-errors", pyFile := "Lib/getopt.py"
    pyFns := ["do_shorts", "short_has_arg", "do_longs", "long_has_args", "GetoptError.__init__"]
    statement := "For a cluster of letters declared without an argument followed by a letter d that requires one, ending the cluster with no argument left, do_shorts raises GetoptError 'option -<d> requires argument', and for such letters followed by an undeclared letter e (and anything after it), 'option -<e> not recognized', both with those earlier options left in the caller's opts; for a typed name p that is a long option n or a prefix of exactly that one entry, do_longs raises 'option --<n> requires argument' when n requires a value and none is left, and 'option --<n> must not have an argument' for p=value when n takes none; for a typed name p (with or without =value) that is a prefix of no entry, do_longs raises 'option --<p> not recognized', and when no entry is p, p= or p=? and p is a prefix of two or more, 'option --<p> not a unique prefix; possible options: ' with those entries in order joined by ', '; every GetoptError has opt the option's full name (the typed name for the last two) and args (msg, opt); GetoptError(msg) without opt has opt '' and args (msg, '')."
    source := "docs: GetoptError (\"raised when an unrecognized option is found in the argument list or when an option requiring an argument is given none ... For long options, an argument given to an option which does not require one will also cause this exception to be raised.\"; \"if there is no specific option to which the exception relates, opt is an empty string.\"), docs: getopt (\"if longopts is ['foo', 'frob'], ... --f will not match uniquely, so GetoptError will be raised\")"
    status := .proven, prop := ``Getopt.MissingArgErrors, thm := some ``Getopt.missingArgErrors_proven
    notes := getoptScope },
  { id := "misc-getopt-in-order-twin", pyFile := "Lib/getopt.py"
    pyFns := ["gnu_getopt"]
    statement := "For every args, s without a leading '-' or '+', longopts and POSIXLY_CORRECT unset or empty, with args and POSIXLY_CORRECT as they stand after list(longopts) has run, gnu_getopt(args, '-' + s, l) and gnu_getopt(args, s, l) raise the same exception, or both return: then the first has the second's (option, value) pairs in order, its (None, [...]) entries are non-empty, and their arguments followed by its remaining list are the second's remaining list."
    source := "docs: gnu_getopt (\"option and non-option arguments may be intermixed\"; \"If the first character of the option string is '-', non-option arguments that are followed by options are added to the list of option-and-value pairs as a pair that has None as its first element and the list of non-option arguments as its second element.\")"
    status := .proven, prop := ``Getopt.InOrderTwin, thm := some ``Getopt.inOrderTwin_proven
    notes := getoptScope },
  { id := "misc-getopt-only-getopt-error", pyFile := "Lib/getopt.py"
    pyFns := ["getopt", "gnu_getopt"]
    statement := "For every shortopts, longopts that is a str or another object that isinstance and list() turn into str items without raising, and args (a list of str) and environment as they stand after list(longopts) has run, an exception from getopt or gnu_getopt is a GetoptError: long_has_args's assert never fails, nothing else is raised, and the loops end. A longopts whose list() raises after any items (a non-iterable's TypeError included, and a __class__ whose lookup in isinstance raises something other than AttributeError) makes getopt and gnu_getopt raise that exception; a GetoptError keeps the msg, opt and args it has."
    source := "docs: GetoptError; docs: getopt (\"longopts, if specified, must be a list of strings\"; \"If longopts is a string it gets treated as a list of a single element.\"); invariant: no hang, no internal error, an iteration error propagates"
    status := .proven, prop := ``Getopt.OnlyGetoptError, thm := some ``Getopt.onlyGetoptError_proven
    notes := getoptScope ++ " list(longopts) runs before args, shortopts or the environment is read (Lib/getopt.py:79-82, 111-114), so its exception comes first, whatever they are." }
]

def entries : List Entry :=
  graphlibEntries ++ schedEntries ++ queueEntries ++ numbersEntries ++ keywordEntries ++
    typesEntries ++ contextlibEntries ++ weakrefEntries ++ getoptEntries

end PyLean.CoreLibs.Misc
