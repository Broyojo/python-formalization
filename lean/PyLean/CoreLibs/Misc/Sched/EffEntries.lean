import PyLean.Registry
import PyLean.CoreLibs.Misc.Sched.EffHeap
import PyLean.CoreLibs.Misc.Sched.EffWrong

/-! Registry entries of `Eff.lean`: `sched.scheduler` with arbitrary objects as times, priorities, clocks, delay functions and
actions. For each exact statement `EffWrong.lean` proves that only the mirror satisfies it, and refutes wrong functions. -/

namespace PyLean.CoreLibs.Misc.Sched

open PyLean.Registry

def effScope : String :=
  "Times, priorities, actions, the clock, the delay function and what comparisons and - give are arbitrary objects: each call of them is any function of the scheduler and the rest of the state, so it may raise anything, enter and cancel events, run the scheduler or replace timefunc and delayfunc. Out of scope: subclasses, assignments to _queue, _lock and _sequence_generator, __init__ called on a scheduler that is in use, other threads (in one thread the RLock changes nothing), MemoryError and RecursionError. Difftest: misc.sched with k = eff."

def schedEffEntries : List Entry := [
  { id := "misc-sched-init-any", pyFile := "Lib/sched.py", pyFns := ["scheduler.__init__"]
    statement := "scheduler(timefunc, delayfunc) has an empty queue, the first sequence number 0, and as timefunc and delayfunc the two objects given, time.monotonic and time.sleep for those left out. Nothing is called, and an earlier state of the object does not matter."
    source := "Doc/library/sched.rst, scheduler; Lib/sched.py:53-60", status := .proven
    prop := ``Eff.InitBody, thm := some ``Eff.initBody_proven, notes := effScope },
  { id := "misc-sched-enterabs-any", pyFile := "Lib/sched.py", pyFns := ["scheduler.enterabs"]
    statement := "enterabs makes an event of the time, priority and action given, the next sequence number, () for an argument left out and a new dict for kwargs left out. The number is used up and the event is at the end of the queue before anything is compared. Then it moves up: it is compared by < with its parent, and changes places with it while it is smaller. Two events are compared as tuples: the first items that are neither the same object nor equal decide, by the truth of <. The first exception is the outcome, with the event left in the queue where it was; a comparison that changed the length of the queue is RuntimeError 'list changed size during iteration'. Without an exception the event itself is returned."
    source := "docstring of enterabs; Lib/sched.py:62-76; Modules/_heapqmodule.c:25-68, 131-150; Objects/tupleobject.c:737-788", status := .proven
    prop := ``Eff.EnterabsBody, thm := some ``Eff.enterabsBody_proven, notes := effScope },
  { id := "misc-sched-cancel-any", pyFile := "Lib/sched.py", pyFns := ["scheduler.cancel"]
    statement := "cancel(x), x an event or any other object, compares the events of the queue with x from the front: the same object is equal and nothing is called; an event is equal when all six items are; for any other object the truth of event == x decides. The first that is equal is taken out, and no other. If none is, ValueError 'list.remove(x): x not in list'. An exception of a comparison is the outcome and cancel changes nothing. After the removal the rest is made a heap by siftup at the positions that heapify takes, in its order; an exception of one of these comparisons is the outcome, with the event gone and the rest in the order reached."
    source := "docstring of cancel; Lib/sched.py:87-96; Objects/listobject.c:3425-3445; Modules/_heapqmodule.c:70-118, 332-406", status := .proven
    prop := ``Eff.CancelBody, thm := some ``Eff.cancelBody_proven
    notes := effScope ++ " The loop over the queue has fuel, because an __eq__ can enter an event each time; the statement is for every fuel, and running out is no Python outcome." },
  { id := "misc-sched-empty-any", pyFile := "Lib/sched.py", pyFns := ["scheduler.empty"]
    statement := "In every state empty() is True exactly when no event is in the queue, else False; it compares nothing and changes nothing."
    source := "docstring of empty; Lib/sched.py:98-101", status := .proven
    prop := ``Eff.EmptyBody, thm := some ``Eff.emptyBody_proven, notes := effScope },
  { id := "misc-sched-run-any", pyFile := "Lib/sched.py", pyFns := ["scheduler.run"]
    statement := "run reads timefunc and delayfunc once, at the start. Each pass: with an empty queue it returns None. Else it looks at the first event, calls timefunc() for now, and tests event.time > now for truth. If true, blocking is tested: if false, event.time - now is returned; if true, delayfunc(event.time - now) is called and the next pass follows. If not, the event that is first by then is popped, the action of the event it looked at is called with its argument and kwargs, delayfunc(0) is called, and the next pass follows. The first exception of any of these is the outcome, in the state it leaves: that of an action comes after its event has left the queue."
    source := "docstring of run; Lib/sched.py:103-152; Modules/_heapqmodule.c:152-183", status := .proven
    prop := ``Eff.RunBody, thm := some ``Eff.runBody_proven
    notes := effScope ++ " The event popped differs from the one whose action runs only when timefunc or > changed the queue. A run need not end, so the loop has fuel; the statement is for every fuel, and running out is no Python outcome." },
  { id := "misc-sched-queue-any", pyFile := "Lib/sched.py", pyFns := ["scheduler.queue"]
    statement := "queue pops from a copy of the queue as often as it has events, and gives the events in the order popped. The scheduler is changed only by what the comparisons themselves do. An exception of a comparison is the outcome, but a StopIteration ends the list with the events popped before."
    source := "docstring of queue; Lib/sched.py:154-167; Modules/_heapqmodule.c:152-183", status := .proven
    prop := ``Eff.QueueBody, thm := some ``Eff.queueBody_proven, notes := effScope },
  { id := "misc-sched-heap-kept", pyFile := "Lib/sched.py"
    pyFns := ["scheduler.__init__", "scheduler.enterabs", "scheduler.cancel", "scheduler.run"]
    statement := "Let the times and priorities be numbers: == and < between them are as for their values, a strict total order (1 and 1.0 have one value; a NaN is excluded), and do nothing else. Call a scheduler good when its events have numbers as times and priorities and different sequence numbers below the next one, and its queue is a heap by (time, priority, sequence). A new scheduler is good. On a good one, enterabs succeeds, adds just its event, and leaves it good; cancel of an event in the queue succeeds, takes out just that event, and leaves it good; cancel of an event that is not there, with a sequence number that no event of the queue has, is a ValueError and changes nothing; the first event, which run looks at, is before all others, and popping it leaves the rest, good. run leaves a good scheduler good in every outcome, when the clock, the delay function, the actions, and >, - and the truth tests do."
    source := "Doc/library/sched.rst; docstrings of enterabs, cancel and run", status := .proven
    prop := ``Eff.HeapKept, thm := some ``Eff.heapKept_proven
    notes := "Numeric times are the documented precondition (Doc/library/sched.rst: timefunc returns a number). Actions, arguments and kwargs are arbitrary and never compared. The theorem takes the events of the queue with the identity or the sequence number of the cancelled event to be that event, which holds for what enterabs returns. Exact outcomes without these conditions: the misc-sched-*-any entries." },
  { id := "misc-sched-queue-in-order", pyFile := "Lib/sched.py", pyFns := ["scheduler.queue"]
    statement := "For a good scheduler (misc-sched-heap-kept), so after any enterabs, cancel and run, queue gives each event of the queue once, in the order of time, then priority, then sequence number, and changes nothing."
    source := "docstring of queue, 'An ordered list of upcoming events'", status := .proven
    prop := ``Eff.QueueInOrder, thm := some ``Eff.queueInOrder_proven
    notes := "Same precondition as misc-sched-heap-kept." }
]

end PyLean.CoreLibs.Misc.Sched
