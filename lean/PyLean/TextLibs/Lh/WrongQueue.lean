import PyLean.TextLibs.Lh.WrongDefs
import PyLean.TextLibs.Lh.FilesSpec
import PyLean.TextLibs.Lh.NetSpec
import PyLean.TextLibs.Lh.QueueSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/handlers.py that it is named after. -/

namespace PyLean.TextLibs.Lh
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `BufferingHandler.__init__`: without `[]`, as if it gave None, no or 0 -/
theorem lhBufferingHandler___init___wrong1 : Refuted (bufInit_only hW) (bufInit (skip "[]" hW)) :=
  bad (bufInit_only hW), (ob 0, ob 3), { tape := [ok (ob 5), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `BufferingHandler.__init__`: `capacity` is not set -/
theorem lhBufferingHandler___init___wrong2 : Refuted (bufInit_only hW) (bufInit (skip "capacity" hW)) :=
  bad (bufInit_only hW), (ob 3, ob 4), { tape := [ok (ob 4), { raise := some (errV "OSError" 1) }] }

/-- `BufferingHandler.__init__`: the attribute `capacity` has another name -/
theorem lhBufferingHandler___init___wrong3 : Refuted (bufInit_only hW) (bufInit (swap "capacity" "other" hW)) :=
  bad (bufInit_only hW), (ob 3, ob 4), { tape := [ok (ob 4), { raise := some (errV "OSError" 1) }] }

/-- `BufferingHandler.__init__`: all of it twice -/
theorem lhBufferingHandler___init___wrong4 : Refuted (bufInit_only hW) (fun a => again (bufInit hW a)) :=
  bad (bufInit_only hW), (ob 0, ob 0), { tape := [ok (ob 3), ok (ob 5), ok (ob 2), ok (ob 1)] }

/-- `BufferingHandler.shouldFlush`: `_ > _` in place of `_ >= _` -/
theorem lhBufferingHandler_shouldFlush_wrong1 : Refuted (bufShould_only hW) (bufShould (swap "_ >= _" "_ > _" hW)) :=
  bad (bufShould_only hW), (ob 5, ob 3), { tape := [ok (ob 0), is 1, ok (.int 2)] }

/-- `BufferingHandler.shouldFlush`: without `len(_)`, as if it gave None, no or 0 -/
theorem lhBufferingHandler_shouldFlush_wrong2 : Refuted (bufShould_only hW) (bufShould (skip "len(_)" hW)) :=
  bad (bufShould_only hW), (ob 3, ob 5), { tape := [ok (ob 1), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `BufferingHandler.shouldFlush`: the attribute `buffer` has another name -/
theorem lhBufferingHandler_shouldFlush_wrong3 : Refuted (bufShould_only hW) (bufShould (swap "buffer" "other" hW)) :=
  bad (bufShould_only hW), (ob 0, ob 3), { tape := [{ raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `BufferingHandler.shouldFlush`: the arguments of `_ >= _` the other way round -/
theorem lhBufferingHandler_shouldFlush_wrong4 : Refuted (bufShould_only hW) (bufShould (turn "_ >= _" hW)) :=
  bad (bufShould_only hW), (ob 5, ob 3), { tape := [ok (ob 0), is 1, ok (.int 2)] }

/-- `BufferingHandler.emit`: each truth is taken for its opposite -/
theorem lhBufferingHandler_emit_wrong1 : Refuted (bufEmit_only hW) (bufEmit (denyAll hW)) :=
  bad (bufEmit_only hW), (ob 0, ob 2), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), no] }

/-- `BufferingHandler.emit`: without `_.shouldFlush(_)`, as if it gave None, no or 0 -/
theorem lhBufferingHandler_emit_wrong2 : Refuted (bufEmit_only hW) (bufEmit (skip "_.shouldFlush(_)" hW)) :=
  bad (bufEmit_only hW), (ob 1, ob 1), { tape := [ok (ob 1), ok (ob 0), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `BufferingHandler.emit`: the attribute `buffer` has another name -/
theorem lhBufferingHandler_emit_wrong3 : Refuted (bufEmit_only hW) (bufEmit (swap "buffer" "other" hW)) :=
  bad (bufEmit_only hW), (ob 5, ob 4), { tape := [{ raise := some (errV "ValueError" 2) }] }

/-- `BufferingHandler.emit`: the arguments of `_.shouldFlush(_)` the other way round -/
theorem lhBufferingHandler_emit_wrong4 : Refuted (bufEmit_only hW) (bufEmit (turn "_.shouldFlush(_)" hW)) :=
  bad (bufEmit_only hW), (ob 4, ob 1), { tape := [ok (ob 4), ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `BufferingHandler.flush`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lhBufferingHandler_flush_wrong1 : Refuted (bufFlush_only hW) (bufFlush (skip "_.__enter__()" hW)) :=
  bad (bufFlush_only hW), (ob 1), { tape := [ok (ob 3), { raise := some (errV "ValueError" 0) }] }

/-- `BufferingHandler.flush`: the attribute `buffer` has another name -/
theorem lhBufferingHandler_flush_wrong2 : Refuted (bufFlush_only hW) (bufFlush (swap "buffer" "other" hW)) :=
  bad (bufFlush_only hW), (ob 0), { tape := [ok (ob 4), ok (ob 5), { raise := some (errV "OSError" 1) }, ok (ob 4)] }

/-- `BufferingHandler.flush`: all of it twice -/
theorem lhBufferingHandler_flush_wrong3 : Refuted (bufFlush_only hW) (fun a => again (bufFlush hW a)) :=
  bad (bufFlush_only hW), (ob 5), { tape := [ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 3), ok (ob 3)] }

/-- `BufferingHandler.flush`: without `_.clear()`, as if it gave None, no or 0 -/
theorem lhBufferingHandler_flush_wrong4 : Refuted (bufFlush_only hW) (bufFlush (skip "_.clear()" hW)) :=
  bad (bufFlush_only hW), (ob 5), { tape := [ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 3), ok (ob 3)] }

/-- `BufferingHandler.close` is not `closeIfFlushed`. -/
theorem lhBufferingHandler_close_wrong1 : Refuted (bufClose_only hW) (closeIfFlushed hW) :=
  bad (bufClose_only hW), (ob 4), { tape := [{ raise := some (errV "ValueError" 1) }, { raise := some (errV "ValueError" 2) }] }

/-- `BufferingHandler.close`: without `_.flush()`, as if it gave None, no or 0 -/
theorem lhBufferingHandler_close_wrong2 : Refuted (bufClose_only hW) (bufClose (skip "_.flush()" hW)) :=
  bad (bufClose_only hW), (ob 5), { tape := [ok (ob 3), ok (ob 4)] }

/-- `BufferingHandler.close`: all of it twice -/
theorem lhBufferingHandler_close_wrong3 : Refuted (bufClose_only hW) (fun a => again (bufClose hW a)) :=
  bad (bufClose_only hW), (ob 5), { tape := [ok (ob 3), ok (ob 4)] }

/-- `BufferingHandler.close`: without `logging.Handler.close(_)`, as if it gave None, no or 0 -/
theorem lhBufferingHandler_close_wrong4 : Refuted (bufClose_only hW) (bufClose (skip "logging.Handler.close(_)" hW)) :=
  bad (bufClose_only hW), (ob 5), { tape := [ok (ob 3), ok (ob 4)] }

/-- `MemoryHandler.__init__`: None is not known as None -/
theorem lhMemoryHandler___init___wrong1 : Refuted (memInit_only hW) (memInit (noNone hW)) :=
  bad (memInit_only hW), (ob 2, ⟨ob 5, some (.int 10), none, some none_⟩), { tape := [ok (ob 2), ok (ob 4), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `MemoryHandler.__init__`: without `BufferingHandler.__init__(_, _)`, as if it gave None, no or 0 -/
theorem lhMemoryHandler___init___wrong2 : Refuted (memInit_only hW) (memInit (skip "BufferingHandler.__init__(_, _)" hW)) :=
  bad (memInit_only hW), (ob 3, ⟨ob 0, some (.int 10), some none_, some none_⟩), { tape := [{ raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `MemoryHandler.__init__`: `flushOnClose` is not set -/
theorem lhMemoryHandler___init___wrong3 : Refuted (memInit_only hW) (memInit (skip "flushOnClose" hW)) :=
  bad (memInit_only hW), (ob 1, ⟨ob 3, some (.int 10), some none_, some none_⟩), { tape := [ok (ob 0), ok (ob 3), ok (ob 0), ok (ob 4)] }

/-- `MemoryHandler.__init__`: the attribute `flushOnClose` has another name -/
theorem lhMemoryHandler___init___wrong4 : Refuted (memInit_only hW) (memInit (swap "flushOnClose" "other" hW)) :=
  bad (memInit_only hW), (ob 1, ⟨ob 3, some (.int 10), some none_, some none_⟩), { tape := [ok (ob 0), ok (ob 3), ok (ob 0), ok (ob 4)] }

/-- `MemoryHandler.shouldFlush`: each truth is taken for its opposite -/
theorem lhMemoryHandler_shouldFlush_wrong1 : Refuted (memShould_only hW) (memShould (denyAll hW)) :=
  bad (memShould_only hW), (ob 2, ob 4), { tape := [ok (ob 4), is 2, ok (.int 0)] }

/-- `MemoryHandler.shouldFlush`: without `len(_)`, as if it gave None, no or 0 -/
theorem lhMemoryHandler_shouldFlush_wrong2 : Refuted (memShould_only hW) (memShould (skip "len(_)" hW)) :=
  bad (memShould_only hW), (ob 0, ob 5), { tape := [ok (ob 4), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `MemoryHandler.shouldFlush`: the attribute `levelno` has another name -/
theorem lhMemoryHandler_shouldFlush_wrong3 : Refuted (memShould_only hW) (memShould (swap "levelno" "other" hW)) :=
  bad (memShould_only hW), (ob 4, ob 5), { tape := [ok (ob 0), is 0, ok (.int 1), ok (ob 0), { raise := some (errV "ValueError" 1) }] }

/-- `MemoryHandler.shouldFlush`: the arguments of `_ >= _` the other way round -/
theorem lhMemoryHandler_shouldFlush_wrong4 : Refuted (memShould_only hW) (memShould (turn "_ >= _" hW)) :=
  bad (memShould_only hW), (ob 2, ob 4), { tape := [ok (ob 4), is 2, ok (.int 0)] }

/-- `MemoryHandler.setTarget`: without `_.__exit__()`, as if it gave None, no or 0 -/
theorem lhMemoryHandler_setTarget_wrong1 : Refuted (setTarget_only hW) (setTarget (skip "_.__exit__()" hW)) :=
  bad (setTarget_only hW), (ob 1, ob 3), { tape := [ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 3)] }

/-- `MemoryHandler.setTarget`: `target` is not set -/
theorem lhMemoryHandler_setTarget_wrong2 : Refuted (setTarget_only hW) (setTarget (skip "target" hW)) :=
  bad (setTarget_only hW), (ob 1, ob 3), { tape := [ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 3)] }

/-- `MemoryHandler.setTarget`: the attribute `target` has another name -/
theorem lhMemoryHandler_setTarget_wrong3 : Refuted (setTarget_only hW) (setTarget (swap "target" "other" hW)) :=
  bad (setTarget_only hW), (ob 1, ob 3), { tape := [ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 3)] }

/-- `MemoryHandler.setTarget`: all of it twice -/
theorem lhMemoryHandler_setTarget_wrong4 : Refuted (setTarget_only hW) (fun a => again (setTarget hW a)) :=
  bad (setTarget_only hW), (ob 1, ob 3), { tape := [ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 3)] }

/-- `MemoryHandler.flush` is not `flushLoses`. -/
theorem lhMemoryHandler_flush_wrong1 : Refuted (memFlush_only hW fuel) (flushLoses hW fuel) :=
  bad (memFlush_only hW fuel), (ob 3), { tape := [ok (ob 3), ok (ob 2), ok (ob 0), no, ok (ob 3)] }

/-- `MemoryHandler.flush` is not `flushOnce`. -/
theorem lhMemoryHandler_flush_wrong2 : Refuted (memFlush_only hW fuel) (flushOnce hW fuel) :=
  bad (memFlush_only hW fuel), (ob 4), { tape := [ok (ob 1), ok (ob 5), ok (ob 5), yes, ok (ob 3), ok (ob 2), { stop := false, o := ob 2 }, { raise := some (errV "KeyboardInterrupt" 0) }, ok (ob 4)] }

/-- `MemoryHandler.flush`: each truth is taken for its opposite -/
theorem lhMemoryHandler_flush_wrong3 : Refuted (memFlush_only hW fuel) (memFlush (denyAll hW) fuel) :=
  bad (memFlush_only hW fuel), (ob 3), { tape := [ok (ob 3), ok (ob 2), ok (ob 0), no, ok (ob 3)] }

/-- `MemoryHandler.flush`: without `_.__enter__()`, as if it gave None, no or 0 -/
theorem lhMemoryHandler_flush_wrong4 : Refuted (memFlush_only hW fuel) (memFlush (skip "_.__enter__()" hW) fuel) :=
  bad (memFlush_only hW fuel), (ob 4), { tape := [ok (ob 4), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `MemoryHandler.flush`: the attribute `target` has another name -/
theorem lhMemoryHandler_flush_wrong5 : Refuted (memFlush_only hW fuel) (memFlush (swap "target" "other" hW) fuel) :=
  bad (memFlush_only hW fuel), (ob 0), { tape := [ok (ob 1), ok (ob 5), { raise := some (errV "OSError" 2) }, { raise := some (errV "OSError" 0) }] }

/-- `MemoryHandler.close` is not `closeUntarget`. -/
theorem lhMemoryHandler_close_wrong1 : Refuted (memClose_only hW) (closeUntarget hW) :=
  bad (memClose_only hW), (ob 5), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }, { raise := some (errV "ValueError" 2) }] }

/-- `MemoryHandler.close`: each truth is taken for its opposite -/
theorem lhMemoryHandler_close_wrong2 : Refuted (memClose_only hW) (memClose (denyAll hW)) :=
  bad (memClose_only hW), (ob 5), { tape := [ok (ob 4), no, { raise := some (errV "ValueError" 2) }] }

/-- `MemoryHandler.close`: None is not known as None -/
theorem lhMemoryHandler_close_wrong3 : Refuted (memClose_only hW) (memClose (noNone hW)) :=
  bad (memClose_only hW), (ob 3), { tape := [ok (ob 3), { raise := some (errV "KeyboardInterrupt" 0) }, ok (ob 1), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 0) }, ok (ob 4)] }

/-- `MemoryHandler.close`: without `_.__exit__()`, as if it gave None, no or 0 -/
theorem lhMemoryHandler_close_wrong4 : Refuted (memClose_only hW) (memClose (skip "_.__exit__()" hW)) :=
  bad (memClose_only hW), (ob 3), { tape := [ok (ob 3), { raise := some (errV "KeyboardInterrupt" 0) }, ok (ob 1), ok (ob 5), { raise := some (errV "KeyboardInterrupt" 0) }, ok (ob 4)] }

/-- `QueueHandler.__init__`: None is not known as None -/
theorem lhQueueHandler___init___wrong1 : Refuted (queueInit_only hW) (queueInit (noNone hW)) :=
  bad (queueInit_only hW), (ob 3, ob 3), { tape := [ok (ob 2), ok (ob 1), ok (ob 5)] }

/-- `QueueHandler.__init__`: without `logging.Handler.__init__(_)`, as if it gave None, no or 0 -/
theorem lhQueueHandler___init___wrong2 : Refuted (queueInit_only hW) (queueInit (skip "logging.Handler.__init__(_)" hW)) :=
  bad (queueInit_only hW), (ob 0, ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `QueueHandler.__init__`: `listener` is not set -/
theorem lhQueueHandler___init___wrong3 : Refuted (queueInit_only hW) (queueInit (skip "listener" hW)) :=
  bad (queueInit_only hW), (ob 3, ob 3), { tape := [ok (ob 2), ok (ob 1), ok (ob 5)] }

/-- `QueueHandler.__init__`: the attribute `listener` has another name -/
theorem lhQueueHandler___init___wrong4 : Refuted (queueInit_only hW) (queueInit (swap "listener" "other" hW)) :=
  bad (queueInit_only hW), (ob 3, ob 3), { tape := [ok (ob 2), ok (ob 1), ok (ob 5)] }

/-- `QueueHandler.enqueue`: without `_.put_nowait(_)`, as if it gave None, no or 0 -/
theorem lhQueueHandler_enqueue_wrong1 : Refuted (enqueue_only hW) (enqueue (skip "_.put_nowait(_)" hW)) :=
  bad (enqueue_only hW), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 1)] }

/-- `QueueHandler.enqueue`: the attribute `queue` has another name -/
theorem lhQueueHandler_enqueue_wrong2 : Refuted (enqueue_only hW) (enqueue (swap "queue" "other" hW)) :=
  bad (enqueue_only hW), (ob 0, ob 3), { tape := [{ raise := some (errV "ValueError" 2) }] }

/-- `QueueHandler.enqueue`: the arguments of `_.put_nowait(_)` the other way round -/
theorem lhQueueHandler_enqueue_wrong3 : Refuted (enqueue_only hW) (enqueue (turn "_.put_nowait(_)" hW)) :=
  bad (enqueue_only hW), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 1)] }

/-- `QueueHandler.enqueue`: all of it twice -/
theorem lhQueueHandler_enqueue_wrong4 : Refuted (enqueue_only hW) (fun a => again (enqueue hW a)) :=
  bad (enqueue_only hW), (ob 2, ob 2), { tape := [ok (ob 4), ok (ob 1)] }

/-- `QueueHandler.prepare`: None is not known as None -/
theorem lhQueueHandler_prepare_wrong1 : Refuted (prepare_only hW) (prepare (noNone hW)) :=
  bad (prepare_only hW), (ob 2, ob 5), { tape := [ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 4), { raise := some (errV "ValueError" 1) }] }

/-- `QueueHandler.prepare`: without `_.format(_)`, as if it gave None, no or 0 -/
theorem lhQueueHandler_prepare_wrong2 : Refuted (prepare_only hW) (prepare (skip "_.format(_)" hW)) :=
  bad (prepare_only hW), (ob 5, ob 2), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `QueueHandler.prepare`: `args` is not set -/
theorem lhQueueHandler_prepare_wrong3 : Refuted (prepare_only hW) (prepare (skip "args" hW)) :=
  bad (prepare_only hW), (ob 2, ob 5), { tape := [ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 4), { raise := some (errV "ValueError" 1) }] }

/-- `QueueHandler.prepare`: the attribute `args` has another name -/
theorem lhQueueHandler_prepare_wrong4 : Refuted (prepare_only hW) (prepare (swap "args" "other" hW)) :=
  bad (prepare_only hW), (ob 2, ob 5), { tape := [ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 4), { raise := some (errV "ValueError" 1) }] }

/-- `QueueHandler.emit`: no `except Exception` -/
theorem lhQueueHandler_emit_wrong1 : Refuted (queueEmit_only hW) (queueEmit (lose "Exception" hW)) :=
  bad (queueEmit_only hW), (ob 0, ob 3), { tape := [{ raise := some (errV "ValueError" 0) }, ok (ob 0)] }

/-- `QueueHandler.emit`: without `_.prepare(_)`, as if it gave None, no or 0 -/
theorem lhQueueHandler_emit_wrong2 : Refuted (queueEmit_only hW) (queueEmit (skip "_.prepare(_)" hW)) :=
  bad (queueEmit_only hW), (ob 2, ob 1), { tape := [{ raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `QueueHandler.emit`: the arguments of `_.prepare(_)` the other way round -/
theorem lhQueueHandler_emit_wrong3 : Refuted (queueEmit_only hW) (queueEmit (turn "_.prepare(_)" hW)) :=
  bad (queueEmit_only hW), (ob 2, ob 1), { tape := [{ raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `QueueHandler.emit`: all of it twice -/
theorem lhQueueHandler_emit_wrong4 : Refuted (queueEmit_only hW) (fun a => again (queueEmit hW a)) :=
  bad (queueEmit_only hW), (ob 5, ob 2), { tape := [ok (ob 1), ok (ob 5)] }

/-- `QueueListener.__init__`: None is not known as None -/
theorem lhQueueListener___init___wrong1 : Refuted (listenerInit_only hW) (listenerInit (noNone hW)) :=
  bad (listenerInit_only hW), (ob 1, ob 1, [], none), { tape := [ok (ob 5), ok (ob 1), { raise := some (errV "ValueError" 2) }] }

/-- `QueueListener.__init__`: `respect_handler_level` is not set -/
theorem lhQueueListener___init___wrong2 : Refuted (listenerInit_only hW) (listenerInit (skip "respect_handler_level" hW)) :=
  bad (listenerInit_only hW), (ob 5, ob 0, [], some none_), { tape := [ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 3)] }

/-- `QueueListener.__init__`: the attribute `handlers` has another name -/
theorem lhQueueListener___init___wrong3 : Refuted (listenerInit_only hW) (listenerInit (swap "handlers" "other" hW)) :=
  bad (listenerInit_only hW), (ob 1, ob 4, [], some none_), { tape := [ok (ob 4), { raise := some (errV "ValueError" 0) }] }

/-- `QueueListener.__init__`: all of it twice -/
theorem lhQueueListener___init___wrong4 : Refuted (listenerInit_only hW) (fun a => again (listenerInit hW a)) :=
  bad (listenerInit_only hW), (ob 5, ob 0, [], some none_), { tape := [ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 3)] }

/-- `QueueListener.__enter__`: without `_.start()`, as if it gave None, no or 0 -/
theorem lhQueueListener___enter___wrong1 : Refuted (listenerEnter_only hW) (listenerEnter (skip "_.start()" hW)) :=
  bad (listenerEnter_only hW), (ob 4), { tape := [ok (ob 4)] }

/-- `QueueListener.__enter__`: None in place of its value -/
theorem lhQueueListener___enter___wrong2 : Refuted (listenerEnter_only hW) (fun a => forget (listenerEnter hW a)) :=
  bad (listenerEnter_only hW), (ob 4), { tape := [ok (ob 4)] }

/-- `QueueListener.__enter__`: all of it twice -/
theorem lhQueueListener___enter___wrong3 : Refuted (listenerEnter_only hW) (fun a => again (listenerEnter hW a)) :=
  bad (listenerEnter_only hW), (ob 4), { tape := [ok (ob 4)] }

/-- `QueueListener.__enter__`: no exception gets out -/
theorem lhQueueListener___enter___wrong4 : Refuted (listenerEnter_only hW) (fun a => mute none_ (listenerEnter hW a)) :=
  bad (listenerEnter_only hW), (ob 2), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `QueueListener.__exit__`: without `_.stop()`, as if it gave None, no or 0 -/
theorem lhQueueListener___exit___wrong1 : Refuted (listenerExit_only hW) (listenerExit (skip "_.stop()" hW)) :=
  bad (listenerExit_only hW), (ob 0, []), { tape := [ok (ob 0)] }

/-- `QueueListener.__exit__`: all of it twice -/
theorem lhQueueListener___exit___wrong2 : Refuted (listenerExit_only hW) (fun a => again (listenerExit hW a)) :=
  bad (listenerExit_only hW), (ob 0, []), { tape := [ok (ob 0)] }

/-- `QueueListener.__exit__`: no exception gets out -/
theorem lhQueueListener___exit___wrong3 : Refuted (listenerExit_only hW) (fun a => mute () (listenerExit hW a)) :=
  bad (listenerExit_only hW), (ob 4, []), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `QueueListener.dequeue`: without `_.get(_)`, as if it gave None, no or 0 -/
theorem lhQueueListener_dequeue_wrong1 : Refuted (dequeue_only hW) (dequeue (skip "_.get(_)" hW)) :=
  bad (dequeue_only hW), (ob 4, ob 5), { tape := [ok (ob 2), ok (ob 3)] }

/-- `QueueListener.dequeue`: the attribute `queue` has another name -/
theorem lhQueueListener_dequeue_wrong2 : Refuted (dequeue_only hW) (dequeue (swap "queue" "other" hW)) :=
  bad (dequeue_only hW), (ob 5, ob 1), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `QueueListener.dequeue`: the arguments of `_.get(_)` the other way round -/
theorem lhQueueListener_dequeue_wrong3 : Refuted (dequeue_only hW) (dequeue (turn "_.get(_)" hW)) :=
  bad (dequeue_only hW), (ob 4, ob 5), { tape := [ok (ob 2), ok (ob 3)] }

/-- `QueueListener.dequeue`: None in place of its value -/
theorem lhQueueListener_dequeue_wrong4 : Refuted (dequeue_only hW) (fun a => forget (dequeue hW a)) :=
  bad (dequeue_only hW), (ob 4, ob 5), { tape := [ok (ob 2), ok (ob 3)] }

/-- `QueueListener.start` is not `startThenKeep`. -/
theorem lhQueueListener_start_wrong1 : Refuted (listenerStart_only hW) (startThenKeep hW) :=
  bad (listenerStart_only hW), (ob 0), { tape := [{}, ok (ob 2), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `QueueListener.start`: None is not known as None -/
theorem lhQueueListener_start_wrong2 : Refuted (listenerStart_only hW) (listenerStart (noNone hW)) :=
  bad (listenerStart_only hW), (ob 5), { tape := [{}, { raise := some (errV "ValueError" 1) }] }

/-- `QueueListener.start`: without `_.start()`, as if it gave None, no or 0 -/
theorem lhQueueListener_start_wrong3 : Refuted (listenerStart_only hW) (listenerStart (skip "_.start()" hW)) :=
  bad (listenerStart_only hW), (ob 3), { tape := [{}, ok (ob 0), ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 1)] }

/-- `QueueListener.start`: `_thread` is not set -/
theorem lhQueueListener_start_wrong4 : Refuted (listenerStart_only hW) (listenerStart (skip "_thread" hW)) :=
  bad (listenerStart_only hW), (ob 0), { tape := [{}, ok (ob 2), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `QueueListener.prepare`: None in place of its value -/
theorem lhQueueListener_prepare_wrong1 : Refuted (listenerPrepare_only (U := St) (O := V)) (fun a => forget (listenerPrepare a)) :=
  bad (listenerPrepare_only (U := St) (O := V)), (ob 5, ob 3), { tape := [] }

/-- `QueueListener.handle` is not `handleAll`. -/
theorem lhQueueListener_handle_wrong1 : Refuted (listenerHandle_only hW fuel) (handleAll hW fuel) :=
  bad (listenerHandle_only hW fuel), (ob 5, ob 3), { tape := [ok (ob 3), ok (ob 4), ok (ob 2), { stop := false, o := ob 5 }, ok (ob 3), no, { raise := some (errV "OSError" 0) }] }

/-- `QueueListener.handle`: each truth is taken for its opposite -/
theorem lhQueueListener_handle_wrong2 : Refuted (listenerHandle_only hW fuel) (listenerHandle (denyAll hW) fuel) :=
  bad (listenerHandle_only hW fuel), (ob 5, ob 3), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), { stop := false, o := ob 4 }, ok (ob 3), yes, { raise := some (errV "ValueError" 0) }] }

/-- `QueueListener.handle`: without `_.handle(_)`, as if it gave None, no or 0 -/
theorem lhQueueListener_handle_wrong3 : Refuted (listenerHandle_only hW fuel) (listenerHandle (skip "_.handle(_)" hW) fuel) :=
  bad (listenerHandle_only hW fuel), (ob 5, ob 3), { tape := [ok (ob 3), ok (ob 4), ok (ob 2), { stop := false, o := ob 5 }, ok (ob 3), no, { raise := some (errV "OSError" 0) }] }

/-- `QueueListener.handle`: the attribute `level` has another name -/
theorem lhQueueListener_handle_wrong4 : Refuted (listenerHandle_only hW fuel) (listenerHandle (swap "level" "other" hW) fuel) :=
  bad (listenerHandle_only hW fuel), (ob 4, ob 5), { tape := [ok (ob 3), ok (ob 4), ok (ob 0), { stop := false, o := ob 0 }, ok (ob 5), yes, ok (ob 3), { raise := some (errV "KeyboardInterrupt" 2) }] }

/-- `QueueListener._monitor` is not `monitorOn`. -/
theorem lhQueueListener__monitor_wrong1 : Refuted (monitor_only hW fuel) (monitorOn hW fuel) :=
  bad (monitor_only hW fuel), (ob 3), { tape := [ok (ob 2), yes, { raise := some (errV "OSError" 2) }] }

/-- `QueueListener._monitor`: the opposite of what `hasattr(_, 'task_done')` says -/
theorem lhQueueListener__monitor_wrong2 : Refuted (monitor_only hW fuel) (monitor (deny "hasattr(_, 'task_done')" hW) fuel) :=
  bad (monitor_only hW fuel), (ob 3), { tape := [ok (ob 5), no, ok (ob 1), ok (ob 1)] }

/-- `QueueListener._monitor`: no `except queue.Empty` -/
theorem lhQueueListener__monitor_wrong3 : Refuted (monitor_only hW fuel) (monitor (lose "queue.Empty" hW) fuel) :=
  bad (monitor_only hW fuel), (ob 1), { tape := [ok (ob 2), no, { raise := some (errV "queue.Empty" 2) }] }

/-- `QueueListener._monitor`: without `_.task_done()`, as if it gave None, no or 0 -/
theorem lhQueueListener__monitor_wrong4 : Refuted (monitor_only hW fuel) (monitor (skip "_.task_done()" hW) fuel) :=
  bad (monitor_only hW fuel), (ob 2), { tape := [ok (ob 1), yes, ok (ob 1), ok (ob 1), ok (ob 1)] }

/-- `QueueListener.enqueue_sentinel`: without `_.put_nowait(_)`, as if it gave None, no or 0 -/
theorem lhQueueListener_enqueue_sentinel_wrong1 : Refuted (enqueueSentinel_only hW) (enqueueSentinel (skip "_.put_nowait(_)" hW)) :=
  bad (enqueueSentinel_only hW), (ob 3), { tape := [ok (ob 2), ok (ob 4), ok (ob 4)] }

/-- `QueueListener.enqueue_sentinel`: the attribute `queue` has another name -/
theorem lhQueueListener_enqueue_sentinel_wrong2 : Refuted (enqueueSentinel_only hW) (enqueueSentinel (swap "queue" "other" hW)) :=
  bad (enqueueSentinel_only hW), (ob 3), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `QueueListener.enqueue_sentinel`: the arguments of `_.put_nowait(_)` the other way round -/
theorem lhQueueListener_enqueue_sentinel_wrong3 : Refuted (enqueueSentinel_only hW) (enqueueSentinel (turn "_.put_nowait(_)" hW)) :=
  bad (enqueueSentinel_only hW), (ob 3), { tape := [ok (ob 2), ok (ob 4), ok (ob 4)] }

/-- `QueueListener.enqueue_sentinel`: all of it twice -/
theorem lhQueueListener_enqueue_sentinel_wrong4 : Refuted (enqueueSentinel_only hW) (fun a => again (enqueueSentinel hW a)) :=
  bad (enqueueSentinel_only hW), (ob 3), { tape := [ok (ob 2), ok (ob 4), ok (ob 4)] }

/-- `QueueListener.stop` is not `stopSoon`. -/
theorem lhQueueListener_stop_wrong1 : Refuted (listenerStop_only hW) (stopSoon hW) :=
  bad (listenerStop_only hW), (ob 5), { tape := [ok (ob 4), yes, ok (ob 5), { raise := some (errV "OSError" 0) }] }

/-- `QueueListener.stop`: each truth is taken for its opposite -/
theorem lhQueueListener_stop_wrong2 : Refuted (listenerStop_only hW) (listenerStop (denyAll hW)) :=
  bad (listenerStop_only hW), (ob 0), { tape := [ok (ob 0), no] }

/-- `QueueListener.stop`: None is not known as None -/
theorem lhQueueListener_stop_wrong3 : Refuted (listenerStop_only hW) (listenerStop (noNone hW)) :=
  bad (listenerStop_only hW), (ob 4), { tape := [ok (ob 4), yes, ok (ob 4), ok (ob 4), ok (ob 5), ok (ob 4)] }

/-- `QueueListener.stop`: without `_.join()`, as if it gave None, no or 0 -/
theorem lhQueueListener_stop_wrong4 : Refuted (listenerStop_only hW) (listenerStop (skip "_.join()" hW)) :=
  bad (listenerStop_only hW), (ob 5), { tape := [ok (ob 2), yes, ok (ob 3), ok (ob 0), { raise := some (errV "KeyboardInterrupt" 0) }] }
end PyLean.TextLibs.Lh
