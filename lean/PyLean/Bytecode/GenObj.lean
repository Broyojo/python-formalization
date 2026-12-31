import PyLean.Registry
import PyLean.Bytecode.StopIterErr
import PyLean.Bytecode.GenObj.Attrs
import PyLean.Bytecode.GenObj.Mend

/-!
`Objects/genobject.c`, CPython 3.15.2: generators, coroutines, async generators.

The model is `GenObj/Model.lean` and `GenObj/AsyncGen.lean`, a state machine over an
abstract `Hooks` record whose `resume` field is the frame evaluator. `GenObj/Script.lean`
instantiates it for the difftest (`difftest/bytecode_gen_diff.py`). The properties hold
for every instantiation; `HooksLegal` in `GenObj/Legal.lean` is the only assumption made
about the interpreter, and only where a statement says so.
-/

namespace PyLean.Bytecode.GenObj

open PyLean.Registry

private def src : String := "Objects/genobject.c"

def entries : List Entry := [
  { id := "gen-send-ex-outcomes", pyFile := src, pyFns := ["gen_send_ex", "gen_send_ex2"]
    statement := "gen_send_ex for every state, argument and frame outcome: non-None to a just-started object is the TypeError of its type; a finished coroutine raises 'cannot reuse already awaited coroutine', a finished generator gives PYGEN_RETURN None to send and NULL with nothing set to next; otherwise the frame runs FRAME_EXECUTING with the value (or None) pushed and no exception, a yield is PYGEN_NEXT with the value and the frame suspended with the instruction and stack it left, a return is PYGEN_RETURN with the frame cleared (None returned to next of a generator or coroutine is NULL with nothing set), and an exception propagates with the frame cleared."
    source := "genobject.c:260-325, :330-375", status := .proven
    prop := ``GenSendExOutcomes, thm := some ``genSendExOutcomes_proven },
  { id := "gen-send-stop-iteration", pyFile := src, pyFns := ["gen_send", "gen_set_stop_iteration"]
    statement := "gen.send(arg) is gen_send_ex with a PYGEN_RETURN of v turned by gen_set_stop_iteration into StopAsyncIteration on an async generator and StopIteration(v) otherwise; a yield is the value and errors pass through, in the world gen_send_ex left."
    source := "genobject.c:385-399, :406-414", status := .proven
    prop := ``GenSendSetsStopIteration, thm := some ``genSendSetsStopIteration_proven },
  { id := "gen-throw-current-outcomes", pyFile := src, pyFns := ["gen_throw_current_exception", "gen_set_stop_iteration"]
    statement := "gen_throw_current_exception runs the FRAME_EXECUTING frame with None pushed and the pending exception thrown: a yield is the result with the frame suspended, a return of v is StopAsyncIteration (async generator) or StopIteration(v) with the frame cleared, and an exception propagates with the frame cleared."
    source := "genobject.c:604-613", status := .proven
    prop := ``GenThrowCurrentOutcomes, thm := some ``genThrowCurrentOutcomes_proven },
  { id := "gen-close-outcomes", pyFile := src, pyFns := ["gen_close", "is_resume", "gen_clear_frame", "gen_send_ex2"]
    statement := "gen_close for every state and frame outcome: created becomes FRAME_CLEARED, gives its frame up and gives None, finished gives None, running is the already-executing ValueError; a suspended object is marked FRAME_EXECUTING, closes its sub-iterator first when in a yield from, and then at a depth-1 RESUME, RESUME_CHECK, RESUME_CHECK_JIT or INSTRUMENTED_RESUME (mask 0x8) with no unwind tools becomes FRAME_CLEARED and gives its frame up without running, and the answer is None (an error of the sub-iterator is not raised then but stays set, entry genclear-close-left); otherwise GeneratorExit (or the sub-iterator's error) is thrown in, a returned value is the result, a yield is the '<kind> ignored GeneratorExit' RuntimeError with the frame suspended, GeneratorExit is swallowed and anything else propagates. Of the frame this entry says only that the generator does not have it any more; the variables are dropped, or move to the frame object when someone else holds that (entry genclear-close)."
    source := "genobject.c:452-461, :464-541", status := .proven
    prop := ``GenCloseOutcomes, thm := some ``genCloseOutcomes_proven },
  { id := "gen-close-iter-outcomes", pyFile := src, pyFns := ["gen_close_iter"]
    statement := "gen_close_iter: an exact generator or coroutine is closed with gen_close and its error is the -1 return; anything else has close looked up, a failed lookup reported as unraisable ('Exception ignored while closing generator') and ignored, no attribute is success, and otherwise close() is called and its error is the -1 return."
    source := "genobject.c:425-449", status := .proven
    prop := ``GenCloseIterOutcomes, thm := some ``genCloseIterOutcomes_proven },
  { id := "gen-set-exception-cases", pyFile := src, pyFns := ["gen_set_exception"]
    statement := "gen_set_exception: a traceback argument that is not None or a traceback is 'throw() third argument must be a traceback object' whatever typ is; then a class is normalized with its value, an instance with a value other than None is 'instance exception may not have a separate value', an instance with none is raised as it is, and anything else is 'exceptions must be classes or instances deriving from BaseException, not <tp_name>'."
    source := "genobject.c:546-601", status := .proven
    prop := ``GenSetExceptionCases, thm := some ``genSetExceptionCases_proven
    notes := "PyErr_NormalizeException is the world-threaded normalize hook: the class constructor is Python code, may re-enter the model and its error is the exception thrown (on 3.15.2, a KeyError raised by __init__ is thrown into the generator and caught there). Tracebacks are not modelled." },
  { id := "gen-throw-outcomes", pyFile := src, pyFns := ["_gen_throw"]
    statement := "_gen_throw for every state and every outcome of the code it runs: running and finished refusals first; not delegating, a gen_set_exception failure writes the state back and raises and a success is thrown into the frame; delegating with GeneratorExit and close_on_genexit, the sub-iterator is closed and its error thrown in, else throw_here; delegating otherwise, an exact generator or coroutine gets _gen_throw recursively, anything else has throw looked up (failure writes the state back and raises, no attribute is throw_here) and called with (typ, val, tb); a value from the sub-iterator writes the state back and is the result, an error is thrown into the frame."
    source := "genobject.c:625-726", status := .proven
    prop := ``GenThrowFOutcomes, thm := some ``genThrowFOutcomes_proven
    notes := "Checked on 3.15.2: an exception class whose __init__ calls next() on the generator being thrown into gets 'generator already executing' (gi_running is True during the normalization, which runs after :649); the difftest class ReInit re-enters the top object from its constructor." },
  { id := "gen-throw-args", pyFile := src, pyFns := ["gen_throw"]
    statement := "gen.throw(*args): no argument is 'throw expected at least 1 argument, got 0' and more than three 'throw expected at most 3 arguments, got n', with nothing run; two or three arguments first emit the DeprecationWarning, whose failure is the result; then _gen_throw with close_on_genexit set and the arguments in the typ, val, tb slots."
    source := "genobject.c:730-757", status := .proven
    prop := ``GenThrowArgs, thm := some ``genThrowArgs_proven },
  { id := "gen-throw-arity", pyFile := src, pyFns := ["gen_throw"]
    statement := "A wrong argument count for throw() is a TypeError and changes nothing."
    source := "genobject.c:737-739", status := .proven
    prop := ``GenThrowArity, thm := some ``genThrowArity_proven },
  { id := "gen-finalize-outcomes", pyFile := src, pyFns := ["gen_finalize"]
    statement := "gen_finalize: a finished object is left alone; an async generator with a finalizer and ag_closed clear has the finalizer called with it, a failure reported as 'Exception ignored while finalizing generator', and nothing else; otherwise a CO_COROUTINE code still FRAME_CREATED gets the never-awaited RuntimeWarning, and everything else is closed with gen_close, a failure with an exception reported as 'Exception ignored while closing generator'."
    source := "genobject.c:108-164", status := .proven
    prop := ``GenFinalizeOutcomes, thm := some ``genFinalizeOutcomes_proven },
  { id := "gen-awaitable-iter-outcomes", pyFile := src, pyFns := ["_PyCoro_GetAwaitableIter", "gen_is_coroutine"]
    statement := "gen_is_coroutine is true exactly for an exact generator whose code has CO_ITERABLE_COROUTINE; _PyCoro_GetAwaitableIter returns a coroutine or such a generator as it is, and otherwise a type with no am_await is the '<tp_name cut to 100 bytes>' object can't be awaited TypeError, a raising __await__ propagates, a coroutine-like result is '<%T>.__await__() must return an iterator, not coroutine', a non-iterator '<%T>.__await__() must return an iterator, not <%T>', and an iterator is the result."
    source := "genobject.c:1226-1235, :1246-1284", status := .proven
    prop := ``AwaitableIterOutcomes, thm := some ``awaitableIterOutcomes_proven },
  { id := "gen-async-unwrap-outcomes", pyFile := src, pyFns := ["async_gen_unwrap_value", "_PyAsyncGenValueWrapperNew"]
    statement := "async_gen_unwrap_value: NULL with nothing set becomes StopAsyncIteration and sets ag_closed, NULL with StopAsyncIteration or GeneratorExit sets ag_closed, any other NULL leaves it, all three clearing ag_running_async; the value _PyAsyncGenValueWrapperNew makes of v becomes StopIteration(v) with ag_running_async cleared; any other value passes through unchanged."
    source := "genobject.c:1912-1938, :2246-2262", status := .proven
    prop := ``AsyncGenUnwrapValueOutcomes, thm := some ``asyncGenUnwrapValueOutcomes_proven
    notes := "Unmodelled: the allocation failure of _PyAsyncGenValueWrapperNew (:2250-2256: on a freelist miss PyObject_GC_New returns NULL and the function returns NULL with MemoryError set)." },
  { id := "gen-async-init-hooks-outcomes", pyFile := src, pyFns := ["async_gen_init_hooks"]
    statement := "async_gen_init_hooks does nothing once ag_hooks_inited is set; otherwise it sets the flag, stores the thread's finalizer if any, and calls firstiter with the generator in that world, its failure being the result."
    source := "genobject.c:1669-1702", status := .proven
    prop := ``AsyncGenInitHooksOutcomes, thm := some ``asyncGenInitHooksOutcomes_proven },
  { id := "gen-async-methods-outcomes", pyFile := src, pyFns := ["async_gen_anext", "async_gen_asend", "async_gen_aclose", "async_gen_athrow", "async_gen_athrow_new"]
    statement := "anext, asend and aclose propagate a hooks failure and otherwise create a fresh AWAITABLE_STATE_INIT awaitable holding NULL, the argument, or no exception; athrow warns first for more than one argument (a failing warning is the result, before the hooks), then runs the hooks, then 'athrow expected at least 1 argument, got 0' / 'athrow expected at most 3 arguments, got n', and otherwise stores its one to three arguments."
    source := "genobject.c:1706-1753, :2599-2621", status := .proven
    prop := ``AsyncGenMethodsOutcomes, thm := some ``asyncGenMethodsOutcomes_proven },
  { id := "gen-asend-send-outcomes", pyFile := src, pyFns := ["async_gen_asend_send", "async_gen_asend_iternext"]
    statement := "asend.send(arg) and __next__: closed is the cannot-reuse RuntimeError; a fresh awaitable on a running generator closes with the already-running RuntimeError; otherwise a fresh awaitable moves to ITER, None or NULL is replaced by ags_sendval, ag_running_async is set and gen_send runs; an async yield is StopIteration(value) and closes the awaitable, a bare value passes through, and NULL closes it with ag_closed set for StopAsyncIteration or GeneratorExit."
    source := "genobject.c:1974-2008, :2025-2028", status := .proven
    prop := ``AsendSendOutcomes, thm := some ``asyncGenAsendSendOutcomes_proven },
  { id := "gen-asend-throw-outcomes", pyFile := src, pyFns := ["async_gen_asend_throw"]
    statement := "asend.throw(*args): the same refusals as send; otherwise a fresh awaitable moves to ITER with ag_running_async set and gen_throw gets the arguments as they are, the result read as for send."
    source := "genobject.c:2032-2065", status := .proven
    prop := ``AsendThrowOutcomes, thm := some ``asendThrowOutcomes_proven },
  { id := "gen-asend-close-outcomes", pyFile := src, pyFns := ["async_gen_asend_close"]
    statement := "asend.close(): None when closed; otherwise asend.throw(GeneratorExit), with StopIteration, StopAsyncIteration and GeneratorExit swallowed, other exceptions propagated, and a value turned into 'coroutine ignored GeneratorExit'."
    source := "genobject.c:2069-2091", status := .proven
    prop := ``AsendCloseOutcomes, thm := some ``asendCloseOutcomes_proven },
  { id := "gen-athrow-send-outcomes", pyFile := src, pyFns := ["async_gen_athrow_send"]
    statement := "athrow/aclose awaitable send(arg): closed is the cannot-reuse RuntimeError; a finished generator closes it with StopIteration; when fresh, a running generator closes it with the mode's already-running RuntimeError, ag_closed with StopAsyncIteration, a non-None value is NON_INIT_CORO_MSG with nothing changed, and otherwise it moves to ITER with ag_running_async set and in aclose mode sets ag_closed and throws GeneratorExit (an async yield is 'async generator ignored GeneratorExit', StopAsyncIteration and GeneratorExit become StopIteration), in athrow mode throws the stored arguments, unwraps and closes on NULL; later steps send the value, aclose mode reading it the same way and athrow mode only unwrapping."
    source := "genobject.c:2301-2421", status := .proven
    prop := ``AthrowSendOutcomes, thm := some ``athrowSendOutcomes_proven },
  { id := "gen-athrow-iternext-outcomes", pyFile := src, pyFns := ["async_gen_athrow_iternext"]
    statement := "athrow/aclose awaitable __next__ is send(None): when fresh it always throws (aclose: GeneratorExit with ag_closed set; athrow: the stored arguments), never the NON_INIT_CORO_MSG refusal, and later it sends None."
    source := "genobject.c:2495-2498", status := .proven
    prop := ``AthrowIternextOutcomes, thm := some ``athrowIternextOutcomes_proven },
  { id := "gen-athrow-throw-outcomes", pyFile := src, pyFns := ["async_gen_athrow_throw"]
    statement := "athrow/aclose awaitable throw(*args): closed is the cannot-reuse RuntimeError; fresh on a running generator closes with the mode's already-running RuntimeError; otherwise (no finished or ag_closed check) it moves to ITER with ag_running_async set and gen_throw gets the arguments, athrow mode unwrapping and closing on NULL, aclose mode turning an async yield into 'async generator ignored GeneratorExit' and StopAsyncIteration or GeneratorExit into StopIteration."
    source := "genobject.c:2425-2491", status := .proven
    prop := ``AthrowThrowOutcomes, thm := some ``athrowThrowOutcomes_proven },
  { id := "gen-athrow-close-outcomes", pyFile := src, pyFns := ["async_gen_athrow_close"]
    statement := "athrow/aclose awaitable close(): None when closed; otherwise throw(GeneratorExit), with StopIteration, StopAsyncIteration and GeneratorExit swallowed, other exceptions propagated, and a value turned into 'coroutine ignored GeneratorExit'."
    source := "genobject.c:2502-2524", status := .proven
    prop := ``AthrowCloseOutcomes, thm := some ``athrowCloseOutcomes_proven },
  { id := "gen-dealloc-finalizers", pyFile := src, pyFns := ["gen_dealloc", "async_gen_asend_dealloc", "async_gen_asend_finalize", "async_gen_athrow_dealloc", "async_gen_athrow_finalize"]
    statement := "gen_dealloc runs the weak reference callbacks first and then, unless the collector already finalized the object, gen_finalize in the world they left; the asend and athrow deallocs run their finalizers likewise, which warn 'coroutine method asend/athrow/aclose ... was never awaited' exactly when the awaitable is still AWAITABLE_STATE_INIT."
    source := "genobject.c:206-239, :1945-1961, :2094-2100, :2272-2285, :2528-2535", status := .proven
    prop := ``DeallocOutcomes, thm := some ``deallocOutcomes_proven
    notes := "Scope: resurrection by a finalizer and the reference drops and frame clearing after it are under the finalization scope limit; PyObject_ClearWeakRefs is the clearWeakrefs hook." },
  { id := "gen-send-rejected-no-effect", pyFile := src, pyFns := ["gen_send_ex", "PyGen_am_send"]
    statement := "For every generator, coroutine or async generator, every argument and every frame evaluator: a call gen_send_ex rejects (non-None to a just-started object, already executing, finished) changes nothing and gives the same result under any frame evaluator, so a finished or running frame is never resumed and each state check comes before any effect."
    source := "invariant: genobject.c:335-367 precede the first write at :368", status := .proven
    prop := ``GenSendRejectedNoEffect, thm := some ``genSendRejectedNoEffect_proven },
  { id := "gen-already-executing", pyFile := src, pyFns := ["gen_send_ex", "gen_raise_already_executing_error"]
    statement := "For every argument, gen_send_ex on an object in FRAME_EXECUTING raises ValueError with the message of its type (generator, coroutine, async generator already executing) and changes nothing."
    source := "Doc/reference/expressions.rst; genobject.c:241-252, :349-352", status := .proven
    prop := ``GenAlreadyExecuting, thm := some ``genAlreadyExecuting_proven },
  { id := "gen-resume-sees-executing", pyFile := src, pyFns := ["gen_send_ex2", "gen_send_ex", "gen_close", "_gen_throw"]
    statement := "Through gen_send_ex, gen_close or _gen_throw at any delegation depth, every call of the frame evaluator sees the frame marked FRAME_EXECUTING: replacing resume by anything at all on any other state changes no result, so a FRAME_CLEARED frame is never resumed."
    source := "invariant: the assert at genobject.c:262", status := .proven
    prop := ``GenResumeSeesExecuting, thm := some ``genResumeSeesExecuting_proven
    notes := "Hypothesis: HooksLegal, new on 3.15. gen_send_ex needs none, but gen_close and _gen_throw run Python code after their write and before the resume and do not look at the state again, so the statement rests on that code not being able to move a FRAME_EXECUTING frame. Every operation of the model refuses to." },
  { id := "gen-send-state-edges", pyFile := src, pyFns := ["gen_send_ex", "gen_send_ex2"]
    statement := "For every object, argument and frame outcome (yielded with oparg 0 or 1, returned, raised), gen_send_ex moves gi_frame_state along a legal edge: CREATED or SUSPENDED* to SUSPENDED* or CLEARED, EXECUTING and CLEARED unchanged."
    source := "invariant: asserts at genobject.c:262, :286, :298, :306", status := .proven
    prop := ``GenSendStateEdges, thm := some ``genSendStateEdges_proven },
  { id := "gen-iternext-vs-send-none", pyFile := src, pyFns := ["gen_iternext", "gen_send", "gen_send_ex", "gen_set_stop_iteration"]
    statement := "On generators and coroutines, next(g) and g.send(None) agree exactly, in result and in the resulting world, for every state and every frame outcome, once a NULL with no exception is read as StopIteration."
    source := "twin paths: gen_iternext (:760-774) and gen_send (:405-414); Doc/reference/expressions.rst generator.__next__", status := .proven
    prop := ``GenIternextVsSendNone, thm := some ``genIternextVsSendNone_proven
    notes := "Precondition: not an async generator, the type assert at genobject.c:763." },
  { id := "gen-send-vs-am-send", pyFile := src, pyFns := ["gen_send", "gen_send_ex", "PyGen_am_send", "gen_set_stop_iteration"]
    statement := "On generators and coroutines, gen.send(arg) is PyGen_am_send(arg) with gen_set_stop_iteration: same world, a yield is returned, a returned value v becomes a StopIteration carrying v, and errors are unchanged. The model does not track object identity."
    source := "twin paths: PyGen_am_send (:377-382) and gen_send (:405-414)", status := .proven
    prop := ``GenSendVsAmSend, thm := some ``genSendVsAmSend_proven },
  { id := "gen-close-idempotent", pyFile := src, pyFns := ["gen_close", "gen_clear_frame"]
    statement := "For every object and frame outcome: if close() returns normally the object is finished, and closing again returns None and changes nothing."
    source := "Doc/reference/expressions.rst generator.close", status := .proven
    prop := ``GenCloseIdempotent, thm := some ``genCloseIdempotent_proven },
  { id := "gen-close-rejects-executing", pyFile := src, pyFns := ["gen_close", "gen_raise_already_executing_error"]
    statement := "close() on an object in FRAME_EXECUTING raises the already-executing ValueError and changes nothing."
    source := "Doc/reference/expressions.rst; invariant: a running frame is not cleared; genobject.c:483-486", status := .proven
    prop := ``GenCloseRejectsExecuting, thm := some ``genCloseRejectsExecuting_proven
    notes := "Refuted on 3.14.7 (bytecode-gen-close-clears-running-frame, which crashed from a __del__ running at a generator's RESUME). 3.15 moved the check to the top of gen_close, before the fast path." },
  { id := "gen-close-rejects-executing-past-resume", pyFile := src, pyFns := ["gen_close"]
    statement := "The same for a frame anywhere but at a depth-1 RESUME with no unwind tools. Kept from the narrowing on 3.14.7, where that was the only case that held; on 3.15 it follows from gen-close-rejects-executing."
    source := "narrowing of gen-close-rejects-executing", status := .proven
    prop := ``GenCloseRejectsExecutingPastResume, thm := some ``genCloseRejectsExecutingPastResume_proven },
  { id := "gen-close-fast-slow-agree", pyFile := src, pyFns := ["gen_close", "is_resume", "gen_clear_frame", "gen_send_ex2"]
    statement := "For a suspended generator at a depth-1 RESUME whose frame raises a thrown GeneratorExit unchanged, gen_close's fast path (no unwind tools) and the slow path (with tools) give the same result, None, and the same final state, FRAME_CLEARED, and behind the fast path the generator does not have the stack of its frame any more (it goes to the frame object when someone else holds that, entry genclear-frame)."
    source := "fast path vs slow path, genobject.c:499-540", status := .proven
    prop := ``GenCloseFastSlowAgree, thm := some ``genCloseFastSlowAgree_proven
    notes := "The hypothesis on the frame is what depth 1 means: no handler but the outermost, whose stopiteration_error passes GeneratorExit through." },
  { id := "gen-ops-state-edges", pyFile := src, pyFns := ["gen_close", "gen_close_iter", "_gen_throw", "gen_throw", "gen_throw_current_exception", "gen_set_exception"]
    statement := "gen_close and gen_throw move every generator in the world along legal edges, write back the state they hold FRAME_EXECUTING over whenever the frame did not run, and leave ag_closed and all awaitables monotone, for all arguments, frame outcomes and reentrant uses of the model from the hooks."
    source := "invariant", status := .proven
    prop := ``GenOpsStateEdges, thm := some ``genOpsStateEdges_proven
    notes := "Hypothesis: HooksLegal (Python code acts through the model). On 3.14.7 this also needed an invariant on executing frames and an assumption on the throw lookup, the two exclusions of the refuted gen-close-rejects-executing and gen-throw-lookup-sees-executing. Neither is needed on 3.15." },
  { id := "gen-async-ops-state-edges", pyFile := src, pyFns := ["async_gen_asend_send", "async_gen_asend_iternext", "async_gen_asend_throw", "async_gen_athrow_send", "async_gen_athrow_iternext", "async_gen_athrow_throw"]
    statement := "The send and throw of asend and athrow awaitables move awaitables only forward (INIT, ITER, CLOSED), frame states along legal edges, and only ever set ag_closed."
    source := "AwaitableState, genobject.c:1601-1605", status := .proven
    prop := ``AsyncOpsStateEdges, thm := some ``asyncOpsStateEdges_proven
    notes := "Hypothesis: HooksLegal, as for gen-ops-state-edges." },
  { id := "gen-async-unwrap-value", pyFile := src, pyFns := ["async_gen_unwrap_value", "_PyAsyncGenValueWrapperNew"]
    statement := "async_gen_unwrap_value: on NULL it clears ag_running_async, turns no-exception into StopAsyncIteration and never clears ag_closed; a wrapped value becomes StopIteration(value) with the flag cleared; anything else passes through with no change."
    source := "genobject.c:1911-1938", status := .proven
    prop := ``AsyncGenUnwrapValue, thm := some ``asyncGenUnwrapValue_proven },
  { id := "gen-asend-error-closes", pyFile := src, pyFns := ["async_gen_asend_send", "async_gen_asend_iternext", "async_gen_asend_throw"]
    statement := "After send or throw of an asend awaitable raises, the awaitable is AWAITABLE_STATE_CLOSED."
    source := "message at genobject.c:1980: an awaited asend cannot be reused", status := .proven
    prop := ``AsendErrorCloses, thm := some ``asendErrorCloses_proven },
  { id := "gen-asend-error-clears-running", pyFile := src, pyFns := ["async_gen_asend_send", "async_gen_asend_throw"]
    statement := "An asend awaitable that passed its state checks clears ag_running_async on every path where send or throw raises."
    source := "invariant: ag_running_async is set only while an awaitable runs the generator", status := .proven
    prop := ``AsendErrorClearsRunning, thm := some ``asendErrorClearsRunning_proven },
  { id := "gen-aclose-error-closes", pyFile := src, pyFns := ["async_gen_athrow_send", "async_gen_athrow_iternext"]
    statement := "An aclose() awaitable that raises from send(None), at any step, is closed."
    source := "narrowing of gen-athrow-error-closes", status := .proven
    prop := ``AcloseErrorCloses, thm := some ``acloseErrorCloses_proven },
  { id := "gen-athrow-start-error-closes", pyFile := src, pyFns := ["async_gen_athrow_send"]
    statement := "The first step of athrow or aclose closes the awaitable and clears ag_running_async whenever it raises."
    source := "narrowing of gen-athrow-error-closes", status := .proven
    prop := ``AThrowStartErrorCloses, thm := some ``aThrowStartErrorCloses_proven },
  { id := "gen-athrow-error-closes", pyFile := src, pyFns := ["async_gen_athrow_send"]
    statement := "An athrow() or aclose() awaitable that raises from send(None), at any step, is closed."
    source := "message at genobject.c:2311; sibling paths at :1820-1822, :2458-2462", status := .refuted
    prop := ``AThrowErrorCloses, thm := some ``aThrowErrorCloses_refuted
    bug := some "bytecode-gen-athrow-awaitable-reusable" },
  { id := "gen-athrow-error-clears-running", pyFile := src, pyFns := ["async_gen_athrow_send"]
    statement := "An athrow() or aclose() awaitable that passed its state checks clears ag_running_async whenever send(None) raises."
    source := "invariant: ag_running_async is set only while an awaitable runs the generator", status := .proven
    prop := ``AThrowErrorClearsRunning, thm := some ``aThrowErrorClearsRunning_proven
    notes := "Refuted on 3.14.7 (bytecode-gen-athrow-bad-args-stuck-running): a bad argument count failed at the first send, after the flag was set. See gen-athrow-bad-args-at-creation." },
  { id := "gen-athrow-bad-args-at-creation", pyFile := src, pyFns := ["async_gen_athrow", "async_gen_athrow_new"]
    statement := "athrow() with no argument or more than three fails where the awaitable would be made, so no awaitable holds a bad argument list."
    source := "genobject.c:2604-2606", status := .proven
    prop := ``AthrowBadArgsRejected, thm := some ``athrowBadArgsRejected_proven
    notes := "Replaces gen-athrow-valid-args-clears-running, the narrowing that gen-athrow-error-clears-running needed on 3.14.7." },
  { id := "gen-athrow-throw-error-closes", pyFile := src, pyFns := ["async_gen_athrow_throw"]
    statement := "After throw on an athrow or aclose awaitable raises, the awaitable is closed, and if it passed its state checks ag_running_async is cleared, in both modes."
    source := "genobject.c:2456-2491", status := .proven
    prop := ``AThrowThrowErrorCloses, thm := some ``aThrowThrowErrorCloses_proven },
  { id := "gen-awaitable-close-idempotent", pyFile := src, pyFns := ["async_gen_asend_close", "async_gen_athrow_close"]
    statement := "If close() of an asend or athrow awaitable returns normally, closing again returns None with no effect."
    source := "genobject.c:2073-2075, :2506-2508", status := .proven
    prop := ``AwaitableCloseIdempotent, thm := some ``awaitableCloseIdempotent_proven },
  { id := "gen-awaitable-closed-terminal", pyFile := src, pyFns := ["async_gen_asend_send", "async_gen_asend_iternext", "async_gen_asend_throw", "async_gen_asend_close", "async_gen_athrow_send", "async_gen_athrow_iternext", "async_gen_athrow_throw", "async_gen_athrow_close"]
    statement := "On a closed awaitable send, next and throw raise the cannot-reuse RuntimeError and close returns None, changing nothing and never reaching the frame."
    source := "genobject.c:1978-1983, :2036-2041, :2305-2310, :2429-2434", status := .proven
    prop := ``AwaitableClosedTerminal, thm := some ``awaitableClosedTerminal_proven },
  { id := "gen-awaitable-running-exclusion", pyFile := src, pyFns := ["async_gen_asend_send", "async_gen_asend_throw", "async_gen_athrow_send", "async_gen_athrow_throw"]
    statement := "A fresh awaitable on a generator with ag_running_async set fails with the matching already-running RuntimeError (anext, aclose or athrow), closes itself and leaves the generator alone."
    source := "genobject.c:1986-1992, :2044-2050, :2321-2334, :2437-2450", status := .proven
    prop := ``AwaitableRunningExclusion, thm := some ``awaitableRunningExclusion_proven },
  { id := "gen-athrow-on-finished", pyFile := src, pyFns := ["async_gen_athrow_send", "async_gen_athrow_iternext"]
    statement := "On a finished generator, send on an open athrow or aclose awaitable closes it with StopIteration, whatever its state and argument, without touching the frame."
    source := "genobject.c:2315-2318", status := .proven
    prop := ``AthrowOnFinished, thm := some ``athrowOnFinished_proven },
  { id := "gen-athrow-on-closed", pyFile := src, pyFns := ["async_gen_athrow_send"]
    statement := "With ag_closed set on an unfinished generator (an ignored aclose()), a fresh athrow or aclose raises StopAsyncIteration without resuming it."
    source := "genobject.c:2337-2341; Doc/reference/expressions.rst agen.aclose", status := .proven
    prop := ``AthrowOnClosed, thm := some ``athrowOnClosed_proven },
  { id := "gen-async-hooks-once", pyFile := src, pyFns := ["async_gen_init_hooks"]
    statement := "async_gen_init_hooks does nothing once ag_hooks_inited is set, and firstiter runs with the flag already set, so a raising hook is not retried and a reentrant call does not run it twice."
    source := "genobject.c:1676-1680", status := .proven
    prop := ``AsyncGenHooksOnce, thm := some ``asyncGenHooksOnce_proven },
  { id := "gen-async-methods-create", pyFile := src, pyFns := ["async_gen_anext", "async_gen_asend", "async_gen_aclose", "async_gen_athrow", "async_gen_asend_new", "async_gen_athrow_new"]
    statement := "anext, asend, aclose and athrow, after the hooks, create an AWAITABLE_STATE_INIT awaitable on the generator holding exactly their argument, or NULL for anext and aclose."
    source := "genobject.c:1705-1753, :2160-2180, :2598-2621", status := .proven
    prop := ``AsyncGenMethodsCreate, thm := some ``asyncGenMethodsCreate_proven },
  { id := "gen-close-stack-bounded", pyFile := src, pyFns := ["gen_close", "gen_close_iter"]
    statement := "A fixed amount of C stack closes any generator: there is a K such that gen_close never recurses more than K levels."
    source := "invariant: no crash from pure Python at the default recursion limit", status := .refuted
    prop := ``GenCloseStackBounded, thm := some ``genCloseStackBounded_refuted
    bug := some "bytecode-gen-close-deep-chain-stack-overflow"
    notes := "The model's fuel stands for the C stack. Segfaults 3.14.7 and main from pure Python." },
  { id := "gen-throw-stack-bounded", pyFile := src, pyFns := ["_gen_throw"]
    statement := "A fixed amount of C stack serves any throw(): there is a K such that _gen_throw never recurses more than K levels."
    source := "invariant: no crash from pure Python at the default recursion limit", status := .refuted
    prop := ``GenThrowStackBounded, thm := some ``genThrowStackBounded_refuted
    bug := some "bytecode-gen-close-deep-chain-stack-overflow" },
  { id := "gen-throw-bad-arg-undelegated", pyFile := src, pyFns := ["gen_throw", "_gen_throw", "gen_set_exception"]
    statement := "With no sub-iterator, throw() of something that cannot be raised changes nothing, on every state, and is the documented TypeError, except that a running generator raises the already-executing ValueError and a finished coroutine the cannot-reuse RuntimeError, since 3.15 looks at the state first."
    source := "genobject.c:628-645, :583-590", status := .proven
    prop := ``GenThrowBadArgUndelegated, thm := some ``genThrowBadArgUndelegated_proven },
  { id := "gen-throw-bad-arg-no-effect", pyFile := src, pyFns := ["gen_throw", "_gen_throw"]
    statement := "With or without a sub-iterator, throw() of something that cannot be raised leaves the generator's state alone."
    source := "method vs equivalent method: the same call with and without delegation", status := .refuted
    prop := ``GenThrowBadArgNoEffect, thm := some ``genThrowBadArgNoEffect_refuted
    bug := some "bytecode-gen-throw-bad-arg-kills-delegator" },
  { id := "gen-throw-no-delegation", pyFile := src, pyFns := ["_gen_throw", "gen_set_exception", "gen_throw_current_exception"]
    statement := "With no sub-iterator, throw of an exception class refuses a running generator, gives a finished generator the normalized exception without running it and a finished coroutine the cannot-reuse RuntimeError, and otherwise throws the normalized exception into the frame with the generator FRAME_EXECUTING."
    source := "genobject.c:628-650, :719-725", status := .proven
    prop := ``GenThrowNoDelegation, thm := some ``genThrowNoDelegation_proven },
  { id := "gen-throw-lookup-sees-executing", pyFile := src, pyFns := ["_gen_throw"]
    statement := "All Python code _gen_throw runs for a sub-iterator runs with the delegating generator marked FRAME_EXECUTING."
    source := "genobject.c:649, before everything at :651-716", status := .proven
    prop := ``GenThrowLookupSeesExecuting, thm := some ``genThrowLookupSeesExecuting_proven
    notes := "Refuted on 3.14.7 (bytecode-gen-throw-attr-lookup-unguarded, which crashed through a throw property). 3.15 marks the generator before any of it." },
  { id := "gen-close-iter-foreign", pyFile := src, pyFns := ["gen_close_iter"]
    statement := "gen_close_iter on an object that is not a generator succeeds when the object has no close attribute, and also when looking the attribute up fails, which is reported and ignored."
    source := "genobject.c:435-440", status := .proven
    prop := ``GenCloseIterForeign, thm := some ``genCloseIterForeign_proven },
  { id := "gen-stopiteration-error-any", pyFile := "Python/intrinsics.c", pyFns := ["stopiteration_error"]
    statement := "stopiteration_error(exc), for any exception and any co_flags of the frame's code. A StopIteration, subclasses included, gives a new RuntimeError: 'async generator raised StopIteration' if CO_ASYNC_GENERATOR is set, else 'coroutine raised StopIteration' if CO_COROUTINE is, else 'generator raised StopIteration'. A StopAsyncIteration, subclasses included, that is no StopIteration gives 'async generator raised StopAsyncIteration' if CO_ASYNC_GENERATOR is set. __cause__ and then __context__ of the new exception are set to exc. An exception of making the text or the RuntimeError goes out. Any other exception is returned as the same object and nothing changes."
    source := "Python/intrinsics.c:140-182; PEP 479", status := .proven
    prop := ``StopErrBody, thm := some ``stopErrBody_proven
    notes := "StopIterErr.lean, over any state and objects; the statement leaves one function (stopErr_unique). PyErr_GivenExceptionMatches walks the MRO of an exception instance and runs no Python code, so it is a test here. Wrong functions refuted: no __cause__, no __context__, nothing converted, everything converted, StopAsyncIteration converted in every kind of code, CO_COROUTINE looked at first, the text of StopIteration for a StopAsyncIteration, exc given out when the RuntimeError cannot be made." },
  { id := "gen-stopiteration-error-heap", pyFile := "Python/intrinsics.c", pyFns := ["stopiteration_error"]
    statement := "On the heap of the machine, for every program, frame and exception instance: when the class of exc and the flags ask for a text, the result is a new exact RuntimeError with args (text,), __cause__ and __context__ the object exc, and __suppress_context__ true; every object that was there is as it was, exc and its own links too. Otherwise the result is exc itself and the state is as it was."
    source := "Python/intrinsics.c:140-182", status := .proven
    prop := ``StopErrHeap, thm := some ``stopErrHeap_proven
    notes := "StopIterErr.lean, about stopIterationError of Builtins.lean, which the machine runs for INTRINSIC_STOPITERATION_ERROR. Type invariants: the frame has a code object, and exc is an instance of a class with BaseException in its MRO. Difftest difftest/bytecode_stoperr_diff.py: every mix of the three flags, none too, classes with one and two bases of nine built-in exceptions, one with a false __class__, and links set before." },
  { id := "gen-pep479-conversion", pyFile := "Python/intrinsics.c", pyFns := []
    statement := "stopiteration_error leaves no StopIteration, and in an async generator no StopAsyncIteration, and passes every other exception through unchanged, which is what the asserts in gen_send_ex2 rely on."
    source := "PEP 479; asserts at genobject.c:318-320; Python/intrinsics.c:141-182", status := .proven
    prop := ``Pep479Conversion, thm := some ``pep479Conversion_proven },
  { id := "gen-frame-never-raises-stopiteration", pyFile := src, pyFns := []
    statement := "A frame never ends by raising StopIteration (the assert at genobject.c:318), on the frames of the difftest's evaluator."
    source := "asserts at genobject.c:318-320", status := .refuted
    prop := ``FrameNeverRaisesStopIteration, thm := some ``frameNeverRaisesStopIteration_refuted
    bug := some "bytecode-gen-throw-created-skips-pep479"
    notes := "Duplicate of python/cpython#152685; aborts debug builds. The counterexample runs the difftest script evaluator, so it covers no CPython function." },
  { id := "gen-name-setters", pyFile := src, pyFns := ["gen_set_name", "gen_set_qualname"]
    statement := "gen.__name__ = v and gen.__qualname__ = v: deletion or a value that is not a str is the TypeError '__name__ must be set to a string object' (resp. '__qualname__ ...') and changes nothing; a str is stored as it is and only that attribute changes."
    source := "genobject.c:845-861, :872-888", status := .proven
    prop := ``GenNameSetterMessages, thm := some ``genNameSetterMessages_proven
    notes := "Obj.str stands for every PyUnicode_Check object, subclasses included; the model has no object identity beyond the value. The getters are one-field reads, excluded as trivial." },
  { id := "gen-make-coro-kinds", pyFile := src, pyFns := ["make_gen", "_Py_MakeCoro"]
    statement := "_Py_MakeCoro always makes an object (allocation failure aside) and picks the type from the masked code flags: exactly CO_GENERATOR a generator, exactly CO_ASYNC_GENERATOR an async generator, anything else (no flag, or two at once, which a release build reaches through code.replace(co_flags=...)) a coroutine; it starts from a cleared frame with the function's names, and initialises the async generator flags and cr_origin."
    source := "genobject.c:1095-1162", status := .proven
    prop := ``PyMakeCoroKinds, thm := some ``pyMakeCoroKinds_proven },
  { id := "gen-cr-origin-take", pyFile := src, pyFns := ["_PyCoro_ComputeOrigin"]
    statement := "cr_origin is the innermost origin_depth frames, innermost first, and no more than the stack has."
    source := "Doc/library/sys.rst set_coroutine_origin_tracking_depth", status := .proven
    prop := ``CrOriginTake, thm := some ``crOriginTake_proven },
  { id := "gen-awaitable-iter-result", pyFile := src, pyFns := ["_PyCoro_GetAwaitableIter", "gen_is_coroutine"]
    statement := "_PyCoro_GetAwaitableIter returns a coroutine or types.coroutine generator as it is, and otherwise only an iterator that is not a coroutine."
    source := "PEP 492; genobject.c:1262-1275, :1225-1232", status := .proven
    prop := ``AwaitableIterResult, thm := some ``awaitableIterResult_proven },
  { id := "gen-finalize-branches", pyFile := src, pyFns := ["gen_finalize"]
    statement := "gen_finalize does nothing to a finished generator, only warns on an unstarted coroutine, and on an async generator with a finalizer only calls it, in each case without resuming the frame."
    source := "genobject.c:107-164", status := .proven
    prop := ``GenFinalizeBranches, thm := some ``genFinalizeBranches_proven },
  { id := "gen-state-attrs", pyFile := src, pyFns := ["gen_getrunning", "gen_getsuspended", "gen_getstate", "cr_getstate", "ag_getstate"]
    statement := "gi_running, gi_suspended and gi_state/cr_state/ag_state for every object in each of the five frame states: created (False, False, *_CREATED), suspended or suspended in yield from (False, True, *_SUSPENDED), executing (True, False, *_RUNNING), cleared (False, False, *_CLOSED); through gen_send_ex the frame runs while the object reads *_RUNNING, and afterwards it reads *_SUSPENDED after a yield and *_CLOSED after a return or exception."
    source := "genobject.c:918-951, :1319-1336, :1768-1785; Include/internal/pycore_frame.h:47-57", status := .proven
    prop := ``GenStateAttrs, thm := some ``genStateAttrs_proven
    notes := "The getters compare the int8 state with the enum values (FrameState.toInt); FRAME_SUSPENDED_YIELD_FROM_LOCKED (3) is in the tables but only the free-threaded build sets it. Wrong functions rejected, each against 3.15.2: gi_running = gi_suspended (after next(g) on `x = yield 1`: running False, suspended True); gi_suspended only for FRAME_SUSPENDED (an outer `yield from inner()` after next: gi_suspended True); gi_state mapping FRAME_SUSPENDED_YIELD_FROM to GEN_RUNNING (that outer: 'GEN_SUSPENDED'); cr_state/ag_state with the GEN_ table (fresh coroutine 'CORO_CREATED', async generator 'AGEN_CREATED'); and inside the frame the object reads gi_running True, 'GEN_RUNNING'. The difftest compares all of them after every operation of gen_drive." },
  { id := "gen-yieldfrom-attr", pyFile := src, pyFns := ["gen_getyieldfrom"]
    statement := "gi_yieldfrom (cr_await, ag_await) is the receiver on the frame's stack exactly in FRAME_SUSPENDED_YIELD_FROM and None in every other state; through gen_send_ex it is None while the frame runs, even when the object was delegating, and afterwards the stack top after a yield with oparg 1 and None after a plain yield, a return or an exception."
    source := "genobject.c:891-914", status := .proven
    prop := ``GenYieldFromAttr, thm := some ``genYieldFromAttr_proven
    notes := "The default build's branch (:907-912); the free-threaded locking loop (:894-906) is out of scope. Wrong functions rejected on 3.15.2: the stack top in any suspended state (after next(g) on `x = yield 1`, gi_yieldfrom is None); the receiver while executing (read from inside inner() during next(outer), outer.gi_yieldfrom is None and outer.gi_state 'GEN_RUNNING'); always None (after next(outer) it is the inner generator)." },
  { id := "gen-frame-attr", pyFile := src, pyFns := ["_gen_getframe", "gen_getframe", "cr_getframe", "ag_getframe"]
    statement := "gi_frame, cr_frame and ag_frame, for every audit hook and state: the object.__getattr__ audit event runs first with the object and the getter's own name, its exception is the result; otherwise the state is read in the world the hooks left: None when cleared, else the frame object."
    source := "genobject.c:954-972, :1307-1310, :1756-1759", status := .proven
    prop := ``GenFrameAttr, thm := some ``genFrameAttr_proven
    notes := "Hooks.audit takes and returns the world, so a hook can close or resume the generator; the frame object's allocation failure is not modelled. Wrong functions rejected on 3.15.2: reading the state before the audit call (an audit hook that closes a suspended generator: gi_frame is None); ignoring the hook's exception (a raising hook: gi_frame raises ValueError('audit')); passing 'gi_frame' for every type (the hook sees 'cr_frame' on a coroutine). The difftest's gen_audit cases run raising, closing and resuming hooks." },
  { id := "gen-code-attr", pyFile := src, pyFns := ["_gen_getcode", "gen_getcode", "cr_getcode", "ag_getcode"]
    statement := "gi_code, cr_code and ag_code, for every audit hook and state: the audit event first with the getter's own name, its exception the result; otherwise the frame's code object read in the world the hooks left, in every state, so a hook that clears the object leaves gi_frame None and gi_code the code."
    source := "genobject.c:975-988, :1313-1316, :1762-1765", status := .proven
    prop := ``GenCodeAttr, thm := some ``genCodeAttr_proven
    notes := "_PyGen_GetCode and PyGen_GetCode are excluded as trivial (one field read). Wrong functions rejected on 3.15.2: None once the frame is cleared, like gi_frame (an audit hook closes the generator: gi_code is still f.__code__, gi_state 'GEN_CLOSED'); skipping the audit call (a raising hook makes gi_code raise); 'gi_code' for every type (the hook sees 'ag_code' on an async generator)." },
  { id := "gen-repr-outcomes", pyFile := src, pyFns := ["gen_repr", "coro_repr", "async_gen_repr"]
    statement := "repr() of a generator, coroutine and async generator, for every str() behaviour: str() of the qualname runs first and its exception (or a non-str return's TypeError) is the result; otherwise '<generator object ', '<coroutine object ' or '<async_generator object ' by the function, the string, ' at ', the address, '>'; after __qualname__ = s the qualname is s."
    source := "genobject.c:829-834, :1287-1292, :1660-1665", status := .proven
    prop := ``GenReprOutcomes, thm := some ``genReprOutcomes_proven
    notes := "%S calls PyObject_Str, Python code for a str subclass, modelled as the world-threading StrHook; %p is the address, abstracted (the difftest replaces 0x... by ADDR). Wrong functions rejected on 3.15.2: the name instead of the qualname (__name__='nm', __qualname__='qq' gives '<generator object qq at ...>'); swallowing str()'s error (a qualname whose __str__ raises makes repr raise ValueError); one prefix for all types (repr of a coroutine starts '<coroutine object ', of an async generator '<async_generator object ')." },
  { id := "gen-sizeof-slots", pyFile := src, pyFns := ["gen_sizeof"]
    statement := "__sizeof__ is the header plus eight bytes per frame slot of the object's code, co_nlocalsplus + co_stacksize, which is the ob_size both allocators (make_gen and gen_new_with_qualname) gave the object, the same header for the three types, in every frame state."
    source := "genobject.c:1011-1019, :1099-1100, :1169-1170; Include/internal/pycore_interpframe.h:125-131; Objects/codeobject.c:550", status := .proven
    prop := ``GenSizeofSlots, thm := some ``genSizeofSlots_proven
    notes := "The header is a build constant (152 on the pod's x86-64 build, quantified in the statement). Wrong functions rejected on 3.15.2: the header alone (a 0- and a 5-parameter generator differ); omitting co_stacksize (the 5-parameter generator is exactly 152 + 8*(co_nlocals + co_stacksize)); the header alone once cleared (the same value created, suspended and closed); a per-type header (a coroutine follows the same formula). The difftest compares __sizeof__ after every gen_drive operation with the script's own co_nlocals and co_stacksize." },
  { id := "gen-new-from-frame", pyFile := src, pyFns := ["gen_new_with_qualname", "PyGen_NewWithQualName", "PyGen_New", "PyCoro_New", "PyAsyncGen_New"]
    statement := "The frame-copying constructors, for every frame and name/qualname argument: the object of the caller's type with ob_size the frame's slots, the frame's code, instruction pointer and stack copied, FRAME_CREATED, a given name or qualname stored as it is (any type) and a NULL one taken from the code; PyCoro_New sets cr_origin NULL at tracking depth 0 and the innermost depth frames otherwise; PyAsyncGen_New zeroes the four fields. The result reads *_CREATED, not running or suspended, with a frame and the frame's code."
    source := "genobject.c:1165-1211, :1573-1595, :1895-1909", status := .proven
    prop := ``GenNewFromFrame, thm := some ``genNewFromFrame_proven
    notes := "FrameIn holds what the model keeps of the frame (code, instruction pointer, stack); the frame object's ownership switch (:1182-1183), its stolen reference (:1185) and allocation failures are not modelled. The difftest's gen_new calls the four functions through ctypes on the frame object of a returned call. Wrong functions rejected on 3.15.2: taking the code's names even when given (PyGen_NewWithQualName(f, 'nm', 42): __name__ 'nm', __qualname__ 42); starting FRAME_CLEARED as make_gen does (gi_state 'GEN_CREATED', gi_frame not None); NULL names left NULL (PyGen_New: __name__ and __qualname__ '_mkframe', gi_code the function's code); PyCoro_New ignoring the tracking depth (depth 2 in a thread: cr_origin names ['tgt', 'run'])." },
  { id := "gen-clear-frame-outcomes", pyFile := src, pyFns := ["_PyGen_ClearFrame"]
    statement := "frame.clear() on a generator's frame (_PyGen_ClearFrame), for every state: finished, nothing; running, RuntimeError 'cannot clear an executing frame'; suspended (either state), RuntimeError 'cannot clear an suspended frame', both with nothing changed; created, the state becomes FRAME_CLEARED, then only for a CO_COROUTINE code the never-awaited warning runs in that cleared world, then the generator gives its frame up. The variables are not dropped then: frame.clear() holds the frame object, and they move into it (entry genclear-gen)."
    source := "genobject.c:178-203; Objects/frameobject.c:2009-2014", status := .proven
    prop := ``GenClearFrameOutcomes, thm := some ``genClearFrameOutcomes_proven
    notes := "The do/while runs once on the default build, where _Py_GEN_TRY_SET_FRAME_STATE is the assignment (:55-57). Wrong functions rejected on 3.15.2: warning for every created object (a generator's gi_frame.clear() records no warning); warning before the state write (warnings.showwarning sees cr_state 'CORO_CLOSED'); clearing a suspended frame (RuntimeError 'cannot clear an suspended frame'); the suspended message for a running frame (sys._getframe().clear() inside the body: 'cannot clear an executing frame'). The difftest runs frame.clear() as a driver step and from inside bodies." },
  { id := "gen-stop-iteration-value", pyFile := src, pyFns := ["_PyGen_SetStopIterationValue", "_PyGen_FetchStopIterationValue"]
    statement := "_PyGen_SetStopIterationValue, for every constructor behaviour and value: StopIteration() for NULL and StopIteration(value) otherwise, a failed call -1 with its exception, else 0 with the instance; with CPython's StopIteration the instance's value is the value itself (a tuple or an exception instance included) and None for NULL. _PyGen_FetchStopIterationValue: nothing pending is None, another exception is -1 and stays pending, a StopIteration whose value slot is set gives that value; so the value set is the value fetched."
    source := "genobject.c:783-826; Objects/exceptions.c:750-765", status := .proven
    prop := ``GenStopIterationValue, thm := some ``genStopIterationValue_proven
    notes := "The constructor call is a parameter (StopIterationCall) so the failure branch is stated; CPython's own call fails only on allocation. The NULL value slot is gen-fetch-stopiteration-null (refuted). Values are compared as model values; identity is checked by the difftest's gen_stopval through r() and on 3.15.2 by `is`. Wrong functions rejected on 3.15.2: PyErr_SetObject's tuple unpacking (a generator returning (1, 2) or () raises StopIteration whose value is that tuple); an exception value turned into the raised exception (returning ValueError('x') gives value is that instance); a fetch that returns None for every StopIteration (yield from an iterator re-raising it gets the tuple back)." },
  { id := "gen-fetch-stopiteration-null", pyFile := src, pyFns := ["_PyGen_FetchStopIterationValue"]
    statement := "_PyGen_FetchStopIterationValue never crashes, whatever exception is pending."
    source := "genobject.c:814-823", status := .refuted
    prop := ``GenFetchStopIterationNoCrash, thm := some ``genFetchStopIterationNoCrash_refuted
    bug := some "bytecode-gen-fetch-stopiteration-null-value"
    notes := "Counterexample: a pending StopIteration subclass instance with a NULL value slot (__init__ without super().__init__()), read with Py_NewRef at :816 before the NULL test at :821. Segfaults on 3.15.2 and main through yield from (PyIter_Send). Duplicate of python/cpython#159090 (open, fix PR gh-159107), whose first comment gives this reproducer." },
  { id := "gen-coro-wrapper-outcomes", pyFile := src, pyFns := ["coro_await", "coro_wrapper_iternext", "coro_wrapper_send", "coro_wrapper_throw", "coro_wrapper_close"]
    statement := "coro.__await__() and its send, __next__, throw and close on a coroutine, for every state, argument and frame outcome, with the coroutine's messages: send refuses a non-None value to a just-started coroutine (TypeError), a running one (ValueError) and a finished one ('cannot reuse already awaited coroutine'), and otherwise runs the frame with the value, a yield the value, a return StopIteration(value), an exception propagated; __next__ the same with None, a None return NULL with nothing set; throw refuses 0 or more than 3 arguments and a running or finished coroutine; close clears a created one, gives None for a finished one, refuses a running one, and a yield after GeneratorExit is 'coroutine ignored GeneratorExit'."
    source := "genobject.c:1295-1304, :1455-1480", status := .proven
    prop := ``CoroWrapperOutcomes, thm := some ``coroWrapperOutcomes_proven
    notes := "CoroWrapper is a separate object holding the coroutine's reference; allocation failure of coro_await is not modelled. Wrong functions rejected on 3.15.2: send through gen_iternext, dropping the argument (cw.send(1) on a created coroutine: TypeError \"can't send non-None value to a just-started coroutine\"); close as throw(GeneratorExit) (cw.close() on a created coroutine returns None, cr_state 'CORO_CLOSED'); the generator messages (from inside the coroutine, cw.send(None): 'coroutine already executing'); throw without the arity check (cw.throw(): 'throw expected at least 1 argument, got 0'); a close that never resumes (a body that awaits again after GeneratorExit: 'coroutine ignored GeneratorExit')." },
  { id := "gen-already-executing-text", pyFile := "Objects/genobject.c"
    pyFns := ["gen_raise_already_executing_error"]
    statement := "A send to a running object raises ValueError with 'generator already executing', 'coroutine already executing' or 'async generator already executing', by its kind, and changes nothing."
    source := "genobject.c:242-252", status := .proven
    prop := ``Mend.Executing, thm := some ``Mend.executing_proven
    notes := "Bytecode/GenObj/Mend.lean, through gen_send_ex, which calls it. Wrong function refuted there: one text for two kinds, whatever the text." },
  { id := "gen-set-stop-iteration-value", pyFile := "Objects/genobject.c"
    pyFns := ["gen_set_stop_iteration"]
    statement := "What return v in the body becomes for the caller of send: StopAsyncIteration without a value for an async generator, else StopIteration with .value v (None for a bare return), v a tuple or an exception included, as one argument."
    source := "genobject.c:385-399", status := .proven
    prop := ``Mend.Stop, thm := some ``Mend.stop_proven
    notes := "Bytecode/GenObj/Mend.lean, through gen_send. Wrong functions refuted there: StopIteration without the value, StopIteration for an async generator." }
]

end PyLean.Bytecode.GenObj
