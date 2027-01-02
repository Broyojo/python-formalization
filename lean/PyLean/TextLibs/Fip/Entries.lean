import PyLean.TextLibs.Fip.WrongFip
import PyLean.TextLibs.Cip.Entries
import PyLean.TextLibs.Fip.WrongFip1
import PyLean.TextLibs.Fip.WrongFip2

/-! Lib/concurrent/futures/interpreter.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def InterpoolTask : Prop := Law FipCall fipCall ∧ Law FipRun fipRun ∧ Law FipPrepare fipPrepare
theorem interpoolTask : InterpoolTask := ⟨law fipCall_iff, law fipRun_iff, law fipPrepare_iff⟩
def InterpoolContext : Prop := (∀ d, Law (fun a => FipMake a d) (fun a => fipMake a d)) ∧ Law FipDel fipDel ∧ Law FipStart fipStart ∧ Law FipEnd fipEnd
theorem interpoolContext : InterpoolContext := ⟨fun _ => law fipMake_iff, law fipDel_iff, law fipStart_iff, law fipEnd_iff⟩
def InterpoolExecutor : Prop := (∀ l, Law (fun a => FipContext a l) (fun a => fipContext a l)) ∧ (∀ k, Law (fun a => FipPool a k) (fun a => fipPool a k))
theorem interpoolExecutor : InterpoolExecutor := ⟨fun _ => law fipContext_iff, fun _ => law fipPool_iff⟩

def fipFrame : String := " Limits that all entries of this file share: self, the class, the queue of the results, the interpreter, the function of a task, interpreters.create(), interpreters.create_queue(), print(), traceback.print_exception(), WorkerContext.prepare() where another method calls it and super().__init__() are objects and functions of the outside. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. An exception of any step goes on, and what would come after it is not done, unless the entry says something else. An exception is known by its class names and its text; that `raise exc from wrapper` sets the cause of exc is not in the model. A call that is made while an exception is handled has this exception in the log. None. at the end of a sentence says what the function gives. "
def fipTried : String := " Difftest: difftest/textlibs_interpool.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def fipEntries : List Entry := [
  { id := "interpool-task", pyFile := "Lib/concurrent/futures/interpreter.py", pyFns := ["do_call", "WorkerContext.run", "WorkerContext.prepare"]
    statement := "do_call(results, func, args, kwargs): func(*args, **kwargs). Each exception of it, also a KeyboardInterrupt, is put into results and then raised again. When results.put() raises NotShareableError, 'exception is not shareable:' is printed to sys.stderr, then traceback.print_exception() gets the exception, None is put into results, and the exception of func() is raised again; another exception of put() goes on in its place. WorkerContext.run(self, task): self.interp.call(do_call, self.results, *task). When it raises ExecutionFailed, self.results.get() is asked: for None the ExecutionFailed is raised again, and else what get() gave is raised. Another exception goes on, and get() is not asked. WorkerContext.prepare(cls, initializer, initargs): two functions, create_context and resolve_task. resolve_task(fn, args, kwargs) gives (fn, args, kwargs), or a TypeError 'scripts not supported' when fn is a str. create_context() gives cls(initdata), where initdata is None for an initializer None and else resolve_task(initializer, initargs, {}), which prepare() calls itself, so a str as initializer is the same TypeError at once."
    source := "Lib/concurrent/futures/interpreter.py:9-48, 82-91", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.InterpoolTask, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.interpoolTask
    notes := "Fip/Model.lean. The law of prepare() is about its two functions called in the order create_context(), resolve_task(fn, args, kwargs). The handler `except ValueError` of prepare() (:40-43) is never reached: resolve_task() raises nothing but the TypeError. Wrong functions refuted (Fip/WrongFip1.lean, Fip/WrongFip2.lean): fipCall_wrong1 to 7, fipRun_wrong1 to 5, fipPrepare_wrong1 to 5." ++ utFrame ++ whFrame ++ fipFrame ++ fipTried },
  { id := "interpool-context", pyFile := "Lib/concurrent/futures/interpreter.py", pyFns := ["WorkerContext.__init__", "WorkerContext.__del__", "WorkerContext.initialize", "WorkerContext.finalize"]
    statement := "WorkerContext(initdata): self.initdata = initdata, self.interp = None, self.results = None. None. __del__(self): self.finalize() unless self.interp is None. None. initialize(self): an AssertionError that holds self.interp when that is not None, and whose text is the str() of it. Else self.interp = interpreters.create(), self.results = interpreters.create_queue(0), and self.run(self.initdata) when self.initdata is true. None. When create_queue() or run() raises anything, self.finalize() is called and the exception goes on; an exception of create() goes on without finalize(). finalize(self): self.results and self.interp become None, and then close() of the interpreter that was there is called, if there was one; so the two are None also when close() raises. None."
    source := "Lib/concurrent/futures/interpreter.py:50-80", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.InterpoolContext, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.interpoolContext
    notes := "Fip/Model.lean. The law asks str() of the interpreter for the text of the AssertionError where Python asks it when the exception is shown; a str() that raises is left out. Wrong functions refuted (Fip/WrongFip1.lean): fipMake_wrong1 to 3, fipDel_wrong1 to 3, fipStart_wrong1 to 5, fipEnd_wrong1 to 4." ++ utFrame ++ whFrame ++ fipFrame ++ fipTried },
  { id := "interpool-executor", pyFile := "Lib/concurrent/futures/interpreter.py", pyFns := ["InterpreterPoolExecutor.prepare_context", "InterpreterPoolExecutor.__init__"]
    statement := "InterpreterPoolExecutor.prepare_context(cls, initializer, initargs): WorkerContext.prepare(initializer, initargs); cls is not looked at. InterpreterPoolExecutor(max_workers=None, thread_name_prefix='', initializer=None, initargs=()): super().__init__(max_workers, p, initializer, initargs) with these four by position, where p is thread_name_prefix when it is true and else 'InterpreterPoolExecutor-' and self._counter(), which is called only then. None."
    source := "Lib/concurrent/futures/interpreter.py:104-123", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.InterpoolExecutor, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.interpoolExecutor
    notes := "Fip/Model.lean. Wrong functions refuted (Fip/WrongFip2.lean): fipContext_wrong1 to 3, fipPool_wrong1 to 4." ++ utFrame ++ whFrame ++ fipFrame ++ fipTried }
]
end PyLean.TextLibs
