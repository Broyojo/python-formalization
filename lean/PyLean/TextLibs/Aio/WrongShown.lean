import PyLean.TextLibs.Aio.Small
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio, the small modules: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The attribute is not there. -/
def noA : A := err "AttributeError"

/-! ### format_helpers.py -/
def srW (isf : List A) (isp : List A) : World := slW [("__code__", o 5), ("co_filename", .ok (st "f.py")), ("co_firstlineno", int 7), ("func", o 6)] [("inspect.unwrap", [o 2]), ("inspect.isfunction", isf), ("isinstance", isp)]
/-- The wrappers are not taken off. -/
theorem fnSource_wrong1 : ¬Law FnSourceAt (fun a => sk "inspect.unwrap" (fnSource a)) := refutedBy fnSource_iff me1 (srW [yes] [no])
/-- A partial has no source. -/
theorem fnSource_wrong2 : ¬Law FnSourceAt (fun a => hear "isinstance" no (fnSource a)) := refutedBy fnSource_iff me1 (srW [no, yes] [yes])
/-- The line of the instruction and not of the definition -/
theorem fnSource_wrong3 : ¬Law FnSourceAt (fun a => asA "co_firstlineno" "co_filename" (fnSource a)) := refutedBy fnSource_iff me1 (srW [yes] [no])
theorem fnSource_wrong4 : ¬Law FnSourceAt (fun a => passL "ValueError" (fnSource a)) := refutedBy fnSource_iff me1 (slW [] [("inspect.unwrap", [err "ValueError"])])
/-- A partialmethod is forgotten. -/
theorem fnSource_wrong5 : ¬Law FnSourceAt (fun a => fake (fun c => decide (c.args.getD 1 .none = .meth (cs "functools.partialmethod"))) no (fnSource a)) := refutedBy fnSource_iff me1 (srW [no, yes] [no, yes])

def csW (p : A) : World := slW [] [("_format_callback", [.ok (st "f()")]), ("_get_function_source", [p]), ("bool", [yes])]
/-- debug is not handed on. -/
theorem cbSource_wrong1 : ¬Law CbSourceAt (fun a => nk "_format_callback" (cbSource a)) := refutedBy cbSource_iff (me1, .obj 2, some (.bool true)) (csW nn)
/-- The default of debug is True. -/
theorem cbSource_wrong2 : ¬Law CbSourceAt (fun a => cbSource (a.1, a.2.1, some (dflt a.2.2 (.bool true)))) := refutedBy cbSource_iff (me1, .obj 2, none) (csW nn)
/-- The place is not told. -/
theorem cbSource_wrong3 : ¬Law CbSourceAt (fun a => hear "_get_function_source" nn (cbSource a)) := refutedBy cbSource_iff (me1, .obj 2, none) (csW (tuple [st "f.py", .int 3]))
theorem cbSource_wrong4 : ¬Law CbSourceAt (fun a => hear "_get_function_source" (tuple [.int 3, st "f.py"]) (cbSource a)) := refutedBy cbSource_iff (me1, .obj 2, none) (csW (tuple [st "f.py", .int 3]))
theorem cbSource_wrong5 : ¬Law CbSourceAt (fun a => cbSource (a.1, .none, a.2.2)) := refutedBy cbSource_iff (me1, .obj 2, none) (csW nn)

def arW : World := slW [] [("reprlib.repr", [.ok (st "a"), .ok (st "b")])]
/-- The arguments are shown without debug: they may be secret. -/
theorem fmtArgs_wrong1 : ¬Law FmtArgsAt (fun a => fmtArgs (a.1, a.2.1, some (.bool true))) := refutedBy fmtArgs_iff (V.list [.int 1], .none, none) arW
/-- The named ones are forgotten. -/
theorem fmtArgs_wrong2 : ¬Law FmtArgsAt (fun a => fmtArgs (a.1, .none, a.2.2)) := refutedBy fmtArgs_iff (V.list [.int 1], .dict (V.list [V.list [st "k", .int 1]]), some (.bool true)) arW
/-- repr() without a limit of the length -/
theorem fmtArgs_wrong3 : ¬Law FmtArgsAt (fun a => sk "reprlib.repr" (fmtArgs a)) := refutedBy fmtArgs_iff (V.list [.int 1], .none, some (.bool true)) arW
/-- One argument has the comma of a tuple. -/
theorem fmtArgs_wrong4 : ¬Law FmtArgsAt (fun a => do let r ← fmtArgs a; let t ← lift (fmtA r); return .str (t.dropLast ++ cs ",)")) := refutedBy fmtArgs_iff (V.list [.int 1], .none, some (.bool true)) arW
theorem fmtArgs_wrong5 : ¬Law FmtArgsAt (fun a => passL "ValueError" (fmtArgs a)) := refutedBy fmtArgs_iff (V.list [.int 1], .none, some (.bool true)) (slW [] [("reprlib.repr", [err "ValueError"])])
/-- A StopIteration goes on as it is. -/
theorem fmtArgs_wrong6 : ¬Law FmtArgsAt (fun a => do match ← tryL (fmtArgs a) ["RuntimeError"] with | .inl _ => fail (builtinX "StopIteration" [] (cs "x")) | .inr v => return v) := refutedBy fmtArgs_iff (V.list [.int 1], .none, some (.bool true)) (slW [] [("reprlib.repr", [err "StopIteration"])])

def shA (s : Option V := none) (d : Option V := none) : CbArgs := ⟨me1, .none, .none, d, s⟩
def sbW (isp : List A := [no]) (q : A := .ok (st "C.f")) (n : A := .ok (st "f")) : World := slW [("__qualname__", q), ("__name__", n), ("func", o 6), ("args", o 7), ("keywords", o 8)] [("isinstance", isp), ("_format_args_and_kwargs", [.ok (st "(1)"), .ok (st "(2)")]), ("repr", [.ok (st "<o>")])]
/-- The short name comes first. -/
theorem cbShown_wrong1 : ¬Law CbShownAt (fun a => seeA "__qualname__" noA (cbShown a)) := refutedBy cbShown_iff shA sbW
/-- An empty __qualname__ is taken. -/
theorem cbShown_wrong2 : ¬Law CbShownAt (fun a => seeA "__qualname__" (.ok (st "C")) (cbShown a)) := refutedBy cbShown_iff shA (sbW (q := .ok (st "")))
/-- The suffix is dropped. -/
theorem cbShown_wrong3 : ¬Law CbShownAt (fun a => cbShown { a with suffix := none }) := refutedBy cbShown_iff (shA (some (st "!"))) sbW
/-- A partial is shown by its own name. -/
theorem cbShown_wrong4 : ¬Law CbShownAt (fun a => hear "isinstance" no (cbShown a)) := refutedBy cbShown_iff shA (sbW [yes, no])
/-- debug is not handed on. -/
theorem cbShown_wrong5 : ¬Law CbShownAt (fun a => cbShown { a with debug := none }) := refutedBy cbShown_iff (shA (d := some (.bool true))) sbW
/-- An object without a name is an AttributeError. -/
theorem cbShown_wrong6 : ¬Law CbShownAt (fun a => do let v ← cbShown a; let _ ← rd a.func "__name__"; return v) := refutedBy cbShown_iff shA (sbW (q := noA) (n := noA))
theorem cbShown_wrong7 : ¬Law CbShownAt (fun a => cbShown { a with args := .none }) := refutedBy cbShown_iff ⟨me1, .obj 3, .none, none, none⟩ sbW

def skW : World := mW [("reverse", [ok])] [("f_back", o 4)] [("sys._getframe", [o 3]), ("traceback.walk_stack", [o 5]), ("traceback.StackSummary.extract", [o 6])]
/-- The limit is 5 when none is given. -/
theorem extractStack_wrong1 : ¬Law ExtractStackAt (fun a => extractStack (a.1, some (if dflt a.2 .none = .none then .int 5 else dflt a.2 .none))) := refutedBy extractStack_iff (none, none) skW
/-- The oldest frame is not the first one. -/
theorem extractStack_wrong2 : ¬Law ExtractStackAt (fun a => sk "reverse" (extractStack a)) := refutedBy extractStack_iff (none, none) skW
/-- extract_stack() itself is in the list. -/
theorem extractStack_wrong3 : ¬Law ExtractStackAt (fun a => seeA "f_back" (o 3) (extractStack a)) := refutedBy extractStack_iff (none, none) skW
/-- The source lines are read. -/
theorem extractStack_wrong4 : ¬Law ExtractStackAt (fun a => nk "traceback.StackSummary.extract" (extractStack a)) := refutedBy extractStack_iff (some (.obj 9), some (.int 3)) skW
/-- The frame that is given is not used. -/
theorem extractStack_wrong5 : ¬Law ExtractStackAt (fun a => extractStack (none, a.2)) := refutedBy extractStack_iff (some (.obj 9), none) skW

/-! ### mixins.py, threads.py -/
def mxW (l : A) (own : List A) : World := ⟨fun c s => if c.fn = cs "getattr" then (own.getD (s.log.filter fun d => decide (d.fn = cs "getattr")).length ok, s.attrs) else if c.fn = cs "events._get_running_loop" then (l, s.attrs) else if c.fn = cs "repr" then (.ok (st "<Lock>"), s.attrs) else (ok, s.attrs), fun _ _ => ([], none)⟩
/-- The loop is not kept. -/
theorem mixLoop_wrong1 : ¬Law MixLoopAt (fun a => ns "_loop" (mixLoop a)) := refutedBy mixLoop_iff me1 (mxW (o 3) [nn, nn, o 3])
/-- A lock is used in two loops. -/
theorem mixLoop_wrong2 : ¬Law MixLoopAt (fun a => passL "RuntimeError" (mixLoop a)) := refutedBy mixLoop_iff me1 (mxW (o 3) [o 4, o 4])
/-- The answer is None. -/
theorem mixLoop_wrong3 : ¬Law MixLoopAt (fun a => andV .none (mixLoop a)) := refutedBy mixLoop_iff me1 (mxW (o 3) [o 3, o 3])
/-- Without a second look under the lock another thread's loop is written over. -/
theorem mixLoop_wrong4 : ¬Law MixLoopAt (fun a => do let l ← fn "events._get_running_loop"; if (← rd a "_loop") = .none then do let _ ← sets a "_loop" l; boundTo a l else boundTo a l) := refutedBy mixLoop_iff me1 (mxW (o 3) [nn, o 4, o 4])

def thA : Threaded × Bool := (⟨.obj 2, [.int 1], [(cs "k", .int 5)]⟩, true)
def thW (r : A := o 7) : World := mW [("run_in_executor", [r])] [("run", o 4)] [("events.get_running_loop", [o 3]), ("contextvars.copy_context", [o 5]), ("functools.partial", [o 6]), ("await", [int 9])]
/-- The context variables are not seen in the thread. -/
theorem toThread_wrong1 : ¬Law ToThreadC (fun a => argF "functools.partial" (·.drop 1) (toThreadC a)) := refutedBy toThreadC_iff thA thW
theorem toThread_wrong2 : ¬Law ToThreadC (fun a => toThreadC ({ a.1 with kwds := [] }, a.2)) := refutedBy toThreadC_iff thA thW
theorem toThread_wrong3 : ¬Law ToThreadC (fun a => toThreadC ({ a.1 with args := [] }, a.2)) := refutedBy toThreadC_iff thA thW
/-- The thread starts with the call, not with the await. -/
theorem toThread_wrong4 : ¬Law ToThreadC (fun a => toThreadC (a.1, true)) := refutedBy toThreadC_iff (thA.1, false) thW
theorem toThread_wrong5 : ¬Law ToThreadC (fun a => andV .none (toThreadC a)) := refutedBy toThreadC_iff thA thW
theorem toThread_wrong6 : ¬Law ToThreadC (fun a => passL "RuntimeError" (toThreadC a)) := refutedBy toThreadC_iff thA (slW [] [("events.get_running_loop", [err "RuntimeError"])])

/-! ### exceptions.py -/
def inI (e : V := .int 5) : V × V × V := (me1, bytesV (cs "ab"), e)
/-- What was read is not kept. -/
theorem incInit_wrong1 : ¬Law IncInitAt (fun a => ns "partial" (incInit a)) := refutedBy incInit_iff inI w0
/-- None is told as None. -/
theorem incInit_wrong2 : ¬Law IncInitAt (fun a => argF "EOFError.__init__" (fun l => [nthV l 0, st "2 bytes read on a total of None expected bytes"]) (incInit a)) := refutedBy incInit_iff (inI .none) w0
theorem incInit_wrong3 : ¬Law IncInitAt (fun a => sk "EOFError.__init__" (incInit a)) := refutedBy incInit_iff inI w0
theorem incInit_wrong4 : ¬Law IncInitAt (fun a => setTo "expected" (.int 0) (incInit a)) := refutedBy incInit_iff inI w0
def redW : World := slW [("partial", int 1), ("expected", int 2), ("args", tuple [st "m", .int 9]), ("consumed", int 3)] [("type", [o 8])]
/-- As pickle does it by itself: with the text. -/
theorem incReduce_wrong1 : ¬Law IncReduceAt (fun a => do let t ← fn "type" [a]; let x ← rd a "args"; return V.list [t, x]) := refutedBy incReduce_iff me1 redW
theorem incReduce_wrong2 : ¬Law IncReduceAt (fun a => asA "expected" "partial" (incReduce a)) := refutedBy incReduce_iff me1 redW
/-- A subclass becomes the base class. -/
theorem incReduce_wrong3 : ¬Law IncReduceAt (fun a => hear "type" (.ok (cls "IncompleteReadError")) (incReduce a)) := refutedBy incReduce_iff me1 redW
theorem limInit_wrong1 : ¬Law LimInitAt (fun a => ns "consumed" (limInit a)) := refutedBy limInit_iff (me1, st "m", .int 3) w0
theorem limInit_wrong2 : ¬Law LimInitAt (fun a => argF "Exception.__init__" (·.take 1) (limInit a)) := refutedBy limInit_iff (me1, st "m", .int 3) w0
theorem limInit_wrong3 : ¬Law LimInitAt (fun a => argF "Exception.__init__" (· ++ [.int 3]) (limInit a)) := refutedBy limInit_iff (me1, st "m", .int 3) w0
theorem limReduce_wrong1 : ¬Law LimReduceAt (fun a => do let t ← fn "type" [a]; let x ← rd a "args"; return V.list [t, x]) := refutedBy limReduce_iff me1 redW
theorem limReduce_wrong2 : ¬Law LimReduceAt (fun a => seeA "consumed" (int 0) (limReduce a)) := refutedBy limReduce_iff me1 redW
theorem limReduce_wrong3 : ¬Law LimReduceAt (fun a => passL "IndexError" (limReduce a)) := refutedBy limReduce_iff me1 (slW [("args", tuple [])] [("type", [o 8])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
