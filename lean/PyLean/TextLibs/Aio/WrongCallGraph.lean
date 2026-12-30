import PyLean.TextLibs.Aio.CallGraph
import PyLean.TextLibs.Aio.WrongShown

/-! Lib/asyncio/graph.py: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- Coroutine 10 waits for 11 and that for 12, with the frames 20, 21, 22; the entry of the frame n is n + 10. -/
def bdW (wait : A := nn) : World := ⟨fun c s => (if c.fn = cs "getattr" then (match c.args with
  | [.obj k, .str n] => if n = cs "get_coro" then .ok (mth "get_coro") else if n = cs "_asyncio_awaited_by" then wait else if n = cs "cr_frame" then o (k + 10) else if k = 12 then nn else o (k + 1)
  | _ => ok) else if target c = cs "get_coro" then o 10 else if c.fn = cs "FrameCallGraphEntry" then (match c.args with | [.obj k] => o (k + 10) | _ => ok) else if c.fn = cs "bool" ∨ c.fn = cs "isinstance" then yes else o 90, s.attrs), fun _ _ => ([], none)⟩
/-- The stack begins with the outermost coroutine. -/
theorem builtG_wrong1 : ¬Law BuiltAt (fun a => argF "FutureCallGraph" (fun l => [nthV l 0, V.list [.obj 30, .obj 31, .obj 32], nthV l 2]) (builtG a)) := refutedBy builtG_iff (me1, none) bdW
/-- The limit is not looked at. -/
theorem builtG_wrong2 : ¬Law BuiltAt (fun a => builtG (a.1, none)) := refutedBy builtG_iff (me1, some (.int 1)) bdW
/-- A limit of 0 is as none. -/
theorem builtG_wrong3 : ¬Law BuiltAt (fun a => builtG (a.1, if dflt a.2 .none = .int 0 then none else a.2)) := refutedBy builtG_iff (me1, some (.int 0)) bdW
/-- A positive limit keeps the frames that a negative one keeps. -/
theorem builtG_wrong4 : ¬Law BuiltAt (fun a => builtG (a.1, match a.2 with | some (.int i) => some (.int (-i)) | v => v)) := refutedBy builtG_iff (me1, some (.int 1)) bdW
/-- The limit is not handed on to those that wait. -/
theorem builtG_wrong5 : ¬Law BuiltAt (fun a => nk "_build_graph_for_future" (builtG a)) := refutedBy builtG_iff (me1, some (.int 1)) (bdW (tuple [.obj 5]))
theorem builtG_wrong6 : ¬Law BuiltAt (fun a => hear "isinstance" yes (builtG a)) := refutedBy builtG_iff (st "x", none) (slW [] [("isinstance", [no])])

/-- Frames 20, 21, 22, each without a generator; the current task is 5. -/
def cpW (loop : A := o 3) (cur : A := o 5) (gens : List Nat := []) (inst : A := no) : World := ⟨fun c s => (if c.fn = cs "getattr" then (match c.args with
  | [.obj k, .str n] => if n = cs "_asyncio_awaited_by" then nn else if n = cs "f_generator" then (if k ∈ gens then o 7 else nn) else if k = 22 then nn else o (k + 1)
  | _ => ok) else if c.fn = cs "events._get_running_loop" then loop else if c.fn = cs "tasks.current_task" then cur else if c.fn = cs "sys._getframe" then o 20 else if c.fn = cs "FrameCallGraphEntry" then (match c.args with | [.obj k] => o (k + 10) | _ => ok)
    else if c.fn = cs "isinstance" then (if c.args.getD 1 .none = cls "futures.Future" then yes else inst) else if c.fn = cs "bool" then yes else o 90, s.attrs), fun _ _ => ([], none)⟩
/-- depth is not handed on: the default is 0. -/
theorem captured_wrong1 : ¬Law CapturedAt (fun a => captured { a with depth := some (.int 0) }) := refutedBy captured_iff ⟨none, none, none⟩ cpW
/-- Without a loop and a future None and no RuntimeError -/
theorem captured_wrong2 : ¬Law CapturedAt (fun a => passL "RuntimeError" (captured a)) := refutedBy captured_iff ⟨none, none, none⟩ (cpW (loop := nn))
/-- The current task that is given is taken for another one. -/
theorem captured_wrong3 : ¬Law CapturedAt (fun a => if a.future = none then captured a else do let g ← fn "_build_graph_for_future" [dflt a.future .none] [(cs "limit", dflt a.limit .none)]; return g) := refutedBy captured_iff ⟨some (.obj 5), none, none⟩ cpW
/-- The limit keeps the newest frames for a positive number. -/
theorem captured_wrong4 : ¬Law CapturedAt (fun a => captured { a with limit := match a.limit with | some (.int i) => some (.int (-i)) | v => v }) := refutedBy captured_iff ⟨none, none, some (.int 1)⟩ cpW
/-- Past the coroutine that the task runs, into the frames of the event loop -/
theorem captured_wrong5 : ¬Law CapturedAt (fun a => fake (fun c => decide (c.args.getD 1 .none = asyncKinds)) no (captured a)) := refutedBy captured_iff ⟨none, none, none⟩ (cpW (gens := [20]) (inst := yes))
/-- No current task is an error. -/
theorem captured_wrong6 : ¬Law CapturedAt (fun a => do let v ← captured a; if v = .none then fail (rtX (cs "no current task")) else return v) := refutedBy captured_iff ⟨none, none, none⟩ (cpW (cur := nn))

/-- The graph 1 of the task 2; when more is given the graphs in it are 3, whose future is one too, without members. -/
def fmW (kind : A := yes) (gen : A := nn) (stack : A := nn) (more : List V := []) : World := ⟨fun c s => (if c.fn = cs "getattr" then (match c.args with
  | [.obj k, .str n] => if n = cs "future" then o 2 else if n = cs "call_stack" then stack else if n = cs "awaited_by" then (if k = 1 then tuple more else tuple []) else if n = cs "f_generator" then gen else if n = cs "co_filename" then .ok (st "f.py")
      else if n = cs "co_qualname" then .ok (st "g") else if n = cs "f_lineno" then int 7 else if n = cs "cr_frame" ∨ n = cs "cr_code" then noA else if n = cs "get_name" then .ok (mth "get_name") else o 8
  | _ => ok) else if target c = cs "get_name" then .ok (st "T") else if c.fn = cs "id" then int 255 else if c.fn = cs "isinstance" then kind else if c.fn = cs "bool" then yes else if c.fn = cs "capture_call_graph" then o 1 else ok, s.attrs), fun _ _ => ([], none)⟩
/-- format_call_graph() itself is in the stack: depth is handed on as it is. -/
theorem formatted_wrong1 : ¬Law FormattedAt (fun a => argK "capture_call_graph" (fun _ => [(cs "depth", .int 1), (cs "limit", .none)]) (formatted a)) := refutedBy formatted_iff ⟨none, none, none⟩ fmW
/-- A task is shown as a future. -/
theorem formatted_wrong2 : ¬Law FormattedAt (fun a => hear "isinstance" no (formatted a)) := refutedBy formatted_iff ⟨none, none, none⟩ fmW
/-- The ones that wait are not shown. -/
theorem formatted_wrong3 : ¬Law FormattedAt (fun a => seeA "awaited_by" nn (formatted a)) := refutedBy formatted_iff ⟨none, none, none⟩ (fmW (more := [.obj 3]))
/-- The graphs in it stand on the same level: without the four blanks. -/
theorem formatted_wrong4 : ¬Law FormattedAt (fun a => do let v ← formatted a; if v = st "* Task(name='T', id=0xff)\n  + Awaited by:\n    * Task(name='T', id=0xff)" then return st "* Task(name='T', id=0xff)\n  + Awaited by:\n* Task(name='T', id=0xff)" else return v) := refutedBy formatted_iff ⟨none, none, none⟩ (fmW (more := [.obj 3]))
/-- An async generator is a generator. -/
theorem formatted_wrong5 : ¬Law FormattedAt (fun a => seeA "ag_frame" noA (formatted a)) := refutedBy formatted_iff ⟨none, none, none⟩ (fmW (gen := o 9) (stack := tuple [.obj 4]))
/-- A line end at the end of the text -/
theorem formatted_wrong6 : ¬Law FormattedAt (fun a => do let v ← formatted a; let t ← lift (fmtA v); return .str (t ++ [10])) := refutedBy formatted_iff ⟨none, none, none⟩ fmW
def ptW (t : A := .ok (st "g")) : World := slW [] [("format_call_graph", [t])]
theorem printed_wrong1 : ¬Law PrintedAt (fun a => nk "print" (printed a)) := refutedBy printed_iff (⟨none, none, none⟩, some (.obj 5)) ptW
theorem printed_wrong2 : ¬Law PrintedAt (fun a => nk "format_call_graph" (printed a)) := refutedBy printed_iff (⟨none, none, none⟩, none) ptW
/-- The text is given and not printed. -/
theorem printed_wrong3 : ¬Law PrintedAt (fun a => fn "format_call_graph" [dflt a.1.future .none] [(cs "depth", dflt a.1.depth (.int 1)), (cs "limit", dflt a.1.limit .none)]) := refutedBy printed_iff (⟨none, none, none⟩, none) ptW
/-- An error of the text is swallowed. -/
theorem printed_wrong4 : ¬Law PrintedAt (fun a => hear "print" ok (passL "OSError" (printed a))) := refutedBy printed_iff (⟨none, none, none⟩, none) (ptW ose)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
