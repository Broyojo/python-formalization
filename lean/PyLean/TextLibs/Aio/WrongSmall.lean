import PyLean.TextLibs.Aio.WrongShown

/-! Lib/asyncio, the small modules: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### base_tasks.py -/
def soW2 (n : String) : World := slW [] [(n, [tuple [st "pending", st "name='a'"]]), ("type", [o 4])]
def tiW (can don w c : A) : World := mW [("cancelling", [can]), ("done", [don]), ("get_name", [.ok (st "T")]), ("insert", [ok])] [("_fut_waiter", w), ("_coro", c)] [("base_futures._future_repr_info", [o 3]), ("coroutines._format_coroutine", [.ok (st "f()")]), ("repr", [.ok (st "<w>")])]
/-- A task that is done after a cancel() is told to be cancelling. -/
theorem taskInfo_wrong1 : ¬Law TaskInfoAt (fun a => hear "done" no (taskInfo a)) := refutedBy taskInfo_iff me1 (tiW (int 1) yes nn nn)
/-- cancelling is not told. -/
theorem taskInfo_wrong2 : ¬Law TaskInfoAt (fun a => hear "cancelling" (int 0) (taskInfo a)) := refutedBy taskInfo_iff me1 (tiW (int 1) no nn nn)
/-- The coroutine is not told. -/
theorem taskInfo_wrong3 : ¬Law TaskInfoAt (fun a => seeA "_coro" nn (taskInfo a)) := refutedBy taskInfo_iff me1 (tiW (int 0) no nn (o 5))
/-- The future that is waited for is not told. -/
theorem taskInfo_wrong4 : ¬Law TaskInfoAt (fun a => seeA "_fut_waiter" nn (taskInfo a)) := refutedBy taskInfo_iff me1 (tiW (int 0) no (o 6) nn)
/-- The name is put at the end. -/
theorem taskInfo_wrong5 : ¬Law TaskInfoAt (fun a => argM "insert" (fun l => .int 9 :: l.drop 1) (taskInfo a)) := refutedBy taskInfo_iff me1 (tiW (int 0) no nn nn)
theorem taskRepr_wrong1 : ¬Law (ShownObjAt "_task_repr_info") (fun a => shownObj "_task_repr_info" (a.1, false)) := refutedBy shownObj_iff (me1, true) (soW2 "_task_repr_info")
theorem taskRepr_wrong2 : ¬Law (ShownObjAt "_task_repr_info") (fun a => andV (st "<Task pending name='a'>") (shownObj "_task_repr_info" a)) := refutedBy shownObj_iff (me1, false) (soW2 "_task_repr_info")
theorem taskRepr_wrong3 : ¬Law (ShownObjAt "_task_repr_info") (shownObj "_future_repr_info") := refutedBy shownObj_iff (me1, false) (soW2 "_task_repr_info")

/-- Frames 20, 21, 22 of the coroutine or of the traceback 30, 31, 32 -/
def gsW (cr : Bool) (e : A) : World := ⟨fun c s => (if c.fn ≠ cs "getattr" then ok else match c.args with
  | [.obj k, .str n] => if n = cs "_coro" then o 5 else if n = cs "cr_frame" then (if cr = true then o 20 else noA) else if n = cs "gi_frame" ∨ n = cs "ag_frame" then noA else if n = cs "_exception" then e else if n = cs "__traceback__" then o 30
      else if n = cs "tb_frame" then o (k - 10) else if k = 22 ∨ k = 32 then nn else o (k + 1)
  | _ => ok, s.attrs), fun _ _ => ([], none)⟩
/-- The oldest frame is not the first. -/
theorem taskStack_wrong1 : ¬Law TaskStackAt (fun a => do let f ← firstFrame a.1 ["cr_frame", "gi_frame", "ag_frame"]; let l ← loop (backTurn "f_back" ownFrame) (a.2, f, []); let v ← lift (newOf l); return v) := refutedBy taskStack_iff (me1, .none) (gsW true nn)
/-- The limit is not looked at. -/
theorem taskStack_wrong2 : ¬Law TaskStackAt (fun a => taskStack (a.1, .none)) := refutedBy taskStack_iff (me1, .int 2) (gsW true nn)
/-- One frame more -/
theorem taskStack_wrong3 : ¬Law TaskStackAt (fun a => taskStack (a.1, match a.2 with | .int n => .int (n + 1) | v => v)) := refutedBy taskStack_iff (me1, .int 1) (gsW true nn)
/-- The traceback of the exception is not shown. -/
theorem taskStack_wrong4 : ¬Law TaskStackAt (fun a => seeA "_exception" nn (taskStack a)) := refutedBy taskStack_iff (me1, .none) (gsW false (o 7))
/-- An async generator is not known. -/
theorem taskStack_wrong5 : ¬Law TaskStackAt (fun a => seeA "ag_frame" noA (taskStack a)) := refutedBy taskStack_iff (me1, .int 0) (slW [("_coro", o 5), ("cr_frame", noA), ("gi_frame", noA), ("ag_frame", o 6), ("_exception", nn)])

def prtA : PrintArgs := ⟨me1, .int 2, .obj 9⟩
def prtW (l : List V) (e : A) : World := mW [("get_stack", [tuple l])] [("f_code", o 4), ("co_filename", .ok (st "f.py")), ("co_name", .ok (st "g")), ("f_lineno", int 7), ("f_globals", o 5), ("_exception", e), ("__class__", o 6)]
  [("linecache.getline", [.ok (st "x = 1")]), ("repr", [.ok (st "<T>")]), ("traceback.format_exception_only", [tuple [st "E\n"]])]
/-- The limit is not handed on. -/
theorem taskPrint_wrong1 : ¬Law TaskPrintAt (fun a => taskPrint { a with limit := .none }) := refutedBy taskPrint_iff prtA (prtW [] nn)
/-- The file is not handed on. -/
theorem taskPrint_wrong2 : ¬Law TaskPrintAt (fun a => nk "print" (taskPrint a)) := refutedBy taskPrint_iff prtA (prtW [] nn)
/-- The exception is not printed. -/
theorem taskPrint_wrong3 : ¬Law TaskPrintAt (fun a => seeA "_exception" nn (taskPrint a)) := refutedBy taskPrint_iff prtA (prtW [.obj 2] (o 7))
/-- Each file is checked for each frame. -/
theorem taskPrint_wrong4 : ¬Law TaskPrintAt (fun a => do let v ← taskPrint a; let _ ← fn "linecache.checkcache" [st "f.py"]; return v) := refutedBy taskPrint_iff prtA (prtW [.obj 2, .obj 3] nn)
/-- The source is that of the file at the start: checkcache() is left out. -/
theorem taskPrint_wrong5 : ¬Law TaskPrintAt (fun a => sk "linecache.checkcache" (taskPrint a)) := refutedBy taskPrint_iff prtA (prtW [.obj 2] nn)
theorem taskPrint_wrong6 : ¬Law TaskPrintAt (fun a => passL "OSError" (taskPrint a)) := refutedBy taskPrint_iff prtA (mW [("get_stack", [tuple []])] [("_exception", nn)] [("print", [ose]), ("repr", [.ok (st "<T>")])])

/-! ### protocols.py -/
def muA : (⟨"Protocol.data_received", false, ["self", "data"], 2, false, [], false⟩ : Stub).Args := ⟨[me1, .int 5], [], false, by decide⟩
/-- As the methods of a transport -/
theorem mute_wrong1 : ¬Law (MuteAt ⟨"Protocol.data_received", false, ["self", "data"], 2, false, [], false⟩) (fun _ => fail notImplX) := refutedBy mute_iff muA w0
theorem mute_wrong2 : ¬Law (MuteAt ⟨"Protocol.data_received", false, ["self", "data"], 2, false, [], false⟩) (fun a => return nthV a.args 1) := refutedBy mute_iff muA w0
theorem mute_wrong3 : ¬Law (MuteAt ⟨"Protocol.data_received", false, ["self", "data"], 2, false, [], false⟩) (fun a => do let _ ← sets me1 "data" (nthV a.args 1); return .none) := refutedBy mute_iff muA w0
def fpA : V × V := (me1, bytesV (cs "abc"))
def fpW (n : A) (g : A := o 3) : World := mW [("get_buffer", [g]), ("buffer_updated", [ok])] [] [("len", [n])]
/-- An empty buffer is asked for again without an end. -/
theorem feedProto_wrong1 : ¬Law FeedProtoAt (fun a => passL "RuntimeError" (feedProto a)) := refutedBy feedProto_iff fpA (fpW (int 0))
/-- What does not fit is dropped. -/
theorem feedProto_wrong2 : ¬Law FeedProtoAt (fun a => hear "len" (int 3) (feedProto a)) := refutedBy feedProto_iff fpA (fpW (int 2))
/-- buffer_updated() is left out. -/
theorem feedProto_wrong3 : ¬Law FeedProtoAt (fun a => sk "buffer_updated" (feedProto a)) := refutedBy feedProto_iff fpA (fpW (int 5))
/-- The protocol is told the size of its buffer and not how much came. -/
theorem feedProto_wrong4 : ¬Law FeedProtoAt (fun a => argM "buffer_updated" (fun _ => [.int 5]) (feedProto a)) := refutedBy feedProto_iff fpA (fpW (int 5))
/-- get_buffer() is called without data too. -/
theorem feedProto_wrong5 : ¬Law FeedProtoAt (fun a => do let _ ← me a.1 "get_buffer" [.int 0]; feedProto a) := refutedBy feedProto_iff (me1, bytesV []) (fpW (int 5))

/-- A text is taken for bytes. -/
theorem feedProto_wrong6 : ¬Law FeedProtoAt (fun a => feedProto (a.1, bytesV (cs "abc"))) := refutedBy feedProto_iff (me1, st "abc") (fpW (int 2))

/-! ### __init__.py -/
def modW (p : String) : World := slW [("platform", .ok (st p)), ("_AbstractEventLoopPolicy", o 3), ("_DefaultEventLoopPolicy", o 4), ("_WindowsSelectorEventLoopPolicy", o 5), ("_WindowsProactorEventLoopPolicy", o 6)]
/-- The Windows classes are there on Linux. -/
theorem modAttr_wrong1 : ¬Law ModAttrAt (fun a => seeA "platform" (.ok (st "win32")) (modAttr a)) := refutedBy modAttr_iff (st "WindowsProactorEventLoopPolicy") (modW "linux")
/-- No warning -/
theorem modAttr_wrong2 : ¬Law ModAttrAt (fun a => sk "warnings._deprecated" (modAttr a)) := refutedBy modAttr_iff (st "DefaultEventLoopPolicy") (modW "linux")
/-- An unknown name gives None. -/
theorem modAttr_wrong3 : ¬Law ModAttrAt (fun a => passL "AttributeError" (modAttr a)) := refutedBy modAttr_iff (st "x") (modW "linux")
/-- The two Windows classes change places. -/
theorem modAttr_wrong4 : ¬Law ModAttrAt (fun a => asA "_WindowsSelectorEventLoopPolicy" "_WindowsProactorEventLoopPolicy" (modAttr a)) := refutedBy modAttr_iff (st "WindowsSelectorEventLoopPolicy") (modW "win32")
/-- Another version of the removal -/
theorem modAttr_wrong5 : ¬Law ModAttrAt (fun a => argK "warnings._deprecated" (fun _ => [(cs "remove", V.list [.int 3, .int 18])]) (modAttr a)) := refutedBy modAttr_iff (st "AbstractEventLoopPolicy") (modW "linux")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
