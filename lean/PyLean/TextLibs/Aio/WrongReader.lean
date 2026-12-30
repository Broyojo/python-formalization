import PyLean.TextLibs.Aio.ReadsRun
import PyLean.TextLibs.Aio.WrongEvents

/-! Lib/asyncio/streams.py: wrong functions that the laws of Aio/Reader.lean and Aio/ReadsRun.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

deriving instance DecidableEq for Sum
/-- A reader: its buffer, and what else is not as in a new one with the limit 4 -/
def rS (b : String) (l : List (String × V) := []) : S := have_ ((l.map fun x => ("self." ++ x.1, x.2)) ++ [("self._buffer", barr (cs b)), ("self._limit", .int 4), ("self._loop", .obj 2), ("self._eof", .bool false), ("self._waiter", .none), ("self._exception", .none), ("self._transport", .obj 3), ("self._paused", .bool false)])
macro "refutedR" i:term:max a:term:max w:term:max s:term:max : term => `(no_lawG $i ["self._buffer", "self._limit", "self._loop", "self._eof", "self._waiter", "self._exception", "self._transport", "self._paused", "self._source_traceback"] 40 $a $w $s (by decide +kernel))
/-- The world of a reader: its future is told of d and what comes with it while it is awaited. -/
def rW (d : String := "") (l : List (T × V) := []) (r : A := ok) (more : List (String × List A) := []) : World :=
  let w := mW ([("create_future", [o 8]), ("cancelled", [no]), ("get_debug", [no])] ++ more)
  { w with run := fun c s => if target c = cs "await" then (r, (s.put ((cs "self._buffer", barr (((s.attrs (cs "self._buffer")).bind rawIn).getD [] ++ cs d)) :: l)).attrs) else w.run c s }
def s0 : S := have_ []
def isEof : List (T × V) := [(cs "self._eof", .bool true)]
/-- What a function of the reader finds, and what it leaves, is another one. -/
def pre {α : Type} (n : String) (v : V) (p : L α) : L α := do let _ ← lift (fP n v); p
def after {α : Type} (n : String) (v : V) (p : L α) : L α := do let r ← p; let _ ← lift (fP n v); return r

/-! ### __init__ and __repr__ -/
/-- The limit 2 ** 15 -/
theorem readerInit_wrong1 : ¬Law ReaderInitAt (fun a => readerInit { a with limit := some (dflt a.limit (.int 32768)) }) := refutedR readerInit_iff ⟨none, some (.obj 2)⟩ rW s0
/-- 0 is a limit. -/
theorem readerInit_wrong2 : ¬Law ReaderInitAt (fun a => if a.limit = some (.int 0) then return .none else readerInit a) := refutedR readerInit_iff ⟨some (.int 0), some (.obj 2)⟩ rW s0
/-- The loop that is given is dropped. -/
theorem readerInit_wrong3 : ¬Law ReaderInitAt (fun a => readerInit { a with loop := none }) := refutedR readerInit_iff ⟨none, some (.obj 2)⟩ (slW [("get_debug", .ok (mth "get_debug"))] [("events.get_event_loop", [o 5]), ("get_debug", [no])]) s0
/-- No traceback in a debug run -/
theorem readerInit_wrong4 : ¬Law ReaderInitAt (fun a => hear "get_debug" no (readerInit a)) := refutedR readerInit_iff ⟨none, some (.obj 2)⟩ (mW [("get_debug", [yes])]) s0
/-- The buffer is bytes. -/
theorem readerInit_wrong5 : ¬Law ReaderInitAt (fun a => after "_buffer" (bytesV []) (readerInit a)) := refutedR readerInit_iff ⟨none, some (.obj 2)⟩ rW s0
/-- The empty buffer is written too. -/
theorem readerRepr_wrong1 : ¬Law ReaderReprAt (fun a => do let b ← lift bufM; if b = [] then return st "<StreamReader 0 bytes>" else readerRepr a) := refutedR readerRepr_iff () w0 (rS "" [("_limit", .int 65536), ("_transport", .none)])
/-- The limit is always written. -/
theorem readerRepr_wrong2 : ¬Law ReaderReprAt (fun _ => return st "<StreamReader limit=65536>") := refutedR readerRepr_iff () w0 (rS "" [("_limit", .int 65536), ("_transport", .none)])
/-- 'paused' is left out. -/
theorem readerRepr_wrong3 : ¬Law ReaderReprAt (fun a => pre "_paused" (.bool false) (readerRepr a)) := refutedR readerRepr_iff () w0 (rS "ab" [("_paused", .bool true), ("_transport", .none)])
theorem readerRepr_wrong4 : ¬Law ReaderReprAt (fun _ => return st "<StreamReader 2 bytes, limit=4>") := refutedR readerRepr_iff () w0 (rS "ab" [("_transport", .none)])

/-! ### The short methods -/
theorem readerExc_wrong1 : ¬Law ReaderExcAt (fun _ => return .none) := refutedR readerExc_iff () w0 (rS "" [("_exception", .obj 5)])
/-- It is raised. -/
theorem readerExc_wrong2 : ¬Law ReaderExcAt (fun _ => do let e ← lift (fR "_exception"); raiseE e) := refutedR readerExc_iff () w0 (rS "" [("_exception", excObj (builtinX "ValueError" []))])
/-- It is given once. -/
theorem readerExc_wrong3 : ¬Law ReaderExcAt (fun a => after "_exception" .none (readerExc a)) := refutedR readerExc_iff () w0 (rS "" [("_exception", .obj 5)])
def wS : S := rS "ab" [("_waiter", .obj 8)]
def tW (c : A := no) : World := mW [("cancelled", [c]), ("set_result", [ok]), ("set_exception", [ok])]
/-- The waiter is not told. -/
theorem setExc_wrong1 : ¬Law SetExcAt (fun e => do let _ ← lift (fP "_exception" e); return .none) := refutedR setExc_iff (.obj 5) tW wS
/-- The waiter stays. -/
theorem setExc_wrong2 : ¬Law SetExcAt (fun e => after "_waiter" (.obj 8) (setExc e)) := refutedR setExc_iff (.obj 5) tW wS
/-- A cancelled one is told too. -/
theorem setExc_wrong3 : ¬Law SetExcAt (fun e => hear "cancelled" no (setExc e)) := refutedR setExc_iff (.obj 5) (tW yes) wS
/-- The exception is not kept. -/
theorem setExc_wrong4 : ¬Law SetExcAt (fun e => after "_exception" .none (setExc e)) := refutedR setExc_iff (.obj 5) tW wS
theorem wakeUp_wrong1 : ¬Law WakeUpAt (fun _ => tellWaiter "set_result" (.bool true)) := refutedR wakeUp_iff () tW wS
theorem wakeUp_wrong2 : ¬Law WakeUpAt (fun a => after "_waiter" (.obj 8) (wakeUp a)) := refutedR wakeUp_iff () tW wS
theorem wakeUp_wrong3 : ¬Law WakeUpAt (fun a => sk "cancelled" (wakeUp a)) := refutedR wakeUp_iff () tW wS
theorem wakeUp_wrong4 : ¬Law WakeUpAt (fun a => hear "cancelled" no (wakeUp a)) := refutedR wakeUp_iff () (tW yes) wS
/-- A second one is taken. -/
theorem setTrans_wrong1 : ¬Law SetTransAt (fun t => pre "_transport" t (return .none)) := refutedR setTrans_iff (.obj 5) w0 (rS "")
theorem setTrans_wrong2 : ¬Law SetTransAt (fun t => do let _ ← setTrans t; return t) := refutedR setTrans_iff (.obj 5) w0 (rS "" [("_transport", .none)])
theorem setTrans_wrong3 : ¬Law SetTransAt (fun t => passL "AssertionError" (setTrans t)) := refutedR setTrans_iff (.obj 5) w0 (rS "")
/-- The first one is taken here too. -/
theorem newTrans_wrong1 : ¬Law NewTransAt (fun t => pre "_transport" t (return .none)) := refutedR newTrans_iff (.obj 5) w0 (rS "" [("_transport", .none)])
theorem newTrans_wrong2 : ¬Law NewTransAt setTrans := refutedR newTrans_iff (.obj 5) w0 (rS "")
theorem newTrans_wrong3 : ¬Law NewTransAt (fun _ => return .none) := refutedR newTrans_iff (.obj 5) w0 (rS "")
def pS (b : String) : S := rS b [("_paused", .bool true)]
/-- Only a buffer that is smaller than the limit -/
theorem mayResume_wrong1 : ¬Law MayResumeAt (fun h => do let b ← lift bufM; if b.length = 4 then return .none else mayResume h) := refutedR mayResume_iff [] w0 (pS "abcd")
/-- A full buffer does not matter. -/
theorem mayResume_wrong2 : ¬Law MayResumeAt (fun h => pre "_limit" (.int 100) (after "_limit" (.int 4) (mayResume h))) := refutedR mayResume_iff [] w0 (pS "abcde")
/-- _paused stays. -/
theorem mayResume_wrong3 : ¬Law MayResumeAt (fun h => after "_paused" (.bool true) (mayResume h)) := refutedR mayResume_iff [] (mW [("resume_reading", [ok])]) (pS "ab")
/-- A transport that was not stopped is resumed too. -/
theorem mayResume_wrong4 : ¬Law MayResumeAt (fun h => pre "_paused" (.bool true) (mayResume h)) := refutedR mayResume_iff [] (mW [("resume_reading", [ok])]) (rS "ab")
theorem feedEof_wrong1 : ¬Law FeedEofAt wakeUp := refutedR feedEof_iff () tW wS
theorem feedEof_wrong2 : ¬Law FeedEofAt (fun _ => pre "_eof" (.bool true) (return .none)) := refutedR feedEof_iff () tW wS
theorem feedEof_wrong3 : ¬Law FeedEofAt (fun a => after "_buffer" (barr []) (feedEof a)) := refutedR feedEof_iff () tW wS
/-- The buffer is not looked at. -/
theorem atEof_wrong1 : ¬Law AtEofAt (fun _ => do let e ← lift (fR "_eof"); return e) := refutedR atEof_iff () w0 (rS "ab" [("_eof", .bool true)])
theorem atEof_wrong2 : ¬Law AtEofAt (fun _ => do let b ← lift bufM; return .bool (decide (b = []))) := refutedR atEof_iff () w0 (rS "")
theorem atEof_wrong3 : ¬Law AtEofAt (fun a => do let v ← atEof a; return .bool (decide (v ≠ .bool true))) := refutedR atEof_iff () w0 (rS "")
def fW (p : A := ok) : World := mW [("pause_reading", [p]), ("cancelled", [no]), ("set_result", [ok])]
def dat (t : String) : FeedArgs := { data := bytesV (cs t) }
/-- Stopped above the limit, not above twice the limit -/
theorem feedData_wrong1 : ¬Law FeedDataAt (fun d => do let r ← feedData d; let _ ← me (.obj 3) "pause_reading"; let _ ← lift (fP "_paused" (.bool true)); return r) := refutedR feedData_iff (dat "def") fW (rS "abc")
/-- Stopped at twice the limit -/
theorem feedData_wrong2 : ¬Law FeedDataAt (fun d => pre "_limit" (fltV (Binary64.F64.ofInt 3)) (feedData d)) := refutedR feedData_iff (dat "abcdefgh") fW (rS "")
/-- The data comes first. -/
theorem feedData_wrong3 : ¬Law FeedDataAt (fun d => do let b ← lift bufM; let r ← feedData d; let _ ← lift (fP "_buffer" (barr ((rawIn d.data).getD [] ++ b))); return r) := refutedR feedData_iff (dat "cd") fW (rS "ab")
/-- After the end the data is dropped. -/
theorem feedData_wrong4 : ¬Law FeedDataAt (fun d => passL "AssertionError" (feedData d)) := refutedR feedData_iff (dat "cd") fW (rS "ab" [("_eof", .bool true)])
/-- A transport that cannot stop: the error goes on. -/
theorem feedData_wrong5 : ¬Law FeedDataAt (fun d => do let r ← feedData d; if (← lift (fR "_transport")) = .none then fail notImplX else return r) := refutedR feedData_iff (dat "abcdefghi") (fW (.error notImplX)) (rS "")
/-- Such a transport is asked again each time. -/
theorem feedData_wrong6 : ¬Law FeedDataAt (fun d => after "_transport" (.obj 3) (feedData d)) := refutedR feedData_iff (dat "abcdefghi") (fW (.error notImplX)) (rS "")
/-- Nobody is woken. -/
theorem feedData_wrong7 : ¬Law FeedDataAt (fun d => pre "_waiter" .none (after "_waiter" (.obj 8) (feedData d))) := refutedR feedData_iff (dat "c") fW wS
/-- Empty data wakes the waiter. -/
theorem feedData_wrong8 : ¬Law FeedDataAt (fun d => do let _ ← wakeUp (); feedData d) := refutedR feedData_iff (dat "") fW wS
/-- A memoryview -/
def aView : FeedArgs := { data := .obj 6, name := fun _ => cs "memoryview", buf := true }
def viewW (b : A) : World := mW [("buffer", [b]), ("cancelled", [no]), ("set_result", [ok]), ("iter", [.ok (.obj 7)]), ("next", [.ok (.int 97), err "StopIteration"])]
/-- Only bytes and bytearrays are taken. -/
theorem feedData_wrong9 : ¬Law FeedDataAt (fun a => if rawIn a.data = none then fail (typeX (cs "a bytes-like object is required, not 'memoryview'")) else feedData a) := refutedR feedData_iff aView (viewW (.ok (bytesV (cs "ab")))) (rS "")
/-- An object with a buffer is gone through. -/
theorem feedData_wrong10 : ¬Law FeedDataAt (fun a => feedData { a with buf := false }) := refutedR feedData_iff aView (viewW (.ok (bytesV (cs "ab")))) (rS "")
/-- What __buffer__() raises goes on. -/
theorem feedData_wrong11 : ¬Law FeedDataAt (fun a => do let _ ← is a.data; let r ← fn "buffer" [a.data]; feedData { data := r }) := refutedR feedData_iff aView (viewW ose) (rS "")
/-- 256 is taken as 0. -/
theorem feedData_wrong12 : ¬Law FeedDataAt (fun a => if a.data = listV [.int 256] then feedData { data := bytesV [0] } else feedData a) := refutedR feedData_iff { data := listV [.int 256] } fW (rS "")
/-- The members before the bad one stay in the buffer. -/
theorem feedData_wrong13 : ¬Law FeedDataAt (fun a => if a.data = listV [.int 65, .none] then do let b ← lift bufM; let _ ← lift (fP "_buffer" (barr (b ++ [65]))); fail (typeX (cs "'NoneType' object cannot be interpreted as an integer")) else feedData a) := refutedR feedData_iff { data := listV [.int 65, .none] } fW (rS "")
/-- `bytes(data)`: a number gives that many zeros. -/
theorem feedData_wrong14 : ¬Law FeedDataAt (fun a => if a.data = .int 2 then feedData { data := bytesV [0, 0] } else feedData a) := refutedR feedData_iff { data := .int 2 } fW (rS "")

/-! ### _wait_for_data -/
def wN : V := st "read"
/-- A second one waits too. -/
theorem waitData_wrong1 : ¬Law WaitDataAt (fun n => pre "_waiter" .none (waitData n)) := refutedR waitData_iff wN rW wS
/-- The stopped transport stays stopped. -/
theorem waitData_wrong2 : ¬Law WaitDataAt (fun n => pre "_paused" (.bool false) (waitData n)) := refutedR waitData_iff wN (rW "" [] ok [("resume_reading", [ok])]) (pS "")
/-- The waiter stays when the await fails. -/
theorem waitData_wrong3 : ¬Law WaitDataAt (fun n => do match ← tryL (waitData n) ["BaseException"] with | .inl e => pre "_waiter" (.obj 8) (fail e) | .inr v => return v) := refutedR waitData_iff wN (rW "" [] ose) (rS "")
/-- Behind the end it only gives None. -/
theorem waitData_wrong4 : ¬Law WaitDataAt (fun n => passL "AssertionError" (waitData n)) := refutedR waitData_iff wN rW (rS "" [("_eof", .bool true)])
/-- What the future gives is given. -/
theorem waitData_wrong5 : ¬Law WaitDataAt (fun n => do let _ ← waitData n; return .int 5) := refutedR waitData_iff wN (rW "" [] (int 5)) (rS "")

/-! ### Coroutines -/
/-- It runs at the call. -/
theorem coro_wrong1 : ¬Law (CoAt "f" id WakeUpAt) (fun a => wakeUp a.1) := refutedR (coF_iff (n := "f") (g := id) (At := WakeUpAt) (p := wakeUp) wakeUp_iff) ((), false) tW wS
/-- A StopIteration goes out. -/
theorem coro_wrong2 : ¬Law (CoAt "f" id WakeUpAt) (fun a => if a.2 = true then wakeUp a.1 else return coroOf "f") := refutedR (coF_iff (n := "f") (g := id) (At := WakeUpAt) (p := wakeUp) wakeUp_iff) ((), true) (tW (err "StopIteration")) wS
theorem coro_wrong3 : ¬Law (CoAt "f" id WakeUpAt) (fun _ => return coroOf "f") := refutedR (coF_iff (n := "f") (g := id) (At := WakeUpAt) (p := wakeUp) wakeUp_iff) ((), true) tW wS

/-! ### readuntil() -/
def bV (t : String) : V := bytesV (cs t)
/-- The separator is cut off. -/
theorem readUntil_wrong1 : ¬Law ReadUntilAt (fun a => do match ← readUntil a with | .val v => return .val (bytesV ((rawIn v).getD []).dropLast) | x => return x) := refutedR readUntil_iff none rW (rS "a\nb")
/-- `b'\r\n'` when it is left out -/
theorem readUntil_wrong2 : ¬Law ReadUntilAt (fun a => readUntil (some (dflt a (bV "\r\n")))) := refutedR readUntil_iff none rW (rS "a\nb\r\n")
/-- The separator counts for the limit. -/
theorem readUntil_wrong3 : ¬Law ReadUntilAt (fun a => pre "_limit" (.int 3) (after "_limit" (.int 4) (readUntil a))) := refutedR readUntil_iff none rW (rS "abcd\n")
/-- The buffer is cleared when it is over the limit. -/
theorem readUntil_wrong4 : ¬Law ReadUntilAt (fun a => after "_buffer" (barr []) (readUntil a)) := refutedR readUntil_iff none rW (rS "abcde\n")
/-- The end is looked at before the buffer. -/
theorem readUntil_wrong5 : ¬Law ReadUntilAt (fun a => do if (← lift (fR "_eof")) = .bool true then do let b ← lift bufM; let _ ← lift (fP "_buffer" (barr [])); return .short (shortT b (cs "undefined")) b .none else readUntil a) := refutedR readUntil_iff none rW (rS "a\nb" [("_eof", .bool true)])
/-- What is there at the end is given, as readline() does. -/
theorem readUntil_wrong6 : ¬Law ReadUntilAt (fun a => do match ← readUntil a with | .short _ b _ => return .val (bytesV b) | x => return x) := refutedR readUntil_iff none (rW "b" isEof) (rS "a")
/-- Each separator is looked for from the end of the last look, not len - 1 before it. -/
theorem readUntil_wrong7 : ¬Law ReadUntilAt (fun a => do match ← readUntil a with | .val _ => do let b ← lift bufM; let _ ← lift (fP "_buffer" (barr [])); return .short (shortT b (cs "undefined")) b .none | x => return x) := refutedR readUntil_iff (some (bV "ab")) (rW "b" isEof) (rS "a")
/-- An empty separator is found at once. -/
theorem readUntil_wrong8 : ¬Law ReadUntilAt (fun a => if a = some (bV "") then return .val (bV "") else readUntil a) := refutedR readUntil_iff (some (bV "")) rW (rS "a")
/-- An exception that was set comes before the separator is looked at. -/
theorem readUntil_wrong9 : ¬Law ReadUntilAt (fun a => unlessExc (readUntil a)) := refutedR readUntil_iff (some (bV "")) rW (rS "a" [("_exception", excObj (builtinX "ValueError" []))])
/-- The transport stays stopped. -/
theorem readUntil_wrong10 : ¬Law ReadUntilAt (fun a => after "_paused" (.bool true) (readUntil a)) := refutedR readUntil_iff none (rW "" [] ok [("resume_reading", [ok])]) (pS "a\n")
/-- Of a tuple only the first separator is looked at, not the shortest one. -/
theorem readUntil_wrong11 : ¬Law ReadUntilAt (fun a => if a = some (V.list [bV "ab", bV ""]) then return .val (bV "") else readUntil a) := by
  intro l
  have h := (l (some (V.list [bV "ab", bV ""])) w0 (rS "") (.ok (.val (bV "")), rS "")).2 ⟨0, rfl⟩
  have e : byLen [bV "ab", bV ""] = [bV "", bV "ab"] := by
    have a : lenN (bV "ab") = 2 := by decide +kernel
    have b : lenN (bV "") = 0 := by decide +kernel
    simp [byLen, List.merge, a, b]
  have g := (h _ ⟨fun _ q => (by cases q; rfl), fun q => by cases q⟩ [bV "ab", bV ""] (fun _ => by decide +kernel) (fun n => absurd (by decide +kernel) n)).2
    (fun x m => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact len_some.2 (by decide +kernel))
  have g := (g.2 (bV "") (bV "ab") [bV ""] [bV "ab"] e e 0 2 (lenOf_iff.2 (by decide +kernel)) (lenOf_iff.2 (by decide +kernel))).1 rfl
  cases g
/-- A tuple of separators: the first of the tuple that is there wins, not the one that ends first. -/
theorem findAt_wrong1 : ¬BestAt (cs "xaby") [cs "by", cs "a"] 0 (some (2, 4)) := by rw [bestAt_iff]; decide +kernel
/-- The place that begins first wins. -/
theorem findAt_wrong2 : ¬BestAt (cs "xaby") [cs "b", cs "aby"] 0 (some (1, 4)) := by rw [bestAt_iff]; decide +kernel
/-- A place before offset is found. -/
theorem findAt_wrong3 : ¬BestAt (cs "aba") [cs "a"] 1 (some (0, 1)) := by rw [bestAt_iff]; decide +kernel

/-! ### readline(), __aiter__ and __anext__ -/
/-- IncompleteReadError goes on. -/
theorem readLine_wrong1 : ¬Law ReadLineAt (fun _ => readUntil none) := refutedR readLine_iff () (rW "b" isEof) (rS "a")
/-- Over the limit without a line end: the buffer stays. -/
theorem readLine_wrong2 : ¬Law ReadLineAt (fun a => do let b ← lift bufM; match ← tryL (readLine a) ["ValueError"] with | .inl e => pre "_buffer" (barr b) (fail e) | .inr v => return v) := refutedR readLine_iff () rW (rS "abcdef" [("_eof", .bool true)])
/-- With a line end: all is dropped, not only the line. -/
theorem readLine_wrong3 : ¬Law ReadLineAt (fun a => do match ← tryL (readLine a) ["ValueError"] with | .inl e => pre "_buffer" (barr []) (fail e) | .inr v => return v) := refutedR readLine_iff () rW (rS "abcdef\ngh")
/-- The LimitOverrunError goes on. -/
theorem readLine_wrong4 : ¬Law ReadLineAt (fun _ => do match ← readUntil none with | .short _ b _ => return .val (bytesV b) | x => return x) := refutedR readLine_iff () rW (rS "abcdef\ngh")
/-- The line end is cut off. -/
theorem readLine_wrong5 : ¬Law ReadLineAt (fun a => do match ← readLine a with | .val v => return .val (bytesV ((rawIn v).getD []).dropLast) | x => return x) := refutedR readLine_iff () rW (rS "ab\n")
/-- `del self._buffer[:e.consumed]`: the line end stays. -/
theorem readLine_wrong6 : ¬Law ReadLineAt (fun a => do match ← tryL (readLine a) ["ValueError"] with | .inl e => pre "_buffer" (barr (cs "\ngh")) (fail e) | .inr v => return v) := refutedR readLine_iff () rW (rS "abcdef\ngh")
theorem aiter_wrong1 : ¬Law AiterAt (fun _ => return .none) := refutedR aiter_iff me1 w0 (rS "")
theorem aiter_wrong2 : ¬Law AiterAt (fun v => do let i ← fn "iter" [v]; return i) := refutedR aiter_iff me1 w0 (rS "")
/-- It has an exception that was set. -/
theorem aiter_wrong3 : ¬Law AiterAt (fun v => unlessExc (return v)) := refutedR aiter_iff me1 w0 (rS "" [("_exception", excObj (builtinX "ValueError" []))])
/-- b'' is given at the end. -/
theorem anext_wrong1 : ¬Law AnextAt readLine := refutedR anext_iff () rW (rS "" [("_eof", .bool true)])
theorem anext_wrong2 : ¬Law AnextAt (fun a => do let v ← anext a; if v = .val (bV "\n") then fail (builtinX "StopAsyncIteration" []) else return v) := refutedR anext_iff () rW (rS "\na")
/-- StopIteration -/
theorem anext_wrong3 : ¬Law AnextAt (fun a => do let v ← readLine a; if v = .val (bV "") then fail (builtinX "StopIteration" []) else return v) := refutedR anext_iff () rW (rS "" [("_eof", .bool true)])

/-! ### read() and readexactly() -/
/-- read() without a size gives what is there. -/
theorem readR_wrong1 : ¬Law ReadRAt (fun a => readR (some (dflt a (.int 100)))) := refutedR readR_iff none (rW "" isEof) (rS "ab")
/-- read(3) waits for three bytes. -/
theorem readR_wrong2 : ¬Law ReadRAt (fun a => readExactly (dflt a (.int (-1)))) := refutedR readR_iff (some (.int 3)) (rW "c") (rS "ab")
/-- All is given, not at most n. -/
theorem readR_wrong3 : ¬Law ReadRAt (fun a => do let b ← lift bufM; if (dflt a (.int (-1))) = .int 0 then readR a else gaveB b) := refutedR readR_iff (some (.int 1)) rW (rS "ab")
/-- read(0) waits. -/
theorem readR_wrong4 : ¬Law ReadRAt (fun a => do let _ ← waitData wN; readR a) := refutedR readR_iff (some (.int 0)) (rW "a") (rS "")
/-- read(0) does not raise what was set. -/
theorem readR_wrong5 : ¬Law ReadRAt (fun a => if a = some (.int 0) then return .val (bV "") else readR a) := refutedR readR_iff (some (.int 0)) rW (rS "" [("_exception", excObj (builtinX "ValueError" []))])
/-- What was given stays in the buffer. -/
theorem readR_wrong6 : ¬Law ReadRAt (fun a => do let b ← lift bufM; after "_buffer" (barr b) (readR a)) := refutedR readR_iff (some (.int 1)) rW (rS "ab")
/-- An IncompleteReadError at the end -/
theorem readR_wrong7 : ¬Law ReadRAt (fun a => do let v ← readR a; if v = .val (bV "") then return .short (shortT [] (cs "1")) [] (.int 1) else return v) := refutedR readR_iff (some (.int 1)) (rW "" isEof) (rS "")
/-- A numpy-like number: it says that it is not 0, not negative and below what is there, and that it is 1. -/
def npW : World := mW [("==", [no]), ("<", [no, yes]), (">", [no]), ("__index__", [int 1]), ("getattr", [ok])]
/-- An object is no size. -/
theorem readR_wrong8 : ¬Law ReadRAt (fun a => if isObj (dflt a (.int (-1))) = true then fail (typeX (cs "n must be an integer or None")) else readR a) := refutedR readR_iff (some (.obj 5)) npW (rS "ab")
def exA3 : V := .int 3
/-- What is there is given at the end. -/
theorem readExactly_wrong1 : ¬Law ReadExactlyAt (fun n => do match ← readExactly n with | .short _ b _ => return .val (bytesV b) | x => return x) := refutedR readExactly_iff exA3 (rW "" isEof) (rS "ab")
/-- The text of readuntil() -/
theorem readExactly_wrong2 : ¬Law ReadExactlyAt (fun n => do match ← readExactly n with | .short _ b n => return .short (shortT b (cs "undefined")) b n | x => return x) := refutedR readExactly_iff exA3 (rW "" isEof) (rS "ab")
def passO (p : L Out) : L Out := do match ← tryL p ["ValueError"] with | .inl _ => gaveB (cs "ab") | .inr v => return v
/-- A negative size reads all. -/
theorem readExactly_wrong3 : ¬Law ReadExactlyAt (fun n => passO (readExactly n)) := refutedR readExactly_iff (.int (-1)) rW (rS "ab")
/-- The exception that was set comes before the size. -/
theorem readExactly_wrong4 : ¬Law ReadExactlyAt (fun n => unlessExc (readExactly n)) := refutedR readExactly_iff (.int (-1)) rW (rS "" [("_exception", excObj (builtinX "OSError" []))])
/-- The limit counts. -/
theorem readExactly_wrong5 : ¬Law ReadExactlyAt (fun n => do let b ← lift bufM; if b.length > 4 then return .over [] 0 else readExactly n) := refutedR readExactly_iff (.int 5) rW (rS "abcdef")
/-- At most n bytes are enough. -/
theorem readExactly_wrong6 : ¬Law ReadExactlyAt (fun n => readR (some n)) := refutedR readExactly_iff exA3 (rW "c") (rS "ab")
/-- An object is no size. -/
theorem readExactly_wrong7 : ¬Law ReadExactlyAt (fun n => if isObj n = true then fail (typeX (cs "n must be an integer or None")) else readExactly n) := refutedR readExactly_iff (.obj 5) npW (rS "ab")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
