import PyLean.TextLibs.Mp.Wrong
import PyLean.TextLibs.Mp.TaskWrong
import PyLean.TextLibs.Mp.Threads

/-! The laws of Mp/Threads.lean for the other threads and the end of a pool, for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw (errG ob yes_ no_ thenKeep)

def HandleTasksLaw (p : Nat → V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) w s, Usual w s → (∀ n, HandleTasksAt n a b c d e w s (p n a b c d e w s)) ∧ Settled fun n => p n a b c d e
theorem handleTasksLaw : HandleTasksLaw handleTasks := fun a b c d e _ _ _ => ⟨fun _ => handleTasks_iff.2 rfl, handleTasks_settled a b c d e⟩
theorem handleTasks_wrong {p : Nat → V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (w : World) (s : S) (dif : look nsw (p 9 a b c d e w s) ≠ look nsw (handleTasks 9 a b c d e w s)) (u : Usual w s := by usual) : ¬HandleTasksLaw p := fun L => law_wrong (fun _ _ _ => handleTasks_iff) nsw w s dif ((L a b c d e w s u).1 9)
/-- The number of the tasks is not told. -/
theorem handleTasks_wrong1 : ¬HandleTasksLaw (fun n a b c d e => without "call" (handleTasks n a b c d e)) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okV (tup [V.list [tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]], .obj 60]), okS "RUN", okN, okN, okN, okN, okN, okN, okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- The workers get no sentinels. -/
theorem handleTasks_wrong2 : ¬HandleTasksLaw (fun n a b c _ e => handleTasks n a b c (V.list []) e) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okV (tup [V.list [tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]], .obj 60]), okS "RUN", okN, okN, okN, okN, okN, okN, okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- The thread of the results gets no sentinel. -/
theorem handleTasks_wrong3 : ¬HandleTasksLaw (fun n a b c d e => without "put" (handleTasks n a b c d e)) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okV (tup [V.list [tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]], .obj 60]), okS "RUN", okN, okN, okN, okN, okN, okN, okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- Nobody is told of a task that cannot be sent. -/
theorem handleTasks_wrong4 : ¬HandleTasksLaw (fun n a b c d e => without "_set" (handleTasks n a b c d e)) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okV (tup [V.list [tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]], .none]), okS "RUN", errG "ValueError", ob 50, okN, okN, okN, okN, okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- A task that cannot be sent is told as a success. -/
theorem handleTasks_wrong5 : ¬HandleTasksLaw (fun n a b c d e => withArgs "_set" (fun l => l.take 2 ++ [tup [.bool true, (mem (l.getD 2 .none)).getD 1 .none]]) (handleTasks n a b c d e)) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okV (tup [V.list [tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]], .none]), okS "RUN", errG "ValueError", ob 50, okN, okN, okN, okN, okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- True is the answer. -/
theorem handleTasks_wrong6 : ¬HandleTasksLaw (fun n a b c d e => thenGive (fun _ => .bool true) (handleTasks n a b c d e)) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okV (tup [V.list [tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]], .obj 60]), okS "RUN", okN, okN, okN, okN, okN, okN, okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- What is no pair is passed over. -/
theorem handleTasks_wrong7 : ¬HandleTasksLaw (fun n a b c d e => calm "TypeError" .none (handleTasks n a b c d e)) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okI 5]) (w0) (by decide +kernel)
/-- An error of the sentinels goes out. -/
theorem handleTasks_wrong8 : ¬HandleTasksLaw (fun n a b c d e => do let r ← handleTasks n a b c d e; let l ← (fun _ s => (.ok s.log, s) : M (List Call)); if l.any (fun c => decide (c.args.head? = some (st "task handler got OSError when sending sentinels"))) = true then raise (builtinX "OSError" [] (cs "m")) else return r) := handleTasks_wrong (.obj 1) (.obj 2) (.obj 3) (V.list [.obj 4, .obj 5]) (.obj 6) (tell [ob 40, ob 41, okN, okN, okN, errG "OSError", okN, okN]) (w0) (by decide +kernel)
def HandleResultsLaw (p : Nat → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) w s, Usual w s → (∀ n, HandleResultsAt n a b c w s (p n a b c w s)) ∧ Settled fun n => p n a b c
theorem handleResultsLaw : HandleResultsLaw handleResults := fun a b c _ _ _ => ⟨fun _ => handleResults_iff.2 rfl, handleResults_settled a b c⟩
theorem handleResults_wrong {p : Nat → V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nsw (p 9 a b c w s) ≠ look nsw (handleResults 9 a b c w s)) (u : Usual w s := by usual) : ¬HandleResultsLaw p := fun L => law_wrong (fun _ _ _ => handleResults_iff) nsw w s dif ((L a b c w s u).1 9)
/-- The results are not told. -/
theorem handleResults_wrong1 : ¬HandleResultsLaw (fun n a b c => without "_set" (handleResults n a b c)) := handleResults_wrong (.obj 1) (.obj 2) (.obj 3) (tell [ob 40, okV (tup [.int 5, .int 0, .obj 9]), okS "RUN", ob 50, okN, okN, okS "RUN", okN, no_, no_, okI 0, okS "RUN", okN]) (w0) (by decide +kernel)
/-- The number in the job is lost. -/
theorem handleResults_wrong2 : ¬HandleResultsLaw (fun n a b c => withArgs "_set" (fun l => l.take 1 ++ l.drop 2) (handleResults n a b c)) := handleResults_wrong (.obj 1) (.obj 2) (.obj 3) (tell [ob 40, okV (tup [.int 5, .int 0, .obj 9]), okS "RUN", ob 50, okN, okN, okS "RUN", okN, no_, no_, okI 0, okS "RUN", okN]) (w0) (by decide +kernel)
/-- The jobs that are left are given up. -/
theorem handleResults_wrong3 : ¬HandleResultsLaw (fun n a b _ => handleResults n a b (dictV [])) := handleResults_wrong (.obj 1) (.obj 2) (.obj 3) (tell [ob 40, okN, okS "RUN", okN, yes_, okS "RUN", okV (tup [.int 5, .int 0, .obj 9]), ob 50, okN, no_, no_, okI 0, okS "RUN", okN]) (w0) (by decide +kernel)
/-- A closed thread is an end like a terminated one. -/
theorem handleResults_wrong4 : ¬HandleResultsLaw (fun n a b c => calm "AssertionError" .none (handleResults n a b c)) := handleResults_wrong (.obj 1) (.obj 2) (.obj 3) (tell [ob 40, okN, okS "CLOSE"]) (w0) (by decide +kernel)
/-- Nobody looks for room in the queue. -/
theorem handleResults_wrong5 : ¬HandleResultsLaw (fun n a b c => without "poll" (handleResults n a b c)) := handleResults_wrong (.obj 1) (.obj 2) (.obj 3) (tell [ob 40, okN, okS "RUN", okN, no_, yes_, okN, ob 60, no_, okI 0, okS "RUN", okN]) (w0) (by decide +kernel)
/-- An error of the pipe goes out. -/
theorem handleResults_wrong6 : ¬HandleResultsLaw (fun n a b c => do let r ← handleResults n a b c; let l ← (fun _ s => (.ok s.log, s) : M (List Call)); if l.any (fun c => decide (c.args.head? = some (st "result handler got EOFError/OSError -- exiting"))) = true then raise (builtinX "OSError" [] (cs "m")) else return r) := handleResults_wrong (.obj 1) (.obj 2) (.obj 3) (tell [ob 40, errG "OSError", okN]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:528-631 -/
def HandlersHere : Prop := HandleTasksLaw handleTasks ∧ HandleResultsLaw handleResults
theorem handlersHere : HandlersHere := ⟨handleTasksLaw, handleResultsLaw⟩
def HelpFinishLaw (p : Nat → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) w s, Usual w s → (∀ n, HelpFinishAt n a b c w s (p n a b c w s)) ∧ Settled fun n => p n a b c
theorem helpFinishLaw : HelpFinishLaw helpFinish := fun a b c _ _ _ => ⟨fun _ => helpFinish_iff.2 rfl, helpFinish_settled a b c⟩
theorem helpFinish_wrong {p : Nat → V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nsw (p 9 a b c w s) ≠ look nsw (helpFinish 9 a b c w s)) (u : Usual w s := by usual) : ¬HelpFinishLaw p := fun L => law_wrong (fun _ _ _ => helpFinish_iff) nsw w s dif ((L a b c w s u).1 9)
/-- The lock is not taken. -/
theorem helpFinish_wrong1 : ¬HelpFinishLaw (fun n a b c => without "acquire" (helpFinish n a b c)) := helpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [okN, ob 3, okN, no_]) (w0) (by decide +kernel)
/-- The pipe stays full. -/
theorem helpFinish_wrong2 : ¬HelpFinishLaw (fun n a b c => without "recv" (helpFinish n a b c)) := helpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [okN, ob 3, okN, yes_, ob 4, yes_, ob 4, okI 1, okN, no_]) (w0) (by decide +kernel)
/-- No other thread gets its turn. -/
theorem helpFinish_wrong3 : ¬HelpFinishLaw (fun n a b c => without "time.sleep" (helpFinish n a b c)) := helpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [okN, ob 3, okN, yes_, ob 4, yes_, ob 4, okI 1, okN, no_]) (w0) (by decide +kernel)
/-- The lock is given back. -/
theorem helpFinish_wrong4 : ¬HelpFinishLaw (fun n a b c => do let r ← helpFinish n a b c; let l ← method "._rlock" a []; let _ ← method "release" l []; return r) := helpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [okN, ob 3, okN, no_, ob 3]) (w0) (by decide +kernel)
/-- The end of the pipe is passed over. -/
theorem helpFinish_wrong5 : ¬HelpFinishLaw (fun n a b c => calm "EOFError" .none (helpFinish n a b c)) := helpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [okN, ob 3, okN, yes_, ob 4, yes_, ob 4, errG "EOFError"]) (w0) (by decide +kernel)
def TpHelpFinishLaw (p : Nat → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) w s, Usual w s → (∀ n, TpHelpFinishAt n a b c w s (p n a b c w s)) ∧ Settled fun n => p n a b c
theorem tpHelpFinishLaw : TpHelpFinishLaw tpHelpFinish := fun a b c _ _ _ => ⟨fun _ => tpHelpFinish_iff.2 rfl, tpHelpFinish_settled a b c⟩
theorem tpHelpFinish_wrong {p : Nat → V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nsw (p 9 a b c w s) ≠ look nsw (tpHelpFinish 9 a b c w s)) (u : Usual w s := by usual) : ¬TpHelpFinishLaw p := fun L => law_wrong (fun _ _ _ => tpHelpFinish_iff) nsw w s dif ((L a b c w s u).1 9)
/-- It waits for a task. -/
theorem tpHelpFinish_wrong1 : ¬TpHelpFinishLaw (fun n a b c => noKw "get" (tpHelpFinish n a b c)) := tpHelpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [okN, errG "Empty"]) (w0) (by decide +kernel)
/-- No sentinels -/
theorem tpHelpFinish_wrong2 : ¬TpHelpFinishLaw (fun n a b _ => tpHelpFinish n a b (.int 0)) := tpHelpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [errG "Empty"]) (w0) (by decide +kernel)
/-- One sentinel more -/
theorem tpHelpFinish_wrong3 : ¬TpHelpFinishLaw (fun n a b c => tpHelpFinish n a b (inc 1 c)) := tpHelpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [errG "Empty"]) (w0) (by decide +kernel)
/-- Any error is taken for the end. -/
theorem tpHelpFinish_wrong4 : ¬TpHelpFinishLaw (fun n a b c => calm "OSError" .none (tpHelpFinish n a b c)) := tpHelpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [errG "OSError"]) (w0) (by decide +kernel)
/-- The lock of a pipe -/
theorem tpHelpFinish_wrong5 : ¬TpHelpFinishLaw (helpFinish) := tpHelpFinish_wrong (.obj 1) (.obj 2) (.int 2) (tell [errG "Empty"]) (w0) (by decide +kernel)
def TerminatePoolLaw (p : Nat → V → V → V → V → V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) w s, Usual w s → (∀ n, TerminatePoolAt n a b c d e f g h i w s (p n a b c d e f g h i w s)) ∧ Settled fun n => p n a b c d e f g h i
theorem terminatePoolLaw : TerminatePoolLaw terminatePool := fun a b c d e f g h i _ _ _ => ⟨fun _ => terminatePool_iff.2 rfl, terminatePool_settled a b c d e f g h i⟩
theorem terminatePool_wrong {p : Nat → V → V → V → V → V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) (w : World) (s : S) (dif : look nsw (p 9 a b c d e f g h i w s) ≠ look nsw (terminatePool 9 a b c d e f g h i w s)) (u : Usual w s := by usual) : ¬TerminatePoolLaw p := fun L => law_wrong (fun _ _ _ => terminatePool_iff) nsw w s dif ((L a b c d e f g h i w s u).1 9)
/-- The workers are not terminated. -/
theorem terminatePool_wrong1 : ¬TerminatePoolLaw (fun n a b c d e f g h i => without "terminate" (terminatePool n a b c d e f g h i)) := terminatePool_wrong (.obj 1) (.obj 2) (.obj 3) (refV 0) (.obj 4) (.obj 5) (.obj 6) (.obj 7) (.obj 8) (tell [okN, okN, okN, okN, okN, okN, yes_, okN, okN, okN, okN, ob 50, okN, yes_, okN, okN, okN, okN, okN, okN, ob 50, okN, okN, ob 50, okN, yes_, okN, yes_, okI 77, okN, okN, no_]) (w0) (by decide +kernel)
/-- Nobody is joined. -/
theorem terminatePool_wrong2 : ¬TerminatePoolLaw (fun n a b c d e f g h i => without "join" (terminatePool n a b c d e f g h i)) := terminatePool_wrong (.obj 1) (.obj 2) (.obj 3) (refV 0) (.obj 4) (.obj 5) (.obj 6) (.obj 7) (.obj 8) (tell [okN, okN, okN, okN, okN, okN, yes_, okN, okN, okN, okN, ob 50, okN, yes_, okN, okN, okN, okN, okN, okN, ob 50, okN, okN, ob 50, okN, yes_, okN, yes_, okI 77, okN, okN, no_]) (w0) (by decide +kernel)
/-- The threads are not told. -/
theorem terminatePool_wrong3 : ¬TerminatePoolLaw (fun n a b c d e f g h i => without "setattr" (terminatePool n a b c d e f g h i)) := terminatePool_wrong (.obj 1) (.obj 2) (.obj 3) (refV 0) (.obj 4) (.obj 5) (.obj 6) (.obj 7) (.obj 8) (tell [okN, okN, okN, okN, okN, okN, yes_, okN, okN, okN, okN, ob 50, okN, yes_, okN, okN, okN, okN, okN, okN, ob 50, okN, okN, ob 50, okN, yes_, okN, yes_, okI 77, okN, okN, no_]) (w0) (by decide +kernel)
/-- The queue is not emptied. -/
theorem terminatePool_wrong4 : ¬TerminatePoolLaw (fun n a b c d e f g h i => without "cls._help_stuff_finish" (terminatePool n a b c d e f g h i)) := terminatePool_wrong (.obj 1) (.obj 2) (.obj 3) (refV 0) (.obj 4) (.obj 5) (.obj 6) (.obj 7) (.obj 8) (tell [okN, okN, okN, okN, okN, okN, yes_, okN, okN, okN, okN, ob 50, okN, yes_, okN, okN, okN, okN, okN, okN, ob 50, okN, okN, ob 50, okN, yes_, okN, yes_, okI 77, okN, okN, no_]) (w0) (by decide +kernel)
/-- The threads of the workers and of the tasks change places. -/
theorem terminatePool_wrong5 : ¬TerminatePoolLaw (fun n a b c d e f g h i => terminatePool n a b c d e g f h i) := terminatePool_wrong (.obj 1) (.obj 2) (.obj 3) (refV 0) (.obj 4) (.obj 5) (.obj 6) (.obj 7) (.obj 8) (tell [okN, okN, okN, okN, okN, okN, yes_, okN, okN, okN, okN, ob 50, okN, yes_, okN, okN, okN, okN, okN, okN, ob 50, okN, okN, ob 50, okN, yes_, okN, yes_, okI 77, okN, okN, no_]) (w0) (by decide +kernel)
/-- Jobs that nobody will answer are passed over. -/
theorem terminatePool_wrong6 : ¬TerminatePoolLaw (fun n a b c d e f g h i => calm "AssertionError" .none (terminatePool n a b c d e f g h i)) := terminatePool_wrong (.obj 1) (.obj 2) (.obj 3) (refV 0) (.obj 4) (.obj 5) (.obj 6) (.obj 7) (.obj 8) (tell [okN, okN, okN, okN, okN, okN, no_, okI 2]) (w0) (by decide +kernel)
/-- The number of the workers is lost. -/
theorem terminatePool_wrong7 : ¬TerminatePoolLaw (fun n a b c d e f g h i => withArgs "cls._help_stuff_finish" (fun l => l.take 2) (terminatePool n a b c d e f g h i)) := terminatePool_wrong (.obj 1) (.obj 2) (.obj 3) (refV 0) (.obj 4) (.obj 5) (.obj 6) (.obj 7) (.obj 8) (tell [okN, okN, okN, okN, okN, okN, yes_, okN, okN, okN, okN, ob 50, okN, yes_, okN, okN, okN, okN, okN, okN, ob 50, okN, okN, ob 50, okN, yes_, okN, yes_, okI 77, okN, okN, no_]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:672-732, 946-954 -/
def StopHere : Prop := HelpFinishLaw helpFinish ∧ TpHelpFinishLaw tpHelpFinish ∧ TerminatePoolLaw terminatePool
theorem stopHere : StopHere := ⟨helpFinishLaw, tpHelpFinishLaw, terminatePoolLaw⟩

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
