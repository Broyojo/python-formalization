import PyLean.TextLibs.Aio.ToolsRun
import PyLean.TextLibs.Aio.WrongReplMain
import PyLean.TextLibs.Aio.WrongToolsData

/-! Lib/asyncio/tools.py: wrong functions that the laws of Aio/ToolsRun.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- sys.exit() raises a SystemExit; the process gives its tasks (the object 82), or what g says. -/
def tvW (g : List A := [o 82]) (ms : List (String × List A) := []) : World := slW [("stderr", o 80)] (ms ++ [("RemoteUnwinder", [o 81]), ("get_all_awaited_by", g), ("sys.exit", [oops "SystemExit"]), ("exit_with_permission_help_text", [oops "SystemExit"]), ("_get_awaited_by_tasks", [o 82]),
  ("build_task_table", [.ok (V.list [V.list [.int 5, st "0x1", st "t", st "f", st "", st "", st "0x0"]])]), ("build_async_tree", [.ok (V.list [V.list [st "a", st "b"]])])])
/-- build_async_tree() finds a cycle. -/
def tvC : World := tvW [] [("build_async_tree", [oops "CycleFoundException"])]
def rteA : A := oops "RuntimeError"
/-- The exception has no arguments. -/
theorem tvCycle_wrong1 : ¬Law TvCycle (fun a => argF "super().__init__" (fun _ => []) (tvCycle a)) := refutedBy tvCycle_iff (me1, V.obj 2, V.obj 3) tvW
theorem tvCycle_wrong2 : ¬Law TvCycle (fun a => ns "cycles" (tvCycle a)) := refutedBy tvCycle_iff (me1, V.obj 2, V.obj 3) tvW
theorem tvCycle_wrong3 : ¬Law TvCycle (fun a => setTo "id2name" .nil (tvCycle a)) := refutedBy tvCycle_iff (me1, V.obj 2, V.obj 3) tvW
theorem tvAll_wrong1 : ¬Law TvAll (fun a => argF "RemoteUnwinder" (fun _ => []) (tvAll a)) := refutedBy tvAll_iff (V.int 7) tvW
/-- The RemoteUnwinder is the answer. -/
theorem tvAll_wrong2 : ¬Law TvAll (fun a => do let u ← fn "RemoteUnwinder" [V.int 7]; return u) := refutedBy tvAll_iff (V.int 7) tvW
theorem tvAll_wrong3 : ¬Law TvAll (fun a => return .nil) := refutedBy tvAll_iff (V.int 7) tvW
/-- The status is 0. -/
theorem tvHelp_wrong1 : ¬Law TvHelp (fun a => argF "sys.exit" (fun _ => [.int 0]) (tvHelp a)) := refutedBy tvHelp_iff [] tvW
/-- The text goes to sys.stdout. -/
theorem tvHelp_wrong2 : ¬Law TvHelp (fun a => nk "print" (tvHelp a)) := refutedBy tvHelp_iff [] tvW
/-- The first line alone -/
theorem tvHelp_wrong3 : ¬Law TvHelp (fun a => argF "print" (fun _ => [st "Error: The specified process cannot be attached to due to insufficient permissions."]) (tvHelp a)) := refutedBy tvHelp_iff [] tvW
/-- The program goes on. -/
theorem tvHelp_wrong4 : ¬Law TvHelp (fun a => sk "sys.exit" (tvHelp a)) := refutedBy tvHelp_iff [] tvW
/-- Three attempts in the place of four -/
theorem tvAsk_wrong1 : ¬Law TvAsk (fun a => tvAsk { a with retries := some (a.retries.getD (.int 2)) }) := refutedBy tvAsk_iff ⟨.int 7, none, fun _ => []⟩ (tvW [rteA, rteA, rteA, o 82])
/-- There is no second attempt. -/
theorem tvAsk_wrong2 : ¬Law TvAsk (fun a => tvAsk { a with retries := some (.int 0) }) := refutedBy tvAsk_iff ⟨.int 7, none, fun _ => []⟩ (tvW [rteA, rteA, rteA, o 82])
theorem tvAsk_wrong3 : ¬Law TvAsk (fun a => argF "get_all_awaited_by" (fun _ => []) (tvAsk a)) := refutedBy tvAsk_iff ⟨.int 7, none, fun _ => []⟩ (tvW [rteA, rteA, rteA, o 82])
/-- The status is 0. -/
theorem tvAsk_wrong4 : ¬Law TvAsk (fun a => argF "sys.exit" (fun _ => [.int 0]) (tvAsk a)) := refutedBy tvAsk_iff ⟨.int 7, none, fun _ => []⟩ (tvW [rteA])
/-- The text is that of the last exception. -/
theorem tvAsk_wrong5 : ¬Law TvAsk (fun a => tvAsk { a with ctx := fun _ => [] }) := refutedBy tvAsk_iff ⟨.int 7, none, fun _ => [builtinX "OSError" [] (cs "first")]⟩ (tvW [rteA])
theorem tvAsk_wrong6 : ¬Law TvAsk (fun a => sk "exit_with_permission_help_text" (tvAsk a)) := refutedBy tvAsk_iff ⟨.int 7, none, fun _ => []⟩ (tvW [oops "PermissionError" ["OSError"]])
/-- A process that is not there has no text of its own. -/
theorem tvAsk_wrong7 : ¬Law TvAsk (fun a => argF "print" (fun _ => [st "Error retrieving tasks: x"]) (tvAsk a)) := refutedBy tvAsk_iff ⟨.int 7, none, fun _ => []⟩ (tvW [oops "ProcessLookupError" ["OSError"]])
/-- The text goes to sys.stdout. -/
theorem tvTell_wrong1 : ¬Law TvTell (fun a => nk "print" (tvTell a)) := refutedBy tvTell_iff ⟨[[.int 1, .int 2, .int 1]], [(.int 1, cs "t")]⟩ tvW
/-- Each task is shown by its id. -/
theorem tvTell_wrong2 : ¬Law TvTell (fun a => tvTell { a with names := [] }) := refutedBy tvTell_iff ⟨[[.int 1, .int 2, .int 1]], [(.int 1, cs "t")]⟩ tvW
/-- The cycles are not shown. -/
theorem tvTell_wrong3 : ¬Law TvTell (fun a => tvTell { a with cycles := [] }) := refutedBy tvTell_iff ⟨[[.int 1, .int 2, .int 1]], [(.int 1, cs "t")]⟩ tvW
theorem tvTell_wrong4 : ¬Law TvTell (fun a => argF "print" (fun l => if l = [st ""] then [] else l) (tvTell a)) := refutedBy tvTell_iff ⟨[[.int 1, .int 2, .int 1]], [(.int 1, cs "t")]⟩ tvW
/-- Another default -/
theorem tvTable_wrong1 : ¬Law TvTable (fun a => tvTable (a.1, some (a.2.getD (.int 2)))) := refutedBy tvTable_iff (V.int 7, none) tvW
/-- retries is not handed on. -/
theorem tvTable_wrong2 : ¬Law TvTable (fun a => nk "_get_awaited_by_tasks" (tvTable a)) := refutedBy tvTable_iff (V.int 7, none) tvW
/-- The line is too short. -/
theorem tvTable_wrong3 : ¬Law TvTable (fun a => argF "print" (fun l => if l = [.str (List.replicate 180 45)] then [.str (List.replicate 100 45)] else l) (tvTable a)) := refutedBy tvTable_iff (V.int 7, none) tvW
theorem tvTable_wrong4 : ¬Law TvTable (fun a => argF "build_task_table" (fun _ => []) (tvTable a)) := refutedBy tvTable_iff (V.int 7, none) tvW
/-- Another default -/
theorem tvTree_wrong1 : ¬Law TvTree (fun a => tvTree (a.1, some (a.2.getD (.int 2)))) := refutedBy tvTree_iff (V.int 7, none) tvW
/-- retries is not handed on. -/
theorem tvTree_wrong2 : ¬Law TvTree (fun a => nk "_get_awaited_by_tasks" (tvTree a)) := refutedBy tvTree_iff (V.int 7, none) tvW
/-- The lines of a tree stand on one line. -/
theorem tvTree_wrong3 : ¬Law TvTree (fun a => argF "print" (fun _ => [st "ab"]) (tvTree a)) := refutedBy tvTree_iff (V.int 7, none) tvW
theorem tvTree_wrong4 : ¬Law TvTree (fun a => argF "print" (fun _ => [st "a\nb\n"]) (tvTree a)) := refutedBy tvTree_iff (V.int 7, none) tvW
theorem tvTree_wrong5 : ¬Law TvTree (fun a => sk "_print_cycle_exception" (tvTree a)) := refutedBy tvTree_iff (V.int 7, none) tvC
/-- The status is 0. -/
theorem tvTree_wrong6 : ¬Law TvTree (fun a => argF "sys.exit" (fun _ => [.int 0]) (tvTree a)) := refutedBy tvTree_iff (V.int 7, none) tvC
/-! ### The parts of the lines -/
def okT {α : Type} (r : Except X α) : Option α := match r with | .ok a => some a | .error _ => none
/-- hex() is asked only for an id without a name, and a text is shown as it is. -/
theorem cycleNames_wrong1 : ¬CycleNames (fun names l => .ok (l.map fun k => (Tools.dget names k).getD (Tools.keyText k))) := fun L => absurd (congrArg okT ((L []).2 [.str []] ⟨[], List.mem_singleton.2 rfl⟩)) (by decide +kernel)
/-- The names are not used. -/
theorem cycleNames_wrong2 : ¬CycleNames (fun _ l => cycleNames [] l) := fun L => absurd (congrArg okT ((L [(.int 1, cs "t")]).1 [1])) (by decide +kernel)
/-- The number without hex() -/
theorem cycleNames_wrong3 : ¬CycleNames (fun names l => match cycleNames names l with | .error e => .error e | .ok _ => .ok (l.map fun k => (Tools.dget names k).getD (match k with | .int i => Tools.decT i | .str t => t))) := fun L => absurd (congrArg okT ((L []).1 [1])) (by decide +kernel)
def row1 : V := V.list [.int 5, st "0x1", st "t", st "f", st "", st "", st "0x0"]
theorem rowLine_wrong {p : V → Except X T} (h : okT (p row1) ≠ okT (rowLine row1)) : ¬RowLine p := fun L => h (congrArg okT ((L 5 (cs "0x1") (cs "t") (cs "f") [] [] (cs "0x0")).trans (rowLine_law 5 (cs "0x1") (cs "t") (cs "f") [] [] (cs "0x0")).symm))
def withWidths (sep : T) (l : List Nat) (v : V) : Except X T := match itemsU v with | some m => (do let r ← cellsOf (cs "list") l m; return Tools.joined sep r) | none => .error badShape
/-- The fields are not filled up. -/
theorem rowLine_wrong1 : ¬RowLine (withWidths (cs " ") [0, 0, 0, 0, 0, 0, 0]) := rowLine_wrong (by decide +kernel)
/-- No blank stands between two fields. -/
theorem rowLine_wrong2 : ¬RowLine (withWidths [] [10, 20, 20, 50, 50, 15, 15]) := rowLine_wrong (by decide +kernel)
/-- The last field is left out. -/
theorem rowLine_wrong3 : ¬RowLine (withWidths (cs " ") [10, 20, 20, 50, 50, 15]) := rowLine_wrong (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
