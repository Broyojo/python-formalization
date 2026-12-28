import PyLean.CoreLibs.ProfMod.MainWay

/-! Lib/profile.py, Lib/profiling/tracing/__init__.py and _utils.py: the statements of the registry. -/

set_option linter.deprecated false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.CoreLibs.PstatsMod

/-- A report without a sort is one with -1. -/
def PlainLaw (f : ∀ {ω : Type}, World ω → Outside → Prof → ω → R Unit × (Prof × ω)) : Prop := ∀ (ω : Type) (W : World ω) X s w, Inv s →
  ReportWay (holder W) (CreateWay W.T) X (.one (.int false (-1))) s w (f W X s w).1 (f W X s w).2.1 (f W X s w).2.2
theorem plain_law : PlainLaw @printPlain := fun ω W X s w hi => report_law ω W X _ s w hi
def CP.PlainLaw (f : ∀ {ω : Type}, CP.World ω → Outside → CP.Obj → ω → R Unit × (CP.Obj × ω)) : Prop := ∀ (ω : Type) (W : CP.World ω) X s w,
  ReportWay (CP.holder W) (CP.CreateWay W) X (.one (.int false (-1))) s w (f W X s w).1 (f W X s w).2.1 (f W X s w).2.2
theorem CP.plain_law : CP.PlainLaw @CP.printPlain := fun ω W X s w => CP.report_law ω W X _ s w

/-! `_Utils.__init__` and the defaults of `run` and `runctx`: wrong functions -/
def wUi1 {V : Type} (self : Dict Txt V) (v : V) : Dict Txt V := self
def wUi2 {V : Type} (self : Dict Txt V) (v : V) : Dict Txt V := self.set (tx "Profile") v
def wUi3 {V : Type} (self : Dict Txt V) (v : V) : Dict Txt V := [(tx "profiler", v)]
theorem utilsInit_law : SetsLaw (tx "profiler") @utilsInit := sets_law _
theorem wUi1_no : ¬SetsLaw (tx "profiler") @wUi1 := fun h => absurd (h Nat [] 0).1 (by decide)
theorem wUi2_no : ¬SetsLaw (tx "profiler") @wUi2 := fun h => absurd (h Nat [] 0).1 (by decide)
theorem wUi3_no : ¬SetsLaw (tx "profiler") @wUi3 := fun h => absurd ((h Nat [([], 1)] 0).2.1 [] (by decide)) (by decide)
theorem defaults_one {f g} (h : DefaultsLaw @f @g) (t a b w) : f CL t w = moduleRun CL t none (.one (.int false (-1))) w ∧ g CL t a b w = moduleRunctx CL t a b none (.one (.int false (-1))) w :=
  ⟨(utils_eq CL (h _ CL t a b w).1).symm, (utils_eq CL (h _ CL t a b w).2).symm⟩
theorem wDf1_no : ¬DefaultsLaw (fun C t => moduleRun C t none (.one (.int false 2))) (fun C t g l => moduleRunctx C t g l) := fun h => absurd (defaults_one h (tx "a") 1 2 []).1 (by decide +kernel)
theorem wDf2_no : ¬DefaultsLaw (fun C t => moduleRun C t (some [])) (fun C t g l => moduleRunctx C t g l) := fun h => absurd (defaults_one h (tx "a") 1 2 []).1 (by decide +kernel)
theorem wDf3_no : ¬DefaultsLaw (fun C t => moduleRun C t) (fun C t g l => moduleRunctx C t l g) := fun h => absurd (defaults_one h (tx "a") 1 2 []).2 (by decide +kernel)

def HandlersAll : Prop :=
  ReturnLaw onReturn ∧
  ExceptionLaw onException ∧
  CallLaw onCall ∧
  CCallLaw onCCall ∧
  KeepsLaw handle ∧
  TotalLaw handle
theorem handlersAll_proven : HandlersAll := ⟨return_law, exception_law, call_law, cCall_law, keeps_law, total_law⟩
def HandlersWrong : Prop :=
  ¬ReturnLaw wRt1 ∧ ¬ReturnLaw wRt2 ∧ ¬ReturnLaw wRt3 ∧ ¬ReturnLaw wRt4 ∧ ¬ExceptionLaw wEx1 ∧ ¬ExceptionLaw wEx2 ∧ ¬ExceptionLaw wEx3 ∧ ¬CallLaw wCa1 ∧ ¬CallLaw wCa2 ∧ ¬CallLaw wCa3 ∧ ¬CallLaw wCa4 ∧ ¬CCallLaw wCc1 ∧ ¬CCallLaw wCc2 ∧ ¬CCallLaw wCc3 ∧ ¬TotalLaw wTo1 ∧ ¬TotalLaw wTo2 ∧ ¬TotalLaw wTo3
theorem handlersWrong_proven : HandlersWrong := ⟨wRt1_no, wRt2_no, wRt3_no, wRt4_no, wEx1_no, wEx2_no, wEx3_no, wCa1_no, wCa2_no, wCa3_no, wCa4_no, wCc1_no, wCc2_no, wCc3_no, wTo1_no, wTo2_no, wTo3_no⟩
def DispatchAll : Prop :=
  DispatchLaw .two (fun T _ => traceDispatch T) ∧
  DispatchLaw .num traceDispatchI ∧
  DispatchLaw .mac traceDispatchMac ∧
  DispatchLaw .all traceDispatchL
theorem dispatchAll_proven : DispatchAll := ⟨dispatch_law .two, dispatch_law .num, dispatch_law .mac, dispatch_law .all⟩
def DispatchWrong : Prop :=
  (¬DispatchLaw .num (wTr1 .num) ∧ ¬DispatchLaw .mac (wTr1 .mac) ∧ ¬DispatchLaw .two (wTr1 .two) ∧ ¬DispatchLaw .all (wTr1 .all)) ∧ (¬DispatchLaw .num (wTr2 .num) ∧ ¬DispatchLaw .mac (wTr2 .mac) ∧ ¬DispatchLaw .two (wTr2 .two) ∧ ¬DispatchLaw .all (wTr2 .all)) ∧ (¬DispatchLaw .num (wTr3 .num) ∧ ¬DispatchLaw .mac (wTr3 .mac) ∧ ¬DispatchLaw .two (wTr3 .two) ∧ ¬DispatchLaw .all (wTr3 .all)) ∧ (¬DispatchLaw .num (wTr4 .num) ∧ ¬DispatchLaw .mac (wTr4 .mac) ∧ ¬DispatchLaw .two (wTr4 .two) ∧ ¬DispatchLaw .all (wTr4 .all)) ∧ (¬DispatchLaw .num (wTr5 .mac) ∧ ¬DispatchLaw .mac (wTr5 .num) ∧ ¬DispatchLaw .two (wTr5 .all) ∧ ¬DispatchLaw .all (wTr5 .two))
theorem dispatchWrong_proven : DispatchWrong := ⟨wTr1_no, wTr2_no, wTr3_no, wTr4_no, wTr5_no⟩
def ObjectAll : Prop :=
  NewLaw @newProfile ∧
  SimLaw simulateCall ∧
  CmdLaw setCmd ∧
  CompleteLaw @cmdComplete ∧
  FakeLaw newFakeCode newFakeFrame reprFakeCode
theorem objectAll_proven : ObjectAll := ⟨new_law, sim_law, cmd_law, complete_law, fake_law⟩
def ObjectWrong : Prop :=
  ¬NewLaw @wNw1 ∧ ¬NewLaw @wNw2 ∧ ¬NewLaw @wNw3 ∧ ¬SimLaw wSi1 ∧ ¬SimLaw wSi2 ∧ ¬SimLaw wSi3 ∧ ¬CmdLaw wCm1 ∧ ¬CmdLaw wCm2 ∧ ¬CmdLaw wCm3 ∧ ¬CompleteLaw @wCo1 ∧ ¬CompleteLaw @wCo2 ∧ ¬CompleteLaw @wCo3 ∧ ¬FakeLaw wFk1 newFakeFrame reprFakeCode ∧ ¬FakeLaw newFakeCode wFk2 reprFakeCode ∧ ¬FakeLaw newFakeCode newFakeFrame wFk3
theorem objectWrong_proven : ObjectWrong := ⟨wNw1_no, wNw2_no, wNw3_no, wSi1_no, wSi2_no, wSi3_no, wCm1_no, wCm2_no, wCm3_no, wCo1_no, wCo2_no, wCo3_no, wFk1_no, wFk2_no, wFk3_no⟩
def StatsAll : Prop :=
  CreateLaw @createStats ∧
  SnapLaw snapshot ∧
  ReportLaw @printStats ∧
  PlainLaw @printPlain ∧
  DumpStatsLaw @dumpStats
theorem statsAll_proven : StatsAll := ⟨create_law, snap_law, report_law, plain_law, dump_law⟩
def StatsWrong : Prop :=
  ¬CreateLaw @wCr1 ∧ ¬CreateLaw @wCr2 ∧ ¬CreateLaw @wCr3 ∧ ¬SnapLaw wSn1 ∧ ¬SnapLaw wSn2 ∧ ¬SnapLaw wSn3 ∧ ¬ReportLaw @wPs1 ∧ ¬ReportLaw @wPs2 ∧ ¬ReportLaw @wPs3 ∧ ¬DumpStatsLaw @wDm1 ∧ ¬DumpStatsLaw @wDm2 ∧ ¬DumpStatsLaw @wDm3
theorem statsWrong_proven : StatsWrong := ⟨wCr1_no, wCr2_no, wCr3_no, wSn1_no, wSn2_no, wSn3_no, wPs1_no, wPs2_no, wPs3_no, wDm1_no, wDm2_no, wDm3_no⟩
def RunsAll : Prop :=
  RunLaw @run ∧
  RunctxLaw @runctx ∧
  RuncallLaw @runcall
theorem runsAll_proven : RunsAll := ⟨run_law, runctx_law, runcall_law⟩
def RunsWrong : Prop :=
  ¬RunctxLaw @wRx1 ∧ ¬RunctxLaw @wRx2 ∧ ¬RunctxLaw @wRx3 ∧ ¬RunLaw @wRu1 ∧ ¬RunLaw @wRu2 ∧ ¬RunLaw @wRu3 ∧ ¬RuncallLaw @wRc1 ∧ ¬RuncallLaw @wRc2 ∧ ¬RuncallLaw @wRc3
theorem runsWrong_proven : RunsWrong := ⟨wRx1_no, wRx2_no, wRx3_no, wRu1_no, wRu2_no, wRu3_no, wRc1_no, wRc2_no, wRc3_no⟩
def CalibrateAll : Prop :=
  CalibrateLaw @calibrate ∧
  InnerLaw @calibrateInner
theorem calibrateAll_proven : CalibrateAll := ⟨calibrate_law, inner_law⟩
def CalibrateWrong : Prop :=
  ¬CalibrateLaw @wCb1 ∧ ¬CalibrateLaw @wCb2 ∧ ¬CalibrateLaw @wCb3 ∧ ¬InnerLaw @wIn1 ∧ ¬InnerLaw @wIn2 ∧ ¬InnerLaw @wIn3 ∧ ¬InnerLaw @wIn4
theorem calibrateWrong_proven : CalibrateWrong := ⟨wCb1_no, wCb2_no, wCb3_no, wIn1_no, wIn2_no, wIn3_no, wIn4_no⟩
def UtilsAll : Prop :=
  SetsLaw (tx "profiler") @utilsInit ∧
  UtilsRunLaw @utilsRun ∧
  UtilsRunctxLaw @utilsRunctx ∧
  ShowLaw @utilsShow ∧
  UtilsRunLaw (fun C t file sort => moduleRun C t file sort) ∧
  UtilsRunctxLaw (fun C t g l file sort => moduleRunctx C t g l file sort) ∧
  DefaultsLaw (fun C t => moduleRun C t) (fun C t g l => moduleRunctx C t g l)
theorem utilsAll_proven : UtilsAll := ⟨utilsInit_law, utilsRun_law, utilsRunctx_law, show_law, moduleRun_law, moduleRunctx_law, defaults_law⟩
def UtilsWrong : Prop :=
  ¬SetsLaw (tx "profiler") @wUi1 ∧ ¬SetsLaw (tx "profiler") @wUi2 ∧ ¬SetsLaw (tx "profiler") @wUi3 ∧ ¬ShowLaw @wSh1 ∧ ¬ShowLaw @wSh2 ∧ ¬ShowLaw @wSh3 ∧ ¬UtilsRunLaw (fun C => wUr C 0) ∧ ¬UtilsRunLaw (fun C => wUr C 1) ∧ ¬UtilsRunLaw (fun C => wUr C 2) ∧ ¬UtilsRunctxLaw (fun C => wUx C 0) ∧ ¬UtilsRunctxLaw (fun C => wUx C 1) ∧ ¬UtilsRunctxLaw (fun C => wUx C 2) ∧ ¬UtilsRunctxLaw @wUx3 ∧ ¬DefaultsLaw (fun C t => moduleRun C t none (.one (.int false 2))) (fun C t g l => moduleRunctx C t g l) ∧ ¬DefaultsLaw (fun C t => moduleRun C t (some [])) (fun C t g l => moduleRunctx C t g l) ∧ ¬DefaultsLaw (fun C t => moduleRun C t) (fun C t g l => moduleRunctx C t l g)
theorem utilsWrong_proven : UtilsWrong := ⟨wUi1_no, wUi2_no, wUi3_no, wSh1_no, wSh2_no, wSh3_no, wUr0_no, wUr1_no, wUr2_no, wUx0_no, wUx1_no, wUx2_no, wUx3_no, wDf1_no, wDf2_no, wDf3_no⟩
namespace M
def MainAll : Prop :=
  MainLaw @main
theorem mainAll_proven : MainAll := main_law
def MainWrong : Prop :=
  ¬MainLaw @wM1 ∧ ¬MainLaw @wM2 ∧ ¬MainLaw @wM3 ∧ ¬MainLaw @wM4 ∧ ¬MainLaw @wM5 ∧ ¬MainLaw @wM6 ∧ ¬MainLaw @wM7
theorem mainWrong_proven : MainWrong := ⟨wM1_no, wM2_no, wM3_no, wM4_no, wM5_no, wM6_no, wM7_no⟩
end M
namespace CP
def SnapshotAll : Prop :=
  LabelLaw label ∧
  SnapshotLaw snapshot ∧
  SnapStatsLaw @snapshotStats ∧
  CreateLaw @createStats ∧
  KeepsCallsIf
theorem snapshotAll_proven : SnapshotAll := ⟨label_law, snapshot_law, snapStats_law, create_law, keepsCallsIf_proven⟩
def SnapshotWrong : Prop :=
  ¬LabelLaw wLb1 ∧ ¬LabelLaw wLb2 ∧ ¬LabelLaw wLb3 ∧ ¬SnapshotLaw wSs1 ∧ ¬SnapshotLaw wSs2 ∧ ¬SnapshotLaw wSs3 ∧ ¬SnapshotLaw wSs4 ∧ ¬SnapStatsLaw @wSp1 ∧ ¬SnapStatsLaw @wSp2 ∧ ¬SnapStatsLaw @wSp3 ∧ ¬CreateLaw @wCt1 ∧ ¬CreateLaw @wCt2 ∧ ¬CreateLaw @wCt3
theorem snapshotWrong_proven : SnapshotWrong := ⟨wLb1_no, wLb2_no, wLb3_no, wSs1_no, wSs2_no, wSs3_no, wSs4_no, wSp1_no, wSp2_no, wSp3_no, wCt1_no, wCt2_no, wCt3_no⟩
def MethodsAll : Prop :=
  RunLaw @run ∧
  RunctxLaw @runctx ∧
  RuncallLaw @runcall ∧
  OnceLaw @enter (fun W => exit W []) ∧
  (∀ {ω : Type} (W : World ω) a b s w, exit W a s w = exit W b s w) ∧
  ReportLaw @printStats ∧
  PlainLaw @printPlain ∧
  DumpStatsLaw @dumpStats
theorem methodsAll_proven : MethodsAll := ⟨run_law, runctx_law, runcall_law, once_law, fun W a b s w => exit_args W a b s w, report_law, plain_law, dump_law⟩
def MethodsWrong : Prop :=
  (¬RunctxLaw (fun W cmd g l => wUn W 0 (W.exec cmd g l)) ∧ ¬RunLaw (fun W cmd => wUn W 0 (W.exec cmd W.main W.main)) ∧ ¬RuncallLaw (fun W n => wUn W 0 (W.call n))) ∧ (¬RunctxLaw (fun W cmd g l => wUn W 1 (W.exec cmd g l)) ∧ ¬RunLaw (fun W cmd => wUn W 1 (W.exec cmd W.main W.main)) ∧ ¬RuncallLaw (fun W n => wUn W 1 (W.call n))) ∧ (¬RunctxLaw (fun W cmd g l => wUn W 2 (W.exec cmd g l)) ∧ ¬RunLaw (fun W cmd => wUn W 2 (W.exec cmd W.main W.main)) ∧ ¬RuncallLaw (fun W n => wUn W 2 (W.call n))) ∧ (¬OnceLaw (fun W s w => exit W [] s w) (fun W => exit W []) ∧ ¬OnceLaw (fun W s w => (.ok (), (s, w))) (fun W => exit W []) ∧ ¬OnceLaw @enter (fun W s w => (.ok (), (s, (W.disable w).2)))) ∧ ¬ReportLaw @wRp1 ∧ ¬ReportLaw @wRp2 ∧ ¬ReportLaw @wRp3 ∧ ¬DumpStatsLaw @wDp1 ∧ ¬DumpStatsLaw @wDp2 ∧ ¬DumpStatsLaw @wDp3
theorem methodsWrong_proven : MethodsWrong := ⟨wRn0_no, wRn1_no, wRn2_no, wOn_no, wRp1_no, wRp2_no, wRp3_no, wDp1_no, wDp2_no, wDp3_no⟩
end CP
end PyLean.CoreLibs.ProfMod
