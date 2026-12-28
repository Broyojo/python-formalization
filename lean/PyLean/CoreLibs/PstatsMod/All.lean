import PyLean.CoreLibs.PstatsMod.WrongLoad

/-! Lib/pstats.py: small constructors, two refuted properties, and the statements of the registry. -/

namespace PyLean.CoreLibs.PstatsMod

/-- `TupleComp.__init__`, :564-565, on the attributes of the object -/
def tupleCompInit {V : Type} (self : Dict Txt V) (l : V) : Dict Txt V := self.set (tx "comp_select_list") l
/-- `StatsLoaderShim.__init__`, :650-651 -/
def shimInit {V : Type} (self : Dict Txt V) (raw : V) : Dict Txt V := self.set (tx "stats") raw
/-- `StatsLoaderShim.create_stats`, :653-654: `pass` -/
def shimCreate {V : Type} (self : Dict Txt V) : Option V × Dict Txt V := (none, self)
/-- The attribute has the very value, and all others are as before. -/
def SetsLaw (name : Txt) (f : ∀ {V : Type}, Dict Txt V → V → Dict Txt V) : Prop := ∀ (V : Type) (self : Dict Txt V) v, (f self v).get name = some v ∧ (∀ k, k ≠ name → (f self v).get k = self.get k) ∧ (f self v).keys = addTo self.keys name
def KeepsLaw (f : ∀ {V : Type}, Dict Txt V → Option V × Dict Txt V) : Prop := ∀ (V : Type) (self : Dict Txt V), f self = (none, self)
theorem sets_law (name : Txt) : SetsLaw name fun self v => self.set name v := fun V self v => ⟨by rw [get_set, if_pos rfl], fun k h => by rw [get_set, if_neg (Ne.symm h)], keys_set ..⟩
theorem tupleComp_law : SetsLaw (tx "comp_select_list") @tupleCompInit := sets_law _
theorem shim_law : SetsLaw (tx "stats") @shimInit := sets_law _
theorem keeps_law : KeepsLaw @shimCreate := fun _ _ => rfl

/-- The calls that all callers of all functions made -/
def callsFrom (o : Obj) : Int := (o.stats.map fun p => (p.2.callers.map fun q => match q.2 with | .calls n => n | .prof n _ _ _ => n).sum).sum
/-- `strip_dirs` keeps the number of calls that come from callers. -/
def StripKeepsCalls : Prop := ∀ o o', stripDirs o = (o', .ok ()) → callsFrom o' = callsFrom o
theorem stripKeepsCalls_refuted : ¬StripKeepsCalls := fun h => absurd (h _ _ (Prod.ext rfl (by decide +kernel) : stripDirs { stats := [(fc, en 3 1 [(fa, .calls 1), (fb, .calls 2)])] } = (_, .ok ()))) (by decide +kernel)
/-- An object that `Stats(file)` makes a SampledStats takes the sort words of that class. -/
def SampledWords : Prop := ∀ (ω : Type) (W : World ω) t w o v, init W false none 0 (.file t) w = (.ok o, v) → o.sampled = true → ∀ k ∈ sortSampled.keys, (sortStats sortDefault o [.text k]).2 ≠ .error (.keyError (.inl k))
def om : Obj := { sampled := true, stats := [(fa, en 1 1 [])], files := [tx "now    m"], totalCalls := 1, primCalls := 1, totalTt := .i 1, maxNameLen := (stdString fa).length }
theorem sampledWords_refuted : ¬SampledWords := fun h => absurd (by decide +kernel) (h _ LW (tx "m") [] om [tx "open", tx "load", tx "close", tx "stamp"] (by decide +kernel) rfl (tx "nsamples") (by decide))

def NamesAll : Prop :=
  StdStringLaw stdR ∧
  StripPathLaw stripPath ∧
  (∀ f, functionName f = f.name)
theorem namesAll_proven : NamesAll := ⟨std_law, strip_law, fun _ => rfl⟩
def NamesWrong : Prop :=
  ¬StdStringLaw wStd1 ∧ ¬StdStringLaw wStd2 ∧ ¬StdStringLaw wStd3 ∧ ¬StdStringLaw wStd4 ∧ ¬StripPathLaw wStrip1 ∧ ¬StripPathLaw wStrip2 ∧ ¬StripPathLaw wStrip3
theorem namesWrong_proven : NamesWrong := ⟨wStd1_no, wStd2_no, wStd3_no, wStd4_no, wStrip1_no, wStrip2_no, wStrip3_no⟩
def F8All : Prop := F8Law f8
theorem f8All_proven : F8All := f8_law
def F8Wrong : Prop :=
  ¬F8Law wF1 ∧ ¬F8Law wF2 ∧ ¬F8Law wF3
theorem f8Wrong_proven : F8Wrong := ⟨wF1_no, wF2_no, wF3_no⟩
def CallersAll : Prop :=
  AddCallersLaw addCallers ∧
  AddFuncLaw addFuncStats ∧
  CountLaw countCalls
theorem callersAll_proven : CallersAll := ⟨addCallers_law, addFunc_law, count_law⟩
def CallersWrong : Prop :=
  ¬AddCallersLaw wAC1 ∧ ¬AddCallersLaw wAC2 ∧ ¬AddCallersLaw wAC3 ∧ ¬AddFuncLaw wAF1 ∧ ¬AddFuncLaw wAF2 ∧ ¬AddFuncLaw wAF3 ∧ ¬CountLaw wC1 ∧ ¬CountLaw wC2 ∧ ¬CountLaw wC3
theorem callersWrong_proven : CallersWrong := ⟨wAC1_no, wAC2_no, wAC3_no, wAF1_no, wAF2_no, wAF3_no, wC1_no, wC2_no, wC3_no⟩
def ObjectAll : Prop :=
  TopLaw topLevelStats ∧
  StripLaw stripDirs ∧
  StripCallersLaw stripCallers ∧
  ReverseLaw reverseOrder ∧
  CalleesLaw calcCallees
theorem objectAll_proven : ObjectAll := ⟨top_law, stripDirs_law, stripCallers_law, reverse_law, callees_law⟩
def ObjectWrong : Prop :=
  ¬TopLaw wT1 ∧ ¬TopLaw wT2 ∧ ¬TopLaw wT3 ∧ ¬TopLaw wT4 ∧ ¬TopLaw wT5 ∧ ¬TopLaw wT6 ∧ ¬StripLaw wS1 ∧ ¬StripLaw wS2 ∧ ¬StripLaw wS3 ∧ ¬StripLaw wS4 ∧ ¬StripLaw wS5 ∧ ¬StripLaw wS6 ∧ ¬ReverseLaw wR1 ∧ ¬ReverseLaw wR2 ∧ ¬ReverseLaw wR3 ∧ ¬CalleesLaw wL1 ∧ ¬CalleesLaw wL2 ∧ ¬CalleesLaw wL3
theorem objectWrong_proven : ObjectWrong := ⟨wT1_no, wT2_no, wT3_no, wT4_no, wT5_no, wT6_no, wS1_no, wS2_no, wS3_no, wS4_no, wS5_no, wS6_no, wR1_no, wR2_no, wR3_no, wL1_no, wL2_no, wL3_no⟩
def SortAll : Prop :=
  CompareLaw @compare ∧
  SortDefsLaw sortArgDefs ∧
  SortLaw (sortStats sortDefault) ∧
  SetsLaw (tx "comp_select_list") @tupleCompInit
theorem sortAll_proven : SortAll := ⟨compare_law, sortDefs_law, sort_law, tupleComp_law⟩
def SortWrong : Prop :=
  ¬CompareLaw @wCmp1 ∧ ¬CompareLaw @wCmp2 ∧ ¬CompareLaw @wCmp3 ∧ ¬SortDefsLaw wD1 ∧ ¬SortDefsLaw wD2 ∧ ¬SortDefsLaw wD3 ∧ ¬SortLaw wO1 ∧ ¬SortLaw wO2 ∧ ¬SortLaw wO3 ∧ ¬SortLaw wO4 ∧ ¬SortLaw wO5 ∧ ¬SortLaw wO6
theorem sortWrong_proven : SortWrong := ⟨wCmp1_no, wCmp2_no, wCmp3_no, wD1_no, wD2_no, wD3_no, wO1_no, wO2_no, wO3_no, wO4_no, wO5_no, wO6_no⟩
def SelectAll : Prop :=
  AmountLaw evalPrintAmount ∧
  ShareLaw share ∧
  ProfileLaw getStatsProfile
theorem selectAll_proven : SelectAll := ⟨amount_law, share_law, profile_law⟩
def SelectWrong : Prop :=
  ¬AmountLaw wE1 ∧ ¬AmountLaw wE2 ∧ ¬AmountLaw wE3 ∧ ¬AmountLaw wE4 ∧ ¬AmountLaw wE5 ∧ ¬AmountLaw wE6 ∧ ¬ProfileLaw wP1 ∧ ¬ProfileLaw wP2 ∧ ¬ProfileLaw wP3 ∧ ¬ProfileLaw wP4 ∧ ¬ProfileLaw wP5
theorem selectWrong_proven : SelectWrong := ⟨wE1_no, wE2_no, wE3_no, wE4_no, wE5_no, wE6_no, wP1_no, wP2_no, wP3_no, wP4_no, wP5_no⟩
def ReportsAll : Prop :=
  PrintListLaw @getPrintList ∧
  TitleLaw @printTitle ∧
  LineLaw @printLine ∧
  PrintStatsLaw @printStats ∧
  SubLaw @printCallSubheading ∧
  HeadingLaw @printCallHeading ∧
  CallLineLaw @printCallLine ∧
  PrintCallersLaw @printCallers ∧
  PrintCalleesLaw @printCallees
theorem reportsAll_proven : ReportsAll := ⟨printList_law, title_law, line_law, printStats_law, sub_law, heading_law, callLine_law, printCallers_law, printCallees_law⟩
def ReportsWrong : Prop :=
  ¬PrintListLaw @wPl1 ∧ ¬PrintListLaw @wPl2 ∧ ¬PrintListLaw @wPl3 ∧ ¬PrintListLaw @wPl4 ∧ ¬PrintListLaw @wPl5 ∧ ¬PrintListLaw @wPl6 ∧ ¬TitleLaw @wTi1 ∧ ¬TitleLaw @wTi2 ∧ ¬TitleLaw @wTi3 ∧ ¬LineLaw @wLi1 ∧ ¬LineLaw @wLi2 ∧ ¬LineLaw @wLi3 ∧ ¬LineLaw @wLi4 ∧ ¬LineLaw @wLi5 ∧ ¬PrintStatsLaw @wPs1 ∧ ¬PrintStatsLaw @wPs2 ∧ ¬PrintStatsLaw @wPs3 ∧ ¬PrintStatsLaw @wPs4 ∧ ¬PrintStatsLaw @wPs5 ∧ ¬SubLaw @wSu1 ∧ ¬SubLaw @wSu2 ∧ ¬SubLaw @wSu3 ∧ ¬HeadingLaw @wHe1 ∧ ¬HeadingLaw @wHe2 ∧ ¬HeadingLaw @wHe3 ∧ ¬CallLineLaw @wCl1 ∧ ¬CallLineLaw @wCl2 ∧ ¬CallLineLaw @wCl3 ∧ ¬CallLineLaw @wCl4 ∧ ¬CallLineLaw @wCl5 ∧ ¬PrintCallersLaw @wPr1 ∧ ¬PrintCallersLaw @wPr2 ∧ ¬PrintCallersLaw @wPr3 ∧ ¬PrintCalleesLaw @wPe1 ∧ ¬PrintCalleesLaw @wPe2 ∧ ¬PrintCalleesLaw @wPe3
theorem reportsWrong_proven : ReportsWrong := ⟨wPl1_no, wPl2_no, wPl3_no, wPl4_no, wPl5_no, wPl6_no, wTi1_no, wTi2_no, wTi3_no, wLi1_no, wLi2_no, wLi3_no, wLi4_no, wLi5_no, wPs1_no, wPs2_no, wPs3_no, wPs4_no, wPs5_no, wSu1_no, wSu2_no, wSu3_no, wHe1_no, wHe2_no, wHe3_no, wCl1_no, wCl2_no, wCl3_no, wCl4_no, wCl5_no, wPr1_no, wPr2_no, wPr3_no, wPe1_no, wPe2_no, wPe3_no⟩
def LoadAll : Prop :=
  LoadLaw @loadStats ∧
  InitLaw @init ∧
  NewLaw (fun W => newStats W false) ∧
  NewSampledLaw @newSampled ∧
  DumpLaw @dumpStats ∧
  FactoryLaw @factory ∧
  SortKeyLaw sortKeyNew ∧
  SetsLaw (tx "stats") @shimInit ∧
  KeepsLaw @shimCreate
theorem loadAll_proven : LoadAll := ⟨fun _ W => load_law W, fun _ W => init_law W, fun _ W => new_law W false, sampled_law, fun _ W o t w => with_law W t true _ w, fun _ W => factory_law W, sortKey_law, shim_law, keeps_law⟩
def LoadWrong : Prop :=
  ¬LoadLaw @wLo1 ∧ ¬LoadLaw @wLo2 ∧ ¬LoadLaw @wLo3 ∧ ¬LoadLaw @wLo4 ∧ ¬LoadLaw @wLo5 ∧ ¬LoadLaw @wLo6 ∧ ¬InitLaw @wIn1 ∧ ¬InitLaw @wIn2 ∧ ¬InitLaw @wIn3 ∧ ¬InitLaw @wIn4 ∧ ¬InitLaw @wIn5 ∧ ¬NewLaw @wNe1 ∧ ¬NewLaw @wNe2 ∧ ¬NewLaw @wNe3 ∧ ¬NewSampledLaw @wSa1 ∧ ¬NewSampledLaw @wSa2 ∧ ¬NewSampledLaw @wSa3 ∧ ¬DumpLaw @wDu1 ∧ ¬DumpLaw @wDu2 ∧ ¬DumpLaw @wDu3 ∧ ¬FactoryLaw @wFa1 ∧ ¬FactoryLaw @wFa2 ∧ ¬FactoryLaw @wFa3 ∧ ¬SortKeyLaw wSk1 ∧ ¬SortKeyLaw wSk2 ∧ ¬SortKeyLaw wSk3
theorem loadWrong_proven : LoadWrong := ⟨wLo1_no, wLo2_no, wLo3_no, wLo4_no, wLo5_no, wLo6_no, wIn1_no, wIn2_no, wIn3_no, wIn4_no, wIn5_no, wNe1_no, wNe2_no, wNe3_no, wSa1_no, wSa2_no, wSa3_no, wDu1_no, wDu2_no, wDu3_no, wFa1_no, wFa2_no, wFa3_no, wSk1_no, wSk2_no, wSk3_no⟩
def AddAll : Prop :=
  AddLaw addOne ∧
  AddItemsLaw @addItems
theorem addAll_proven : AddAll := ⟨add_law, fun _ W o l w => addLoop_way W l.reverse o w⟩
def AddWrong : Prop :=
  ¬AddLaw wA1 ∧ ¬AddLaw wA2 ∧ ¬AddLaw wA3 ∧ ¬AddLaw wA4 ∧ ¬AddItemsLaw @wAd1 ∧ ¬AddItemsLaw @wAd2 ∧ ¬AddItemsLaw @wAd3 ∧ ¬AddItemsLaw @wAd4 ∧ ¬AddItemsLaw @wAd5
theorem addWrong_proven : AddWrong := ⟨wA1_no, wA2_no, wA3_no, wA4_no, wAd1_no, wAd2_no, wAd3_no, wAd4_no, wAd5_no⟩
def BrowserAll : Prop :=
  StartLaw @newBrowser ∧
  GenericLaw @generic ∧
  AddCmdLaw @doAdd ∧
  ReadCmdLaw @doRead ∧
  ReverseCmdLaw @doReverse ∧
  StripCmdLaw @doStrip ∧
  SortCmdLaw @doSort ∧
  CompleteLaw completeSort ∧
  PostLaw @postcmd ∧
  EndLaw @doEOF @doQuit ∧
  HelpLaw @method
theorem browserAll_proven : BrowserAll := ⟨start_law, generic_law, addCmd_law, readCmd_law, reverseCmd_law, stripCmd_law, sortCmd_law, complete_law, post_law, end_law, help_law⟩
def BrowserWrong : Prop :=
  ¬StartLaw @wSt1 ∧ ¬StartLaw @wSt2 ∧ ¬StartLaw @wSt3 ∧ ¬GenericLaw @wGe1 ∧ ¬GenericLaw @wGe2 ∧ ¬GenericLaw @wGe3 ∧ ¬AddCmdLaw @wAc1 ∧ ¬AddCmdLaw @wAc2 ∧ ¬AddCmdLaw @wAc3 ∧ ¬ReadCmdLaw @wRe1 ∧ ¬ReadCmdLaw @wRe2 ∧ ¬ReadCmdLaw @wRe3 ∧ ¬ReadCmdLaw @wRe4 ∧ ¬ReverseCmdLaw @wRv1 ∧ ¬ReverseCmdLaw @wRv2 ∧ ¬ReverseCmdLaw @wRv3 ∧ ¬StripCmdLaw @wSc1 ∧ ¬StripCmdLaw @wSc2 ∧ ¬StripCmdLaw @wSc3 ∧ ¬SortCmdLaw @wSo1 ∧ ¬SortCmdLaw @wSo2 ∧ ¬SortCmdLaw @wSo3 ∧ ¬CompleteLaw wCo1 ∧ ¬CompleteLaw wCo2 ∧ ¬CompleteLaw wCo3 ∧ ¬PostLaw @wPo1 ∧ ¬PostLaw @wPo2 ∧ ¬PostLaw @wPo3 ∧ ¬EndLaw @wEn1 @doQuit ∧ ¬EndLaw @wEn2 @doQuit ∧ ¬EndLaw @doEOF @wEn3 ∧ ¬HelpLaw @wHp1 ∧ ¬HelpLaw @wHp2 ∧ ¬HelpLaw @wHp3
theorem browserWrong_proven : BrowserWrong := ⟨wSt1_no, wSt2_no, wSt3_no, wGe1_no, wGe2_no, wGe3_no, wAc1_no, wAc2_no, wAc3_no, wRe1_no, wRe2_no, wRe3_no, wRe4_no, wRv1_no, wRv2_no, wRv3_no, wSc1_no, wSc2_no, wSc3_no, wSo1_no, wSo2_no, wSo3_no, wCo1_no, wCo2_no, wCo3_no, wPo1_no, wPo2_no, wPo3_no, wEn1_no, wEn2_no, wEn3_no, wHp1_no, wHp2_no, wHp3_no⟩
end PyLean.CoreLibs.PstatsMod
