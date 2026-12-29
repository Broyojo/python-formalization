import PyLean.Registry
import PyLean.Pickle.CW.GlobalWrong
import PyLean.Pickle.CW.Small
import PyLean.Pickle.CW.Heap
import PyLean.Pickle.CW.Twins

/-! Modules/_pickle.c, CPython 3.15.2: the entries of the mirror of the C pickler that writes to a file and calls user code. -/

namespace PyLean.Pickle.CW
open PyLean.Registry

def MemoAll : Prop := CopyTableLaw copyAt ∧
  ClearLaw clearTable ∧
  GetLaw getTable ∧
  SetLaw setTable ∧
  MemoPutLaw memoPut
theorem memoAll_proven : MemoAll := ⟨copyAt_law, clear_law, get_law, set_law, memoPut_law⟩

def MemoWrong : Prop := ¬GetLaw wGet1 ∧
  ¬GetLaw wGet2 ∧
  ¬GetLaw wGet3 ∧
  ¬SetLaw wSet1 ∧
  ¬SetLaw wSet2 ∧
  ¬SetLaw wSet3 ∧
  ¬SetLaw wSet4 ∧
  ¬ClearLaw wClr1 ∧
  ¬ClearLaw wClr2 ∧
  ¬ClearLaw wClr3 ∧
  ¬MemoPutLaw wPu1 ∧
  ¬MemoPutLaw wPu2 ∧
  ¬MemoPutLaw wPu3 ∧
  ¬MemoPutLaw wPu4 ∧
  ¬MemoPutLaw wPu5 ∧
  ¬CopyTableLaw wCt1 ∧
  ¬CopyTableLaw wCt2 ∧
  ¬CopyTableLaw wCt3 ∧
  ¬CopyTableLaw wCt4
theorem memoWrong_proven : MemoWrong := ⟨wGet1_no, wGet2_no, wGet3_no, wSet1_no, wSet2_no, wSet3_no, wSet4_no, wClr1_no, wClr2_no, wClr3_no, wPu1_no, wPu2_no, wPu3_no, wPu4_no, wPu5_no, wCt1_no, wCt2_no, wCt3_no, wCt4_no⟩

def BufferAll : Prop := ClearBufferLaw clearBuffer ∧
  GetStringLaw getString ∧
  FlushLaw flush ∧
  BoundaryLaw boundary ∧
  WriteBytesLaw writeBytes
theorem bufferAll_proven : BufferAll := ⟨clearBuffer_law, getString_law, flush_law, boundary_law, writeBytes_law⟩

def BufferWrong : Prop := ¬ClearBufferLaw wCb1 ∧
  ¬ClearBufferLaw wCb2 ∧
  ¬ClearBufferLaw wCb3 ∧
  ¬GetStringLaw wGs1 ∧
  ¬GetStringLaw wGs2 ∧
  ¬GetStringLaw wGs3 ∧
  ¬GetStringLaw wGs4 ∧
  ¬FlushLaw wFl1 ∧
  ¬FlushLaw wFl2 ∧
  ¬FlushLaw wFl3 ∧
  ¬BoundaryLaw wBo1 ∧
  ¬BoundaryLaw wBo2 ∧
  ¬BoundaryLaw wBo3 ∧
  ¬WriteBytesLaw wWb1 ∧
  ¬WriteBytesLaw wWb2 ∧
  ¬WriteBytesLaw wWb3 ∧
  ¬WriteBytesLaw wWb4
theorem bufferWrong_proven : BufferWrong := ⟨wCb1_no, wCb2_no, wCb3_no, wGs1_no, wGs2_no, wGs3_no, wGs4_no, wFl1_no, wFl2_no, wFl3_no, wBo1_no, wBo2_no, wBo3_no, wWb1_no, wWb2_no, wWb3_no, wWb4_no⟩

def AttrsAll : Prop := SetProtocolLaw setProtocol ∧
  SetStreamLaw setStream ∧
  PersistentIdLaw persistentId ∧
  OptionalAttrLaw optionalAttr ∧
  GetAttrLaw getattr ∧
  SetAttrLaw setattr
theorem attrsAll_proven : AttrsAll := ⟨setProtocol_law, setStream_law, persistentId_law, optionalAttr_law, getattr_law, setattr_law⟩

def AttrsWrong : Prop := ¬SetProtocolLaw wPr1 ∧
  ¬SetProtocolLaw wPr2 ∧
  ¬SetProtocolLaw wPr3 ∧
  ¬SetProtocolLaw wPr4 ∧
  ¬SetProtocolLaw wPr5 ∧
  ¬SetProtocolLaw wPr6 ∧
  ¬SetStreamLaw wSs1 ∧
  ¬SetStreamLaw wSs2 ∧
  ¬SetStreamLaw wSs3 ∧
  ¬GetAttrLaw wGa1 ∧
  ¬GetAttrLaw wGa2 ∧
  ¬GetAttrLaw wGa3 ∧
  ¬SetAttrLaw wSa1 ∧
  ¬SetAttrLaw wSa2 ∧
  ¬SetAttrLaw wSa3 ∧
  ¬PersistentIdLaw wPi1 ∧
  ¬PersistentIdLaw wPi2 ∧
  ¬PersistentIdLaw wPi3 ∧
  ¬OptionalAttrLaw wOa1 ∧
  ¬OptionalAttrLaw wOa2 ∧
  ¬OptionalAttrLaw wOa3 ∧
  ¬OptionalAttrLaw wOa4 ∧
  ¬OptionalAttrLaw wOa5 ∧
  ¬OptionalAttrLaw wOa6 ∧
  ¬OptionalAttrLaw wOa7 ∧
  ¬OptionalAttrLaw wOa8
theorem attrsWrong_proven : AttrsWrong := ⟨wPr1_no, wPr2_no, wPr3_no, wPr4_no, wPr5_no, wPr6_no, wSs1_no, wSs2_no, wSs3_no, wGa1_no, wGa2_no, wGa3_no, wSa1_no, wSa2_no, wSa3_no, wPi1_no, wPi2_no, wPi3_no, wOa1_no, wOa2_no, wOa3_no, wOa4_no, wOa5_no, wOa6_no, wOa7_no, wOa8_no⟩

def ProxyAll : Prop := MemoClearLaw clearMemo ∧
  MemoClearLaw (fun h p => proxyClear h (getMemo p)) ∧
  CopyLaw proxyCopy ∧
  ReduceLaw proxyReduce ∧
  GetMemoLaw getMemo ∧
  SetMemoAtLaw setMemoAt
theorem proxyAll_proven : ProxyAll := ⟨clearMemo_law, proxyClear_law, copy_law, reduce_law, getMemo_law, setMemoAt_law⟩

def ProxyWrong : Prop := ¬MemoClearLaw wMc1 ∧
  ¬MemoClearLaw wMc2 ∧
  ¬MemoClearLaw wMc3 ∧
  ¬CopyLaw wCo1 ∧
  ¬CopyLaw wCo2 ∧
  ¬CopyLaw wCo3 ∧
  ¬ReduceLaw wRd1 ∧
  ¬ReduceLaw wRd2 ∧
  ¬ReduceLaw wRd3 ∧
  ¬GetMemoLaw wGm1 ∧
  ¬GetMemoLaw wGm2 ∧
  ¬GetMemoLaw wGm3 ∧
  ¬SetMemoAtLaw wHm1 ∧
  ¬SetMemoAtLaw wHm2 ∧
  ¬SetMemoAtLaw wHm3 ∧
  ¬SetMemoAtLaw wHm4 ∧
  ¬SetMemoAtLaw wHm5 ∧
  ¬SetMemoAtLaw wHm6
theorem proxyWrong_proven : ProxyWrong := ⟨wMc1_no, wMc2_no, wMc3_no, wCo1_no, wCo2_no, wCo3_no, wRd1_no, wRd2_no, wRd3_no, wGm1_no, wGm2_no, wGm3_no, wHm1_no, wHm2_no, wHm3_no, wHm4_no, wHm5_no, wHm6_no⟩

def DumpAll : Prop := DumpLaw dump ∧
  DumpMethodLaw dumpMethod ∧
  InitLaw init ∧
  ModuleDumpLaw moduleDump ∧
  ModuleDumpsLaw moduleDumps
theorem dumpAll_proven : DumpAll := ⟨dump_law, dumpMethod_law, init_law, moduleDump_law, moduleDumps_law⟩

def DumpWrong : Prop := ¬DumpLaw wDu1 ∧
  ¬DumpLaw wDu2 ∧
  ¬DumpLaw wDu3 ∧
  ¬DumpLaw wDu4 ∧
  ¬DumpLaw wDu5 ∧
  ¬DumpLaw wDu6 ∧
  ¬DumpLaw wDu7 ∧
  ¬DumpLaw wDu8 ∧
  ¬DumpLaw wDu9 ∧
  ¬DumpMethodLaw wDm1 ∧
  ¬DumpMethodLaw wDm2 ∧
  ¬DumpMethodLaw wDm3 ∧
  ¬DumpMethodLaw wDm4 ∧
  ¬InitLaw wIn1 ∧
  ¬InitLaw wIn2 ∧
  ¬InitLaw wIn3 ∧
  ¬InitLaw wIn4 ∧
  ¬InitLaw wIn5 ∧
  ¬InitLaw wIn6 ∧
  ¬ModuleDumpLaw wMd1 ∧
  ¬ModuleDumpLaw wMd2 ∧
  ¬ModuleDumpLaw wMd3 ∧
  ¬ModuleDumpsLaw wMs1 ∧
  ¬ModuleDumpsLaw wMs2 ∧
  ¬ModuleDumpsLaw wMs3
theorem dumpWrong_proven : DumpWrong := ⟨wDu1_no, wDu2_no, wDu3_no, wDu4_no, wDu5_no, wDu6_no, wDu7_no, wDu8_no, wDu9_no, wDm1_no, wDm2_no, wDm3_no, wDm4_no, wIn1_no, wIn2_no, wIn3_no, wIn4_no, wIn5_no, wIn6_no, wMd1_no, wMd2_no, wMd3_no, wMs1_no, wMs2_no, wMs3_no⟩

def AtomsAll : Prop := SaveFloatLaw @saveFloat ∧
  SaveBytesLaw @saveBytes ∧
  SaveByteArrayLaw @saveByteArray ∧
  SaveBufferLaw @saveBuffer ∧
  RawEscapeLaw rawEscape
theorem atomsAll_proven : AtomsAll := ⟨saveFloat_law, saveBytes_law, saveByteArray_law, saveBuffer_law, rawEscape_law⟩

def AtomsWrong : Prop := ¬SaveFloatLaw @wSf1 ∧
  ¬SaveFloatLaw @wSf2 ∧
  ¬SaveFloatLaw @wSf3 ∧
  ¬SaveBytesLaw @wSb1 ∧
  ¬SaveBytesLaw @wSb2 ∧
  ¬SaveBytesLaw @wSb3 ∧
  ¬SaveBytesLaw @wSb4 ∧
  ¬SaveByteArrayLaw @wBa1 ∧
  ¬SaveByteArrayLaw @wBa2 ∧
  ¬SaveByteArrayLaw @wBa3 ∧
  ¬SaveBufferLaw @wBu1 ∧
  ¬SaveBufferLaw @wBu2 ∧
  ¬SaveBufferLaw @wBu3 ∧
  ¬SaveBufferLaw @wBu4 ∧
  ¬RawEscapeLaw wRe1 ∧
  ¬RawEscapeLaw wRe2 ∧
  ¬RawEscapeLaw wRe3 ∧
  ¬RawEscapeLaw wRe4
theorem atomsWrong_proven : AtomsWrong := ⟨wSf1_no, wSf2_no, wSf3_no, wSb1_no, wSb2_no, wSb3_no, wSb4_no, wBa1_no, wBa2_no, wBa3_no, wBu1_no, wBu2_no, wBu3_no, wBu4_no, wRe1_no, wRe2_no, wRe3_no, wRe4_no⟩

def ContainersAll : Prop := FastEnterLaw @fastEnter ∧
  FastLeaveLaw fastLeave ∧
  StoreTupleLaw @storeTuple ∧
  SaveTupleLaw @saveTuple ∧
  BatchListLaw @batchList ∧
  ListExactLaw @batchListExact ∧
  SaveListLaw @saveList ∧
  BatchDictLaw @batchDict ∧
  DictExactLaw @batchDictExact ∧
  DictCallLaw @dictExact ∧
  SaveDictLaw @saveDict
theorem containersAll_proven : ContainersAll := ⟨fastEnter_law, fastLeave_law, storeTuple_law, saveTuple_law, batchList_law, listExact_law, saveList_law, batchDict_law, dictExact_law, dictCall_law, saveDict_law⟩

def ContainersWrong : Prop := ¬FastEnterLaw @wFe1 ∧
  ¬FastEnterLaw @wFe2 ∧
  ¬FastEnterLaw @wFe3 ∧
  ¬FastEnterLaw @wFe4 ∧
  ¬FastLeaveLaw wFv1 ∧
  ¬FastLeaveLaw wFv2 ∧
  ¬FastLeaveLaw wFv3 ∧
  ¬StoreTupleLaw @wSt1 ∧
  ¬StoreTupleLaw @wSt2 ∧
  ¬StoreTupleLaw @wSt3 ∧
  ¬StoreTupleLaw @wSt4 ∧
  ¬StoreTupleLaw @wSt5 ∧
  ¬SaveTupleLaw @wTu1 ∧
  ¬SaveTupleLaw @wTu2 ∧
  ¬SaveTupleLaw @wTu3 ∧
  ¬SaveTupleLaw @wTu4 ∧
  ¬ListExactLaw @wLe1 ∧
  ¬ListExactLaw @wLe2 ∧
  ¬ListExactLaw @wLe3 ∧
  ¬ListExactLaw @wLe4 ∧
  ¬ListExactLaw @wLe5 ∧
  ¬ListExactLaw @wLe6 ∧
  ¬ListExactLaw @wLe7 ∧
  ¬BatchListLaw @wBl1 ∧
  ¬BatchListLaw @wBl2 ∧
  ¬BatchListLaw @wBl3 ∧
  ¬BatchListLaw @wBl4 ∧
  ¬BatchListLaw @wBl5 ∧
  ¬BatchListLaw @wBl6 ∧
  ¬SaveListLaw @wSl1 ∧
  ¬SaveListLaw @wSl2 ∧
  ¬SaveListLaw @wSl3 ∧
  ¬SaveListLaw @wSl4 ∧
  ¬SaveListLaw @wSl5 ∧
  ¬SaveDictLaw @wSd1 ∧
  ¬SaveDictLaw @wSd2 ∧
  ¬SaveDictLaw @wSd3 ∧
  ¬SaveDictLaw @wSd4 ∧
  ¬SaveDictLaw @wSd5 ∧
  ¬DictExactLaw @wDe1 ∧
  ¬DictExactLaw @wDe2 ∧
  ¬DictExactLaw @wDe3 ∧
  ¬DictExactLaw @wDe4 ∧
  ¬DictExactLaw @wDe5 ∧
  ¬DictExactLaw @wDe6 ∧
  ¬DictExactLaw @wDe7 ∧
  ¬BatchDictLaw @wBd1 ∧
  ¬BatchDictLaw @wBd2 ∧
  ¬BatchDictLaw @wBd3 ∧
  ¬BatchDictLaw @wBd4 ∧
  ¬BatchDictLaw @wBd5 ∧
  ¬BatchDictLaw @wBd6 ∧
  ¬DictCallLaw @wDx1 ∧
  ¬DictCallLaw @wDx2 ∧
  ¬DictCallLaw @wDx3
theorem containersWrong_proven : ContainersWrong := ⟨wFe1_no, wFe2_no, wFe3_no, wFe4_no, wFv1_no, wFv2_no, wFv3_no, wSt1_no, wSt2_no, wSt3_no, wSt4_no, wSt5_no, wTu1_no, wTu2_no, wTu3_no, wTu4_no, wLe1_no, wLe2_no, wLe3_no, wLe4_no, wLe5_no, wLe6_no, wLe7_no, wBl1_no, wBl2_no, wBl3_no, wBl4_no, wBl5_no, wBl6_no, wSl1_no, wSl2_no, wSl3_no, wSl4_no, wSl5_no, wSd1_no, wSd2_no, wSd3_no, wSd4_no, wSd5_no, wDe1_no, wDe2_no, wDe3_no, wDe4_no, wDe5_no, wDe6_no, wDe7_no, wBd1_no, wBd2_no, wBd3_no, wBd4_no, wBd5_no, wBd6_no, wDx1_no, wDx2_no, wDx3_no⟩

def SetsAll : Prop := SaveSetLaw @saveSet ∧
  FrozenImplLaw @frozenImpl ∧
  SaveFrozenLaw @saveFrozen
theorem setsAll_proven : SetsAll := ⟨saveSet_law, frozenImpl_law, saveFrozen_law⟩

def SetsWrong : Prop := ¬SaveSetLaw @wSe1 ∧
  ¬SaveSetLaw @wSe2 ∧
  ¬SaveSetLaw @wSe3 ∧
  ¬SaveSetLaw @wSe4 ∧
  ¬SaveSetLaw @wSe5 ∧
  ¬SaveSetLaw @wSe6 ∧
  ¬SaveSetLaw @wSe7 ∧
  ¬FrozenImplLaw @wFi1 ∧
  ¬FrozenImplLaw @wFi2 ∧
  ¬FrozenImplLaw @wFi3 ∧
  ¬FrozenImplLaw @wFi4 ∧
  ¬FrozenImplLaw @wFi5 ∧
  ¬FrozenImplLaw @wFi6 ∧
  ¬SaveFrozenLaw @wFz1 ∧
  ¬SaveFrozenLaw @wFz2 ∧
  ¬SaveFrozenLaw @wFz3 ∧
  ¬SaveFrozenLaw @wFz4
theorem setsWrong_proven : SetsWrong := ⟨wSe1_no, wSe2_no, wSe3_no, wSe4_no, wSe5_no, wSe6_no, wSe7_no, wFi1_no, wFi2_no, wFi3_no, wFi4_no, wFi5_no, wFi6_no, wFz1_no, wFz2_no, wFz3_no, wFz4_no⟩

def SaveAll : Prop := SavePersLaw @savePersId ∧
  GetClassLaw @getClass ∧
  SaveObjLaw @saveObj ∧
  SaveTypeLaw @saveType ∧
  SaveSingletonLaw @saveSingleton ∧
  SaveReduceLaw @saveReduce
theorem saveAll_proven : SaveAll := ⟨savePers_law, getClass_law, saveObj_law, saveType_law, saveSingleton_law, saveReduce_law⟩

def SaveWrong : Prop := ¬SavePersLaw @wPe1 ∧
  ¬SavePersLaw @wPe2 ∧
  ¬SavePersLaw @wPe3 ∧
  ¬SavePersLaw @wPe4 ∧
  ¬GetClassLaw @wGc1 ∧
  ¬GetClassLaw @wGc2 ∧
  ¬GetClassLaw @wGc3 ∧
  ¬SaveObjLaw @wSo1 ∧
  ¬SaveObjLaw @wSo2 ∧
  ¬SaveObjLaw @wSo3 ∧
  ¬SaveObjLaw @wSo4 ∧
  ¬SaveObjLaw @wSo5 ∧
  ¬SaveObjLaw @wSo6 ∧
  ¬SaveObjLaw @wSo7 ∧
  ¬SaveObjLaw @wSo8 ∧
  ¬SaveTypeLaw @wTy1 ∧
  ¬SaveTypeLaw @wTy2 ∧
  ¬SaveTypeLaw @wTy3 ∧
  ¬SaveSingletonLaw @wSn1 ∧
  ¬SaveSingletonLaw @wSn2 ∧
  ¬SaveSingletonLaw @wSn3 ∧
  ¬SaveReduceLaw @wRe1' ∧
  ¬SaveReduceLaw @wRd1' ∧
  ¬SaveReduceLaw @wRd2' ∧
  ¬SaveReduceLaw @wRd3' ∧
  ¬SaveReduceLaw @wRd4' ∧
  ¬SaveReduceLaw @wRd5' ∧
  ¬SaveReduceLaw @wRd6' ∧
  ¬SaveReduceLaw @wRd7'
theorem saveWrong_proven : SaveWrong := ⟨wPe1_no, wPe2_no, wPe3_no, wPe4_no, wGc1_no, wGc2_no, wGc3_no, wSo1_no, wSo2_no, wSo3_no, wSo4_no, wSo5_no, wSo6_no, wSo7_no, wSo8_no, wTy1_no, wTy2_no, wTy3_no, wSn1_no, wSn2_no, wSn3_no, wRe1'_no, wRd1'_no, wRd2'_no, wRd3'_no, wRd4'_no, wRd5'_no, wRd6'_no, wRd7'_no⟩

def GlobalAll : Prop := SplitLaw splitPath ∧
  JoinLaw joinPath ∧
  MangleLaw manglePath ∧
  CheckPathLaw @checkPath ∧
  DottedPathLaw @dottedPath ∧
  GetPathLaw @getPath @getPathOpt ∧
  CheckModuleLaw @checkModule ∧
  WhichLaw @whichModule ∧
  FixImportsLaw @fixImports ∧
  SaveGlobalLaw @saveGlobal
theorem globalAll_proven : GlobalAll := ⟨split_law, join_law, mangle_law, checkPath_law, dottedPath_law, getPath_law, checkModule_law, which_law, fixImports_law, saveGlobal_law⟩

def GlobalWrong : Prop := ¬SplitLaw wSp1 ∧
  ¬SplitLaw wSp2 ∧
  ¬SplitLaw wSp3 ∧
  ¬JoinLaw wJn1 ∧
  ¬JoinLaw wJn2 ∧
  ¬JoinLaw wJn3 ∧
  ¬MangleLaw wMg1 ∧
  ¬MangleLaw wMg2 ∧
  ¬MangleLaw wMg3 ∧
  ¬CheckPathLaw @wCp1 ∧
  ¬CheckPathLaw @wCp2 ∧
  ¬CheckPathLaw @wCp3 ∧
  ¬CheckPathLaw @wCp4 ∧
  ¬DottedPathLaw @wDp1 ∧
  ¬DottedPathLaw @wDp2 ∧
  ¬DottedPathLaw @wDp3 ∧
  ¬DottedPathLaw @wDp4 ∧
  ¬GetPathLaw @wGp1 @getPathOpt ∧
  ¬GetPathLaw @wGp2 @getPathOpt ∧
  ¬GetPathLaw @getPath @wGp3 ∧
  ¬GetPathLaw @getPath @wGp4 ∧
  ¬CheckModuleLaw @wCm1 ∧
  ¬CheckModuleLaw @wCm2 ∧
  ¬CheckModuleLaw @wCm3 ∧
  ¬WhichLaw @wWh1 ∧
  ¬WhichLaw @wWh2 ∧
  ¬WhichLaw @wWh3 ∧
  ¬WhichLaw @wWh4 ∧
  ¬WhichLaw @wWh5 ∧
  ¬FixImportsLaw @wFx1 ∧
  ¬FixImportsLaw @wFx2 ∧
  ¬FixImportsLaw @wFx3 ∧
  ¬SaveGlobalLaw @wGl1 ∧
  ¬SaveGlobalLaw @wGl2 ∧
  ¬SaveGlobalLaw @wGl3 ∧
  ¬SaveGlobalLaw @wGl4 ∧
  ¬SaveGlobalLaw @wGl5 ∧
  ¬SaveGlobalLaw @wGl6 ∧
  ¬SaveGlobalLaw @wGl7
theorem globalWrong_proven : GlobalWrong := ⟨wSp1_no, wSp2_no, wSp3_no, wJn1_no, wJn2_no, wJn3_no, wMg1_no, wMg2_no, wMg3_no, wCp1_no, wCp2_no, wCp3_no, wCp4_no, wDp1_no, wDp2_no, wDp3_no, wDp4_no, wGp1_no, wGp2_no, wGp3_no, wGp4_no, wCm1_no, wCm2_no, wCm3_no, wWh1_no, wWh2_no, wWh3_no, wWh4_no, wWh5_no, wFx1_no, wFx2_no, wFx3_no, wGl1_no, wGl2_no, wGl3_no, wGl4_no, wGl5_no, wGl6_no, wGl7_no⟩

def limits : String := "Limits: a new mirror of the C objects in Pickle/CW, beside the older ones of this module; one thread; an object is its address; memory does not run out."
def test : String := "Direct test: difftest/pickle_cw_diff.py --cases 20000, seeds 1 to 4: sequences of calls on a real _pickle.Pickler with a file, persistent_id, reducer_override, dispatch_table, reducers, buffer callbacks, __index__ and sys.modules that raise and call back; answers, exceptions with their text and notes, all bytes and all calls compared."

def registry : List Entry := [
  { id := "cpickle-memo", pyFile := "Modules/_pickle.c"
    pyFns := ["PyMemoTable_Copy", "PyMemoTable_Clear", "PyMemoTable_Get", "PyMemoTable_Set", "memo_put"]
    statement := "The memo of the C pickler, a hash table from objects to indices. Get: the index of an object that is there, else nothing. Set: the object has the index from then on and all others keep theirs; an object that was there is not counted again; a table that is full to two thirds after a new object gets the smallest size 8 * 2^j that is at least four times the count (two times above 50000). Copy: a new table at another address, with the same objects, indices, count and number of slots; what is stored in one of the two later is not seen in the other. Clear: no object, count 0, the same size. memo_put, for a pickler that has a memo, that is, whose __init__ has succeeded: nothing with fast on. Else the object gets the number of objects in the memo as its index, and the opcode follows: MEMOIZE from protocol 4 on; below that PUT with digits if bin is 0, BINPUT with one byte below 256, LONG_BINPUT with four bytes below 2**32; above that PicklingError 'memo id too large for LONG_BINPUT', and the object stays in the memo."
    source := "Modules/_pickle.c:780-805, :814-824, :919-960, :1947-1997", status := .proven, prop := ``MemoAll, thm := some ``memoAll_proven
    notes := s!"Where a key is looked for depends on addresses, so the place is any function that finds the key or an empty slot (Good); the order of probing is not claimed. {limits} {test}" },
  { id := "cpickle-memo-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["PyMemoTable_Copy", "PyMemoTable_Clear", "PyMemoTable_Get", "PyMemoTable_Set", "memo_put"]
    statement := "19 wrong functions do not have the laws of cpickle-memo. Get: 0 for an object that is not there; the entry of another object; index 0 taken for no entry. Set: an object that is there counted again; the first index kept; a table that never grows; two times the count in place of four. Clear: the count kept; the size 8 again; the entries kept. Copy: the same table; the count 0; the last slot lost; the old table emptied. memo_put: fast ignored; indices from 1; MEMOIZE from protocol 5 on only; no entry in the memo; the protocol in place of bin."
    source := "Modules/_pickle.c:780-805, :814-824, :919-960, :1947-1997", status := .proven, prop := ``MemoWrong, thm := some ``memoWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-buffer", pyFile := "Modules/_pickle.c"
    pyFns := ["_Pickler_ClearBuffer", "_Pickler_GetString", "_Pickler_FlushToFile", "_Pickler_OpcodeBoundary", "_Pickler_write_bytes"]
    statement := "The output of the C pickler. _Pickler_ClearBuffer: an empty buffer and no open frame. _Pickler_GetString: all bytes with the open frame closed (a frame of fewer than four bytes gets no header), and no buffer. _Pickler_FlushToFile: write is called once with these bytes; its answer is dropped, its exception goes on. _Pickler_OpcodeBoundary: nothing before the open frame has 65536 bytes; then it is closed, and with a file written out. _Pickler_write_bytes: fewer than 65536 bytes go into the buffer behind the header; more of them end the frame and stand outside of any frame, and with a file write gets first all bytes before the data, then the object itself, or new bytes if there is none; after an exception the second call does not happen."
    source := "Modules/_pickle.c:969-1081, :2553-2616", status := .proven, prop := ``BufferAll, thm := some ``bufferAll_proven
    notes := s!"write is any function; it can change the memo, fast, bin and the attributes, but not the buffer. {limits} {test}" },
  { id := "cpickle-buffer-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["_Pickler_ClearBuffer", "_Pickler_GetString", "_Pickler_FlushToFile", "_Pickler_OpcodeBoundary", "_Pickler_write_bytes"]
    statement := "17 wrong functions do not have the laws of cpickle-buffer. ClearBuffer: the frame stays open; framing off; no buffer. GetString: the frame not closed; the buffer kept; a frame of three bytes; no header for four bytes. FlushToFile: the exception of write dropped; write not called; the frame not closed. OpcodeBoundary: nothing; the frame closed at each boundary; the frame not written out. write_bytes: always through the buffer; the data always as a new object; framing on again after an exception; the header lost."
    source := "Modules/_pickle.c:969-1081, :2553-2616", status := .proven, prop := ``BufferWrong, thm := some ``bufferWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-attrs", pyFile := "Modules/_pickle.c"
    pyFns := ["_Pickler_SetProtocol", "_Pickler_SetOutputStream", "persistent_id", "pickler_get_optional_attr", "Pickler_getattr", "Pickler_setattr"]
    statement := "_Pickler_SetProtocol: None is 5, a negative number is 5, a number above 5 raises ValueError 'pickle protocol must be <= 5'; only an object that is no int is asked for __index__, once, and its exception goes on; bin is protocol > 0, and fix_imports holds below protocol 3 only; an int outside of a C long raises OverflowError 'Python int too large to convert to C long'; an exception changes nothing. _Pickler_SetOutputStream: the attribute write is looked up and kept; TypeError \"file must have a 'write' attribute\" if there is none; another exception goes on; after either of them write is not set. persistent_id of the type: None for every object. pickler_get_optional_attr: a __getattr__ of any class in the MRO of the type counts, also of one behind Pickler; a __getattribute__ counts only if its class comes before Pickler. If none counts, the generic lookup without an exception for a missing attribute; if one does, the full lookup, whose AttributeError means nothing and whose other exceptions go on. Pickler.__getattribute__: an assigned persistent_id is the answer for that name; all else goes the generic way. Pickler.__setattr__: persistent_id is kept in the pickler; its deletion never raises; all else goes the generic way."
    source := "Modules/_pickle.c:1183-1225, :4844-4866, :5419-5445", status := .proven, prop := ``AttrsAll, thm := some ``attrsAll_proven
    notes := s!"The body of persistent_id is constant: it answers None and looks at no argument. A __getattribute__ or __getattr__ that is set on a class later counts as defined there. A class that takes the method of Pickler itself, __getattribute__ = _pickle.Pickler.__getattribute__, counts as one that defines none. The test has the method in the pickler's class, in its base before Pickler, and in a mixin behind Pickler. {limits} {test}" },
  { id := "cpickle-attrs-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["_Pickler_SetProtocol", "_Pickler_SetOutputStream", "persistent_id", "pickler_get_optional_attr", "Pickler_getattr", "Pickler_setattr"]
    statement := "26 wrong functions do not have the laws of cpickle-attrs. SetProtocol: 4 as default; an exception for a negative number; fix_imports dropped; fix_imports for protocol 3 too; __index__ refused; no limit above. SetOutputStream: no error for a missing write; every exception taken for a missing write; the file kept in place of its method. persistent_id: the object; the pickler; the object if it is the pickler. pickler_get_optional_attr: any exception as a missing attribute; an AttributeError that goes on; the generic lookup always; only __getattribute__ counted; only the first class looked at; an exception for a missing attribute; the classes behind Pickler ignored; a __getattribute__ behind Pickler counted. getattr: the assigned one ignored; the answer for every name; an exception without one. setattr: every name the generic way; an exception for the deletion of nothing; the deletion dropped."
    source := "Modules/_pickle.c:1183-1225, :4844-4866, :5419-5445", status := .proven, prop := ``AttrsWrong, thm := some ``attrsWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-memo-proxy", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_Pickler_clear_memo_impl", "_pickle_PicklerMemoProxy_clear_impl", "_pickle_PicklerMemoProxy_copy_impl", "_pickle_PicklerMemoProxy___reduce___impl", "Pickler_get_memo", "Pickler_set_memo"]
    statement := "Pickler.clear_memo() and PicklerMemoProxy.clear(), each: the memo of this pickler is empty, those of all others stay, and without a memo nothing happens. copy(): a new dict with one item for each object, id(object) with the pair (index, object). __reduce__(): (dict, (that dict,)). Pickler.memo: a proxy of this pickler. The setter: from a proxy the pickler gets a copy, at another address, with the same objects; what is stored in one of the two memos later is not seen in the other, and the memos of all other picklers stay; from a dict the objects of its values, whose keys are not looked at, and if an object is there twice the last index counts; a value that is no tuple of two raises TypeError \"'memo' values must be 2-item tuples\", an index that is no int the error of PyLong_AsSsize_t, and any other object TypeError with the name of its type cut after 200 bytes; an exception changes nothing; a deletion raises TypeError."
    source := "Modules/_pickle.c:4942-4949, :5202-5278, :5348-5416", status := .proven, prop := ``ProxyAll, thm := some ``proxyAll_proven
    notes := s!"An object is its address. The order of the items of copy() depends on addresses and is not claimed. copy() and the setter with a proxy use the memo of the pickler without a check; a pickler that has none is not covered. A proxy belongs to an object: type(p.memo)() is not covered. {limits} {test}" },
  { id := "cpickle-memo-proxy-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_Pickler_clear_memo_impl", "_pickle_PicklerMemoProxy_clear_impl", "_pickle_PicklerMemoProxy_copy_impl", "_pickle_PicklerMemoProxy___reduce___impl", "Pickler_get_memo", "Pickler_set_memo"]
    statement := "18 wrong functions do not have the laws of cpickle-memo-proxy. clear (both): nothing cleared; all memos cleared; no memo after it. copy: the index as key; an entry lost; indices from 1. __reduce__: another type; no argument; an empty dict. memo: always the proxy of one pickler; that of another one; the address in 8 bits. The setter: the address of the other pickler's memo, without a copy; the memo of the other pickler emptied; the first index of an object; an empty memo after a bad value; the name of the type not cut; a deletion allowed."
    source := "Modules/_pickle.c:4942-4949, :5202-5278, :5348-5416", status := .proven, prop := ``ProxyWrong, thm := some ``proxyWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-dump", pyFile := "Modules/_pickle.c"
    pyFns := ["dump", "_pickle_Pickler_dump_impl", "_pickle_Pickler___init___impl", "_pickle_dump_impl", "_pickle_dumps_impl"]
    statement := "For a pickler whose __init__ has succeeded, dump: persistent_id and then reducer_override are looked up by these names, where persistent_id of the type itself counts as none if it is bound to this pickler; then the header 80 and the protocol from protocol 2 on, what save(self, obj, 0) writes for the caller's object, and a full stop, with framing from protocol 4 on; at the end framing is off and the hooks are gone, also after an exception. Pickler.dump: PicklingError 'Pickler.__init__() was not called by NAME.__init__()' without a file; RuntimeError 'Pickler object is already used' while one runs; else the buffer is emptied, dump runs, and the rest is written; the pickler is free again after each outcome. Pickler.__init__: RuntimeError if the pickler runs; a second call drops the file, the memo, persistent_id, dispatch_table and what a run with fast had open; then protocol, file and buffer callback in this order; then the memo, an empty buffer, fast 0, and dispatch_table if it is not set; if its lookup raises, none is set, also if the lookup itself has set one. pickle.dump and pickle.dumps: a new pickler, the same steps, the first exception ends it; one write with the rest, or the bytes as the answer."
    source := "Modules/_pickle.c:4869-4927, :4963-4994, :5129-5182, :8056-8149", status := .proven, prop := ``DumpAll, thm := some ``dumpAll_proven
    notes := s!"Each function is stated for any functions in place of those that it calls. What the steps of __init__, pickle.dump and pickle.dumps get (protocol, fix_imports, file, buffer_callback, the object) is the caller's argument, unchanged; the statement has the steps with their arguments already in them. NAME is tp_name, so '_pickle.Pickler' for the type itself. dump starts with an empty buffer, as all its callers give it one. A Pickler that has a file but no memo, which is what an __init__ leaves that fails at its last argument, is not covered: the C code uses the memo without a check, so dump of such a pickler is not run by the test. {limits} {test}" },
  { id := "cpickle-dump-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["dump", "_pickle_Pickler_dump_impl", "_pickle_Pickler___init___impl", "_pickle_dump_impl", "_pickle_dumps_impl"]
    statement := "25 wrong functions do not have the laws of cpickle-dump. dump: no full stop; the hooks kept after an exception; a header in protocol 1; framing left on; pers_save 1; another object; the type's method of another pickler taken for none; another name in place of reducer_override; a persistent_id that is not found taken for none. Pickler.dump: no check of the mark; the mark kept after an exception; the buffer not emptied; the name of the type dropped. __init__: persistent_id kept; the file before the protocol; dispatch_table looked up again; fast kept; the table kept that a lookup sets before it raises; the open objects of fast mode kept. pickle.dump: nothing written at the end; the exception of write dropped; the callback before the file. pickle.dumps: without the last frame; the callback not checked; an exception of dump dropped."
    source := "Modules/_pickle.c:4869-4927, :4963-4994, :5129-5182, :8056-8149", status := .proven, prop := ``DumpWrong, thm := some ``dumpWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-atoms", pyFile := "Modules/_pickle.c"
    pyFns := ["save_float", "save_bytes", "save_bytearray", "save_picklebuffer", "raw_unicode_escape"]
    statement := "save_float: BINFLOAT with the eight bytes from the highest on if bin is on, else FLOAT, the repr and a newline; bin decides, not the protocol. save_bytes: below protocol 3 the call bytes() or _codecs.encode(TEXT, 'latin1'); else SHORT_BINBYTES up to 255 bytes, BINBYTES up to 2**32 - 1, above that BINBYTES8 from protocol 4 on and OverflowError in protocol 3; then the data and the memo. save_bytearray: below protocol 5 the call bytearray() or bytearray(BYTES); from 5 on BYTEARRAY8 for every size. save_picklebuffer: the checks for the protocol, a released buffer and one that is not contiguous, in this order; a callback is called with the object, and a true answer, or no callback, puts the data into the pickle, as bytes if read-only and else as a bytearray, while a false one gives NEXT_BUFFER, with READONLY_BUFFER if it is read-only, and no memo; its exceptions go on. raw_unicode_escape: character by character, from 65536 on \\U with eight digits, from 256 on and for the backslash, NUL, newline, return and 0x1a \\u with four, every other one its byte."
    source := "Modules/_pickle.c:2504-2543, :2667-2713, :2743-2909", status := .proven, prop := ``AtomsAll, thm := some ``atomsAll_proven
    notes := s!"The repr of a float is an argument; it is compared by the test. The text and 'latin1' of the call of _codecs.encode are named by a constructor; pickle-dumps-twins-norec has the bytes. {limits} {test}" },
  { id := "cpickle-atoms-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["save_float", "save_bytes", "save_bytearray", "save_picklebuffer", "raw_unicode_escape"]
    statement := "18 wrong functions do not have the laws of cpickle-atoms. save_float: the lowest byte first; the protocol in place of bin; no newline. save_bytes: no memo; one protocol later; SHORT_BINBYTES below 255 only; the empty bytes as a text. save_bytearray: no memo; the opcode from protocol 4 on; a length of four bytes. save_picklebuffer: an exception of the callback dropped; contiguous not checked; always read-only; an exception of the truth test dropped. raw_unicode_escape: the backslash as it is; 0x100 not escaped; upper-case digits; four digits for everything."
    source := "Modules/_pickle.c:2504-2543, :2667-2713, :2743-2909", status := .proven, prop := ``AtomsWrong, thm := some ``atomsWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-containers", pyFile := "Modules/_pickle.c"
    pyFns := ["fast_save_enter", "fast_save_leave", "store_tuple_elements", "save_tuple", "batch_list", "batch_list_exact", "save_list", "batch_dict", "batch_dict_exact_impl", "batch_dict_exact", "save_dict"]
    statement := "Tuples, lists and dicts. In fast mode the first 49 levels only count; from the 50th on an object that is open already raises ValueError \"fast mode: can't pickle cyclic objects including object type NAME at ADDRESS\", and the level is left again, also after an exception. A tuple: empty, one opcode without a memo; else the items first, behind a MARK unless there are at most three in protocol 2 or later; if the tuple is in the memo then, it holds itself, and what was pushed is popped and it is fetched; else TUPLE1, TUPLE2, TUPLE3 or TUPLE and the memo. An exception of an item gets the note 'when serializing TYPE item INDEX', where TYPE is the module and the qualified name of the type, not cut. A list or dict: the empty container (bin decides how it is written), the memo, then the items if there are any, in protocol 0 through iter() or items() with one APPEND or SETITEM each. An exact list or dict goes in batches of 1000 behind a MARK, a last batch of one with APPEND or SETITEM. Each item is looked up when its turn comes, in the list or table as it is then; if the size at the end of a batch is not the first one, smaller or larger, RuntimeError 'list changed size during iteration' or 'dictionary changed size during iteration' follows; after a last single item the size is not looked at. From an iterator two items are fetched before the first is saved. An item of a dict that is no tuple of two raises TypeError when its turn comes; an exception of a value gets the note 'when serializing TYPE item KEY' with the repr of the key, and if that repr raises, its exception goes on in place of the first; an exception of a key gets none."
    source := "Modules/_pickle.c:2254-2304, :3007-3391, :3405-3702", status := .proven, prop := ``ContainersAll, thm := some ``containersAll_proven
    notes := s!"A list or dict that a callback changes so that its size stays and nothing is left behind the place where the loop is, before all items are counted, is not covered: the C loop then takes empty batches. The same change before the last single pair of a dict is left out too; there the C loop takes no empty batch, but does not look at the answer of PyDict_Next. From an iterator: saving an item does not move the iterator, and what it gives does not change while it is used. The list or dict that is given to the batch functions is not an argument in the law of save_list and save_dict. batch_dict_exact is a call of batch_dict_exact_impl between two macros that do nothing in this build. The depth check (_Py_EnterRecursiveCall) is a function that may raise. most, the number of items a loop takes from an iterator, is a bound of the model. {limits} {test}" },
  { id := "cpickle-containers-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["fast_save_enter", "fast_save_leave", "store_tuple_elements", "save_tuple", "batch_list", "batch_list_exact", "save_list", "batch_dict", "batch_dict_exact_impl", "batch_dict_exact", "save_dict"]
    statement := "55 wrong functions do not have the laws of cpickle-containers. fast_save_enter: 51 levels; the count not reset at a cycle; no address; no search. fast_save_leave: the object stays open; no error for one that is not open; the count kept. store_tuple_elements: no note; indices from 1; an exception dropped; other words in the note; one name for every type. save_tuple: no note; no memo; a tuple that holds itself made twice; TUPLE1 from protocol 3 on. batch_list: no note; another opcode; the batches of protocol 0; an exception dropped; other words in the note; one name for every type. batch_list_exact: no note; another opcode; no check of the size; an exception dropped; batches of 999; a larger size not noticed; other words in the note. save_list: no memo; no check of the depth; no iter() in protocol 0; the level not left; DICT in place of LIST. batch_dict: no note; something that is no pair passed over; another opcode; the batches of protocol 0; a placeholder for a repr that raises; other words in the note. batch_dict_exact_impl: no note; SETITEMS for one pair; no check of the size; an exception dropped; the value first; a larger size not noticed; a placeholder for a repr that raises. batch_dict_exact: called twice; its exception dropped; another dict. save_dict: no memo; no check of the depth; no items() in protocol 0; the level not left; the list opcode."
    source := "Modules/_pickle.c:2254-2304, :3007-3391, :3405-3702", status := .proven, prop := ``ContainersWrong, thm := some ``containersWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-sets", pyFile := "Modules/_pickle.c"
    pyFns := ["save_set", "save_frozenset_impl", "save_frozenset"]
    statement := "Below protocol 4 a set goes as the call set(LIST) and a frozenset as frozenset(LIST). From 4 on: a set is EMPTY_SET, the memo, and batches of at most 1000 items of MARK, items, ADDITEMS, also for a single item; each item is looked up in the table as it is when its turn comes; an exception of an item gets the note 'when serializing TYPE element'; if the size at the end of a batch is not the first one, smaller or larger, RuntimeError 'set changed size during iteration' follows, for a set of one too. A frozenset is MARK and its items, each fetched from an iterator and then saved, with the same note; if it is in the memo by then, POP_MARK and a fetch from there, else FROZENSET and the memo. save_frozenset puts the check for cycles of fast mode around it: an exception of the check goes on at once, and the level is left after every outcome of the body."
    source := "Modules/_pickle.c:3705-3872", status := .proven, prop := ``SetsAll, thm := some ``setsAll_proven
    notes := s!"The items come in the order of the table, which is an argument. A set that a callback changes so that its size stays and nothing is left behind the place where the loop is, before all items are counted, is not covered: the C loop then takes empty batches without end (bugs/pickle-c-set-endless-batches.yaml). Saving an item of a frozenset does not move the iterator, and what it gives does not change while it is used. {limits} {test}" },
  { id := "cpickle-sets-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["save_set", "save_frozenset_impl", "save_frozenset"]
    statement := "17 wrong functions do not have the laws of cpickle-sets. save_set: no note; no memo; no check of the size; EMPTY_SET in protocol 3; an exception of the list dropped; a larger size not noticed; other words in the note. save_frozenset_impl: no note; the memo not looked at; another opcode; an exception of the list dropped; other words in the note; one name for every type. save_frozenset: the level not left; the body first; the level not left after an exception; an exception of leaving dropped."
    source := "Modules/_pickle.c:3705-3872", status := .proven, prop := ``SetsWrong, thm := some ``setsWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-save", pyFile := "Modules/_pickle.c"
    pyFns := ["save_pers", "get_class", "save", "save_type", "save_singleton_type", "save_reduce"]
    statement := "save: a frame may end; then the hook persistent_id is asked, unless the object is such an id; None, bools, ints and floats are saved without the memo; any other object that is in the memo is fetched; bytes and str come before the check of the depth, dict, set, frozenset, list, tuple, bytearray and PickleBuffer after it; then reducer_override, unless it answers NotImplemented; a type or function goes by name; for all others the pickler's own dispatch_table or that of copyreg, __reduce_ex__(protocol) and __reduce__(); a str answer is a global name, a tuple goes to save_reduce, all else raises PicklingError; this error and the exceptions of save_reduce get the note 'when serializing TYPE object'. save_pers: None writes nothing; with bin the id and BINPERSID; without it PERSID and a line with its str(), which has to be ASCII. get_class: __class__, or the type if there is none. save_type: the types of None, Ellipsis and NotImplemented as type(None) and so on, all others by name. save_reduce: 2 to 6 items, a callable, a tuple, two iterators or None, a callable or None, each with its message; from protocol 2 on NEWOBJ for copyreg.__newobj__, where another class than that of the object raises PicklingError with the reprs of both, or the exception of a repr, and NEWOBJ_EX (from 4 on, before that a call of partial) for __newobj_ex__; else the function, the arguments and REDUCE; then the memo, or a fetch if the object is there by now, the list items, the dict items, and the state with BUILD or by the call of the sixth item."
    source := "Modules/_pickle.c:4168-4841", status := .proven, prop := ``SaveAll, thm := some ``saveAll_proven
    notes := s!"The functions that save calls for each type are parameters here and have laws of their own. Classes are compared by identity. The NULL object of save_reduce is left out; no caller gives it. In save_reduce every save is save(self, x, 0); the parameter that stands for it has no pers_save flag. The depth check is a function that may raise. A newline in the str() of a persistent id is written as it is, as in C. {limits} {test}" },
  { id := "cpickle-save-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["save_pers", "get_class", "save", "save_type", "save_singleton_type", "save_reduce"]
    statement := "29 wrong functions do not have the laws of cpickle-save. save_pers: None as an id; other characters dropped; the id asked for its own persistent id; another opcode. get_class: always the type; an exception dropped; the object in place of the type. save: the persistent id asked for its own; the memo first; NotImplemented as an answer; __reduce_ex__(0); no check of the depth; no note; the own dispatch_table not used; other words in the note. save_type: no special types; all by name; two of the types exchanged. save_singleton_type: the type of the type; of the singleton; an exception dropped. save_reduce: no note; the memo not looked at; the sixth item dropped; any class for __newobj__; seven items allowed; NEWOBJ_EX in protocol 3; a placeholder for a repr that raises; other words in the notes."
    source := "Modules/_pickle.c:4168-4841", status := .proven, prop := ``SaveWrong, thm := some ``saveWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-global", pyFile := "Modules/_pickle.c"
    pyFns := ["get_dotted_path", "join_dotted_path", "mangle_dotted_path", "check_dotted_path", "getattribute", "_checkmodule", "whichmodule", "fix_imports", "save_global"]
    statement := "How a class or function is saved by name. The name is the one given, or __qualname__, or __name__; one that is no str raises TypeError 'must be str, not TYPE' with the module and the qualified name of its type, not cut; it is split at the dots, also around empty parts; each part __x but the first is mangled with the part before it, as the compiler does. A part <locals> raises PicklingError. Every message with the repr or str of an object, a name or an exception is made by user code: if that raises, its exception is the outcome. The module is __module__, or if there is none or it is None the first module of sys.modules, but None, __main__ and __mp_main__, in which the name is the object itself, and else __main__. A module that __module__ names is imported (ImportError, ValueError and a name that is not there become PicklingError), and the name has to be the object; one that the search found is not imported. From protocol 2 on a code of the extension registry goes in place of the names: EXT1, EXT2 or EXT4 by its size, TypeError if it is no int, RuntimeError outside 1 to 2**31 - 1. Protocol 4: the two names and STACK_GLOBAL. Below: GLOBAL with two lines, UTF-8 in protocol 3 and ASCII below, with the names of Python 2 below protocol 3 if fix_imports holds, and a call of getattr for each further part. fix_imports: the pair of module and name is looked for first, then the module alone; values of other types raise RuntimeError."
    source := "Modules/_pickle.c:2000-2243, :3875-4165", status := .proven, prop := ``GlobalAll, thm := some ``globalAll_proven
    notes := s!"sys.modules, copyreg and _compat_pickle are functions of the outside that may raise. The first exception, which is kept as __context__ of the PicklingError, is not stated. most is a bound on the number of modules. {limits} {test}" },
  { id := "cpickle-global-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["get_dotted_path", "join_dotted_path", "mangle_dotted_path", "check_dotted_path", "getattribute", "_checkmodule", "whichmodule", "fix_imports", "save_global"]
    statement := "39 wrong functions do not have the laws of cpickle-global. get_dotted_path: the parts of a str: empty ones dropped, the first dot only, the parts reversed; the whole body: tp_name in the message, the name cut after 200 bytes, no error for another object, one split at most. join_dotted_path: no dots; a dot at the end; the first part lost. mangle_dotted_path: the underscores of the class kept; __x__ mangled; always the answer 0. check_dotted_path: no check; the first part only; another object in the message; a placeholder for a repr that raises. getattribute: the last name only; an exception dropped; an exception with raises off; a missing name passed over. _checkmodule: __main__ searched; the name is enough; an exception dropped. whichmodule: __module__ taken without a look; ImportError as it is; the module found by the search imported; <locals> allowed; a placeholder for a repr that raises. fix_imports: modules only; the old module name kept; values not checked. save_global: the registry not asked; STACK_GLOBAL in protocol 3; no memo; the given name not used; the code 256 in one byte; the name of a type cut; a placeholder for a repr that raises."
    source := "Modules/_pickle.c:2000-2243, :3875-4165", status := .proven, prop := ``GlobalWrong, thm := some ``globalWrong_proven, notes := "Wrong.lean, SaveWrong.lean, GlobalWrong.lean, Small.lean and Heap.lean in Pickle/CW." },
  { id := "cpickle-memoize-twins", pyFile := "Modules/_pickle.c", pyFns := ["memo_put", "_Pickler.memoize", "_Pickler.put"]
    statement := "Two picklers, one of C and one of Python, with the same protocol, bin and fast, and with the same objects at the same indices in their memos, put an object into the memo. With fast neither does anything. An object that is not in the memo gets the number of objects as its index in both, and both write the same bytes: MEMOIZE from protocol 4 on, PUT with digits without bin, BINPUT below 256, LONG_BINPUT below 2**32; after a write that keeps the options and the memo, the two memos are the same again; if the write of the file raises, memoize goes on with this exception and the object is not in the memo of Python. They part in two cases. With bin, below protocol 4 and from 2**32 objects on, C raises PicklingError 'memo id too large for LONG_BINPUT', has the object in the memo and has written nothing, and Python raises struct.error with the text of pack and changes nothing. For an object that is in the memo already Python raises AssertionError without a text and changes nothing, and C goes on without an exception."
    source := "invariant: C accelerator vs pure-Python twin; Modules/_pickle.c:1947-1997, Lib/pickle.py:518-550", status := .proven, prop := ``Twin.MemoTwinsAll, thm := some ``Twin.memoTwinsAll
    notes := "Limits. memo_put writes to the buffer of the C pickler and not to the file, so the exception of the file is stated for Python only. The index of 2**32 cannot be run; the texts are from the source. What a write that changes the memo or the options does is not compared. python -O, which has no assert, is not covered. No difftest compares the two directly: the mirrors are compared with the interpreter one by one, memo_put by difftest/pickle_cw_diff.py and memoize by difftest/pickle_pkl_diff.py." },
  { id := "cpickle-memoize-twins-wrong", pyFile := "Modules/_pickle.c", pyFns := ["memo_put", "_Pickler.memoize", "_Pickler.put"]
    statement := "8 wrong functions break cpickle-memoize-twins. For memo_put: fast ignored; indices from 1; MEMOIZE from protocol 5 on only; no entry in the memo. For memoize: no assertion; the memo before the write; fast ignored; an exception of the file dropped."
    source := "Modules/_pickle.c:1947-1997, Lib/pickle.py:518-550", status := .proven, prop := ``Twin.MemoTwinsWrong, thm := some ``Twin.memoTwinsWrong, notes := "Pickle/CW/Twins.lean." } ]
end PyLean.Pickle.CW
