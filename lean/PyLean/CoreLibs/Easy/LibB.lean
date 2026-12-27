import PyLean.CoreLibs.Easy.Chain

/-! Small bodies of the other library files, CPython 3.15.2. Each function is its body; the row of a file has one conjunct for each. -/

namespace PyLean.CoreLibs.Easy

open PyLean PyLean.CoreLibs.Cli

/-! ### Lib/importlib/resources/_adapters.py -/

/-- `TraversableResourcesLoader.__init__`, :25-26. -/
def res_adapters_TraversableResourcesLoader___init__ : Body := fun _ W self args => do setA W self "spec" (args.headD .none); pure .none
/-- `CompatibilityFiles.SpecPath.is_file`, :64-65. -/
def res_adapters_CompatibilityFiles_SpecPath_is_file : Body := fun _ _ _ _ => pure (.bool false)
/-- `CompatibilityFiles.SpecPath.name`, :75-76. -/
def res_adapters_CompatibilityFiles_SpecPath_name : Body := fun _ W self _ => do let v ← getA W self "_spec"; getA W v "name"
/-- `CompatibilityFiles.ChildPath.iterdir`, :91-92. -/
def res_adapters_CompatibilityFiles_ChildPath_iterdir : Body := fun _ _ _ _ => alloc ⟨"tuple_iterator", [], []⟩
/-- `CompatibilityFiles.ChildPath.name`, :104-105. -/
def res_adapters_CompatibilityFiles_ChildPath_name : Body := fun _ W self _ => getA W self "_name"
/-- `CompatibilityFiles.OrphanPath.iterdir`, :123-124. -/
def res_adapters_CompatibilityFiles_OrphanPath_iterdir : Body := fun _ _ _ _ => alloc ⟨"tuple_iterator", [], []⟩
/-- `CompatibilityFiles.OrphanPath.is_file`, :126-127. -/
def res_adapters_CompatibilityFiles_OrphanPath_is_file : Body := fun _ _ _ _ => pure (.bool false)
/-- `CompatibilityFiles.OrphanPath.open`, :138-139. -/
def res_adapters_CompatibilityFiles_OrphanPath_open : Body := fun _ _ _ _ => throw "FileNotFoundError" [.str "Can't open orphan path"]
/-- `CompatibilityFiles.__init__`, :141-142. -/
def res_adapters_CompatibilityFiles___init__ : Body := fun _ W self args => do setA W self "spec" (args.headD .none); pure .none
def res_adapters_row : Prop :=
  (SetsAttr res_adapters_TraversableResourcesLoader___init__ "spec" fun args => args.headD .none) ∧
  Gives res_adapters_CompatibilityFiles_SpecPath_is_file (.ok (.bool false)) ∧
  TwoReads res_adapters_CompatibilityFiles_SpecPath_name "_spec" "name" ∧
  (GivesNew res_adapters_CompatibilityFiles_ChildPath_iterdir fun _ => ⟨"tuple_iterator", [], []⟩) ∧
  GivesAttr res_adapters_CompatibilityFiles_ChildPath_name "_name" ∧
  (GivesNew res_adapters_CompatibilityFiles_OrphanPath_iterdir fun _ => ⟨"tuple_iterator", [], []⟩) ∧
  Gives res_adapters_CompatibilityFiles_OrphanPath_is_file (.ok (.bool false)) ∧
  Gives res_adapters_CompatibilityFiles_OrphanPath_open (.error ⟨"FileNotFoundError", [.str "Can't open orphan path"]⟩) ∧
  (SetsAttr res_adapters_CompatibilityFiles___init__ "spec" fun args => args.headD .none) ∧
  Pins ∧ ChainPins
theorem res_adapters_row_proven : res_adapters_row := ⟨sets_attr _ _, gives_pure _, two_reads _ _, gives_new (fun _ => ⟨"tuple_iterator", [], []⟩), gives_attr _, gives_new (fun _ => ⟨"tuple_iterator", [], []⟩), gives_pure _, gives_throw _ _, sets_attr _ _, pins, chainPins⟩

/-! ### Lib/importlib/_bootstrap_external.py -/

/-- `_LoaderBasics.create_module`, :742-743. -/
def bootstrap_external__LoaderBasics_create_module : Body := fun _ _ _ _ => pure (.none)
/-- `SourcelessFileLoader.get_source`, :1003-1005. -/
def bootstrap_external_SourcelessFileLoader_get_source : Body := fun _ _ _ _ => pure (.none)
/-- `ExtensionFileLoader.get_code`, :1047-1049. -/
def bootstrap_external_ExtensionFileLoader_get_code : Body := fun _ _ _ _ => pure (.none)
/-- `ExtensionFileLoader.get_source`, :1051-1053. -/
def bootstrap_external_ExtensionFileLoader_get_source : Body := fun _ _ _ _ => pure (.none)
/-- `NamespaceLoader.is_package`, :1154-1155. -/
def bootstrap_external_NamespaceLoader_is_package : Body := fun _ _ _ _ => pure (.bool true)
/-- `NamespaceLoader.get_source`, :1157-1158. -/
def bootstrap_external_NamespaceLoader_get_source : Body := fun _ _ _ _ => pure (.str "")
/-- `NamespaceLoader.create_module`, :1163-1164. -/
def bootstrap_external_NamespaceLoader_create_module : Body := fun _ _ _ _ => pure (.none)
def bootstrap_external_row : Prop :=
  Gives bootstrap_external__LoaderBasics_create_module (.ok (.none)) ∧
  Gives bootstrap_external_SourcelessFileLoader_get_source (.ok (.none)) ∧
  Gives bootstrap_external_ExtensionFileLoader_get_code (.ok (.none)) ∧
  Gives bootstrap_external_ExtensionFileLoader_get_source (.ok (.none)) ∧
  Gives bootstrap_external_NamespaceLoader_is_package (.ok (.bool true)) ∧
  Gives bootstrap_external_NamespaceLoader_get_source (.ok (.str "")) ∧
  Gives bootstrap_external_NamespaceLoader_create_module (.ok (.none)) ∧
  Pins
theorem bootstrap_external_row_proven : bootstrap_external_row := ⟨gives_pure _, gives_pure _, gives_pure _, gives_pure _, gives_pure _, gives_pure _, gives_pure _, pins⟩

/-! ### Lib/importlib/resources/simple.py -/

/-- `ResourceContainer.__init__`, :55-56. -/
def res_simple_ResourceContainer___init__ : Body := fun _ W self args => do setA W self "reader" (args.headD .none); pure .none
/-- `ResourceContainer.is_dir`, :58-59. -/
def res_simple_ResourceContainer_is_dir : Body := fun _ _ _ _ => pure (.bool true)
/-- `ResourceContainer.is_file`, :61-62. -/
def res_simple_ResourceContainer_is_file : Body := fun _ _ _ _ => pure (.bool false)
/-- `ResourceContainer.open`, :69-70. -/
def res_simple_ResourceContainer_open : Body := fun _ _ _ _ => throw "IsADirectoryError" []
/-- `ResourceHandle.is_file`, :82-83. -/
def res_simple_ResourceHandle_is_file : Body := fun _ _ _ _ => pure (.bool true)
/-- `ResourceHandle.is_dir`, :85-86. -/
def res_simple_ResourceHandle_is_dir : Body := fun _ _ _ _ => pure (.bool false)
/-- `ResourceHandle.joinpath`, :94-95. -/
def res_simple_ResourceHandle_joinpath : Body := fun _ _ _ _ => throw "RuntimeError" [.str "Cannot traverse into a resource"]
def res_simple_row : Prop :=
  (SetsAttr res_simple_ResourceContainer___init__ "reader" fun args => args.headD .none) ∧
  Gives res_simple_ResourceContainer_is_dir (.ok (.bool true)) ∧
  Gives res_simple_ResourceContainer_is_file (.ok (.bool false)) ∧
  Gives res_simple_ResourceContainer_open (.error ⟨"IsADirectoryError", []⟩) ∧
  Gives res_simple_ResourceHandle_is_file (.ok (.bool true)) ∧
  Gives res_simple_ResourceHandle_is_dir (.ok (.bool false)) ∧
  Gives res_simple_ResourceHandle_joinpath (.error ⟨"RuntimeError", [.str "Cannot traverse into a resource"]⟩) ∧
  Pins
theorem res_simple_row_proven : res_simple_row := ⟨sets_attr _ _, gives_pure _, gives_pure _, gives_throw _ _, gives_pure _, gives_pure _, gives_throw _ _, pins⟩

/-! ### Lib/asyncio/tasks.py -/

/-- `Task.get_coro`, :140-141. -/
def aio_tasks_Task_get_coro : Body := fun _ W self _ => getA W self "_coro"
/-- `Task.get_context`, :143-144. -/
def aio_tasks_Task_get_context : Body := fun _ W self _ => getA W self "_context"
/-- `Task.get_name`, :146-147. -/
def aio_tasks_Task_get_name : Body := fun _ W self _ => getA W self "_name"
/-- `Task.cancelling`, :234-240. -/
def aio_tasks_Task_cancelling : Body := fun _ W self _ => getA W self "_num_cancels_requested"
/-- `_AsCompletedIterator.__aiter__`, :591-592. -/
def aio_tasks__AsCompletedIterator___aiter__ : Body := fun _ _ self _ => pure self
/-- `_AsCompletedIterator.__iter__`, :594-595. -/
def aio_tasks__AsCompletedIterator___iter__ : Body := fun _ _ self _ => pure self
def aio_tasks_row : Prop :=
  GivesAttr aio_tasks_Task_get_coro "_coro" ∧
  GivesAttr aio_tasks_Task_get_context "_context" ∧
  GivesAttr aio_tasks_Task_get_name "_name" ∧
  GivesAttr aio_tasks_Task_cancelling "_num_cancels_requested" ∧
  GivesSelf aio_tasks__AsCompletedIterator___aiter__ ∧
  GivesSelf aio_tasks__AsCompletedIterator___iter__ ∧
  Pins
theorem aio_tasks_row_proven : aio_tasks_row := ⟨gives_attr _, gives_attr _, gives_attr _, gives_attr _, gives_self, gives_self, pins⟩

/-! ### Lib/operator.py -/

/-- `attrgetter.__reduce__`, :276-277. -/
def operator_attrgetter___reduce__ : Body := fun _ W self _ => do let c ← getA W self "__class__"; let v ← getA W self "_attrs"; pure (.tuple [c, v])
/-- `itemgetter.__reduce__`, :307-308. -/
def operator_itemgetter___reduce__ : Body := fun _ W self _ => do let c ← getA W self "__class__"; let v ← getA W self "_items"; pure (.tuple [c, v])
def operator_row : Prop :=
  ClassAnd operator_attrgetter___reduce__ "_attrs" ∧
  ClassAnd operator_itemgetter___reduce__ "_items" ∧
  Pins ∧ ChainPins
theorem operator_row_proven : operator_row := ⟨class_and _, class_and _, pins, chainPins⟩

/-! ### Lib/email/_header_value_parser.py -/

/-- `WhiteSpaceTokenList.value`, :207-208. -/
def email_hvp_WhiteSpaceTokenList_value : Body := fun _ _ _ _ => pure (.str " ")
/-- `InvalidMailbox.display_name`, :510-511. -/
def email_hvp_InvalidMailbox_display_name : Body := fun _ _ _ _ => pure (.none)
/-- `Terminal.pop_trailing_ws`, :936-938. -/
def email_hvp_Terminal_pop_trailing_ws : Body := fun _ _ _ _ => pure (.none)
/-- `ValueTerminal.startswith_fws`, :967-968. -/
def email_hvp_ValueTerminal_startswith_fws : Body := fun _ _ _ _ => pure (.bool false)
/-- `EWWhiteSpaceTerminal.value`, :974-975. -/
def email_hvp_EWWhiteSpaceTerminal_value : Body := fun _ _ _ _ => pure (.str "")
def email_hvp_row : Prop :=
  Gives email_hvp_WhiteSpaceTokenList_value (.ok (.str " ")) ∧
  Gives email_hvp_InvalidMailbox_display_name (.ok (.none)) ∧
  Gives email_hvp_Terminal_pop_trailing_ws (.ok (.none)) ∧
  Gives email_hvp_ValueTerminal_startswith_fws (.ok (.bool false)) ∧
  Gives email_hvp_EWWhiteSpaceTerminal_value (.ok (.str "")) ∧
  Pins
theorem email_hvp_row_proven : email_hvp_row := ⟨gives_pure _, gives_pure _, gives_pure _, gives_pure _, gives_pure _, pins⟩

/-! ### Lib/importlib/resources/abc.py -/

/-- `ResourceReader.open_resource`, :28-37. -/
def res_abc_ResourceReader_open_resource : Body := fun _ _ _ _ => throw "FileNotFoundError" []
/-- `ResourceReader.resource_path`, :40-50. -/
def res_abc_ResourceReader_resource_path : Body := fun _ _ _ _ => throw "FileNotFoundError" []
/-- `ResourceReader.is_resource`, :53-58. -/
def res_abc_ResourceReader_is_resource : Body := fun _ _ _ _ => throw "FileNotFoundError" []
/-- `ResourceReader.contents`, :61-63. -/
def res_abc_ResourceReader_contents : Body := fun _ _ _ _ => throw "FileNotFoundError" []
/-- `TraversableResources.resource_path`, :182-183. -/
def res_abc_TraversableResources_resource_path : Body := fun _ _ _ args => throw "FileNotFoundError" args
def res_abc_row : Prop :=
  Gives res_abc_ResourceReader_open_resource (.error ⟨"FileNotFoundError", []⟩) ∧
  Gives res_abc_ResourceReader_resource_path (.error ⟨"FileNotFoundError", []⟩) ∧
  Gives res_abc_ResourceReader_is_resource (.error ⟨"FileNotFoundError", []⟩) ∧
  Gives res_abc_ResourceReader_contents (.error ⟨"FileNotFoundError", []⟩) ∧
  (∀ (ω : Type) (W : World ω) self r s, res_abc_TraversableResources_resource_path ω W self [r] s = (.error ⟨"FileNotFoundError", [r]⟩, s)) ∧
  Pins ∧ ChainPins
theorem res_abc_row_proven : res_abc_row := ⟨gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_throw _ _, fun _ _ _ _ _ => rfl, pins, chainPins⟩

/-! ### Lib/importlib/resources/readers.py -/

/-- `FileReader.files`, :33-34. -/
def res_readers_FileReader_files : Body := fun _ W self _ => getA W self "path"
/-- `MultiplexedPath.is_dir`, :91-92. -/
def res_readers_MultiplexedPath_is_dir : Body := fun _ _ _ _ => pure (.bool true)
/-- `MultiplexedPath.is_file`, :94-95. -/
def res_readers_MultiplexedPath_is_file : Body := fun _ _ _ _ => pure (.bool false)
/-- `NamespaceReader.files`, :183-184. -/
def res_readers_NamespaceReader_files : Body := fun _ W self _ => getA W self "path"
def res_readers_row : Prop :=
  GivesAttr res_readers_FileReader_files "path" ∧
  Gives res_readers_MultiplexedPath_is_dir (.ok (.bool true)) ∧
  Gives res_readers_MultiplexedPath_is_file (.ok (.bool false)) ∧
  GivesAttr res_readers_NamespaceReader_files "path" ∧
  Pins
theorem res_readers_row_proven : res_readers_row := ⟨gives_attr _, gives_pure _, gives_pure _, gives_attr _, pins⟩

/-! ### Lib/statistics.py -/

/-- `NormalDist.mean`, :1344-1346. -/
def statistics_NormalDist_mean : Body := fun _ W self _ => getA W self "_mu"
/-- `NormalDist.median`, :1349-1351. -/
def statistics_NormalDist_median : Body := fun _ W self _ => getA W self "_mu"
/-- `NormalDist.mode`, :1354-1360. -/
def statistics_NormalDist_mode : Body := fun _ W self _ => getA W self "_mu"
/-- `NormalDist.stdev`, :1363-1365. -/
def statistics_NormalDist_stdev : Body := fun _ W self _ => getA W self "_sigma"
def statistics_row : Prop :=
  GivesAttr statistics_NormalDist_mean "_mu" ∧
  GivesAttr statistics_NormalDist_median "_mu" ∧
  GivesAttr statistics_NormalDist_mode "_mu" ∧
  GivesAttr statistics_NormalDist_stdev "_sigma" ∧
  Pins
theorem statistics_row_proven : statistics_row := ⟨gives_attr _, gives_attr _, gives_attr _, gives_attr _, pins⟩

/-! ### Lib/weakref.py -/

/-- `WeakValueDictionary.__len__`, :125-126. -/
def weakref_WeakValueDictionary___len__ : Body := fun _ W self _ => do let m ← getA W self "data"; let k ← W.len m; pure (.int k)
/-- `WeakValueDictionary.__repr__`, :135-136. -/
def weakref_WeakValueDictionary___repr__ : Body := fun _ W self _ => do
  let c ← getA W self "__class__"; let n ← getA W c "__name__"
  let t ← text W n; pure (.str ("<" ++ t ++ " at " ++ hex (W.id self) ++ ">"))
/-- `WeakKeyDictionary.__len__`, :328-329. -/
def weakref_WeakKeyDictionary___len__ : Body := fun _ W self _ => do let m ← getA W self "data"; let k ← W.len m; pure (.int k)
/-- `WeakKeyDictionary.__repr__`, :331-332. -/
def weakref_WeakKeyDictionary___repr__ : Body := fun _ W self _ => do
  let c ← getA W self "__class__"; let n ← getA W c "__name__"
  let t ← text W n; pure (.str ("<" ++ t ++ " at " ++ hex (W.id self) ++ ">"))
def weakref_row : Prop :=
  LenOf weakref_WeakValueDictionary___len__ "data" ∧
  (∀ (ω : Type) (W : World ω) self args s R, R = weakref_WeakValueDictionary___repr__ ω W self args s ↔ After W self "__class__" s R fun c s => After W c "__name__" s R fun n s =>
    Then (text W n s) R fun t s => R = (.ok (.str ("<" ++ t ++ " at " ++ hex (W.id self) ++ ">")), s)) ∧
  LenOf weakref_WeakKeyDictionary___len__ "data" ∧
  (∀ (ω : Type) (W : World ω) self args s R, R = weakref_WeakKeyDictionary___repr__ ω W self args s ↔ After W self "__class__" s R fun c s => After W c "__name__" s R fun n s =>
    Then (text W n s) R fun t s => R = (.ok (.str ("<" ++ t ++ " at " ++ hex (W.id self) ++ ">")), s)) ∧
  Pins ∧ ChainPins
theorem weakref_row_proven : weakref_row := ⟨len_of _, by
    intro ω W self args s R; rw [← then_last]; unfold weakref_WeakValueDictionary___repr__; simp only [then_bind, then_pure, after_iff], len_of _, by
    intro ω W self args s R; rw [← then_last]; unfold weakref_WeakKeyDictionary___repr__; simp only [then_bind, then_pure, after_iff], pins, chainPins⟩

/-! ### Lib/asyncio/locks.py -/

/-- `Lock.locked`, :86-88. -/
def aio_locks_Lock_locked : Body := fun _ W self _ => getA W self "_locked"
/-- `Event.is_set`, :178-180. -/
def aio_locks_Event_is_set : Body := fun _ W self _ => getA W self "_value"
/-- `Barrier.parties`, :603-605. -/
def aio_locks_Barrier_parties : Body := fun _ W self _ => getA W self "_parties"
def aio_locks_row : Prop :=
  GivesAttr aio_locks_Lock_locked "_locked" ∧
  GivesAttr aio_locks_Event_is_set "_value" ∧
  GivesAttr aio_locks_Barrier_parties "_parties" ∧
  Pins
theorem aio_locks_row_proven : aio_locks_row := ⟨gives_attr _, gives_attr _, gives_attr _, pins⟩

/-! ### Lib/csv.py -/

/-- `DictReader.__iter__`, :154-155. -/
def csv_DictReader___iter__ : Body := fun _ _ self _ => pure self
/-- `DictReader.fieldnames`, :168-169. -/
def csv_DictReader_fieldnames : Body := fun _ W self args => do setA W self "_fieldnames" (args.headD .none); pure .none
/-- `Sniffer.__init__`, :236-238. -/
def csv_Sniffer___init__ : Body := fun _ W self _ => do let d ← alloc ⟨"list", [], [.str ",", .str "\t", .str ";", .str " ", .str ":"]⟩; setA W self "preferred" d; pure .none
def csv_row : Prop :=
  GivesSelf csv_DictReader___iter__ ∧
  (SetsAttr csv_DictReader_fieldnames "_fieldnames" fun args => args.headD .none) ∧
  SetsNew csv_Sniffer___init__ "preferred" ⟨"list", [], [.str ",", .str "\t", .str ";", .str " ", .str ":"]⟩ ∧
  Pins ∧ ChainPins
theorem csv_row_proven : csv_row := ⟨gives_self, sets_attr _ _, sets_new _ _, pins, chainPins⟩

/-! ### Lib/http/cookies.py -/

/-- `Morsel.key`, :292-293. -/
def cookies_Morsel_key : Body := fun _ W self _ => getA W self "_key"
/-- `Morsel.value`, :296-297. -/
def cookies_Morsel_value : Body := fun _ W self _ => getA W self "_value"
/-- `Morsel.coded_value`, :300-301. -/
def cookies_Morsel_coded_value : Body := fun _ W self _ => getA W self "_coded_value"
def cookies_row : Prop :=
  GivesAttr cookies_Morsel_key "_key" ∧
  GivesAttr cookies_Morsel_value "_value" ∧
  GivesAttr cookies_Morsel_coded_value "_coded_value" ∧
  Pins
theorem cookies_row_proven : cookies_row := ⟨gives_attr _, gives_attr _, gives_attr _, pins⟩

/-! ### Lib/importlib/metadata/__init__.py -/

/-- `EntryPoint.module`, :228-229. -/
def metadata_EntryPoint_module : Body := fun _ W self _ => do let v ← getA W self "_match"; getA W v "module"
/-- `EntryPoint.attr`, :232-233. -/
def metadata_EntryPoint_attr : Body := fun _ W self _ => do let v ← getA W self "_match"; getA W v "attr"
/-- `EntryPoint._key`, :295-296. -/
def metadata_EntryPoint__key : Body := fun _ W self _ => do let a ← getA W self "name"; let b ← getA W self "value"; let c ← getA W self "group"; pure (.tuple [a, b, c])
def metadata_row : Prop :=
  TwoReads metadata_EntryPoint_module "_match" "module" ∧
  TwoReads metadata_EntryPoint_attr "_match" "attr" ∧
  (∀ (ω : Type) (W : World ω) self args s R, R = metadata_EntryPoint__key ω W self args s ↔ After W self "name" s R fun a s => After W self "value" s R fun b s => After W self "group" s R fun c s =>
    R = (.ok (.tuple [a, b, c]), s)) ∧
  Pins ∧ ChainPins
theorem metadata_row_proven : metadata_row := ⟨two_reads _ _, two_reads _ _, by
    intro ω W self args s R; rw [← then_last]; unfold metadata_EntryPoint__key; simp only [then_bind, then_pure, after_iff], pins, chainPins⟩

/-! ### Lib/ipaddress.py -/

/-- `_BaseAddress.__int__`, :566-567. -/
def ipaddress__BaseAddress___int__ : Body := fun _ W self _ => getA W self "_ip"
/-- `_BaseNetwork.prefixlen`, :785-786. -/
def ipaddress__BaseNetwork_prefixlen : Body := fun _ W self _ => getA W self "_prefixlen"
/-- `IPv6Address.scope_id`, :2021-2030. -/
def ipaddress_IPv6Address_scope_id : Body := fun _ W self _ => getA W self "_scope_id"
def ipaddress_row : Prop :=
  GivesAttr ipaddress__BaseAddress___int__ "_ip" ∧
  GivesAttr ipaddress__BaseNetwork_prefixlen "_prefixlen" ∧
  GivesAttr ipaddress_IPv6Address_scope_id "_scope_id" ∧
  Pins
theorem ipaddress_row_proven : ipaddress_row := ⟨gives_attr _, gives_attr _, gives_attr _, pins⟩

/-! ### Lib/stat.py -/

/-- `S_ISDOOR`, :78-80. -/
def stat_S_ISDOOR : Body := fun _ _ _ _ => pure (.bool false)
/-- `S_ISPORT`, :82-84. -/
def stat_S_ISPORT : Body := fun _ _ _ _ => pure (.bool false)
/-- `S_ISWHT`, :86-88. -/
def stat_S_ISWHT : Body := fun _ _ _ _ => pure (.bool false)
def stat_row : Prop :=
  Gives stat_S_ISDOOR (.ok (.bool false)) ∧
  Gives stat_S_ISPORT (.ok (.bool false)) ∧
  Gives stat_S_ISWHT (.ok (.bool false)) ∧
  Pins
theorem stat_row_proven : stat_row := ⟨gives_pure _, gives_pure _, gives_pure _, pins⟩

/-! ### Lib/dataclasses.py -/

/-- `_HAS_DEFAULT_FACTORY_CLASS.__repr__`, :176-177. -/
def dataclasses__HAS_DEFAULT_FACTORY_CLASS___repr__ : Body := fun _ _ _ _ => pure (.str "<factory>")
/-- `_FIELD_BASE.__repr__`, :195-196. -/
def dataclasses__FIELD_BASE___repr__ : Body := fun _ W self _ => getA W self "name"
def dataclasses_row : Prop :=
  Gives dataclasses__HAS_DEFAULT_FACTORY_CLASS___repr__ (.ok (.str "<factory>")) ∧
  GivesAttr dataclasses__FIELD_BASE___repr__ "name" ∧
  Pins
theorem dataclasses_row_proven : dataclasses_row := ⟨gives_pure _, gives_attr _, pins⟩

/-! ### Lib/fractions.py -/

/-- `Fraction.numerator`, :442-443. -/
def fractions_Fraction_numerator : Body := fun _ W self _ => getA W self "_numerator"
/-- `Fraction.denominator`, :446-447. -/
def fractions_Fraction_denominator : Body := fun _ W self _ => getA W self "_denominator"
def fractions_row : Prop :=
  GivesAttr fractions_Fraction_numerator "_numerator" ∧
  GivesAttr fractions_Fraction_denominator "_denominator" ∧
  Pins
theorem fractions_row_proven : fractions_row := ⟨gives_attr _, gives_attr _, pins⟩

/-! ### Lib/genericpath.py -/

/-- `ALL_BUT_LAST.__repr__`, :209-210. -/
def genericpath_ALL_BUT_LAST___repr__ : Body := fun _ _ _ _ => pure (.str "os.path.ALL_BUT_LAST")
/-- `ALLOW_MISSING.__repr__`, :217-218. -/
def genericpath_ALLOW_MISSING___repr__ : Body := fun _ _ _ _ => pure (.str "os.path.ALLOW_MISSING")
def genericpath_row : Prop :=
  Gives genericpath_ALL_BUT_LAST___repr__ (.ok (.str "os.path.ALL_BUT_LAST")) ∧
  Gives genericpath_ALLOW_MISSING___repr__ (.ok (.str "os.path.ALLOW_MISSING")) ∧
  Pins
theorem genericpath_row_proven : genericpath_row := ⟨gives_pure _, gives_pure _, pins⟩

/-! ### Lib/gettext.py -/

/-- `NullTranslations.info`, :322-323. -/
def gettext_NullTranslations_info : Body := fun _ W self _ => getA W self "_info"
/-- `NullTranslations.charset`, :325-326. -/
def gettext_NullTranslations_charset : Body := fun _ W self _ => getA W self "_charset"
def gettext_row : Prop :=
  GivesAttr gettext_NullTranslations_info "_info" ∧
  GivesAttr gettext_NullTranslations_charset "_charset" ∧
  Pins
theorem gettext_row_proven : gettext_row := ⟨gives_attr _, gives_attr _, pins⟩

/-! ### Lib/importlib/abc.py -/

/-- `MetaPathFinder.discover`, :48-55. -/
def importlib_abc_MetaPathFinder_discover : Body := fun _ _ _ _ => pure (.tuple [])
/-- `PathEntryFinder.discover`, :71-78. -/
def importlib_abc_PathEntryFinder_discover : Body := fun _ _ _ _ => pure (.tuple [])
def importlib_abc_row : Prop :=
  Gives importlib_abc_MetaPathFinder_discover (.ok (.tuple [])) ∧
  Gives importlib_abc_PathEntryFinder_discover (.ok (.tuple [])) ∧
  Pins
theorem importlib_abc_row_proven : importlib_abc_row := ⟨gives_pure _, gives_pure _, pins⟩

/-! ### Lib/random.py -/

/-- `SystemRandom.seed`, :924-926. -/
def random_SystemRandom_seed : Body := fun _ _ _ _ => pure (.none)
/-- `SystemRandom._notimplemented`, :928-930. -/
def random_SystemRandom__notimplemented : Body := fun _ _ _ _ => throw "NotImplementedError" [.str "System entropy source does not have state."]
def random_row : Prop :=
  Gives random_SystemRandom_seed (.ok (.none)) ∧
  Gives random_SystemRandom__notimplemented (.error ⟨"NotImplementedError", [.str "System entropy source does not have state."]⟩) ∧
  Pins
theorem random_row_proven : random_row := ⟨gives_pure _, gives_throw _ _, pins⟩

/-! ### Lib/shlex.py -/

/-- `shlex.punctuation_chars`, :67-68. -/
def shlex_shlex_punctuation_chars : Body := fun _ W self _ => getA W self "_punctuation_chars"
/-- `shlex.__iter__`, :295-296. -/
def shlex_shlex___iter__ : Body := fun _ _ self _ => pure self
def shlex_row : Prop :=
  GivesAttr shlex_shlex_punctuation_chars "_punctuation_chars" ∧
  GivesSelf shlex_shlex___iter__ ∧
  Pins
theorem shlex_row_proven : shlex_row := ⟨gives_attr _, gives_self, pins⟩

/-! ### Lib/threading.py -/

/-- `Event.is_set`, :610-612. -/
def threading_Event_is_set : Body := fun _ W self _ => getA W self "_flag"
/-- `Barrier.parties`, :824-826. -/
def threading_Barrier_parties : Body := fun _ W self _ => getA W self "_parties"
def threading_row : Prop :=
  GivesAttr threading_Event_is_set "_flag" ∧
  GivesAttr threading_Barrier_parties "_parties" ∧
  Pins
theorem threading_row_proven : threading_row := ⟨gives_attr _, gives_attr _, pins⟩

/-! ### Lib/urllib/parse.py -/

/-- `_ResultBase.__copy__`, :302-303. -/
def urlparse__ResultBase___copy__ : Body := fun _ _ self _ => pure self
/-- `_ResultBase.__deepcopy__`, :305-306. -/
def urlparse__ResultBase___deepcopy__ : Body := fun _ _ self _ => pure self
def urlparse_row : Prop :=
  GivesSelf urlparse__ResultBase___copy__ ∧
  GivesSelf urlparse__ResultBase___deepcopy__ ∧
  Pins
theorem urlparse_row_proven : urlparse_row := ⟨gives_self, gives_self, pins⟩

/-! ### Lib/asyncio/futures.py -/

/-- `Future._log_traceback`, :117-118. -/
def aio_futures_Future__log_traceback : Body := fun _ W self _ => getA W self "_Future__log_traceback"
def aio_futures_row : Prop :=
  GivesAttr aio_futures_Future__log_traceback "_Future__log_traceback" ∧
  Pins
theorem aio_futures_row_proven : aio_futures_row := ⟨gives_attr _, pins⟩

/-! ### Lib/asyncio/queues.py -/

/-- `Queue.maxsize`, :106-108. -/
def aio_queues_Queue_maxsize : Body := fun _ W self _ => getA W self "_maxsize"
def aio_queues_row : Prop :=
  GivesAttr aio_queues_Queue_maxsize "_maxsize" ∧
  Pins
theorem aio_queues_row_proven : aio_queues_row := ⟨gives_attr _, pins⟩

/-! ### Lib/collections/__init__.py -/

/-- `Counter.__missing__`, :619-622. -/
def collections_Counter___missing__ : Body := fun _ _ _ _ => pure (.int 0)
def collections_row : Prop :=
  Gives collections_Counter___missing__ (.ok (.int 0)) ∧
  Pins
theorem collections_row_proven : collections_row := ⟨gives_pure _, pins⟩

/-! ### Lib/getopt.py -/

/-- `GetoptError.__str__`, :44-45. -/
def getopt_GetoptError___str__ : Body := fun _ W self _ => getA W self "msg"
def getopt_row : Prop :=
  GivesAttr getopt_GetoptError___str__ "msg" ∧
  Pins
theorem getopt_row_proven : getopt_row := ⟨gives_attr _, pins⟩

/-! ### Lib/importlib/_abc.py -/

/-- `Loader.create_module`, :10-18. -/
def importlib__abc_Loader_create_module : Body := fun _ _ _ _ => pure (.none)
def importlib__abc_row : Prop :=
  Gives importlib__abc_Loader_create_module (.ok (.none)) ∧
  Pins
theorem importlib__abc_row_proven : importlib__abc_row := ⟨gives_pure _, pins⟩

/-! ### Lib/importlib/_bootstrap.py -/

/-- `ModuleSpec.cached`, :626-627. -/
def bootstrap_ModuleSpec_cached : Body := fun _ W self args => do setA W self "_cached" (args.headD .none); pure .none
def bootstrap_row : Prop :=
  (SetsAttr bootstrap_ModuleSpec_cached "_cached" fun args => args.headD .none) ∧
  Pins
theorem bootstrap_row_proven : bootstrap_row := ⟨sets_attr _ _, pins⟩

/-! ### Lib/importlib/metadata/_context.py -/

/-- `ExceptionTrap.__enter__`, :47-48. -/
def meta_context_ExceptionTrap___enter__ : Body := fun _ _ self _ => pure self
def meta_context_row : Prop :=
  GivesSelf meta_context_ExceptionTrap___enter__ ∧
  Pins
theorem meta_context_row_proven : meta_context_row := ⟨gives_self, pins⟩

/-! ### Lib/importlib/metadata/_functools.py -/

/-- `noop`, :110-115. -/
def meta_functools_noop : Body := fun _ _ _ _ => pure (.none)
def meta_functools_row : Prop :=
  Gives meta_functools_noop (.ok (.none)) ∧
  Pins
theorem meta_functools_row_proven : meta_functools_row := ⟨gives_pure _, pins⟩

/-! ### Lib/pickletools.py -/

/-- `StackObject.__repr__`, :976-977. -/
def pickletools_StackObject___repr__ : Body := fun _ W self _ => getA W self "name"
def pickletools_row : Prop :=
  GivesAttr pickletools_StackObject___repr__ "name" ∧
  Pins
theorem pickletools_row_proven : pickletools_row := ⟨gives_attr _, pins⟩

/-! ### Lib/plistlib.py -/

/-- `UID.__index__`, :90-91. -/
def plistlib_UID___index__ : Body := fun _ W self _ => getA W self "data"
def plistlib_row : Prop :=
  GivesAttr plistlib_UID___index__ "data" ∧
  Pins
theorem plistlib_row_proven : plistlib_row := ⟨gives_attr _, pins⟩

/-! ### Lib/py_compile.py -/

/-- `PyCompileError.__str__`, :62-63. -/
def py_compile_PyCompileError___str__ : Body := fun _ W self _ => getA W self "msg"
def py_compile_row : Prop :=
  GivesAttr py_compile_PyCompileError___str__ "msg" ∧
  Pins
theorem py_compile_row_proven : py_compile_row := ⟨gives_attr _, pins⟩

/-! ### Lib/re/_parser.py -/

/-- `State.groups`, :84-85. -/
def re_parser_State_groups : Body := fun _ W self _ => do let m ← getA W self "groupwidths"; let k ← W.len m; pure (.int k)
def re_parser_row : Prop :=
  LenOf re_parser_State_groups "groupwidths" ∧
  Pins ∧ ChainPins
theorem re_parser_row_proven : re_parser_row := ⟨len_of _, pins, chainPins⟩

/-! ### Lib/xml/etree/ElementPath.py -/

/-- `_SelectorContext.__init__`, :359-360. -/
def elementpath__SelectorContext___init__ : Body := fun _ W self args => do setA W self "root" (args.headD .none); pure .none
def elementpath_row : Prop :=
  (SetsAttr elementpath__SelectorContext___init__ "root" fun args => args.headD .none) ∧
  Pins
theorem elementpath_row_proven : elementpath_row := ⟨sets_attr _ _, pins⟩

/-! ### Lib/zoneinfo/_zoneinfo.py -/

/-- `ZoneInfo.key`, :106-107. -/
def zoneinfo_ZoneInfo_key : Body := fun _ W self _ => getA W self "_key"
def zoneinfo_row : Prop :=
  GivesAttr zoneinfo_ZoneInfo_key "_key" ∧
  Pins
theorem zoneinfo_row_proven : zoneinfo_row := ⟨gives_attr _, pins⟩
end PyLean.CoreLibs.Easy
