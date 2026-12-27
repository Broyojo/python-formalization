import PyLean.CoreLibs.Easy.Chain

/-! The small bodies of the abstract base classes, CPython 3.15.2. Each function is its body; the row of a file has one conjunct for each. -/

namespace PyLean.CoreLibs.Easy

open PyLean PyLean.CoreLibs.Cli

/-! ### Lib/_collections_abc.py -/

/-- `Hashable.__hash__`, :125-126. -/
def abc_Hashable___hash__ : Body := fun _ _ _ _ => pure (.int 0)
/-- `Awaitable.__await__`, :140-141. -/
def abc_Awaitable___await__ : Gen := genNone
/-- `Coroutine.send`, :157-161. -/
def abc_Coroutine_send : Body := fun _ _ _ _ => throw "StopIteration" []
/-- `AsyncIterable.__aiter__`, :201-202. -/
def abc_AsyncIterable___aiter__ : Body := fun _ _ _ _ => throw "TypeError" [.str "Can't instantiate abstract class AsyncIterator without an implementation for abstract method '__anext__'"]
/-- `AsyncIterator.__anext__`, :218-220. The body runs when the coroutine is awaited. -/
def abc_AsyncIterator___anext__ : Body := fun _ _ _ _ => throw "StopAsyncIteration" []
/-- `AsyncIterator.__aiter__`, :222-223. -/
def abc_AsyncIterator___aiter__ : Body := fun _ _ self _ => pure self
/-- `AsyncGenerator.__anext__`, :236-240. The body runs when the coroutine is awaited. -/
def abc_AsyncGenerator___anext__ : Body := fun _ W self _ => do let m ← getA W self "asend"; let c ← W.call m [.none]; W.await c
/-- `AsyncGenerator.asend`, :243-247. The body runs when the coroutine is awaited. -/
def abc_AsyncGenerator_asend : Body := fun _ _ _ _ => throw "StopAsyncIteration" []
/-- `Iterable.__iter__`, :288-290. -/
def abc_Iterable___iter__ : Gen := genNothing
/-- `Iterator.__next__`, :306-308. -/
def abc_Iterator___next__ : Body := fun _ _ _ _ => throw "StopIteration" []
/-- `Iterator.__iter__`, :310-311. -/
def abc_Iterator___iter__ : Body := fun _ _ self _ => pure self
/-- `Reversible.__reversed__`, :341-343. -/
def abc_Reversible___reversed__ : Gen := genNothing
/-- `Generator.__next__`, :356-360. -/
def abc_Generator___next__ : Body := fun _ W self _ => do let m ← getA W self "send"; W.call m [.none]
/-- `Generator.send`, :363-367. -/
def abc_Generator_send : Body := fun _ _ _ _ => throw "StopIteration" []
/-- `Sized.__len__`, :408-409. -/
def abc_Sized___len__ : Body := fun _ _ _ _ => pure (.int 0)
/-- `Container.__contains__`, :423-424. -/
def abc_Container___contains__ : Body := fun _ _ _ _ => pure (.bool false)
/-- `Buffer.__buffer__`, :451-452. -/
def abc_Buffer___buffer__ : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Callable.__call__`, :534-535. -/
def abc_Callable___call__ : Body := fun _ _ _ _ => pure (.bool false)
/-- `Set._from_iterable`, :598-604. -/
def abc_Set__from_iterable : Body := fun _ W self args => W.call self args
/-- `MutableSet.add`, :705-707. -/
def abc_MutableSet_add : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `MutableSet.discard`, :710-712. -/
def abc_MutableSet_discard : Body := fun _ _ _ _ => throw "NotImplementedError" []
/-- `Mapping.keys`, :807-809. -/
def abc_Mapping_keys : Body := fun _ _ self _ => alloc ⟨"KeysView", [("_mapping", .value self)], []⟩
/-- `Mapping.items`, :811-813. -/
def abc_Mapping_items : Body := fun _ _ self _ => alloc ⟨"ItemsView", [("_mapping", .value self)], []⟩
/-- `Mapping.values`, :815-817. -/
def abc_Mapping_values : Body := fun _ _ self _ => alloc ⟨"ValuesView", [("_mapping", .value self)], []⟩
/-- `MappingView.__init__`, :835-836. -/
def abc_MappingView___init__ : Body := fun _ W self args => do setA W self "_mapping" (args.headD .none); pure .none
/-- `MappingView.__len__`, :838-839. -/
def abc_MappingView___len__ : Body := fun _ W self _ => do let m ← getA W self "_mapping"; let k ← W.len m; pure (.int k)
/-- `KeysView.__iter__`, :858-859. -/
def abc_KeysView___iter__ : Gen := genFrom "_mapping"
/-- `MutableMapping.__delitem__`, :925-926. -/
def abc_MutableMapping___delitem__ : Body := fun _ _ _ _ => throw "KeyError" []
/-- `MutableSequence.__setitem__`, :1115-1116. -/
def abc_MutableSequence___setitem__ : Body := fun _ _ _ _ => throw "IndexError" []
/-- `MutableSequence.__delitem__`, :1119-1120. -/
def abc_MutableSequence___delitem__ : Body := fun _ _ _ _ => throw "IndexError" []
def abc_row : Prop :=
  Gives abc_Hashable___hash__ (.ok (.int 0)) ∧
  YieldsNone abc_Awaitable___await__ ∧
  Gives abc_Coroutine_send (.error ⟨"StopIteration", []⟩) ∧
  Gives abc_AsyncIterable___aiter__ (.error ⟨"TypeError", [.str "Can't instantiate abstract class AsyncIterator without an implementation for abstract method '__anext__'"]⟩) ∧
  Gives abc_AsyncIterator___anext__ (.error ⟨"StopAsyncIteration", []⟩) ∧
  GivesSelf abc_AsyncIterator___aiter__ ∧
  AwaitsAttr abc_AsyncGenerator___anext__ "asend" [.none] ∧
  Gives abc_AsyncGenerator_asend (.error ⟨"StopAsyncIteration", []⟩) ∧
  YieldsNothing abc_Iterable___iter__ ∧
  Gives abc_Iterator___next__ (.error ⟨"StopIteration", []⟩) ∧
  GivesSelf abc_Iterator___iter__ ∧
  YieldsNothing abc_Reversible___reversed__ ∧
  CallsAttr abc_Generator___next__ "send" [.none] ∧
  Gives abc_Generator_send (.error ⟨"StopIteration", []⟩) ∧
  Gives abc_Sized___len__ (.ok (.int 0)) ∧
  Gives abc_Container___contains__ (.ok (.bool false)) ∧
  Gives abc_Buffer___buffer__ (.error ⟨"NotImplementedError", []⟩) ∧
  Gives abc_Callable___call__ (.ok (.bool false)) ∧
  (∀ (ω : Type) (W : World ω) self args s, abc_Set__from_iterable ω W self args s = W.call self args s) ∧
  Gives abc_MutableSet_add (.error ⟨"NotImplementedError", []⟩) ∧
  Gives abc_MutableSet_discard (.error ⟨"NotImplementedError", []⟩) ∧
  (GivesNew abc_Mapping_keys fun self => ⟨"KeysView", [("_mapping", .value self)], []⟩) ∧
  (GivesNew abc_Mapping_items fun self => ⟨"ItemsView", [("_mapping", .value self)], []⟩) ∧
  (GivesNew abc_Mapping_values fun self => ⟨"ValuesView", [("_mapping", .value self)], []⟩) ∧
  (SetsAttr abc_MappingView___init__ "_mapping" fun args => args.headD .none) ∧
  LenOf abc_MappingView___len__ "_mapping" ∧
  YieldsFrom abc_KeysView___iter__ "_mapping" ∧
  Gives abc_MutableMapping___delitem__ (.error ⟨"KeyError", []⟩) ∧
  Gives abc_MutableSequence___setitem__ (.error ⟨"IndexError", []⟩) ∧
  Gives abc_MutableSequence___delitem__ (.error ⟨"IndexError", []⟩) ∧
  Pins ∧ ChainPins
theorem abc_row_proven : abc_row := ⟨gives_pure _, yields_none, gives_throw _ _, gives_throw _ _, gives_throw _ _, gives_self, awaits_attr _ _, gives_throw _ _, yields_nothing, gives_throw _ _, gives_self, yields_nothing, calls_attr _ _, gives_throw _ _, gives_pure _, gives_pure _, gives_throw _ _, gives_pure _, fun _ _ _ _ _ => rfl, gives_throw _ _, gives_throw _ _, gives_new (fun self => ⟨"KeysView", [("_mapping", .value self)], []⟩), gives_new (fun self => ⟨"ItemsView", [("_mapping", .value self)], []⟩), gives_new (fun self => ⟨"ValuesView", [("_mapping", .value self)], []⟩), sets_attr _ _, len_of _, yields_from _, gives_throw _ _, gives_throw _ _, gives_throw _ _, pins, chainPins⟩
end PyLean.CoreLibs.Easy
