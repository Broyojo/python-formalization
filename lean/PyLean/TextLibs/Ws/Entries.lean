import PyLean.Registry
import PyLean.TextLibs.Ws.Wrong

/-! Registry entries of Lib/_weakrefset.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
namespace Ws

def Basics : Prop := ∀ (U O : Type) (W : World U O), (Only (InitSteps W) fun a => init W a.1 a.2) ∧ (Only (RemoverSteps W) fun a => remover W a.1 a.2) ∧ Only (LenSteps W) (len W) ∧
  (Only (ContainsSteps W) fun a => contains W a.1 a.2) ∧ Only (ReduceSteps W) (reduce W) ∧ (Only (AddSteps W) fun a => add W a.1 a.2) ∧ Only (ClearSteps W) (clear W) ∧ Only (CopySteps W) (copy W) ∧
  (Only (DropSteps W "_.remove(_)") fun a => drop W "_.remove(_)" a.1 a.2) ∧ (Only (DropSteps W "_.discard(_)") fun a => drop W "_.discard(_)" a.1 a.2) ∧
  (∀ n, Only (UpdateSteps W n) fun a => update W n a.1 a.2) ∧ Only (ReprSteps W) (repr W)
theorem basics_proven : Basics := fun _ _ W => ⟨init_only W, remover_only W, len_only W, contains_only W, reduce_only W, add_only W, clear_only W, copy_only W, drop_only W _, drop_only W _, update_only W, repr_only W⟩
def Guards : Prop := ∀ (U O : Type) (W : World U O), (∀ n yld, Only (IterSteps W n yld) (iter W n yld)) ∧ (∀ n, Only (PopSteps W n) (pop W n)) ∧ Alive W
theorem guards_proven : Guards := fun _ _ W => ⟨iter_only W, pop_only W, alive_proven W⟩
def Changes : Prop := ∀ (U O : Type) (W : World U O), (Only (IorSteps W) fun a => ior W a.1 a.2) ∧
  (∀ m ∈ ["_.difference_update(_)", "_.symmetric_difference_update(_)"], Only (ViaCopySteps W m) fun a => viaCopy W m a.1 a.2) ∧
  (∀ m ∈ ["_.__isub__(_)", "_.__iand__(_)", "_.__ixor__(_)"], Only (ViaOpSteps W m) fun a => viaOp W m a.1 a.2) ∧
  (Only (OrClearSteps W "_.difference_update(_)" genRefs false) fun a => orClear W "_.difference_update(_)" genRefs false a.1 a.2) ∧
  (Only (OrClearSteps W "_.symmetric_difference_update(_)" genRem true) fun a => orClear W "_.symmetric_difference_update(_)" genRem true a.1 a.2) ∧ (Only (IandSteps W) fun a => iand W a.1 a.2) ∧
  (∀ n yld, Only (RefsSteps W n yld) (refsGen W n yld)) ∧ ∀ n yld, Only (RefsRemSteps W n yld) fun a => refsRemGen W n yld a.1 a.2
theorem changes_proven : Changes := fun _ _ W => ⟨ior_only W, fun m _ => viaCopy_only W m, fun m _ => viaOp_only W m, orClear_only W _ _ _, orClear_only W _ _ _, iand_only W, refs_only W, refsRem_only W⟩
def Compares : Prop := ∀ (U O : Type) (W : World U O), (∀ m ∈ ["_.issubset(_)", "_.issuperset(_)"], Only (SubsetSteps W m) fun a => withRefs W m genRefs [] a.1 a.2) ∧
  (∀ m ∈ ["_ < _", "_ > _"], Only (OrderSteps W m) fun a => order W m a.1 a.2) ∧ (Only (EqSteps W) fun a => eq W a.1 a.2) ∧ (Only (InterSteps W) fun a => inter W a.1 a.2) ∧ (Only (UnionSteps W) fun a => union W a.1 a.2) ∧
  (Only (DisjointSteps W) fun a => isdisjoint W a.1 a.2) ∧ (∀ n yld, Only (RefsSteps W n yld) (refsGen W n yld)) ∧ (∀ n yld, Only (InSteps W n yld) fun a => inGen W n yld a.1 a.2) ∧
  ∀ n yld, Only (UnionGenSteps W n yld) fun a => unionGen W n yld a.1 a.2
theorem compares_proven : Compares := fun _ _ W => ⟨fun m _ => subset_only W m, fun m _ => order_only W m, eq_only W, inter_only W, union_only W, disjoint_only W, refs_only W, in_only W, unionGen_only W⟩
end Ws

def wsScope : String := "TextLibs/Ws/Body.lean, Spec.lean, in the world of TextLibs/Tb/World.lean. Everything outside a body is any world: the attributes of self, the set self.data and its methods, ref, and what a reference gives are steps that can give any object, raise any exception and change everything, so an item can die between any two steps. A step is named by the text of the call and has its arguments in order. Another method that is called is such a step, and what it does is in its own entry. Only says that the body fulfils the statement and that no function with another outcome does. If a step raises, that is the outcome, and nothing follows, unless the statement says more. There is no memory model: when an item dies, and that the callback is then called, is not in the statement. Limits: what the builtin set does with a generator that it is given is its own; close and throw of the generators; MemoryError and RecursionError in the body itself; __context__ of what is raised; signals. Each loop has a bound on its passes, beyond which the statement says nothing. Wrong.lean refutes at least three other functions for each. Difftest difftest/textlibs_weakset.py runs the real methods with fakes that write each step to a log, and the generator expressions as cases of their own. "

def wsEntries : List Entry := [
  { id := "ws-basics", pyFile := "Lib/_weakrefset.py", pyFns := ["WeakSet.__init__", "WeakSet.__len__", "WeakSet.__contains__", "WeakSet.__reduce__", "WeakSet.add", "WeakSet.clear", "WeakSet.copy", "WeakSet.remove", "WeakSet.discard", "WeakSet.update", "WeakSet.__repr__"]
    statement := "__init__ stores a new set in data and in _remove a function that has a weak reference to self, and then, unless data is None or not given, calls self.update(data). That function, called with a reference, does nothing if self is dead and else discards the reference from self.data. __len__ is the length of data. __contains__ is False if ref(item) raises TypeError, and else whether data has the reference; another exception goes out. __reduce__ gives (self.__class__, (list(self),), self.__getstate__()). add adds ref(item, self._remove) to data. clear clears data. copy calls the class of self with self. remove and discard call the method of data with ref(item), whose TypeError goes out. update calls self.add for each item of other, before the next is asked for. __repr__ is the repr of data."
    source := "Lib/_weakrefset.py:12-22, 32-52, 64-72, 144-145", status := .proven
    prop := ``Ws.Basics, thm := some ``Ws.basics_proven
    notes := wsScope },
  { id := "ws-guards", pyFile := "Lib/_weakrefset.py", pyFns := ["WeakSet.__iter__", "WeakSet.pop"]
    statement := "__iter__ goes through a copy of data and asks each reference for its item when the one before has been taken; it gives the item on unless it is None. pop takes references from data until one gives an item that is not None, and gives that item; a KeyError when data is asked is KeyError 'pop from empty WeakSet'. So pop never gives None, which stands for a dead item, whatever happens between the steps; and __iter__ never gives None on: two consumers that do the same with every other object see the same."
    source := "Lib/_weakrefset.py:24-30, 54-62", status := .proven
    prop := ``Ws.Guards, thm := some ``Ws.guards_proven
    notes := wsScope ++ "Alive is the law; it does not mention the loops." },
  { id := "ws-changes", pyFile := "Lib/_weakrefset.py", pyFns := ["WeakSet.__ior__", "WeakSet.difference", "WeakSet.symmetric_difference", "WeakSet.difference_update", "WeakSet.intersection_update", "WeakSet.symmetric_difference_update", "WeakSet.__isub__", "WeakSet.__iand__", "WeakSet.__ixor__"]
    statement := "__ior__ calls self.update(other) and gives self. difference and symmetric_difference make self.copy(), call difference_update or symmetric_difference_update of it with other, and give it. difference_update, intersection_update and symmetric_difference_update call __isub__, __iand__ and __ixor__ and give None. __isub__ and __ixor__ clear data if other is self; else, like __iand__ always, they call difference_update, symmetric_difference_update or intersection_update of data with a generator over other, whose iterator is asked for before the call. All three give self. The generator gives ref(item) for each item, in __ixor__ ref(item, self._remove), with _remove read each time; each item is asked for when the reference before has been taken."
    source := "Lib/_weakrefset.py:74-91, 97-101, 122-135", status := .proven
    prop := ``Ws.Changes, thm := some ``Ws.changes_proven
    notes := wsScope },
  { id := "ws-compares", pyFile := "Lib/_weakrefset.py", pyFns := ["WeakSet.issubset", "WeakSet.issuperset", "WeakSet.__lt__", "WeakSet.__gt__", "WeakSet.__eq__", "WeakSet.intersection", "WeakSet.union", "WeakSet.isdisjoint"]
    statement := "issubset and issuperset give what the method of data gives for a generator of ref(item) for the items of other. __lt__ and __gt__ give data < and data > set(map(ref, other)). __eq__ gives NotImplemented if other is no instance of the class of self, else data == set(map(ref, other)). intersection calls the class of self with a generator of those items of other that are in self, each asked for when the one before has been taken; union calls it with a generator of all items of self and then all of other, whose iterator is asked for when self has ended. isdisjoint is whether the length of self.intersection(other) is 0."
    source := "Lib/_weakrefset.py:93-95, 103-120, 137-142", status := .proven
    prop := ``Ws.Compares, thm := some ``Ws.compares_proven
    notes := wsScope }
]
end PyLean.TextLibs
