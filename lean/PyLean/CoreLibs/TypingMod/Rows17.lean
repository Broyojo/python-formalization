import PyLean.CoreLibs.TypingMod.Rows16

/-! What the registry names for Lib/typing.py, seventeenth part: what the cache does to the order of the type parameters. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)

/-- `X[a]` and then `X[b]` through `_tp_cache`, for a special alias X and an empty cache: the outcome of the second. -/
def second (E : Env) (s : Sga) (a b : Ob) : R Ob :=
  let f := fun (_ : Nat) x => s.getitem E x
  let r := tpInner (hashErr E) oeq f [] 0 a
  (tpInner (hashErr E) oeq f r.2.1 r.2.2 b).1
/-- An earlier subscript has no effect on what `X[b][args]` is. -/
def CacheOrder : Prop := ∀ (E : Env) (s : Sga) (a b x y args : Ob), second E s a b = .ok x → s.getitem E b = .ok y → subscript E x args = subscript E y args
/-- `List[Union[List[T], S]]` and then `List[Union[S, List[T]]][int, str]`: the two unions are equal, so the second alias is the first one, whose first parameter is T. -/
theorem cacheOrder_refuted : ¬ CacheOrder := fun h => by
  have := h E0 ⟨listT, 1, "List", false, []⟩ (.union [lT, sT]) (.union [sT, lT]) (.gen .plain listT [.union [lT, sT]] (some "List") false) (.gen .plain listT [.union [sT, lT]] (some "List") false) (.tup [intT, strT]) (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel
end PyLean.CoreLibs.TypingMod
