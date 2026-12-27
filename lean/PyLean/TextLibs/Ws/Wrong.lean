import PyLean.TextLibs.Ws.Spec
import PyLean.TextLibs.Tb.FormatWrong

/-! Wrong functions that the statements of Spec.lean refute. -/

namespace PyLean.TextLibs.Ws

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Tb.Tp

def yl (v : V) : M St Unit := do let _ ← op "yield" [v]
def nah (n : Int) : Tp.Item := { it n with b := false }
def ten : List Tp.Item := (List.range 12).map fun (n : Nat) => nah n
def yes : List Tp.Item := (List.range 12).map fun (n : Nat) => it n
def live : List Tp.Item := [it 1, it 2, it 3, it 4, it 5, it 6, halt, halt, halt]
def tyErr : Tp.Item := { raise := some (.typeError "x") }

/-- Without `_remove`; the data dropped; None taken as data -/
theorem init_wrong : ¬Only (InitSteps tW) (fun a => do tW.setattr "data" a.1 (← tW.call "set()" [])) ∧
    ¬Only (InitSteps tW) (fun a => init tW a.1 none) ∧
    ¬Only (InitSteps tW) (fun a => init tW a.1 (some (a.2.getD (ob 3)))) :=
  ⟨wrong init_only tW, (ob 1, none), ten, wrong init_only tW, (ob 1, some (ob 2)), ten, wrong init_only tW, (ob 1, none), ten⟩
/-- Also for a dead WeakSet; nothing; the reference to the set discarded -/
theorem remover_wrong : ¬Only (RemoverSteps tW) (fun a => do let x ← tW.call "_()" [a.2]; void (tW.call "_.discard(_)" [x, a.1])) ∧
    ¬Only (RemoverSteps tW) (fun a => do void (tW.call "_()" [a.2])) ∧
    ¬Only (RemoverSteps tW) (fun a => remover tW a.2 a.2) :=
  ⟨wrong remover_only tW, (ob 1, ob 2), [{ it 1 with o := [0] }, it 2, it 3], wrong remover_only tW, (ob 1, ob 2), ten, wrong remover_only tW, (ob 1, ob 2), ten⟩
/-- None is given on; no copy; the references are given -/
theorem iter_wrong : ¬Only (IterSteps tW 9 yl) (fun a => do let it ← tW.call "iter(_)" [← tW.call "_.copy()" [← dat tW a]]; forX tW (fun _ r => do yl (← tW.call "_()" [r])) it 9 ()) ∧
    ¬Only (IterSteps tW 9 yl) (fun a => do let it ← tW.call "iter(_)" [← dat tW a]; forX tW (fun _ r => do let i ← tW.call "_()" [r]; if tW.isNone i = true then pure () else yl i) it 9 ()) ∧
    ¬Only (IterSteps tW 9 yl) (fun a => do let it ← tW.call "iter(_)" [← tW.call "_.copy()" [← dat tW a]]; forX tW (fun _ r => yl r) it 9 ()) :=
  ⟨wrong iter_only tW 9 yl, ob 1, [it 1, it 2, it 3, it 4, { it 5 with o := [0] }, halt, halt], wrong iter_only tW 9 yl, ob 1, live, wrong iter_only tW 9 yl, ob 1, live⟩
/-- 0; the length of the WeakSet; one less -/
theorem len_wrong : ¬Only (LenSteps tW) (fun _ => pure 0) ∧
    ¬Only (LenSteps tW) (fun a => tW.num "len(_)" [a]) ∧
    ¬Only (LenSteps tW) (fun a => do return (← len tW a) - 1) :=
  ⟨wrong len_only tW, ob 1, [it 1, { it 1 with i := 3 }], wrong len_only tW, ob 1, [it 1, { it 1 with i := 3 }], wrong len_only tW, ob 1, [it 1, { it 1 with i := 3 }]⟩
/-- TypeError goes out; True for every object; False -/
theorem contains_wrong : ¬Only (ContainsSteps tW) (fun a => do let r ← tW.call "ref(_)" [a.2]; tW.test "_ in _" [r, ← dat tW a.1]) ∧
    ¬Only (ContainsSteps tW) (fun _ => pure true) ∧
    ¬Only (ContainsSteps tW) (fun _ => pure false) :=
  ⟨wrong contains_only tW, (ob 1, ob 2), [tyErr], wrong contains_only tW, (ob 1, ob 2), [it 1, it 1, nah 1], wrong contains_only tW, (ob 1, ob 2), [it 1, it 1, it 1]⟩
/-- No state; the WeakSet for its list; the list not in a tuple -/
theorem reduce_wrong : ¬Only (ReduceSteps tW) (fun a => do let c ← tW.attr "__class__" a; return tW.tup [c, tW.tup [← tW.call "list(_)" [a]]]) ∧
    ¬Only (ReduceSteps tW) (fun a => do let c ← tW.attr "__class__" a; return tW.tup [c, tW.tup [a], ← tW.call "_.__getstate__()" [a]]) ∧
    ¬Only (ReduceSteps tW) (fun a => do let c ← tW.attr "__class__" a; let l ← tW.call "list(_)" [a]; return tW.tup [c, l, ← tW.call "_.__getstate__()" [a]]) :=
  ⟨wrong reduce_only tW, ob 1, ten, wrong reduce_only tW, ob 1, ten, wrong reduce_only tW, ob 1, ten⟩
/-- A reference without the callback; the item itself; nothing -/
theorem add_wrong : ¬Only (AddSteps tW) (fun a => drop tW "_.add(_)" a.1 a.2) ∧
    ¬Only (AddSteps tW) (fun a => do void (tW.call "_.add(_)" [← dat tW a.1, a.2])) ∧
    ¬Only (AddSteps tW) (fun _ => pure ()) :=
  ⟨wrong add_only tW, (ob 1, ob 2), ten, wrong add_only tW, (ob 1, ob 2), ten, wrong add_only tW, (ob 1, ob 2), ten⟩
/-- Nothing; a new set; the last item popped -/
theorem clear_wrong : ¬Only (ClearSteps tW) (fun _ => pure ()) ∧
    ¬Only (ClearSteps tW) (fun a => do tW.setattr "data" a (← tW.call "set()" [])) ∧
    ¬Only (ClearSteps tW) (fun a => do void (tW.call "_.pop()" [← dat tW a])) :=
  ⟨wrong clear_only tW, ob 1, ten, wrong clear_only tW, ob 1, ten, wrong clear_only tW, ob 1, ten⟩
/-- The same object; an empty one; a WeakSet of the references -/
theorem copy_wrong : ¬Only (CopySteps tW) (fun a => pure a) ∧
    ¬Only (CopySteps tW) (fun a => tW.call "_.__class__()" [a]) ∧
    ¬Only (CopySteps tW) (fun a => do tW.call "_.__class__(_)" [a, ← dat tW a]) :=
  ⟨wrong copy_only tW, ob 1, ten, wrong copy_only tW, ob 1, ten, wrong copy_only tW, ob 1, ten⟩
/-- A dead item is given; the KeyError of the set goes out; the reference is given -/
theorem pop_wrong : ¬Only (PopSteps tW 9) (fun a => do tW.call "_()" [← tW.call "_.pop()" [← dat tW a]]) ∧
    ¬Only (PopSteps tW 9) (fun a => do tW.call "_()" [← tW.call "_.pop()" [← dat tW a]]) ∧
    ¬Only (PopSteps tW 9) (fun a => do tW.call "_.pop()" [← dat tW a]) :=
  ⟨wrong pop_only tW 9, ob 1, [it 1, it 2, { it 3 with o := [0] }, it 4, it 5, it 6], wrong pop_only tW 9, ob 1, [it 1, { it 2 with raise := some (.named "KeyError" "x") }], wrong pop_only tW 9, ob 1, ten⟩
/-- `remove` and `discard`: the other of the two; the item itself; nothing -/
theorem drop_wrong (m : String) (h : m = "_.remove(_)" ∨ m = "_.discard(_)") : ¬Only (DropSteps tW m) (fun a => drop tW (if m = "_.remove(_)" then "_.discard(_)" else "_.remove(_)") a.1 a.2) ∧
    ¬Only (DropSteps tW m) (fun a => do void (tW.call m [← dat tW a.1, a.2])) ∧ ¬Only (DropSteps tW m) (fun _ => pure ()) := by
  rcases h with rfl | rfl
  · exact ⟨wrong drop_only tW "_.remove(_)", (ob 1, ob 2), ten, wrong drop_only tW "_.remove(_)", (ob 1, ob 2), ten, wrong drop_only tW "_.remove(_)", (ob 1, ob 2), ten⟩
  · exact ⟨wrong drop_only tW "_.discard(_)", (ob 1, ob 2), ten, wrong drop_only tW "_.discard(_)", (ob 1, ob 2), ten, wrong drop_only tW "_.discard(_)", (ob 1, ob 2), ten⟩
/-- Nothing; the items added to the other one; only the first item -/
theorem update_wrong : ¬Only (UpdateSteps tW 9) (fun _ => pure ()) ∧
    ¬Only (UpdateSteps tW 9) (fun a => do let it ← tW.call "iter(_)" [a.2]; forX tW (fun _ e => void (tW.call "_.add(_)" [a.2, e])) it 9 ()) ∧
    ¬Only (UpdateSteps tW 9) (fun a => do let it ← tW.call "iter(_)" [a.2]; match ← tW.next it with | some e => void (tW.call "_.add(_)" [a.1, e]) | none => pure ()) :=
  ⟨wrong update_only tW 9, (ob 1, ob 2), [it 1, it 2, it 3, it 4, it 5, halt], wrong update_only tW 9, (ob 1, ob 2), [it 1, it 2, it 3, it 4, it 5, halt], wrong update_only tW 9, (ob 1, ob 2), [it 1, it 2, it 3, it 4, it 5, halt]⟩
/-- The other is given; no update; the two exchanged -/
theorem ior_wrong : ¬Only (IorSteps tW) (fun a => do let _ ← ior tW a.1 a.2; return a.2) ∧
    ¬Only (IorSteps tW) (fun a => pure a.1) ∧
    ¬Only (IorSteps tW) (fun a => ior tW a.2 a.1) :=
  ⟨wrong ior_only tW, (ob 1, ob 2), ten, wrong ior_only tW, (ob 1, ob 2), ten, wrong ior_only tW, (ob 1, ob 2), ten⟩
/-- The WeakSet itself is changed; it is given; the other operation -/
theorem difference_wrong : ¬Only (ViaCopySteps tW "_.difference_update(_)") (fun a => do let _ ← tW.call "_.difference_update(_)" [a.1, a.2]; return a.1) ∧
    ¬Only (ViaCopySteps tW "_.difference_update(_)") (fun a => do let _ ← viaCopy tW "_.difference_update(_)" a.1 a.2; return a.1) ∧
    ¬Only (ViaCopySteps tW "_.difference_update(_)") (fun a => viaCopy tW "_.symmetric_difference_update(_)" a.1 a.2) :=
  ⟨wrong viaCopy_only tW "_.difference_update(_)", (ob 1, ob 2), ten, wrong viaCopy_only tW "_.difference_update(_)", (ob 1, ob 2), ten, wrong viaCopy_only tW "_.difference_update(_)", (ob 1, ob 2), ten⟩
/-- The WeakSet itself is changed; it is given; the other operation -/
theorem symm_wrong : ¬Only (ViaCopySteps tW "_.symmetric_difference_update(_)") (fun a => do let _ ← tW.call "_.symmetric_difference_update(_)" [a.1, a.2]; return a.1) ∧
    ¬Only (ViaCopySteps tW "_.symmetric_difference_update(_)") (fun a => do let _ ← viaCopy tW "_.symmetric_difference_update(_)" a.1 a.2; return a.1) ∧
    ¬Only (ViaCopySteps tW "_.symmetric_difference_update(_)") (fun a => viaCopy tW "_.difference_update(_)" a.1 a.2) :=
  ⟨wrong viaCopy_only tW "_.symmetric_difference_update(_)", (ob 1, ob 2), ten, wrong viaCopy_only tW "_.symmetric_difference_update(_)", (ob 1, ob 2), ten, wrong viaCopy_only tW "_.symmetric_difference_update(_)", (ob 1, ob 2), ten⟩
/-- Nothing; the two exchanged; the other operation -/
theorem differenceUpdate_wrong : ¬Only (ViaOpSteps tW "_.__isub__(_)") (fun _ => pure ()) ∧
    ¬Only (ViaOpSteps tW "_.__isub__(_)") (fun a => viaOp tW "_.__isub__(_)" a.2 a.1) ∧
    ¬Only (ViaOpSteps tW "_.__isub__(_)") (fun a => viaOp tW "_.__iand__(_)" a.1 a.2) :=
  ⟨wrong viaOp_only tW "_.__isub__(_)", (ob 1, ob 2), ten, wrong viaOp_only tW "_.__isub__(_)", (ob 1, ob 2), ten, wrong viaOp_only tW "_.__isub__(_)", (ob 1, ob 2), ten⟩
/-- Nothing; the two exchanged; the other operation -/
theorem interUpdate_wrong : ¬Only (ViaOpSteps tW "_.__iand__(_)") (fun _ => pure ()) ∧
    ¬Only (ViaOpSteps tW "_.__iand__(_)") (fun a => viaOp tW "_.__iand__(_)" a.2 a.1) ∧
    ¬Only (ViaOpSteps tW "_.__iand__(_)") (fun a => viaOp tW "_.__isub__(_)" a.1 a.2) :=
  ⟨wrong viaOp_only tW "_.__iand__(_)", (ob 1, ob 2), ten, wrong viaOp_only tW "_.__iand__(_)", (ob 1, ob 2), ten, wrong viaOp_only tW "_.__iand__(_)", (ob 1, ob 2), ten⟩
/-- Nothing; the two exchanged; the other operation -/
theorem symmUpdate_wrong : ¬Only (ViaOpSteps tW "_.__ixor__(_)") (fun _ => pure ()) ∧
    ¬Only (ViaOpSteps tW "_.__ixor__(_)") (fun a => viaOp tW "_.__ixor__(_)" a.2 a.1) ∧
    ¬Only (ViaOpSteps tW "_.__ixor__(_)") (fun a => viaOp tW "_.__isub__(_)" a.1 a.2) :=
  ⟨wrong viaOp_only tW "_.__ixor__(_)", (ob 1, ob 2), ten, wrong viaOp_only tW "_.__ixor__(_)", (ob 1, ob 2), ten, wrong viaOp_only tW "_.__ixor__(_)", (ob 1, ob 2), ten⟩
/-- No look at `self is other`; the data are cleared always; the other is given -/
theorem isub_wrong : ¬Only (OrClearSteps tW "_.difference_update(_)" genRefs false) (fun a => do let _ ← withRefs tW "_.difference_update(_)" genRefs [] a.1 a.2; return a.1) ∧
    ¬Only (OrClearSteps tW "_.difference_update(_)" genRefs false) (fun a => do let _ ← tW.call "_.clear()" [← dat tW a.1]; return a.1) ∧
    ¬Only (OrClearSteps tW "_.difference_update(_)" genRefs false) (fun a => do let _ ← orClear tW "_.difference_update(_)" genRefs false a.1 a.2; return a.2) :=
  ⟨wrong orClear_only tW "_.difference_update(_)" genRefs false, (ob 1, ob 1), ten, wrong orClear_only tW "_.difference_update(_)" genRefs false, (ob 1, ob 2), ten, wrong orClear_only tW "_.difference_update(_)" genRefs false, (ob 1, ob 2), ten⟩
/-- No look at `self is other`; the data are cleared always; the other is given -/
theorem ixor_wrong : ¬Only (OrClearSteps tW "_.symmetric_difference_update(_)" genRem true) (fun a => do let _ ← withRefs tW "_.symmetric_difference_update(_)" genRem [] a.1 a.2; return a.1) ∧
    ¬Only (OrClearSteps tW "_.symmetric_difference_update(_)" genRem true) (fun a => do let _ ← tW.call "_.clear()" [← dat tW a.1]; return a.1) ∧
    ¬Only (OrClearSteps tW "_.symmetric_difference_update(_)" genRem true) (fun a => do let _ ← orClear tW "_.symmetric_difference_update(_)" genRem true a.1 a.2; return a.2) :=
  ⟨wrong orClear_only tW "_.symmetric_difference_update(_)" genRem true, (ob 1, ob 1), ten, wrong orClear_only tW "_.symmetric_difference_update(_)" genRem true, (ob 1, ob 2), ten, wrong orClear_only tW "_.symmetric_difference_update(_)" genRem true, (ob 1, ob 2), ten⟩
/-- The two exchanged; all of the other; an empty one -/
theorem inter_wrong : ¬Only (InterSteps tW) (fun a => inter tW a.2 a.1) ∧
    ¬Only (InterSteps tW) (fun a => tW.call "_.__class__(_)" [a.1, a.2]) ∧
    ¬Only (InterSteps tW) (fun a => tW.call "_.__class__()" [a.1]) :=
  ⟨wrong inter_only tW, (ob 1, ob 2), ten, wrong inter_only tW, (ob 1, ob 2), ten, wrong inter_only tW, (ob 1, ob 2), ten⟩
/-- The other is given; the difference; nothing done -/
theorem iand_wrong : ¬Only (IandSteps tW) (fun a => do let _ ← iand tW a.1 a.2; return a.2) ∧
    ¬Only (IandSteps tW) (fun a => do let _ ← withRefs tW "_.difference_update(_)" genRefs [] a.1 a.2; return a.1) ∧
    ¬Only (IandSteps tW) (fun a => pure a.1) :=
  ⟨wrong iand_only tW, (ob 1, ob 2), ten, wrong iand_only tW, (ob 1, ob 2), ten, wrong iand_only tW, (ob 1, ob 2), ten⟩
/-- The other question; the two exchanged; the items instead of references -/
theorem issubset_wrong : ¬Only (SubsetSteps tW "_.issubset(_)") (fun a => withRefs tW "_.issuperset(_)" genRefs [] a.1 a.2) ∧
    ¬Only (SubsetSteps tW "_.issubset(_)") (fun a => withRefs tW "_.issubset(_)" genRefs [] a.2 a.1) ∧
    ¬Only (SubsetSteps tW "_.issubset(_)") (fun a => do tW.call "_.issubset(_)" [← dat tW a.1, a.2]) :=
  ⟨wrong subset_only tW "_.issubset(_)", (ob 1, ob 2), ten, wrong subset_only tW "_.issubset(_)", (ob 1, ob 2), ten, wrong subset_only tW "_.issubset(_)", (ob 1, ob 2), ten⟩
/-- The other question; the two exchanged; the items instead of references -/
theorem issuperset_wrong : ¬Only (SubsetSteps tW "_.issuperset(_)") (fun a => withRefs tW "_.issubset(_)" genRefs [] a.1 a.2) ∧
    ¬Only (SubsetSteps tW "_.issuperset(_)") (fun a => withRefs tW "_.issuperset(_)" genRefs [] a.2 a.1) ∧
    ¬Only (SubsetSteps tW "_.issuperset(_)") (fun a => do tW.call "_.issuperset(_)" [← dat tW a.1, a.2]) :=
  ⟨wrong subset_only tW "_.issuperset(_)", (ob 1, ob 2), ten, wrong subset_only tW "_.issuperset(_)", (ob 1, ob 2), ten, wrong subset_only tW "_.issuperset(_)", (ob 1, ob 2), ten⟩
/-- Not strict; the two exchanged; the items instead of references -/
theorem lt_wrong : ¬Only (OrderSteps tW "_ < _") (fun a => order tW "_ <= _" a.1 a.2) ∧
    ¬Only (OrderSteps tW "_ < _") (fun a => order tW "_ < _" a.2 a.1) ∧
    ¬Only (OrderSteps tW "_ < _") (fun a => do let d ← dat tW a.1; tW.call "_ < _" [d, ← tW.call "set(_)" [a.2]]) :=
  ⟨wrong order_only tW "_ < _", (ob 1, ob 2), ten, wrong order_only tW "_ < _", (ob 1, ob 2), ten, wrong order_only tW "_ < _", (ob 1, ob 2), ten⟩
/-- Not strict; the two exchanged; the items instead of references -/
theorem gt_wrong : ¬Only (OrderSteps tW "_ > _") (fun a => order tW "_ >= _" a.1 a.2) ∧
    ¬Only (OrderSteps tW "_ > _") (fun a => order tW "_ > _" a.2 a.1) ∧
    ¬Only (OrderSteps tW "_ > _") (fun a => do let d ← dat tW a.1; tW.call "_ > _" [d, ← tW.call "set(_)" [a.2]]) :=
  ⟨wrong order_only tW "_ > _", (ob 1, ob 2), ten, wrong order_only tW "_ > _", (ob 1, ob 2), ten, wrong order_only tW "_ > _", (ob 1, ob 2), ten⟩
/-- No look at the class; False for another class; NotImplemented always -/
theorem eq_wrong : ¬Only (EqSteps tW) (fun a => order tW "_ == _" a.1 a.2) ∧
    ¬Only (EqSteps tW) (fun a => do let t ← tW.test "isinstance(_, _.__class__)" [a.2, a.1]; if t = false then return tW.bool false else order tW "_ == _" a.1 a.2) ∧
    ¬Only (EqSteps tW) (fun _ => pure tW.notImplemented) :=
  ⟨wrong eq_only tW, (ob 1, ob 2), [nah 1], wrong eq_only tW, (ob 1, ob 2), [nah 1], wrong eq_only tW, (ob 1, ob 2), yes⟩
/-- The two exchanged; the first alone; the second alone -/
theorem union_wrong : ¬Only (UnionSteps tW) (fun a => union tW a.2 a.1) ∧
    ¬Only (UnionSteps tW) (fun a => copy tW a.1) ∧
    ¬Only (UnionSteps tW) (fun a => tW.call "_.__class__(_)" [a.1, a.2]) :=
  ⟨wrong union_only tW, (ob 1, ob 2), ten, wrong union_only tW, (ob 1, ob 2), ten, wrong union_only tW, (ob 1, ob 2), ten⟩
/-- Negated; True; the union -/
theorem disjoint_wrong : ¬Only (DisjointSteps tW) (fun a => do return !(← isdisjoint tW a.1 a.2)) ∧
    ¬Only (DisjointSteps tW) (fun _ => pure true) ∧
    ¬Only (DisjointSteps tW) (fun a => do let k ← tW.num "len(_)" [← tW.call "_.union(_)" [a.1, a.2]]; return k = 0) :=
  ⟨wrong disjoint_only tW, (ob 1, ob 2), [it 1, { it 1 with i := 1 }], wrong disjoint_only tW, (ob 1, ob 2), [it 1, { it 1 with i := 1 }], wrong disjoint_only tW, (ob 1, ob 2), [it 1, { it 1 with i := 1 }]⟩
/-- Of the WeakSet; of its list; an empty text -/
theorem repr_wrong : ¬Only (ReprSteps tW) (fun a => tW.call "repr(_)" [a]) ∧
    ¬Only (ReprSteps tW) (fun a => do tW.call "repr(_)" [← tW.call "list(_)" [a]]) ∧
    ¬Only (ReprSteps tW) (fun _ => pure (str [])) :=
  ⟨wrong repr_only tW, ob 1, ten, wrong repr_only tW, ob 1, ten, wrong repr_only tW, ob 1, ten⟩
/-- The items; nothing; twice -/
theorem refs_wrong : ¬Only (RefsSteps tW 9 yl) (fun a => forX tW (fun _ i => yl i) a 9 ()) ∧
    ¬Only (RefsSteps tW 9 yl) (fun _ => pure ()) ∧
    ¬Only (RefsSteps tW 9 yl) (fun a => refsGen tW 9 (fun v => do yl v; yl v) a) :=
  ⟨wrong refs_only tW 9 yl, ob 1, [it 1, it 2, it 3, it 4, halt, halt, halt], wrong refs_only tW 9 yl, ob 1, [it 1, it 2, it 3, it 4, halt, halt, halt], wrong refs_only tW 9 yl, ob 1, [it 1, it 2, it 3, it 4, halt, halt, halt]⟩
/-- Without the callback; nothing; twice -/
theorem refsRem_wrong : ¬Only (RefsRemSteps tW 9 yl) (fun a => refsGen tW 9 yl a.2) ∧
    ¬Only (RefsRemSteps tW 9 yl) (fun _ => pure ()) ∧
    ¬Only (RefsRemSteps tW 9 yl) (fun a => refsRemGen tW 9 (fun v => do yl v; yl v) a.1 a.2) :=
  ⟨wrong refsRem_only tW 9 yl, (ob 1, ob 2), [it 1, it 2, it 3, it 4, halt, halt, halt], wrong refsRem_only tW 9 yl, (ob 1, ob 2), [it 1, it 2, it 3, it 4, halt, halt, halt], wrong refsRem_only tW 9 yl, (ob 1, ob 2), [it 1, it 2, it 3, it 4, halt, halt, halt]⟩
/-- All items; nothing; those that are not in it -/
theorem in_wrong : ¬Only (InSteps tW 9 yl) (fun a => forX tW (fun _ i => yl i) a.2 9 ()) ∧
    ¬Only (InSteps tW 9 yl) (fun _ => pure ()) ∧
    ¬Only (InSteps tW 9 yl) (fun a => forX tW (fun _ i => do let t ← tW.test "_ in _" [i, a.1]; if t = true then pure () else yl i) a.2 9 ()) :=
  ⟨wrong in_only tW 9 yl, (ob 1, ob 2), [it 1, nah 2, halt, halt], wrong in_only tW 9 yl, (ob 1, ob 2), [it 1, nah 2, halt, halt], wrong in_only tW 9 yl, (ob 1, ob 2), [it 1, nah 2, halt, halt]⟩
/-- The other first; the first alone; the second alone -/
theorem unionGen_wrong : ¬Only (UnionGenSteps tW 9 yl) (fun a => unionGen tW 9 yl a.2 a.1) ∧
    ¬Only (UnionGenSteps tW 9 yl) (fun a => do let it ← tW.call "iter(_)" [a.1]; forX tW (fun _ e => yl e) it 9 ()) ∧
    ¬Only (UnionGenSteps tW 9 yl) (fun a => do let it ← tW.call "iter(_)" [a.2]; forX tW (fun _ e => yl e) it 9 ()) :=
  ⟨wrong unionGen_only tW 9 yl, (ob 1, ob 2), [it 1, it 2, it 3, halt, it 4, halt], wrong unionGen_only tW 9 yl, (ob 1, ob 2), [it 1, it 2, it 3, halt, it 4, halt], wrong unionGen_only tW 9 yl, (ob 1, ob 2), [it 1, it 2, it 3, halt, it 4, halt]⟩
end PyLean.TextLibs.Ws
