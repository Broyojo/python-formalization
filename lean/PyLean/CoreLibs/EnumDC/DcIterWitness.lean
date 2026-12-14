import PyLean.CoreLibs.EnumDC.DcIterDiff
import PyLean.CoreLibs.EnumDC.DcProcessProps

/-! Concrete runs of the dict loops of `fields()` (Lib/dataclasses.py:1480), `_process_class` (:1105, :1142, :1171) and
`_add_slots` (:1395, :1417) over the universe of `DcIterDiff.lean` (whose `dz_fields`/`dz_slots` difftests compare it
with CPython 3.15.2), with Python code run per item changing the dict being iterated. Each fixes one outcome that a
wrong implementation of the loop would get differently:
- a key added or removed by the code of one item makes the next step the `RuntimeError` "dictionary changed size during
  iteration" (a snapshot such as `list(fields.values())` finishes instead);
- storing an existing key again changes nothing (an implementation that refuses any write raises);
- deleting a key and adding it back keeps the size: the iterator walks the entries array, where the key now sits at the
  end, so it is visited again, and an insertion that finds the table full compacts it (`insertion_resize`), so the
  iterator's position skips the entry that moved into it; when the visits run past `len`, the step is the
  `RuntimeError` "dictionary keys changed during iteration" (a re-read of the current items, or a walk that ignores
  `len`, gives other results);
- the loop of :1395 stops at the first cell updated, so code of a later member never runs.
The matching Python runs are `dz_fields`/`dz_slots`/`dp_class` cases, and the `__class__`-property run of :1105. -/

namespace PyLean.CoreLibs.EnumDC

open PyLean

/-- A dataclass `C` whose fields (all `_FIELD`) are `names`, field `h` hooked, the `fields` dict built by inserting them
into `{}` (as :1123 builds it) and held as `C.__dict__['__dataclass_fields__']`. -/
def zSt (mode : String) (names : List String) (h : Nat) (fh : String) (fhk : Nat) : ZS :=
  let flds : Array ZF := (names.zipIdx.map fun (n, i) => ({ name := n.toList, ftype := 0, hooked := i == h } : ZF)).toArray
  { flds := flds, fdt := tOfItems zTxt (names.zipIdx.map fun (n, i) => (ZO.str n.toList, ZO.fld i)),
    cd := #[tOfItems id [("__dataclass_fields__".toList, ZO.fd)], {}], mode := mode, fh := fh, fhk := fhk }

/-- The names of the fields of an outcome, or the exception. -/
def zNames (r : EStateM.Result PyExc ZS (List ZO)) : Option (List String) × Option String :=
  match r with
  | .ok fs s => (some (fs.map fun f => match f with
      | .fld i => String.ofList (s.flds.getD i default).name
      | _ => "?"), none)
  | .error e _ => (none, some (e.className ++ ": " ++ e.message))

def zUnit (r : EStateM.Result PyExc ZS Unit) : Option String :=
  match r with
  | .ok () _ => none
  | .error e _ => some (e.className ++ ": " ++ e.message)

/-- The live source `valuesSrc` makes for the `fields` dict of a state. -/
def zSrc (s : ZS) : VSrc ZS ZO ZO := .dict (fun s' => zEnv.dictTab s' .fd) (dictIterOf s.fdt)

/-! ### `fields(C)`, :1480 (`_field_type` getter hooked) -/

/-- The first read pops the last field: the next step raises. -/
theorem dzFields_pop :
    zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c"] 0 "pop" 1)) =
      (none, some "RuntimeError: dictionary changed size during iteration") := by decide

/-- Re-storing a field under its own key on every read changes nothing. -/
theorem dzFields_set :
    zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c"] 0 "set" 0)) =
      (some ["a", "b", "c"], none) := by decide

/-- Five fields, `a` deleted and re-added at its first read: the re-insert finds the table full (usable 0 after five
inserts into 8 slots), the compaction moves `c` to position 1, where the iterator stands, so `b` is not visited; `a` is
visited again at the end. -/
theorem dzFields_delreResize :
    zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c", "d", "e"] 0 "delre" 1)) =
      (some ["a", "c", "d", "e", "a"], none) := by decide

/-- Three fields, the same: no resize, so the walk reaches `a` again after `len` visits. -/
theorem dzFields_delreKeys :
    zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c"] 0 "delre" 1)) =
      (none, some "RuntimeError: dictionary keys changed during iteration") := by decide

/-! ### `_process_class`, :1142 and :1171 (`_field_type` getter hooked) -/

def zPc : PcEnv ZS ZO where
  modIn _ := pure true
  modGet _ := pure .other
  newParams _ s := (.other, s)
  isField o := fun s => .ok false (if o == .w then zWHook s else s)
  delattr _ _ := pure ()
  typeFromAnn _ _ := pure .other
  getField _ _ _ _ := pure .other
  initFn _ _ _ _ _ _ fb _ := pure fb
  execCreate _ _ _ := pure []
  updateAbstract o := pure o
  newTuple _ s := (.other, s)
  annNames _ := []
  missing := .other
  falseO := .bool false
  fieldMark := .mark 0
  initVarMark := .mark 2
  replaceO := .other
  recReprO := .other
  frozenErrO := .other
  autoDocO := .other

theorem dzRealFields_pop :
    let s := zSt "fields" ["a", "b", "c"] 1 "pop" 1
    zNames (realFieldsS zEnv zPc (zSrc s).fuel (zSrc s) s) =
      (none, some "RuntimeError: dictionary changed size during iteration") := by decide

theorem dzRealFields_delreResize :
    let s := zSt "fields" ["a", "b", "c", "d", "e"] 0 "delre" 1
    zNames (realFieldsS zEnv zPc (zSrc s).fuel (zSrc s) s) = (some ["a", "c", "d", "e", "a"], none) := by decide

theorem dzAllInit_delreKeys :
    let s := zSt "fields" ["a", "b", "c"] 0 "delre" 1
    zNames (allInitFields zEnv (zAnnEnv []) zPc (zSrc s).fuel (zSrc s) s) =
      (none, some "RuntimeError: dictionary keys changed during iteration") := by decide

theorem dzAllInit_set :
    let s := zSt "fields" ["a", "b", "c"] 2 "set" 0
    zNames (allInitFields zEnv (zAnnEnv []) zPc (zSrc s).fuel (zSrc s) s) = (some ["a", "b", "c"], none) := by decide

/-! ### `_process_class`, :1105: `isinstance(value, Field)` runs a `__class__` property that writes the class -/

/-- A class namespace (class `1`) with these items, and the `__class__` hook of `w`. -/
def zClsSt (items : List (String × ZO)) (wh : String) (whk : Nat) : ZS :=
  { cd := #[{}, tOfItems id (items.map fun (k, v) => (k.toList, v))], wh := wh, whk := whk, cells := #[.cls 0] }

theorem dzStray_add :
    let s := zClsSt [("x", .other), ("w", .w), ("y", .other)] "add" 1
    zUnit (strayLoop zEnv zSlotsEnv zPc [] (.cls 1) (dictFuel (zSlotsEnv.clsIter s (.cls 1)))
      (zSlotsEnv.clsIter s (.cls 1)) s) = some "RuntimeError: dictionary changed size during iteration" := by decide

theorem dzStray_set :
    let s := zClsSt [("x", .other), ("w", .w), ("y", .other)] "set" 1
    zUnit (strayLoop zEnv zSlotsEnv zPc [] (.cls 1) (dictFuel (zSlotsEnv.clsIter s (.cls 1)))
      (zSlotsEnv.clsIter s (.cls 1)) s) = none := by decide

/-- The last item adds a key: the loop's next step still sees it (the size check comes before the end test). -/
theorem dzStray_addLast :
    let s := zClsSt [("x", .other), ("w", .w)] "add" 1
    zUnit (strayLoop zEnv zSlotsEnv zPc [] (.cls 1) (dictFuel (zSlotsEnv.clsIter s (.cls 1)))
      (zSlotsEnv.clsIter s (.cls 1)) s) = some "RuntimeError: dictionary changed size during iteration" := by decide

/-! ### `_add_slots`, :1395 (`w.__wrapped__` hooked) and :1417 (`name` getter hooked) -/

def zCell (r : EStateM.Result PyExc ZS Unit) : Option String × List ZO :=
  match r with
  | .ok () s => (none, s.cells.toList)
  | .error e s => (some (e.className ++ ": " ++ e.message), s.cells.toList)

def zCellRun (s : ZS) : EStateM.Result PyExc ZS Unit :=
  cellLoop zEnv zSlotsEnv (.cls 0) (.cls 1) (dictFuel (zSlotsEnv.clsIter s (.cls 1))) (zSlotsEnv.clsIter s (.cls 1)) s

/-- `hasattr(w, '__wrapped__')` adds `zz` to the new class: the next step raises, the later cell not updated. -/
theorem dzCell_add :
    zCell (zCellRun (zClsSt [("w", .w), ("sm", .fn ["__class__".toList] (some 0))] "add" 1)) =
      (some "RuntimeError: dictionary changed size during iteration", [.cls 0]) := by decide

/-- Re-storing `w`: the walk goes on to `sm`, whose cell it updates. -/
theorem dzCell_set :
    zCell (zCellRun (zClsSt [("w", .w), ("sm", .fn ["__class__".toList] (some 0))] "set" 1)) =
      (none, [.cls 1]) := by decide

/-- The cell of `sm` is updated first: the loop stops, `w` never read. -/
theorem dzCell_breakFirst :
    zCell (zCellRun (zClsSt [("sm", .fn ["__class__".toList] (some 0)), ("w", .w)] "add" 1)) =
      (none, [.cls 1]) := by decide

def zFtRun (s : ZS) : Option String :=
  zUnit (fieldTypeLoop zEnv zSlotsEnv (s.flds.toList.map fun f => (f.name, ZO.other)) (zSrc s).fuel (zSrc s) s)

theorem dzFieldType_pop : zFtRun (zSt "slots" ["a", "b", "c"] 0 "pop" 1) =
    some "RuntimeError: dictionary changed size during iteration" := by decide +kernel

theorem dzFieldType_add : zFtRun (zSt "slots" ["a", "b", "c"] 2 "add" 1) =
    some "RuntimeError: dictionary changed size during iteration" := by decide +kernel

theorem dzFieldType_delreKeys : zFtRun (zSt "slots" ["a", "b", "c"] 0 "delre" 1) =
    some "RuntimeError: dictionary keys changed during iteration" := by decide +kernel

theorem dzFieldType_set : zFtRun (zSt "slots" ["a", "b", "c"] 0 "set" 0) = none := by decide +kernel

/-! ### The `try` of :1418-1421 (`name` getter of field `b` hooked)

The outcome of the loop and the number of `type` stores on `b`. Each run rejects a wrong `try`:
- the getter raises `KeyError`: swallowed, `b` skipped (rejects "propagate every exception of `f.name`", the model
  before this fix);
- it raises an instance of a `KeyError` subclass: swallowed too (rejects an exact-class test);
- it raises `TypeError`: goes out (rejects "swallow everything");
- it returns a name whose `__hash__` raises a `KeyError` subclass: swallowed (rejects a `try` holding only the
  `name` lookup), one whose `__hash__` raises `ValueError`: goes out; an `int` name is missing: skipped;
- the getter returns the name: `b.type` is stored once (rejects "never store"). -/

def zFtRunT (s : ZS) : Option String × Nat :=
  match fieldTypeLoop zEnv zSlotsEnv (s.flds.toList.map fun f => (f.name, ZO.other)) (zSrc s).fuel (zSrc s) s with
  | .ok () s' => (none, s'.tset)
  | .error e s' => (some (e.className ++ ": " ++ e.message), s'.tset)

theorem dzFieldType_rKE : zFtRunT (zSt "slots" ["a", "b", "c"] 1 "rKE" 1) = (none, 0) := by decide +kernel
theorem dzFieldType_rKEs : zFtRunT (zSt "slots" ["a", "b", "c"] 1 "rKEs" 1) = (none, 0) := by decide +kernel
theorem dzFieldType_rTE : zFtRunT (zSt "slots" ["a", "b", "c"] 1 "rTE" 1) = (some "TypeError: n", 0) := by decide +kernel
theorem dzFieldType_hKEs : zFtRunT (zSt "slots" ["a", "b", "c"] 1 "hKEs" 1) = (none, 0) := by decide +kernel
theorem dzFieldType_hVE : zFtRunT (zSt "slots" ["a", "b", "c"] 1 "hVE" 1) = (some "ValueError: h", 0) := by decide +kernel
theorem dzFieldType_int : zFtRunT (zSt "slots" ["a", "b", "c"] 1 "int" 1) = (none, 0) := by decide +kernel
theorem dzFieldType_store : zFtRunT (zSt "slots" ["a", "b", "c"] 1 "" 1) = (none, 1) := by decide +kernel

/-- The rows' concrete runs, for the registry. -/
def FieldsWitness : Prop :=
  zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c"] 0 "pop" 1)) =
      (none, some "RuntimeError: dictionary changed size during iteration") ∧
  zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c"] 0 "set" 0)) = (some ["a", "b", "c"], none) ∧
  zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c", "d", "e"] 0 "delre" 1)) =
      (some ["a", "c", "d", "e", "a"], none) ∧
  zNames (dcFields zEnv (.mark 0) (.cls 0) (zSt "fields" ["a", "b", "c"] 0 "delre" 1)) =
      (none, some "RuntimeError: dictionary keys changed during iteration")

theorem fieldsWitness_proven : FieldsWitness :=
  ⟨dzFields_pop, dzFields_set, dzFields_delreResize, dzFields_delreKeys⟩

def ProcessClassWitness : Prop :=
  (let s := zSt "fields" ["a", "b", "c"] 1 "pop" 1
   zNames (realFieldsS zEnv zPc (zSrc s).fuel (zSrc s) s) =
      (none, some "RuntimeError: dictionary changed size during iteration")) ∧
  (let s := zSt "fields" ["a", "b", "c", "d", "e"] 0 "delre" 1
   zNames (realFieldsS zEnv zPc (zSrc s).fuel (zSrc s) s) = (some ["a", "c", "d", "e", "a"], none)) ∧
  (let s := zSt "fields" ["a", "b", "c"] 0 "delre" 1
   zNames (allInitFields zEnv (zAnnEnv []) zPc (zSrc s).fuel (zSrc s) s) =
      (none, some "RuntimeError: dictionary keys changed during iteration")) ∧
  (let s := zSt "fields" ["a", "b", "c"] 2 "set" 0
   zNames (allInitFields zEnv (zAnnEnv []) zPc (zSrc s).fuel (zSrc s) s) = (some ["a", "b", "c"], none)) ∧
  (let s := zClsSt [("x", .other), ("w", .w), ("y", .other)] "add" 1
   zUnit (strayLoop zEnv zSlotsEnv zPc [] (.cls 1) (dictFuel (zSlotsEnv.clsIter s (.cls 1)))
      (zSlotsEnv.clsIter s (.cls 1)) s) = some "RuntimeError: dictionary changed size during iteration") ∧
  (let s := zClsSt [("x", .other), ("w", .w), ("y", .other)] "set" 1
   zUnit (strayLoop zEnv zSlotsEnv zPc [] (.cls 1) (dictFuel (zSlotsEnv.clsIter s (.cls 1)))
      (zSlotsEnv.clsIter s (.cls 1)) s) = none) ∧
  (let s := zClsSt [("x", .other), ("w", .w)] "add" 1
   zUnit (strayLoop zEnv zSlotsEnv zPc [] (.cls 1) (dictFuel (zSlotsEnv.clsIter s (.cls 1)))
      (zSlotsEnv.clsIter s (.cls 1)) s) = some "RuntimeError: dictionary changed size during iteration")

theorem processClassWitness_proven : ProcessClassWitness :=
  ⟨dzRealFields_pop, dzRealFields_delreResize, dzAllInit_delreKeys, dzAllInit_set, dzStray_add, dzStray_set,
   dzStray_addLast⟩

def AddSlotsWitness : Prop :=
  zCell (zCellRun (zClsSt [("w", .w), ("sm", .fn ["__class__".toList] (some 0))] "add" 1)) =
      (some "RuntimeError: dictionary changed size during iteration", [.cls 0]) ∧
  zCell (zCellRun (zClsSt [("w", .w), ("sm", .fn ["__class__".toList] (some 0))] "set" 1)) = (none, [.cls 1]) ∧
  zCell (zCellRun (zClsSt [("sm", .fn ["__class__".toList] (some 0)), ("w", .w)] "add" 1)) = (none, [.cls 1]) ∧
  zFtRun (zSt "slots" ["a", "b", "c"] 0 "pop" 1) = some "RuntimeError: dictionary changed size during iteration" ∧
  zFtRun (zSt "slots" ["a", "b", "c"] 2 "add" 1) = some "RuntimeError: dictionary changed size during iteration" ∧
  zFtRun (zSt "slots" ["a", "b", "c"] 0 "delre" 1) = some "RuntimeError: dictionary keys changed during iteration" ∧
  zFtRun (zSt "slots" ["a", "b", "c"] 0 "set" 0) = none ∧
  zFtRunT (zSt "slots" ["a", "b", "c"] 1 "rKE" 1) = (none, 0) ∧
  zFtRunT (zSt "slots" ["a", "b", "c"] 1 "rKEs" 1) = (none, 0) ∧
  zFtRunT (zSt "slots" ["a", "b", "c"] 1 "rTE" 1) = (some "TypeError: n", 0) ∧
  zFtRunT (zSt "slots" ["a", "b", "c"] 1 "hKEs" 1) = (none, 0) ∧
  zFtRunT (zSt "slots" ["a", "b", "c"] 1 "hVE" 1) = (some "ValueError: h", 0) ∧
  zFtRunT (zSt "slots" ["a", "b", "c"] 1 "int" 1) = (none, 0) ∧
  zFtRunT (zSt "slots" ["a", "b", "c"] 1 "" 1) = (none, 1)

theorem addSlotsWitness_proven : AddSlotsWitness :=
  ⟨dzCell_add, dzCell_set, dzCell_breakFirst, dzFieldType_pop, dzFieldType_add, dzFieldType_delreKeys,
   dzFieldType_set, dzFieldType_rKE, dzFieldType_rKEs, dzFieldType_rTE, dzFieldType_hKEs, dzFieldType_hVE,
   dzFieldType_int, dzFieldType_store⟩

/-! ### The rows: the mirror for every environment, and the concrete runs -/

def FieldsRow : Prop := FieldsExactAll ∧ FieldsWitness
theorem fieldsRow_proven : FieldsRow := ⟨fieldsExactAll_proven, fieldsWitness_proven⟩

/-- The `_process_class` row: its whole-body mirror, with `valuesSrc` (`ValuesSrcExact`) and the dict iterator's step
(`DictStep`) that its loops run, and the concrete runs. -/
def ProcessClassRow : Prop :=
  ProcessClassExactAll ∧ (∀ (σ O : Type), @ValuesSrcExact σ O) ∧ DictStep ∧ ProcessClassWitness
theorem processClassRow_proven : ProcessClassRow :=
  ⟨processClassExactAll_proven, fun σ O => @valuesSrcExact_proven σ O, dictStep_proven, processClassWitness_proven⟩

/-- The `_add_slots` row, likewise self-contained: its loops run `valuesSrc` (:1417) and the dict iterator (:1395,
:1417). -/
def AddSlotsRow : Prop := AddSlotsExactAll ∧ (∀ (σ O : Type), @ValuesSrcExact σ O) ∧ DictStep ∧ AddSlotsWitness
theorem addSlotsRow_proven : AddSlotsRow :=
  ⟨addSlotsExactAll_proven, fun σ O => @valuesSrcExact_proven σ O, dictStep_proven, addSlotsWitness_proven⟩

end PyLean.CoreLibs.EnumDC
