import PyLean.CoreLibs.Flp.Model

/-! The modules of an interpreter by their index: PyState_FindModule() and its relatives. Python/import.c:533-744, CPython 3.15.2, as it is written, without the assertions, which a release build leaves out. Objects are of a type O, module definitions of a type D; `none` is NULL. -/

namespace PyLean.CoreLibs.Imx
open PyLean.CoreLibs.Flp (T cs)

inductive Cls | systemError | indexError
  deriving DecidableEq
/-- An exception: one that a function here sets, or another one, such as a MemoryError of the list -/
inductive Exc (O : Type) | told (c : Cls) (t : T) | other (e : O)
  deriving DecidableEq
structure St (O D : Type) where
  exc : Option (Exc O)
  /-- MODULES_BY_INDEX(interp) -/
  modules : Option (List O)
  /-- LAST_MODULE_INDEX -/
  last : Int
  /-- def->m_base.m_index and def->m_base.m_copy of each definition -/
  index : D → Int
  copy : D → Option O
  /-- what PyErr_FormatUnraisable() got: the exception and the text -/
  unraisable : List (Option (Exc O) × T)
/-- What is outside -/
structure World (O D : Type) where
  /-- None -/
  nothing : O
  /-- def->m_slots is not NULL -/
  slots : D → Bool
  /-- the exception of PyList_New(0), of PyList_Append() to a list with so many items, of PyList_SetSlice(); `none` when it works -/
  newList : Option O
  append : Nat → Option O
  setSlice : Option O
  /-- PyModule_Check(o), PyModule_GetDef(o) -/
  isModule : O → Bool
  defOf : O → Option D
/-- The process can end: Py_FatalError() with the function that calls it, and for "module %p already added" the module -/
inductive Res (A O D : Type) | val (a : A) (s : St O D) | fatal (fn : T) (t : T) (o : Option O) (s : St O D)

section
variable {O D : Type} [DecidableEq O] [DecidableEq D] (W : World O D)
/-- _PyImport_GetNextModuleIndex() (:533-537) -/
def next_ (s : St O D) : Int × St O D := (s.last + 1, { s with last := s.last + 1 })
/-- _get_module_index_from_def() (:545-554) -/
def getIndex_ (d : D) (s : St O D) : Int := s.index d
/-- _set_module_index() (:556-575) -/
def setIndex_ (d : D) (i : Int) (s : St O D) : St O D :=
  if i = s.index d then s else if s.index d = 0 then { s with index := fun x => if x = d then i else s.index x } else { s with index := fun x => if x = d then i else s.index x }
/-- _modules_by_index_check() (:577-590) -/
def check_ (i : Int) (s : St O D) : Option T :=
  if i ≤ 0 then some (cs "invalid module index") else
  match s.modules with
  | none => some (cs "Interpreters module-list not accessible.")
  | some l => if i ≥ l.length then some (cs "Module index out of bounds.") else none
/-- _modules_by_index_get() (:592-600) -/
def get_ (i : Int) (s : St O D) : Option O :=
  if (check_ i s).isSome = true then none else
  match (s.modules.getD [])[i.toNat]? with
  | none => none
  | some res => if res = W.nothing then none else some res
/-- The loop of _modules_by_index_set() (:615-619), with the number of its steps: the list, and the exception that ends it -/
def fill_ : Nat → List O → Option O × List O
  | 0, l => (none, l)
  | n + 1, l => match W.append l.length with
    | some e => (some e, l)
    | none => fill_ n (l ++ [W.nothing])
/-- PyList_SetItem(l, i, o) (Objects/listobject.c:474-500) -/
def setItem_ (l : List O) (i : Int) (o : O) (s : St O D) : Int × St O D :=
  if i < 0 ∨ i ≥ l.length then (-1, { s with modules := some l, exc := some (.told .indexError (cs "list assignment index out of range")) })
  else (0, { s with modules := some (l.set i.toNat o) })
/-- _modules_by_index_set() (:602-622) -/
def set_ (i : Int) (m : O) (s : St O D) : Int × St O D :=
  let run (l : List O) : Int × St O D := match fill_ W (i + 1 - l.length).toNat l with
    | (some e, l) => (-1, { s with modules := some l, exc := some (.other e) })
    | (none, l) => setItem_ l i m s
  match s.modules with
  | none => (match W.newList with | some e => (-1, { s with exc := some (.other e) }) | none => run [])
  | some l => run l
/-- _modules_by_index_clear_one() (:624-633) -/
def clearOne_ (i : Int) (s : St O D) : Res Int O D := match check_ i s with
  | some err => .fatal (cs "_modules_by_index_clear_one") err none s
  | none => let r := setItem_ (s.modules.getD []) i W.nothing s; .val r.1 r.2
/-- PyState_FindModule() (:636-645) -/
def find_ (d : D) (s : St O D) : Option O × St O D := if W.slots d = true then (none, s) else (get_ W (getIndex_ d s) s, s)
/-- _PyState_AddModule() (:651-667) -/
def addOld_ (m : O) (d : Option D) (s : St O D) : Int × St O D := match d with
  | none => (-1, s)
  | some d => if W.slots d = true then (-1, { s with exc := some (.told .systemError (cs "PyState_AddModule called on module with slots")) }) else set_ W (getIndex_ d s) m s
/-- PyState_AddModule() (:669-697) -/
def add_ (m : O) (d : Option D) (s : St O D) : Res Int O D := match d with
  | none => .fatal (cs "PyState_AddModule") (cs "module definition is NULL") none s
  | some d =>
    if W.slots d = true then .val (-1) { s with exc := some (.told .systemError (cs "PyState_AddModule called on module with slots")) } else
    let i := getIndex_ d s
    if s.modules.isSome = true ∧ i < (s.modules.getD []).length ∧ (s.modules.getD [])[i.toNat]? = some m then .fatal (cs "PyState_AddModule") (cs "module %p already added") (some m) s
    else let r := set_ W i m s; .val r.1 r.2
/-- PyState_RemoveModule() (:699-711) -/
def remove_ (d : D) (s : St O D) : Res Int O D :=
  if W.slots d = true then .val (-1) { s with exc := some (.told .systemError (cs "PyState_RemoveModule called on module with slots")) } else clearOne_ W (getIndex_ d s) s
/-- The loop of _PyImport_ClearModulesByIndex() (:722-734): the saved copies -/
def copies_ : List O → (D → Option O) → D → Option O
  | [], c => c
  | m :: l, c => copies_ l (if W.isModule m = true then match W.defOf m with | some d => fun x => if x = d then none else c x | none => c else c)
/-- _PyImport_ClearModulesByIndex() (:714-744) -/
def clear_ (s : St O D) : St O D := match s.modules with
  | none => s
  | some l =>
    let s := { s with copy := copies_ W l s.copy }
    match W.setSlice with
    | some e => { s with exc := none, unraisable := s.unraisable ++ [(some (.other e), cs "Exception ignored while clearing interpreters module list")] }
    | none => { s with modules := some [] }
end
end PyLean.CoreLibs.Imx
