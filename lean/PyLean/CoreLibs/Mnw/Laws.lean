import PyLean.CoreLibs.Mnw.Model

/-! What the functions of Mnw give (Objects/moduleobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Mnw
open PyLean.CoreLibs.Flp (Exc T cs)

variable {O S : Type} [DecidableEq O]
/-- An exception ends it; else it goes on. -/
def after {α β : Type} (r : Except (Exc O) α × St O S) (k : α → St O S → Res O S β) : Res O S β := match r with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok a, s) => k a s
def chain {α β : Type} (r : Res O S α) (k : α → St O S → Res O S β) : Res O S β := match r with
  | (.error e, s) => (.error e, s)
  | (.ok a, s) => k a s
/-- A SystemError with this text, or on -/
def barring {β : Type} (t : Option T) (s : St O S) (k : Res O S β) : Res O S β := match t with
  | some t => (.error (.plain (.msg "SystemError" t)), s)
  | none => k
/-- A step that is there only under a condition -/
def ifSo (P : Prop) [Decidable P] (f : Op O S Unit) (s : St O S) : Except (Exc O) Unit × St O S := if P then f s else (.ok (), s)
/-- The first text whose condition holds -/
def firstOf : List (Bool × T) → Option T
  | [] => none
  | (b, t) :: l => if b then some t else firstOf l

/-- The slots that were read, the last one first. The value of a slot is that of its last one. -/
abbrev Items := List (Nat × Nat)
def value (l : Items) (id default : Nat) : Nat := (l.lookup id).getD default
/-- The seven slots that stand for a member of PyModuleDef: number, member, whether the value is that of the definition -/
def members : List (Nat × String × (Def → Nat → Bool)) := [(100, "m_name", fun d v => d.name = v), (101, "m_doc", fun d v => d.doc = v), (102, "m_size", fun d v => d.size = ssize v), (103, "m_methods", fun d v => d.methods = v),
  (104, "m_traverse", fun d v => d.traverse = v), (105, "m_clear", fun d v => d.clear = v), (106, "m_free", fun d v => d.free = v)]
def module (name : T) (t : T) : T := cs "module " ++ name ++ t
section
variable (W : World O S)
/-- Why a slot is refused, when these came before it -/
def objection (name : T) (original : Option Nat) (l : Items) (id v : Nat) : Option T := match original with
  | none => if id = 85 ∧ value l 85 0 ≠ 0 then some (module name (cs " has multiple Py_mod_exec slots")) else none
  | some p => if id = 110 ∧ v ≠ p then some (module name (cs ": arbitrary Py_mod_token not allowed with PyModuleDef")) else match members.lookup id with
    | some (member, same) => if same (W.defs p) v = true then none else some (module name (cs ": " ++ cs (Slt.names.getD id "") ++ cs " conflicts with PyModuleDef." ++ cs member))
    | none => none
/-- All slots are read in order, up to the first exception. -/
def walked (name : T) (original : Option Nat) : List (Op O S (Nat × Nat)) → Items → St O S → Res O S Items
  | [], l, s => (.ok l, s)
  | f :: fs, l, s => after (f s) fun i s => after (ifSo (i.1 = 109) (W.abi i.2 name) s) fun _ s => barring (objection W name original l i.1 i.2) s (walked name original fs (i :: l) s)
/-- The members: those of the definition, or those that the slots give, NULL and 0 for a slot that is not there -/
def like (original : Option Nat) (l : Items) : Def := match original with
  | some p => W.defs p
  | none => { name := value l 100 0, doc := value l 101 0, size := ssize (value l 102 0), methods := value l 103 0, slots := 0, traverse := value l 104 0, clear := value l 105 0, free := value l 106 0 }
def has (l : Items) (id : Nat) : Bool := l.any (·.1 = id)
/-- Why no module is made of these slots -/
def refusal (name : T) (original : Option Nat) (l : Items) : Option T := firstOf [
  (decide (original = none) && !has l 109, module name (cs " does not define Py_mod_abi, which is mandatory for modules defined from slots only.")),
  (decide ((like W original l).size < 0), module name (cs ": m_size may not be negative for multi-phase initialization"))]
/-- The value of Py_mod_multiple_interpreters is not enough for this interpreter. -/
def Foreign (k : Nat) : Prop := W.isMain = false ∧ (k = 0 ∨ k ≠ 2 ∧ W.ownGil = true)
instance (k : Nat) : Decidable (Foreign W k) := inferInstanceAs (Decidable (_ ∧ _))
/-- What a create function gives -/
def Created (name : T) (r : (Option O × Option (Exc O)) × St O S) : Res O S O := match r with
  | ((some m, none), s) => (.ok m, s)
  | ((none, some e), s) => (.error (.plain e), s)
  | ((none, none), s) => (.error (.plain (.msg "SystemError" (cs "creation of module " ++ name ++ cs " failed without setting an exception"))), s)
  | ((some _, some e), s) => (.error (.caused (.msg "SystemError" (cs "creation of module " ++ name ++ cs " raised unreported exception")) e), s)
/-- Why an object that is no module does not go with these slots -/
def misfit (name : T) (original : Option Nat) (l : Items) : Option T := let d := like W original l; firstOf [
  (decide (0 < d.size) || d.traverse != 0 || d.clear != 0 || d.free != 0, module name (cs " is not a module object, but requests module state")),
  (has l 85, module name (cs " specifies execution slots, but did not create a ModuleType instance")),
  (value l 110 0 != 0, module name (cs " specifies a token, but did not create a ModuleType instance"))]
/-- What the module keeps -/
def keeps (original : Option Nat) (l : Items) (r : Mod O) : Mod O :=
  let d := like W original l
  { r with state := none, size := d.size, traverse := d.traverse, clear := d.clear, free := d.free, exec := if original = none then value l 85 0 else 0, token := original.getD (value l 110 0), tokenIsDef := original.isSome || r.tokenIsDef }
/-- The functions and the doc of a table, when they are there -/
def dressed (m : O) (add : Nat → Op O S Unit) (d : Def) (s : St O S) (k : St O S → Res O S O) : Res O S O :=
  after (ifSo (d.methods ≠ 0) (add d.methods) s) fun _ s => after (ifSo (d.doc ≠ 0) (W.setDoc m d.doc) s) fun _ s => k s
end

structure Fns where
  defInit : ∀ {O S : Type}, Nat → St O S → Nat × St O S
  dictWatcher : ∀ {O S : Type} [DecidableEq O], World O S → Bool → O → Option O → St O S → Int × St O S
  initWatcher : ∀ {O S : Type}, Nat → St O S → Int × St O S
  trackModule : ∀ {O S : Type} [DecidableEq O], O → St O S → St O S
  newNotrack : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Res O S O
  newModule : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Res O S O
  newObject : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Res O S O
  new : ∀ {O S : Type} [DecidableEq O], World O S → Nat → St O S → Res O S O
  copyMembers : ∀ {O S : Type} [DecidableEq O], O → Def → St O S → St O S
  createInitialized : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Int → St O S → Res O S O
  create2 : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Int → St O S → Res O S O
  fromSlots : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → Int → Option Nat → St O S → Res O S O
  fromDef : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → Int → St O S → Res O S O
  fromArray : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → St O S → Res O S O
  dealloc : ∀ {O S : Type} [DecidableEq O], World O S → Int → O → St O S → St O S
  traverse : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Int × St O S
def fns : Fns where
  defInit := defInit_
  dictWatcher W := dictWatcher_ W
  initWatcher := initWatcher_
  trackModule := trackModule_
  newNotrack W := newNotrack_ W
  newModule W := newModule_ W
  newObject W := newObject_ W
  new W := new_ W
  copyMembers := copyMembers_
  createInitialized W := createInitialized_ W
  create2 W := create2_ W
  fromSlots W := fromSlots_ W
  fromDef W := fromDef_ W
  fromArray W := fromArray_ W
  dealloc W := dealloc_ W
  traverse W := traverse_ W

/-- The state that m_free and m_traverse may ask for is there: none is wanted, or there is one. -/
def Ready (r : Mod O) (f : Nat) : Prop := f ≠ 0 ∧ ¬(0 < r.size ∧ r.state = none)
instance (r : Mod O) (f : Nat) : Decidable (Ready r f) := inferInstanceAs (Decidable (_ ∧ _))
/-- m is made from the slots of the source as module_from_slots_and_spec() does it. -/
def FromSlots (F : Fns) (W : World O S) (src : Src) (spec : O) (version : Int) (original : Option Nat) (s : St O S) : Res O S O :=
  after (W.getName spec s) fun nameobj s => match W.asUTF8 nameobj with
    | .error e => (.error (.plain e), s)
    | .ok name => after (W.checkApi name version s) fun _ s =>
      chain (walked W name original (W.steps src name) [] s) fun l s =>
      barring (refusal W name original l) s <|
      after (ifSo (Foreign W (value l 86 1)) (W.subinterp name) s) fun _ s =>
      chain (if value l 84 0 = 0 then F.newObject W nameobj s else Created name (W.create (value l 84 0) spec (original.getD 0) s)) fun m s =>
      barring (if W.isModule m = true then none else misfit W name original l) s <|
      dressed W m (W.addMethods m nameobj) (like W original l) (if W.isModule m = true then s.on m (keeps W original l) else s) fun s => (.ok m, s)

structure Law (F : Fns) : Prop where
  defInit : ∀ {O S : Type} d (s : St O S), ((s.heads d).index ≠ 0 → F.defInit d s = (d, s)) ∧
    ((s.heads d).index = 0 → ∃ h, F.defInit d s = (d, { s with heads := h, last := s.last + 1 }) ∧ h d = { index := s.last + 1, refs := if (s.heads d).refs < 2 ^ 31 then 1 else (s.heads d).refs, typed := true } ∧ ∀ x, x ≠ d → h x = s.heads x)
  dictWatcher : ∀ {O S : Type} [DecidableEq O] (W : World O S) modified dict new s, ((modified = true ∧ ∃ v, new = some v ∧ W.isLazy v = true) → ∃ g, F.dictWatcher W modified dict new s = (0, { s with version := g }) ∧ g dict = 0 ∧ ∀ x, x ≠ dict → g x = s.version x) ∧
    (¬(modified = true ∧ ∃ v, new = some v ∧ W.isLazy v = true) → F.dictWatcher W modified dict new s = (0, s))
  initWatcher : ∀ {O S : Type} f (s : St O S), ∃ l, F.initWatcher f s = (0, { s with watchers := l }) ∧ l.length = s.watchers.length ∧ (2 < s.watchers.length → l[2]? = some f) ∧ ∀ i, i ≠ 2 → l[i]? = s.watchers[i]?
  trackModule : ∀ {O S : Type} [DecidableEq O] m (s : St O S), ∃ g h, F.trackModule m s = { s with tag := g, tracked := h } ∧ h m = true ∧ (∀ x, x ≠ m → h x = s.tracked x) ∧
    ∀ x k, (g x).testBit k = true ↔ (s.tag x).testBit k = true ∨ (k = 2 ∧ (s.mods m).dict = some x)
  newNotrack : ∀ {O S : Type} [DecidableEq O] (W : World O S) mt s, F.newNotrack W mt s = after (W.alloc mt s) fun m s => after (W.newDict (s.on m fun r => { dict := r.dict })) fun d s => (.ok m, s.on m fun r => { r with dict := some d })
  newModule : ∀ {O S : Type} [DecidableEq O] (W : World O S) mt s, F.newModule W mt s = chain (F.newNotrack W mt s) fun m s => (.ok m, F.trackModule m s)
  newObject : ∀ {O S : Type} [DecidableEq O] (W : World O S) name s, F.newObject W name s = chain (F.newNotrack W W.moduleType s) fun m s => after (W.initDict m ((s.mods m).dict.getD m) name s) fun _ s => (.ok m, F.trackModule m s)
  new : ∀ {O S : Type} [DecidableEq O] (W : World O S) name s, F.new W name s = after (W.fromString name s) fun n s => F.newObject W n s
  copyMembers : ∀ {O S : Type} [DecidableEq O] m d (s : St O S), F.copyMembers m d s = s.on m fun r => { r with free := d.free, clear := d.clear, traverse := d.traverse, size := d.size }
  createInitialized : ∀ {O S : Type} [DecidableEq O] (W : World O S) p version s, F.createInitialized W p version s =
    after (W.checkApi (W.text (W.defs p).name) version (F.defInit p s).2) fun _ s =>
    barring (if (W.defs p).slots = 0 then none else some (module (W.text (W.defs p).name) (cs ": PyModule_Create is incompatible with m_slots"))) s <|
    chain (F.new W (W.resolve (W.defs p).name s).1 (W.resolve (W.defs p).name s).2) fun m s =>
    if 0 < (W.defs p).size ∧ W.enough (W.defs p).size = false then (.error (.plain (.msg "MemoryError" [])), s) else
    dressed W m (W.addFunctions m) (W.defs p) (if 0 < (W.defs p).size then s.on m fun r => { r with state := some (List.replicate (W.defs p).size.toNat 0) } else s) fun s =>
    (.ok m, s.on m fun r => { r with token := p, tokenIsDef := true, size := (W.defs p).size, traverse := (W.defs p).traverse, clear := (W.defs p).clear, free := (W.defs p).free })
  create2 : ∀ {O S : Type} [DecidableEq O] (W : World O S) p version s, (W.initialized = true → F.create2 W p version s = F.createInitialized W p version s) ∧
    (W.initialized = false → F.create2 W p version s = (.error (.plain (.msg "SystemError" (cs "Python import machinery not initialized"))), s))
  fromSlots : ∀ {O S : Type} [DecidableEq O] (W : World O S) spec version s, (∀ a, a ≠ 0 → F.fromSlots W a spec version none s = FromSlots F W (.array a) spec version none s) ∧ ∀ p, F.fromSlots W 0 spec version (some p) s = FromSlots F W (.legacy p) spec version (some p) s
  fromDef : ∀ {O S : Type} [DecidableEq O] (W : World O S) p spec version s, F.fromDef W p spec version s = FromSlots F W (.legacy p) spec version (some p) (F.defInit p s).2
  fromArray : ∀ {O S : Type} [DecidableEq O] (W : World O S) a spec s, (a = 0 → F.fromArray W a spec s = (.error (.plain (.msg "SystemError" (cs "PyModule_FromSlotsAndSpec called with NULL slots"))), s)) ∧ (a ≠ 0 → F.fromArray W a spec s = FromSlots F W (.array a) spec 1013 none s)
  dealloc : ∀ {O S : Type} [DecidableEq O] (W : World O S) verbose m s,
    let s1 : St O S := { s with tracked := fun x => if x = m then false else s.tracked x }
    ∃ s2, (∀ n, verbose ≠ 0 → (s.mods m).name = some n → s2 = W.destroy n s1) ∧ (verbose = 0 ∨ (s.mods m).name = none → s2 = s1) ∧
      (Ready ((W.clearWeak m s2).mods m) ((W.clearWeak m s2).mods m).free → F.dealloc W verbose m s = W.freeFn ((W.clearWeak m s2).mods m).free m (W.clearWeak m s2)) ∧
      (¬Ready ((W.clearWeak m s2).mods m) ((W.clearWeak m s2).mods m).free → F.dealloc W verbose m s = W.clearWeak m s2)
  traverse : ∀ {O S : Type} [DecidableEq O] (W : World O S) m s, ∃ r s1, (Ready (s.mods m) (s.mods m).traverse → W.traverse (s.mods m).traverse m s = (r, s1)) ∧ (¬Ready (s.mods m) (s.mods m).traverse → r = 0 ∧ s1 = s) ∧
    (r ≠ 0 → F.traverse W m s = (r, s1)) ∧ (r = 0 → (∀ d, (s1.mods m).dict = some d → F.traverse W m s = W.visit d s1) ∧ ((s1.mods m).dict = none → F.traverse W m s = (0, s1)))
end PyLean.CoreLibs.Mnw
