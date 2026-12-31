import PyLean.CoreLibs.Mdf.Model
import PyLean.CoreLibs.Slt.Tables

/-! How a module is made: Objects/moduleobject.c:81-144, 171-258, 323-688, 1139-1165, 1530-1546, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Mnw

open PyLean.CoreLibs.Flp (Exc T cs)
export PyLean.CoreLibs.Mdf (Err int)

/-- PyModuleObject, with a pointer to memory or to a C function as a number, 0 for NULL. state is what stands at md_state, `none` for NULL; dict and name are objects. -/
structure Mod (O : Type) where
  dict : Option O := none
  state : Option (List Nat) := none
  size : Int := 0
  traverse : Nat := 0
  clear : Nat := 0
  free : Nat := 0
  exec : Nat := 0
  token : Nat := 0
  tokenIsDef : Bool := false
  name : Option O := none
  weak : Nat := 0
  deriving DecidableEq
/-- PyModuleDef without its head: the pointers and m_size -/
structure Def where
  name : Nat := 0
  doc : Nat := 0
  size : Int := 0
  methods : Nat := 0
  slots : Nat := 0
  traverse : Nat := 0
  clear : Nat := 0
  free : Nat := 0
  deriving DecidableEq
/-- The head of a definition: m_index, ob_refcnt with its 32 bits, whether the type is `moduledef` -/
structure Head where
  index : Int
  refs : Nat
  typed : Bool
  deriving DecidableEq
/-- tag: the watchers of a dict, one bit each; version: dk_version of its keys; last: LAST_MODULE_INDEX; watchers: the callbacks of the interpreter -/
structure St (O S : Type) where
  mods : O → Mod O
  heads : Nat → Head
  last : Int
  tag : O → Nat
  version : O → Nat
  tracked : O → Bool
  watchers : List Nat
  out : S
abbrev Res (O S α : Type) := Except (Err O) α × St O S
/-- A call of the outside: each can raise and can change the state. -/
abbrev Op (O S α : Type) := St O S → Except (Exc O) α × St O S
/-- Where the slots come from: the argument slots, or m_slots of a definition -/
inductive Src | array (p : Nat) | legacy (d : Nat)

structure World (O S : Type) where
  isModule : O → Bool
  /-- the type object `module` -/
  moduleType : O
  defs : Nat → Def
  /-- the interpreter has sys.modules; is it the main one; has it its own GIL -/
  initialized : Bool
  isMain : Bool
  ownGil : Bool
  /-- a string in memory as %s gives it, and as PyUnicode_FromString() makes a str of it -/
  text : Nat → T
  fromString : Nat → Op O S O
  /-- spec.name -/
  getName : O → Op O S O
  /-- PyUnicode_AsUTF8() as C reads it, up to the first NUL -/
  asUTF8 : O → Except (Exc O) T
  /-- check_api_version(name, version) (entry mobjdef-version) -/
  checkApi : T → Int → Op O S Unit
  /-- what _PySlotIterator_Next() gives with this name, call by call: a number and 64 bits, or an exception (entry slotiter-next) -/
  steps : Src → T → List (Op O S (Nat × Nat))
  /-- PyABIInfo_Check(info, name) (entry modsupport-abi) -/
  abi : Nat → T → Op O S Unit
  /-- _PyImport_CheckSubinterpIncompatibleExtensionAllowed(name) -/
  subinterp : T → Op O S Unit
  /-- the call of a Py_mod_create function with spec and the definition: the object that it returns, and the exception that is set then -/
  create : Nat → O → Nat → St O S → (Option O × Option (Exc O)) × St O S
  /-- _PyImport_ResolveNameWithPackageContext(name): the string that it returns -/
  resolve : Nat → St O S → Nat × St O S
  /-- _PyType_AllocNoTrack(type, 0), PyDict_New() -/
  alloc : O → Op O S O
  newDict : Op O S O
  /-- module_init_dict(m, dict, name, NULL) (entry mobj-object) -/
  initDict : O → O → O → Op O S Unit
  /-- whether PyMem_Malloc() has this many bytes -/
  enough : Int → Bool
  /-- _add_methods_to_object(m, name, table), PyModule_AddFunctions(m, table) (entry mobjdef-functions), PyModule_SetDocString(m, doc) (entry mobj-object) -/
  addMethods : O → O → Nat → Op O S Unit
  addFunctions : O → Nat → Op O S Unit
  setDoc : O → Nat → Op O S Unit
  /-- PyLazyImport_CheckExact() -/
  isLazy : O → Bool
  /-- the call of a visitproc, of m_traverse, of m_free; PySys_FormatStderr("# destroy %U\n", name); FT_CLEAR_WEAKREFS() -/
  visit : O → St O S → Int × St O S
  traverse : Nat → O → St O S → Int × St O S
  freeFn : Nat → O → St O S → St O S
  destroy : O → St O S → St O S
  clearWeak : O → St O S → St O S

variable {O S : Type} [DecidableEq O]
def lift {α : Type} (r : Except (Exc O) α × St O S) : Res O S α := match r with | (.error e, s) => (.error (.plain e), s) | (.ok a, s) => (.ok a, s)
def system {α : Type} (t : T) (s : St O S) : Res O S α := (.error (.plain (.msg "SystemError" t)), s)
def St.on (s : St O S) (m : O) (g : Mod O → Mod O) : St O S := { s with mods := fun x => if x = m then g (s.mods m) else s.mods x }
def noMemory : Err O := .plain (.msg "MemoryError" [])
/-- MODULE_WATCHER_ID (Include/internal/pycore_dict.h:299) and the address of module_dict_watcher -/
def watcherId : Nat := 2

/-- Py_SET_REFCNT(def, 1) (Include/refcount.h:126-136, 154-175): an immortal object keeps its count, as one that PyModuleDef_HEAD_INIT begins. -/
def setRefs_ (n : Nat) : Nat := if n ≥ 2 ^ 31 then n else 1
/-- PyModuleDef_Init() (:81-144), with _PyImport_GetNextModuleIndex() (Python/import.c:533-537); the answer is the pointer. -/
def defInit_ (d : Nat) (s : St O S) : Nat × St O S :=
  if (s.heads d).index = 0 then (d, { s with heads := fun x => if x = d then ⟨s.last + 1, setRefs_ (s.heads d).refs, true⟩ else s.heads x, last := s.last + 1 }) else (d, s)
/-- module_dict_watcher() (:200-216): event is PyDict_EVENT_MODIFIED or not. -/
def dictWatcher_ (W : World O S) (modified : Bool) (dict : O) (new : Option O) (s : St O S) : Int × St O S :=
  if modified = true ∧ (match new with | none => false | some v => W.isLazy v) = true then (0, { s with version := fun x => if x = dict then 0 else s.version x }) else (0, s)
/-- _PyModule_InitModuleDictWatcher() (:218-225); f is the address of module_dict_watcher(). -/
def initWatcher_ (f : Nat) (s : St O S) : Int × St O S := (0, { s with watchers := s.watchers.set watcherId f })
/-- track_module() (:227-234). The two calls in front do nothing in a build with the GIL (Objects/dictobject.c:1812-1830, Objects/object.c:2803-2813). -/
def trackModule_ (m : O) (s : St O S) : St O S :=
  let s : St O S := match (s.mods m).dict with | some d => { s with tag := fun x => if x = d then s.tag d ||| 1 <<< watcherId else s.tag x } | none => s
  { s with tracked := fun x => if x = m then true else s.tracked x }

section
variable (W : World O S)
/-- new_module_notrack() (:171-198) -/
def newNotrack_ (mt : O) (s : St O S) : Res O S O := match W.alloc mt s with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok m, s) =>
    let s := s.on m fun r => { r with state := none, weak := 0, name := none, tokenIsDef := false, size := 0, traverse := 0, clear := 0, free := 0, exec := 0, token := 0 }
    match W.newDict s with
    | (.error e, s) => (.error (.plain e), s)
    | (.ok d, s) => (.ok m, s.on m fun r => { r with dict := some d })
/-- new_module() (:236-244) -/
def newModule_ (mt : O) (s : St O S) : Res O S O := match newNotrack_ W mt s with
  | (.error e, s) => (.error e, s)
  | (.ok m, s) => (.ok m, trackModule_ m s)
/-- PyModule_NewObject() (:246-261) -/
def newObject_ (name : O) (s : St O S) : Res O S O := match newNotrack_ W W.moduleType s with
  | (.error e, s) => (.error e, s)
  | (.ok m, s) => match W.initDict m ((s.mods m).dict.getD m) name s with
    | (.error e, s) => (.error (.plain e), s)
    | (.ok (), s) => (.ok m, trackModule_ m s)
/-- PyModule_New() (:263-274) -/
def new_ (name : Nat) (s : St O S) : Res O S O := match W.fromString name s with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok n, s) => newObject_ W n s
end
/-- module_copy_members_from_deflike() (:334-343) -/
def copyMembers_ (m : O) (d : Def) (s : St O S) : St O S := s.on m fun r => { r with size := d.size, traverse := d.traverse, clear := d.clear, free := d.free }

section
variable (W : World O S)
/-- _PyModule_CreateInitialized() (:345-398) from the state on (:370-398) -/
def fill_ (m : O) (p : Nat) (s : St O S) : Res O S O :=
  let d := W.defs p
  match (if d.methods ≠ 0 then W.addFunctions m d.methods s else (.ok (), s)) with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok (), s) => match (if d.doc ≠ 0 then W.setDoc m d.doc s else (.ok (), s)) with
    | (.error e, s) => (.error (.plain e), s)
    | (.ok (), s) => (.ok m, copyMembers_ m d (s.on m fun r => { r with token := p, tokenIsDef := true }))
def createInitialized_ (p : Nat) (version : Int) (s : St O S) : Res O S O :=
  let s := (defInit_ p s).2
  let d := W.defs p
  match W.checkApi (W.text d.name) version s with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok (), s) =>
    if d.slots ≠ 0 then system (cs "module " ++ W.text d.name ++ cs ": PyModule_Create is incompatible with m_slots") s else
    match W.resolve d.name s with
    | (name, s) => match new_ W name s with
      | (.error e, s) => (.error e, s)
      | (.ok m, s) =>
        if d.size > 0 then
          if W.enough d.size = false then (.error noMemory, s) else fill_ W m p (s.on m fun r => { r with state := some (List.replicate d.size.toNat 0) })
        else fill_ W m p s
/-- PyModule_Create2() (:323-332) -/
def create2_ (p : Nat) (version : Int) (s : St O S) : Res O S O :=
  if W.initialized = false then system (cs "Python import machinery not initialized") s else createInitialized_ W p version s

/-- The variables of module_from_slots_and_spec() that its loop sets (:409-419); seen: the slots that the iterator has seen -/
structure Vars where
  create : Nat := 0
  multiple : Nat := 1
  requiresGil : Bool := true
  token : Nat := 0
  exec : Nat := 0
  like : Def
  seen : List Nat := []
/-- The number as a Py_ssize_t -/
def ssize (v : Nat) : Int := if v < 2 ^ 63 then v else v - 2 ^ 64
/-- DEF_SLOT_CASE (:494-522): the error text for a member that is not the one of the definition -/
def conflict_ (name : T) (original : Option Nat) (same : Def → Bool) (id : Nat) (member : String) : Option T := match original with
  | none => none
  | some p => if same (W.defs p) = false then some (cs "module " ++ name ++ cs ": " ++ cs (Slt.names.getD id "") ++ cs " conflicts with PyModuleDef." ++ cs member) else none
def setMember_ (c : Option T) (l : Def) (k : Def → Def) : Except T Def := match c with | some t => .error t | none => .ok (k l)
/-- The switch in the loop (:450-523): the text of a SystemError, or the variables afterwards. The check of Py_mod_abi stands in the loop. -/
def slot_ (name : T) (original : Option Nat) (id v : Nat) (l : Vars) : Except T Vars :=
  match id with
  | 84 => .ok { l with create := v }
  | 85 => if original = none then
      if l.exec ≠ 0 then .error (cs "module " ++ name ++ cs " has multiple Py_mod_exec slots") else .ok { l with exec := v }
    else .ok l
  | 86 => .ok { l with multiple := v }
  | 87 => .ok { l with requiresGil := decide (v ≠ 1) }
  | 110 => if original ≠ none ∧ original ≠ some v then .error (cs "module " ++ name ++ cs ": arbitrary Py_mod_token not allowed with PyModuleDef") else .ok { l with token := v }
  | 100 => (setMember_ (conflict_ W name original (fun d => d.name = v) 100 "m_name") l.like fun d => { d with name := v }).map fun d => { l with like := d }
  | 101 => (setMember_ (conflict_ W name original (fun d => d.doc = v) 101 "m_doc") l.like fun d => { d with doc := v }).map fun d => { l with like := d }
  | 102 => (setMember_ (conflict_ W name original (fun d => d.size = ssize v) 102 "m_size") l.like fun d => { d with size := ssize v }).map fun d => { l with like := d }
  | 103 => (setMember_ (conflict_ W name original (fun d => d.methods = v) 103 "m_methods") l.like fun d => { d with methods := v }).map fun d => { l with like := d }
  | 104 => (setMember_ (conflict_ W name original (fun d => d.traverse = v) 104 "m_traverse") l.like fun d => { d with traverse := v }).map fun d => { l with like := d }
  | 105 => (setMember_ (conflict_ W name original (fun d => d.clear = v) 105 "m_clear") l.like fun d => { d with clear := v }).map fun d => { l with like := d }
  | 106 => (setMember_ (conflict_ W name original (fun d => d.free = v) 106 "m_free") l.like fun d => { d with free := v }).map fun d => { l with like := d }
  | _ => .ok l
/-- The loop (:449-523) -/
def read_ (name : T) (original : Option Nat) : List (Op O S (Nat × Nat)) → Vars → St O S → Res O S Vars
  | [], l, s => (.ok l, s)
  | f :: fs, l, s => match f s with
    | (.error e, s) => (.error (.plain e), s)
    | (.ok (id, v), s) =>
      let l := { l with seen := id :: l.seen }
      match (if id = 109 then W.abi v name s else (.ok (), s)) with
      | (.error e, s) => (.error (.plain e), s)
      | (.ok (), s) => match slot_ W name original id v l with
        | .error t => system t s
        | .ok l => read_ name original fs l s
/-- The creation (:571-600) -/
def make_ (name : T) (nameobj spec : O) (create p : Nat) (s : St O S) : Res O S O :=
  if create ≠ 0 then match W.create create spec p s with
    | ((none, none), s) => system (cs "creation of module " ++ name ++ cs " failed without setting an exception") s
    | ((none, some e), s) => (.error (.plain e), s)
    | ((some _, some e), s) => (.error (.caused (.msg "SystemError" (cs "creation of module " ++ name ++ cs " raised unreported exception")) e), s)
    | ((some m, none), s) => (.ok m, s)
  else newObject_ W nameobj s
/-- The functions and the doc (:645-660) -/
def tail_ (nameobj m : O) (d : Def) (s : St O S) : Res O S O := match (if d.methods ≠ 0 then W.addMethods m nameobj d.methods s else (.ok (), s)) with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok (), s) => match (if d.doc ≠ 0 then W.setDoc m d.doc s else (.ok (), s)) with
    | (.error e, s) => (.error (.plain e), s)
    | (.ok (), s) => (.ok m, s)
/-- Behind the creation (:602-660) -/
def finish_ (name : T) (nameobj m : O) (original : Option Nat) (l : Vars) (s : St O S) : Res O S O :=
  let r : Res O S Unit :=
    if W.isModule m = true then
      let s := copyMembers_ m l.like (s.on m fun r => { r with state := none })
      let s := match original with
        | some p => s.on m fun r => { r with token := p, tokenIsDef := true }
        | none => s.on m fun r => { r with token := l.token }
      (.ok (), s.on m fun r => { r with exec := l.exec })
    else if l.like.size > 0 ∨ l.like.traverse ≠ 0 ∨ l.like.clear ≠ 0 ∨ l.like.free ≠ 0 then system (cs "module " ++ name ++ cs " is not a module object, but requests module state") s
    else if l.seen.contains 85 then system (cs "module " ++ name ++ cs " specifies execution slots, but did not create a ModuleType instance") s
    else if l.token ≠ 0 then system (cs "module " ++ name ++ cs " specifies a token, but did not create a ModuleType instance") s
    else (.ok (), s)
  match r with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) => tail_ W nameobj m l.like s
/-- module_from_slots_and_spec() (:402-667): slots is NULL when there is a definition. -/
def fromSlots_ (slots : Nat) (spec : O) (version : Int) (original : Option Nat) (s : St O S) : Res O S O :=
  match W.getName spec s with
  | (.error e, s) => (.error (.plain e), s)
  | (.ok nameobj, s) => match W.asUTF8 nameobj with
    | .error e => (.error (.plain e), s)
    | .ok name => match W.checkApi name version s with
      | (.error e, s) => (.error (.plain e), s)
      | (.ok (), s) =>
        let (src, like) : Src × Def := if slots ≠ 0 then (.array slots, {}) else (.legacy (original.getD 0), W.defs (original.getD 0))
        match read_ W name original (W.steps src name) { like := like } s with
        | (.error e, s) => (.error e, s)
        | (.ok l, s) =>
          if original = none ∧ l.seen.contains 109 = false then system (cs "module " ++ name ++ cs " does not define Py_mod_abi, which is mandatory for modules defined from slots only.") s
          else if l.like.size < 0 then system (cs "module " ++ name ++ cs ": m_size may not be negative for multi-phase initialization") s
          else match (if l.multiple = 0 then (if W.isMain = false then W.subinterp name s else (.ok (), s))
              else if l.multiple ≠ 2 ∧ W.ownGil = true ∧ W.isMain = false then W.subinterp name s else (.ok (), s)) with
            | (.error e, s) => (.error (.plain e), s)
            | (.ok (), s) => match make_ W name nameobj spec l.create (original.getD 0) s with
              | (.error e, s) => (.error e, s)
              | (.ok m, s) => finish_ W name nameobj m original l s
/-- PyModule_FromDefAndSpec2() (:669-674) -/
def fromDef_ (p : Nat) (spec : O) (version : Int) (s : St O S) : Res O S O := fromSlots_ W 0 spec version (some p) (defInit_ p s).2
/-- PyModule_FromSlotsAndSpec() (:676-688) -/
def fromArray_ (slots : Nat) (spec : O) (s : St O S) : Res O S O :=
  if slots = 0 then system (cs "PyModule_FromSlotsAndSpec called with NULL slots") s else fromSlots_ W slots spec 1013 none s

/-- module_dealloc() (:1139-1165) up to the last references: verbose is that of the configuration. -/
def dealloc_ (verbose : Int) (m : O) (s : St O S) : St O S :=
  let s : St O S := { s with tracked := fun x => if x = m then false else s.tracked x }
  let s := if verbose ≠ 0 then (match (s.mods m).name with | some n => W.destroy n s | none => s) else s
  let s := W.clearWeak m s
  if (s.mods m).free ≠ 0 ∧ ((s.mods m).size ≤ 0 ∨ (s.mods m).state ≠ none) then W.freeFn (s.mods m).free m s else s
/-- module_traverse() (:1530-1546) -/
def traverse_ (m : O) (s : St O S) : Int × St O S :=
  let r : Int × St O S := if (s.mods m).traverse ≠ 0 ∧ ((s.mods m).size ≤ 0 ∨ (s.mods m).state ≠ none) then W.traverse (s.mods m).traverse m s else (0, s)
  if r.1 ≠ 0 then r else match (r.2.mods m).dict with
    | some d => let v := W.visit d r.2; if v.1 ≠ 0 then v else (0, v.2)
    | none => (0, r.2)
end
end PyLean.CoreLibs.Mnw
