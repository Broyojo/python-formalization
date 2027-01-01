import PyLean.CoreLibs.Flp.Model

/-! The cache of extension modules: the table _PyRuntime.imports.extensions with the definitions of modules that are made by their init function, and the copies of their dicts. Python/import.c:1059-1606, 1741-1802, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; a definition and a function in C are addresses; `none` is NULL. Py_GIL_DISABLED is not set. -/

namespace PyLean.CoreLibs.Ixc
open PyLean.CoreLibs.Flp (T cs)

/-- m_base of a PyModuleDef -/
structure Base (O : Type) where
  mInit : Option Nat
  mIndex : Int
  mCopy : Option O
  deriving DecidableEq
/-- struct extensions_cache_value: the definition, 0 for NULL; m_dict is the copy of a dict and the ID of the interpreter that owns it; origin is 1 for a core module, 2 for a built-in one and 3 for one from a file -/
structure Val (O : Type) where
  definition : Nat
  mInit : Option Nat
  mIndex : Int
  mDict : Option (O × Int)
  origin : Nat
  deriving DecidableEq
/-- The entries of the table, each with its key and its value; the value is NULL after the entry was deleted. -/
abbrev Table (O : Type) := List (List Nat × Option (Val O))
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- EXTENSIONS.hashtable, and whether EXTENSIONS.mutex is held -/
  table : Option (Table O)
  locked : Bool
  /-- m_base of each definition -/
  base : Nat → Base O
  out : S
/-- What memory is asked for: a value; a key of so many bytes; the table; an entry of it, with the room for more buckets -/
inductive Mem | value | key (n : Nat) | table | entry
  deriving DecidableEq

structure World (O S : Type) where
  /-- whether there is memory; PyErr_NoMemory() -/
  memory : Mem → S → Bool
  noMemory : St O S → St O S
  /-- _PyUnicode_AsUTF8NoNUL(): the bytes, or NULL with an exception; PyDict_Copy() -/
  utf8 : O → St O S → Option (List Nat) × St O S
  copyDict : O → St O S → Option O × St O S
  /-- PyInterpreterState_GetID() of the current interpreter; its sysdict_copy and builtins_copy -/
  interpId : S → Int
  sysCopy : S → O
  builtinsCopy : S → O
  /-- PyUnicode_CompareWithASCIIString(name, t) == 0 -/
  isText : O → T → Bool
  /-- m_size of a definition, and whether its m_slots is not NULL -/
  size : Nat → S → Int
  hasSlots : Nat → S → Bool
  /-- Py_HashBuffer() -/
  hashBuffer : List Nat → Nat

section
variable {O S : Type} [DecidableEq O] (W : World O S)
def setBase (d : Nat) (b : Base O) (s : St O S) : St O S := { s with base := fun n => if n = d then b else s.base n }
/-- extensions_lock_acquire(), extensions_lock_release() (:1061-1071) -/
def acquire_ (s : St O S) : St O S := { s with locked := true }
def release_ (s : St O S) : St O S := { s with locked := false }
/-- alloc_extensions_cache_value() (:1129-1140) -/
def alloc_ (s : St O S) : Option (Val O) × St O S := if W.memory .value s.out = true then (some ⟨0, none, 0, none, 0⟩, s) else (none, W.noMemory s)
/-- _get_cached_module_index() (:1148-1153) -/
def index_ (v : Val O) : Int := v.mIndex
/-- fixup_cached_def() (:1155-1189), with _set_module_index() (:561-586): m_index is the new one after each branch of it -/
def fixup_ (v : Val O) (s : St O S) : St O S :=
  setBase v.definition ⟨v.mInit, v.mIndex, match v.mDict with | some (c, _) => some c | none => (s.base v.definition).mCopy⟩ s
/-- restore_old_cached_def() (:1191-1195) -/
def restore_ (d : Nat) (old : Base O) (s : St O S) : St O S := setBase d old s
/-- del_cached_def() (:1203-1214) -/
def delDef_ (v : Val O) (s : St O S) : St O S := setBase v.definition { s.base v.definition with mCopy := none } s
/-- init_cached_m_dict() (:1216-1259): the answer and the value after it -/
def initDict_ (v : Val O) (mDict : Option O) (s : St O S) : (Int × Val O) × St O S := match mDict with
  | none => ((0, v), s)
  | some d => match W.copyDict d s with
    | (none, s) => ((-1, v), s)
    | (some c, s) => ((0, { v with mDict := some (c, W.interpId s.out) }), s)
/-- del_cached_m_dict() (:1261-1272) -/
def delDict_ (v : Val O) : Val O := { v with mDict := none }
/-- get_core_module_dict() (:1741-1758) -/
def core_ (name path : O) (s : S) : Option O :=
  if path = name then (if W.isText name (cs "sys") = true then some (W.sysCopy s) else if W.isText name (cs "builtins") = true then some (W.builtinsCopy s) else none) else none
/-- is_core_module() (:1761-1775) -/
def isCore_ (name path : O) : Int :=
  if path = name then (if W.isText name (cs "sys") = true then 1 else if W.isText name (cs "builtins") = true then 1 else 0) else 0
/-- get_cached_m_dict() (:1277-1293) -/
def getDict_ (v : Val O) (name path : O) (s : St O S) : Option O := if v.origin = 1 then core_ W name path s.out else (s.base v.definition).mCopy
/-- del_extensions_cache_value() (:1295-1304) -/
def delValue_ (raw : Option (Val O)) (s : St O S) : St O S := match raw with
  | none => s
  | some v => delDef_ (delDict_ v) s
/-- _get_extension_kind() (:1778-1802): 0 unknown, 1 single-phase, 2 multi-phase; a definition of NULL is `none` -/
def kind_ (d : Option Nat) (checkSize : Bool) (s : St O S) : Nat := match d with
  | none => 1
  | some d => if W.hasSlots d s.out = true then 2 else if checkSize = true ∧ W.size d s.out = -1 then 1 else if (s.base d).mInit ≠ none then 1 else 0
/-- hashtable_key_from_2_strings() (:1306-1334) -/
def key_ (a b : O) (sep : Nat) (s : St O S) : Option (List Nat) × St O S :=
  let x := W.utf8 a s
  let y := W.utf8 b x.2
  match x.1, y.1 with
  | some p, some q => if W.memory (.key (p.length + 1 + q.length + 1)) y.2.out = true then (some (p ++ sep :: q), y.2) else (none, W.noMemory y.2)
  | _, _ => (none, y.2)
/-- hashtable_hash_str() (:1336-1340), hashtable_compare_str() (:1342-1346) -/
def hash_ (key : List Nat) : Nat := W.hashBuffer key
def compare_ (a b : List Nat) : Int := if a = b then 1 else 0
/-- hashtable_next_match_def() (:1360-1377): the answer, and data->matched after it -/
def nextMatch_ (d : Nat) (value matched : Option (Val O)) : Int × Option (Val O) := match value with
  | none => (0, matched)
  | some v => if v.definition = d then (1, some v) else (0, matched)
/-- _Py_hashtable_foreach() with hashtable_next_match_def() and a data->def: it goes over the entries in the order of the list, up to the first answer that is not 0. -/
def each_ (d : Nat) : Table O → Option (Val O) → Option (Val O)
  | [], m => m
  | e :: t, m => let r := nextMatch_ d e.2 m; if r.1 = 0 then each_ d t r.2 else r.2
/-- _find_cached_def() (:1379-1386): data is {0} and def is not stored in it, so data->def is NULL. -/
def findDef_ (_ : Nat) (t : Table O) : Option (Val O) := each_ 0 t none
/-- _extensions_cache_init() (:1391-1407) -/
def init_ (s : St O S) : Int × St O S := if W.memory .table s.out = true then (0, { s with table := some [] }) else (-1, W.noMemory { s with table := none })
/-- _Py_hashtable_get_entry(): the value of the entry with this key, `none` when there is no entry -/
def entry : Table O → List Nat → Option (Option (Val O))
  | [], _ => none
  | e :: t, k => if compare_ k e.1 ≠ 0 then some e.2 else entry t k
/-- The table after entry->value = v -/
def store (v : Option (Val O)) : Table O → List Nat → Table O
  | [], _ => []
  | e :: t, k => if compare_ k e.1 ≠ 0 then (e.1, v) :: t else e :: store v t k
/-- _extensions_cache_find_unlocked() (:1409-1429): the entry, what is stored in *p_key, `none` for nothing, and the state -/
def find_ (wants : Bool) (path name : O) (s : St O S) : Option (Option (Val O)) × Option (List Nat) × St O S := match s.table with
  | none => (none, none, s)
  | some t => match key_ W path name 58 s with
    | (none, s) => (none, none, s)
    | (some k, s) => (entry t k, if wants = true then some k else none, s)
/-- _extensions_cache_get() (:1431-1449) -/
def get_ (path name : O) (s : St O S) : Option (Val O) × St O S :=
  let f := find_ W false path name (acquire_ s)
  match f.1 with
  | none => (none, release_ f.2.2)
  | some v => (v, release_ f.2.2)
/-- _extensions_cache_set() (:1451-1568), from the allocation of the value on: `found` is whether there is an entry, whose value is NULL then, and old is m_base of the definition before all. `none` is for a key that is NULL, when there is memory for the entry: strlen() in hashtable_hash_str() reads from it. -/
def add_ (found : Bool) (key : Option (List Nat)) (d : Nat) (mInit : Option Nat) (mIndex : Int) (mDict : Option O) (origin : Nat) (old : Base O) (s : St O S) : Option (Option (Val O) × St O S) :=
  let a := alloc_ W s
  match a.1 with
  | none => some (none, release_ (restore_ d old a.2))
  | some _ =>
    let i := initDict_ W ⟨d, mInit, mIndex, none, origin⟩ mDict a.2
    let v := i.1.2
    let failed (s : St O S) : Option (Option (Val O) × St O S) := some (none, release_ (delValue_ (some v) (restore_ d old s)))
    if i.1.1 < 0 then failed i.2 else
    let s := fixup_ v i.2
    match found, key with
    | true, some k => some (some v, release_ { s with table := s.table.map fun t => store (some v) t k })
    | true, none => some (some v, release_ s)
    -- _Py_hashtable_set() asks for the memory first, and then for the hash of the key
    | false, k => if W.memory .entry s.out = true then (match k with | none => none | some k => some (some v, release_ { s with table := s.table.map fun t => t ++ [(k, some v)] })) else failed (W.noMemory s)
def set_ (path name : O) (d : Nat) (mInit : Option Nat) (mIndex : Int) (mDict : Option O) (origin : Nat) (s : St O S) : Option (Option (Val O) × St O S) :=
  let old := s.base d
  let s := acquire_ s
  let i := if s.table = none then init_ W s else (0, s)
  if i.1 < 0 then some (none, release_ (restore_ d old i.2)) else
  let f := find_ W true path name i.2
  match f.1 with
  | some (some v) => some (some v, release_ f.2.2)
  | e => add_ W e.isSome f.2.1 d mInit mIndex mDict origin old f.2.2
/-- _extensions_cache_delete() (:1570-1597) -/
def delete_ (path name : O) (s : St O S) : St O S :=
  let s := acquire_ s
  match s.table with
  | none => release_ s
  | some t => match key_ W path name 58 s with
    | (none, s) => release_ s
    | (some k, s) => match entry t k with
      | some (some v) => release_ (delValue_ (some v) { s with table := some (store none t k) })
      | _ => release_ s
/-- _extensions_cache_clear_all() (:1599-1606); `none` for a table that is NULL, which _Py_hashtable_destroy() reads from -/
def clearAll_ (s : St O S) : Option (St O S) := match s.table with
  | none => none
  | some t => some { t.foldl (fun s e => delValue_ e.2 s) s with table := none }
end
end PyLean.CoreLibs.Ixc
