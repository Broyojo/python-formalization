import PyLean.CoreLibs.Flp.Model

/-! The table of built-in modules. Python/import.c:2494-2503 and 2634-2751, CPython 3.15.2, as it is written. A table is a place in memory, of a type P; what stands there is a list of entries, up to the first one whose name is NULL. A name is an address, a number, and the state tells the characters that stand there: the program owns this memory, and no function here copies or changes it. `none` is NULL. -/

namespace PyLean.CoreLibs.Imt
open PyLean.CoreLibs.Flp (T cs)

/-- The characters of a name as bytes -/
abbrev Bytes := List Nat
/-- struct _inittab: name, the address of its characters, and initfunc -/
structure Entry (F : Type) where
  name : Nat
  init : Option F
  deriving DecidableEq
structure St (P F S : Type) where
  /-- PyImport_Inittab, the static inittab_copy and INITTAB of the runtime -/
  inittab : P
  copy : Option P
  internal : Option P
  mem : P → List (Entry F)
  /-- the characters at an address, up to the null character -/
  text : Nat → Bytes
  /-- all the rest, the exception that is set too -/
  out : S
/-- What is outside -/
structure World (P F S O : Type) where
  /-- _PyMem_DefaultRawRealloc(p, size) and _PyMem_DefaultRawMalloc(size): a place, or NULL; the entries that are kept are put there by the function itself -/
  realloc : Option P → Nat → S → Option P × S
  malloc : Nat → S → Option P × S
  /-- _PyMem_DefaultRawFree(p) -/
  free : Option P → S → S
  /-- PyList_New(0); PyUnicode_FromString(name); PyList_Append(), true when it works -/
  newList : S → Bool × S
  str : Bytes → S → Option O × S
  append : O → S → Bool × S
inductive Res (A P F S : Type) | val (a : A) (s : St P F S) | fatal (fn : T) (t : T) (s : St P F S)
/-- sizeof(struct _inittab), two pointers; SIZE_MAX / sizeof(struct _inittab) - 1 -/
def size : Nat := 16
def most : Nat := (2 ^ 64 - 1) / size - 1

section
variable {P F S O : Type} [DecidableEq P] (W : World P F S O)
/-- lookup_inittab_entry() (:2493-2503): the number of the entry. name is the text of info->name, which is compared as ASCII text (Objects/unicodeobject.c). -/
def lookup_ (text : Nat → Bytes) (name : Bytes) (table : List (Entry F)) : Option Nat := table.findIdx? fun e => text e.name = name
/-- PyImport_ExtendInittab() (:2638-2679) -/
def extend_ (new : List (Entry F)) (s : St P F S) : Res Int P F S :=
  if s.internal.isSome = true then .fatal (cs "PyImport_ExtendInittab") (cs "PyImport_ExtendInittab() may not be called after Py_Initialize()") s else
  let n := new.length
  if n = 0 then .val 0 s else
  let i := (s.mem s.inittab).length
  let (p, out) := if i + n ≤ most then W.realloc s.copy (size * (i + n + 1)) s.out else (none, s.out)
  match p with
  | none => .val (-1) { s with out := out }
  | some p =>
    -- realloc() keeps the entries of inittab_copy
    let kept := match s.copy with | some c => s.mem c | none => []
    let there := if s.copy ≠ some s.inittab then s.mem s.inittab else kept
    .val 0 { s with inittab := p, copy := some p, mem := fun x => if x = p then there.take i ++ new else s.mem x, out := out }
/-- PyImport_AppendInittab() (:2681-2698) -/
def append_ (name : Option Nat) (init : Option F) (s : St P F S) : Res Int P F S :=
  if s.internal.isSome = true then .fatal (cs "PyImport_AppendInittab") (cs "PyImport_AppendInittab() may not be called after Py_Initialize()") s else
  extend_ W (match name with | some n => [⟨n, init⟩] | none => []) s
/-- init_builtin_modules_table() (:2703-2719) -/
def init_ (s : St P F S) : Int × St P F S :=
  let n := (s.mem s.inittab).length + 1
  match W.malloc (n * size) s.out with
  | (none, out) => (-1, { s with out := out })
  | (some p, out) => (0, { s with internal := some p, mem := fun x => if x = p then s.mem s.inittab else s.mem x, out := out })
/-- fini_builtin_modules_table() (:2721-2727) -/
def fini_ (s : St P F S) : St P F S := { s with internal := none, out := W.free s.internal s.out }
/-- The loop of _PyImport_GetBuiltinModuleNames() (:2738-2749) -/
def names_ (text : Nat → Bytes) : List (Entry F) → List O → S → Option (List O) × S
  | [], l, out => (some l, out)
  | e :: t, l, out => match W.str (text e.name) out with
    | (none, out) => (none, out)
    | (some o, out) => match W.append o out with
      | (false, out) => (none, out)
      | (true, out) => names_ text t (l ++ [o]) out
/-- _PyImport_GetBuiltinModuleNames() (:2729-2751), with the table INITTAB -/
def getNames_ (text : Nat → Bytes) (table : List (Entry F)) (out : S) : Option (List O) × S := match W.newList out with
  | (false, out) => (none, out)
  | (true, out) => names_ W text table [] out
end
end PyLean.CoreLibs.Imt
