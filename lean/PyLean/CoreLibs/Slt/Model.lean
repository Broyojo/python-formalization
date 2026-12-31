import PyLean.CoreLibs.Slt.Tables

/-! The iterator over the slots of a type or a module, Python/slots.c and Include/internal/pycore_slots.h:23-131, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Slt
open PyLean.CoreLibs.Flp (Exc T cs)

/-- _PySlot_KIND; Rk: what the iterator is for (`kind`); Sk: of which structure an array is (`slot_struct_kind`) -/
inductive Kind | type | mod | compat | slot
  deriving DecidableEq
inductive Rk | type | mod
  deriving DecidableEq
inductive Sk | slot | type | mod
  deriving DecidableEq
def Rk.kind : Rk → Kind | .type => .type | .mod => .mod
/-- A structure in memory: PySlot with all four fields, or PyType_Slot and PyModuleDef_Slot, whose int is id and whose pointer is val. val holds the 64 bits of the union. -/
structure Raw where
  id : Int
  flags : Nat := 0
  reserved : Nat := 0
  val : Nat
  deriving DecidableEq
/-- _PySlotIterator_state: the address, 0 for NULL -/
structure Fr where
  addr : Nat
  kind : Sk
  deriving DecidableEq
/-- _PySlotIterator: cur is the place of `state` in `states`; level is a uint8_t, seen has four unsigned ints; id to val are `current`. -/
structure It where
  states : List Fr
  cur : Nat
  level : Nat
  seen : List Nat
  kind : Rk
  atEnd : Bool
  first : Bool
  name : Option T
  id : Nat
  flags : Nat
  reserved : Nat
  val : Nat
  deriving DecidableEq
/-- The outside: the structure of a kind at an address, and PyErr_WarnFormat(class, stack level, text), which can raise -/
structure World (O S : Type) where
  read : Sk → Nat → Raw
  warn : String → Nat → T → S → Option (Exc O) × S

def frame (it : It) (i : Nat) : Fr := it.states.getD i ⟨0, .slot⟩
def top (it : It) : Fr := frame it it.cur
def int (n : Nat) : T := cs (toString n)
def hex (n : Nat) : T := Nat.toDigits 16 n

/-- kind_name() (:20-30) -/
def kindName_ : Kind → String | .type => "type" | .mod => "module" | .compat => "compat" | .slot => "generic slot"
/-- _PySlot_GetName() (Include/internal/pycore_slots.h:107-117) -/
def getName_ (id : Nat) : String := if id ≥ count then "<unknown_slot>" else names.getD id ""
/-- init_with_kind() (:32-49), _PySlotIterator_Init(), _PySlotIterator_InitLegacy() (:51-63) -/
def init_ (it : It) (slots : Nat) (kind : Rk) (sk : Sk) : It :=
  { it with cur := 0, states := it.states.set 0 ⟨slots, sk⟩, kind := kind, name := none, level := 0, atEnd := false, first := true, id := 0, seen := it.seen.map fun _ => 0 }
def initSlots_ (it : It) (slots : Nat) (kind : Rk) : It := init_ it slots kind .slot
def initLegacy_ (it : It) (slots : Nat) (kind : Rk) : It := init_ it slots kind (match kind with | .type => .type | .mod => .mod)
/-- _PySlotIterator_Rewind() (:65-76) -/
def rewind_ (it : It) (slots : Nat) : It := { it with atEnd := false, states := it.states.set it.cur { top it with addr := slots }, first := false }
/-- seen_index(), seen_mask() (:78-88), of a uint16_t -/
def seenIndex_ (id : Nat) : Nat := id / 32
def seenMask_ (id : Nat) : Nat := 1 <<< (id % 32)
/-- _PySlotIterator_SawSlot() (:90-96) -/
def sawSlot_ (it : It) (id : Nat) : Bool := it.seen.getD (seenIndex_ (id % 65536)) 0 &&& seenMask_ (id % 65536) ≠ 0
/-- advance() (:98-110): each of the three structures has 16 bytes. -/
def advance_ (it : It) : It := match (top it).kind with
  | .slot => { it with states := it.states.set it.cur { top it with addr := (top it).addr + 16 } }
  | .type => { it with states := it.states.set it.cur { top it with addr := (top it).addr + 16 } }
  | .mod => { it with states := it.states.set it.cur { top it with addr := (top it).addr + 16 } }

variable {O S : Type}
def system (t : T) : Exc O := .msg "SystemError" t
/-- "%s%s%s has multiple %s (%d) slots" -/
def multiple_ (it : It) : T := cs (kindName_ it.kind.kind) ++ (match it.name with | some _ => cs " " | none => []) ++ it.name.getD [] ++ cs " has multiple " ++ cs (getName_ it.id) ++ cs " (" ++ int it.id ++ cs ") slots"
/-- _PySlot_err_bad_slot() (Include/internal/pycore_slots.h:119-133) -/
def badSlot_ (kind : String) (id : Nat) : Exc O :=
  if id < count then system (cs "invalid " ++ cs kind ++ cs " slot " ++ int id ++ cs " (" ++ cs (names.getD id "") ++ cs ")")
  else if id = invalid then system (cs "invalid slot (Py_slot_invalid, " ++ int id ++ cs ")")
  else system (cs "unknown " ++ cs kind ++ cs " slot ID " ++ int id)

section
variable (W : World O S)
/-- The switch over the data type in handle_first_run() (:329-341) -/
def isNull_ (it : It) : Bool := match dtype it.id with | .ptr => it.val = 0 | .func => it.val = 0 | _ => false
/-- The copy of a structure to `current` (:143-165), and the number that its id has for the kind (:174-186) -/
def load_ (r : Raw) (it : It) : It := match (top it).kind with
  | .slot => { it with id := (r.id % 65536).toNat, flags := r.flags, reserved := r.reserved, val := r.val }
  | .type => { it with id := (r.id % 65536).toNat, flags := 4, reserved := 0, val := r.val }
  | .mod => { it with id := (r.id % 65536).toNat, flags := 4, reserved := 0, val := r.val }
def resolve_ (it : It) : Nat := match it.kind with | .type => resolveType it.id | .mod => resolveMod it.id
/-- handle_first_run() (:310-404): the exception of -1, or the iterator -/
def handleFirst_ (it : It) (s : S) : Except (Exc O) It × S :=
  if mustBeStatic it.id = true ∧ it.flags &&& 2 = 0 ∧ (top it).kind = .slot then (.error (system (cs (getName_ it.id) ++ cs " requires PySlot_STATIC")), s) else
  let r : Option (Exc O) × S := if nullHandling it.id ≠ .allow ∧ isNull_ it = true then
      if nullHandling it.id = .reject then (some (system (cs "NULL not allowed for slot " ++ cs (getName_ it.id))), s)
      else if (frame it 0).kind = .slot then W.warn "DeprecationWarning" 1 (cs "NULL value in slot " ++ cs (getName_ it.id) ++ cs " is deprecated") s
      else (none, s)
    else (none, s)
  match r with
  | (some e, s) => (.error e, s)
  | (none, s) =>
    let r : Option (Exc O) × S := if dupHandling it.id ≠ .allow then
        if sawSlot_ it it.id = true then
          if dupHandling it.id = .reject then (some (system (multiple_ it)), s)
          else if (frame it 0).kind = .slot then W.warn "DeprecationWarning" 0 (multiple_ it ++ cs ". This is deprecated.") s
          else (none, s)
        else (none, s)
      else (none, s)
    match r with
    | (some e, s) => (.error e, s)
    | (none, s) => (.ok { it with seen := it.seen.set (seenIndex_ it.id) (it.seen.getD (seenIndex_ it.id) 0 ||| seenMask_ it.id) }, s)

/-- What _PySlotIterator_Next() leaves: the iterator, the answer, and the exception that is set -/
structure Ret (O : Type) where
  it : It
  more : Bool
  exc : Option (Exc O)
  deriving DecidableEq
inductive Out (O : Type) | again (it : It) | ret (r : Ret O)
/-- `error:` (:303-305) -/
def fail_ (it : It) (e : Exc O) : Out O := .ret ⟨{ it with id := invalid }, true, some e⟩
/-- One round of the loop of _PySlotIterator_Next() (:127-300) -/
def round_ (it : It) (s : S) : Out O × S :=
  if (top it).addr = 0 then
    if it.level = 0 then (.ret ⟨{ it with atEnd := true }, false, none⟩, s)
    else (.again (advance_ { it with level := it.level - 1, cur := it.level - 1 }), s)
  else
    let it := load_ (W.read (top it).kind (top it).addr) it
    let orig := it.id
    let it : It := { it with id := resolve_ it }
    if it.id = invalid then
      if it.flags &&& 1 ≠ 0 then (.again (advance_ it), s) else (fail_ it (badSlot_ (kindName_ it.kind.kind) orig), s)
    else if it.id = 0 then
      if it.flags &&& 1 ≠ 0 then (fail_ it (system (cs "invalid flags for Py_slot_end: 0x" ++ hex it.flags)), s)
      else (.again { it with states := it.states.set it.cur { top it with addr := 0 } }, s)
    else if it.id = 92 ∨ it.id = 93 ∨ it.id = 94 then
      if it.val = 0 then (.again (advance_ it), s)
      else if (frame it 0).kind = .mod ∧ (top it).kind = .slot ∧ it.flags &&& 2 = 0 then (fail_ it (system (cs "slots included from PyModuleDef must be static")), s)
      else
        let it := { it with level := (it.level + 1) % 256 }
        if it.level ≥ 5 then (fail_ it (system (cs (getName_ it.id) ++ cs " (slot " ++ int orig ++ cs "): too many levels of nested slots")), s)
        else (.again { it with cur := it.level, states := it.states.set it.level ⟨it.val, if it.id = 92 then .slot else if it.id = 93 then .type else .mod⟩ }, s)
    else
      let it := advance_ it
      if it.first = true then match handleFirst_ W it s with
        | (.error e, s) => (fail_ it e, s)
        | (.ok it, s) => (.ret ⟨it, it.id ≠ 0, none⟩, s)
      else (.ret ⟨it, it.id ≠ 0, none⟩, s)
/-- The loop, for at most n rounds; `none` is no answer of Python. -/
def loop_ : Nat → It → S → Option (Ret O × S)
  | 0, _, _ => none
  | n + 1, it, s => match round_ W it s with
    | (.ret r, s) => some (r, s)
    | (.again it, s) => loop_ n it s
/-- _PySlotIterator_Next() (:114-307) -/
def next_ (n : Nat) (it : It) (s : S) : Option (Ret O × S) := loop_ W n { it with id := invalid } s
end
end PyLean.CoreLibs.Slt
