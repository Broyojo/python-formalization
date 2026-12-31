import PyLean.CoreLibs.Slt.Model

/-! What the iterator over slots gives (Python/slots.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Slt
open PyLean.CoreLibs.Flp (Exc T cs)

/-- The name of the slot in a text -/
def called (id : Nat) : T := cs (names.getD id "")
def Rk.word : Rk → String | .type => "type" | .mod => "module"
def Rk.struct : Rk → Sk | .type => .type | .mod => .mod
def Rk.known : Rk → Nat → Nat | .type => resolveType | .mod => resolveMod
/-- The iterator stands at the next structure of the array that it is in. -/
def behind (it : It) : It := { it with states := it.states.set it.cur ⟨(top it).addr + 16, (top it).kind⟩ }
/-- The structure where the iterator stands is `current`, with the number that it has for this kind. -/
def loaded (r : Raw) (it : It) : It := { it with id := it.kind.known (r.id % 65536).toNat, flags := if (top it).kind = .slot then r.flags else 4, reserved := if (top it).kind = .slot then r.reserved else 0, val := r.val }
def failed {O : Type} (it : It) (e : Exc O) : Ret O := ⟨{ it with id := 0xffff }, true, some e⟩
def sys {O : Type} (t : T) : Exc O := .msg "SystemError" t
/-- A number that the kind does not know -/
def unknown (k : Rk) (n : Nat) : T :=
  if n < 111 then cs "invalid " ++ cs k.word ++ cs " slot " ++ int n ++ cs " (" ++ called n ++ cs ")"
  else if n = 0xffff then cs "invalid slot (Py_slot_invalid, 65535)" else cs "unknown " ++ cs k.word ++ cs " slot ID " ++ int n
def twice (it : It) : T := cs it.kind.word ++ (match it.name with | some n => ' ' :: n | none => []) ++ cs " has multiple " ++ called it.id ++ cs " (" ++ int it.id ++ cs ") slots"
/-- Numbers of slots with another array behind them -/
def Nested (id : Nat) : Prop := id = 92 ∨ id = 93 ∨ id = 94
instance (id : Nat) : Decidable (Nested id) := inferInstanceAs (Decidable (_ ∨ _))
def structOf (id : Nat) : Sk := if id = 92 then .slot else if id = 93 then .type else .mod

/-- NULL in a slot that holds a pointer or a function -/
def Null (it : It) : Prop := it.val = 0 ∧ (dtype it.id = .ptr ∨ dtype it.id = .func)
instance (it : It) : Decidable (Null it) := inferInstanceAs (Decidable (_ ∧ _))
/-- id was seen: the bit id of the four numbers -/
def Seen (it : It) (id : Nat) : Prop := (it.seen.getD (id / 32) 0).testBit (id % 32) = true
instance (it : It) (id : Nat) : Decidable (Seen it id) := inferInstanceAs (Decidable (_ = _))
def Unstatic (it : It) : Prop := mustBeStatic it.id = true ∧ it.flags.testBit 1 = false ∧ (top it).kind = .slot
instance (it : It) : Decidable (Unstatic it) := inferInstanceAs (Decidable (_ ∧ _))
/-- The bit of the slot is set, and no other bit has changed. -/
def Marked (it it' : It) : Prop := ∀ i k, (it'.seen.getD i 0).testBit k = true ↔ (it.seen.getD i 0).testBit k = true ∨ (i = it.id / 32 ∧ k = it.id % 32)
section
variable {O S : Type} (W : World O S)
/-- y is the outcome of a step that gives a warning if P. -/
def Warned (P : Prop) (level : Nat) (t : T) (s : S) (y : Except (Exc O) It × S) (Then : S → Prop) : Prop :=
  (P → (∀ e s', W.warn "DeprecationWarning" level t s = (some e, s') → y = (.error e, s')) ∧ ∀ s', W.warn "DeprecationWarning" level t s = (none, s') → Then s') ∧ (¬P → Then s)
/-- The first visit of a slot: may it be there without PySlot_STATIC, as NULL, and once more? Then it is noted as seen. -/
def First (it : It) (s : S) (y : Except (Exc O) It × S) : Prop :=
  (Unstatic it → y = (.error (sys (called it.id ++ cs " requires PySlot_STATIC")), s)) ∧
  (¬Unstatic it → Null it → nullHandling it.id = .reject → y = (.error (sys (cs "NULL not allowed for slot " ++ called it.id)), s)) ∧
  (¬Unstatic it → ¬(Null it ∧ nullHandling it.id = .reject) →
    Warned W (Null it ∧ nullHandling it.id = .deprecated ∧ (frame it 0).kind = .slot) 1 (cs "NULL value in slot " ++ called it.id ++ cs " is deprecated") s y fun s =>
      (Seen it it.id → dupHandling it.id = .reject → y = (.error (sys (twice it)), s)) ∧
      (¬(Seen it it.id ∧ dupHandling it.id = .reject) →
        Warned W (Seen it it.id ∧ dupHandling it.id = .deprecated ∧ (frame it 0).kind = .slot) 0 (twice it ++ cs ". This is deprecated.") s y fun s =>
          ∃ it', y = (.ok it', s) ∧ it' = { it with seen := it'.seen } ∧ it'.seen.length = it.seen.length ∧ Marked it it'))

/-- The way to the next slot. first is what is done with a slot on the first run. -/
inductive Next (first : It → S → Except (Exc O) It × S) : It → S → Ret O → S → Prop
  | theEnd {it s} : (top it).addr = 0 → it.level = 0 → Next first it s ⟨{ it with atEnd := true }, false, none⟩ s
  | back {it s r s'} : (top it).addr = 0 → it.level ≠ 0 → Next first (behind { it with level := it.level - 1, cur := it.level - 1 }) s r s' → Next first it s r s'
  | skip {it s r s' x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → x.id = 0xffff → x.flags.testBit 0 = true → Next first (behind x) s r s' → Next first it s r s'
  | unknown {it s x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → x.id = 0xffff → x.flags.testBit 0 = false →
      Next first it s (failed x (sys (unknown it.kind ((W.read (top it).kind (top it).addr).id % 65536).toNat))) s
  | badEnd {it s x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → x.id = 0 → x.flags.testBit 0 = true → Next first it s (failed x (sys (cs "invalid flags for Py_slot_end: 0x" ++ hex x.flags))) s
  | arrayEnd {it s r s' x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → x.id = 0 → x.flags.testBit 0 = false →
      Next first { x with states := x.states.set x.cur ⟨0, (top x).kind⟩ } s r s' → Next first it s r s'
  | noArray {it s r s' x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → Nested x.id → x.val = 0 → Next first (behind x) s r s' → Next first it s r s'
  | unstatic {it s x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → Nested x.id → x.val ≠ 0 → (frame it 0).kind = .mod → (top it).kind = .slot → x.flags.testBit 1 = false →
      Next first it s (failed x (sys (cs "slots included from PyModuleDef must be static"))) s
  | deep {it s x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → Nested x.id → x.val ≠ 0 → ¬((frame it 0).kind = .mod ∧ (top it).kind = .slot ∧ x.flags.testBit 1 = false) → 5 ≤ (it.level + 1) % 256 →
      Next first it s (failed { x with level := (it.level + 1) % 256 } (sys (called x.id ++ cs " (slot " ++ int ((W.read (top it).kind (top it).addr).id % 65536).toNat ++ cs "): too many levels of nested slots"))) s
  | enter {it s r s' x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → Nested x.id → x.val ≠ 0 → ¬((frame it 0).kind = .mod ∧ (top it).kind = .slot ∧ x.flags.testBit 1 = false) → (it.level + 1) % 256 < 5 →
      Next first { x with level := (it.level + 1) % 256, cur := (it.level + 1) % 256, states := x.states.set ((it.level + 1) % 256) ⟨x.val, structOf x.id⟩ } s r s' → Next first it s r s'
  | refused {it s x e s'} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → x.id ≠ 0xffff → x.id ≠ 0 → ¬Nested x.id → it.first = true → first (behind x) s = (.error e, s') → Next first it s (failed (behind x) e) s'
  | seen {it s x it' s'} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → x.id ≠ 0xffff → x.id ≠ 0 → ¬Nested x.id → it.first = true → first (behind x) s = (.ok it', s') → Next first it s ⟨it', decide (it'.id ≠ 0), none⟩ s'
  | again {it s x} : (top it).addr ≠ 0 → x = loaded (W.read (top it).kind (top it).addr) it → x.id ≠ 0xffff → x.id ≠ 0 → ¬Nested x.id → it.first = false → Next first it s ⟨behind x, true, none⟩ s
end

structure Fns where
  kindName : Kind → String
  init : It → Nat → Rk → Sk → It
  initSlots : It → Nat → Rk → It
  initLegacy : It → Nat → Rk → It
  rewind : It → Nat → It
  seenIndex : Nat → Nat
  seenMask : Nat → Nat
  sawSlot : It → Nat → Bool
  advance : It → It
  handleFirst : ∀ {O S : Type}, World O S → It → S → Except (Exc O) It × S
  next : ∀ {O S : Type}, World O S → Nat → It → S → Option (Ret O × S)
def fns : Fns where
  kindName := kindName_
  init := init_
  initSlots := initSlots_
  initLegacy := initLegacy_
  rewind := rewind_
  seenIndex := seenIndex_
  seenMask := seenMask_
  sawSlot := sawSlot_
  advance := advance_
  handleFirst W := handleFirst_ W
  next W := next_ W

/-- An iterator at the start of an array: nothing seen, a first run -/
def Started (old it : It) (slots : Nat) (kind : Rk) (sk : Sk) : Prop :=
  it = { old with states := ⟨slots, sk⟩ :: old.states.tail, cur := 0, level := 0, seen := [0, 0, 0, 0], kind := kind, atEnd := false, first := true, name := none, id := 0 }

structure Law (F : Fns) : Prop where
  kindName : F.kindName .type = "type" ∧ F.kindName .mod = "module" ∧ F.kindName .compat = "compat" ∧ F.kindName .slot = "generic slot"
  init : ∀ it slots kind sk, it.states.length = 5 → it.seen.length = 4 → Started it (F.init it slots kind sk) slots kind sk
  initSlots : ∀ it slots kind, it.states.length = 5 → it.seen.length = 4 → Started it (F.initSlots it slots kind) slots kind .slot
  initLegacy : ∀ it slots kind, it.states.length = 5 → it.seen.length = 4 → Started it (F.initLegacy it slots kind) slots kind kind.struct
  rewind : ∀ it slots, F.rewind it slots = { it with atEnd := false, first := false, states := it.states.set it.cur ⟨slots, (top it).kind⟩ }
  seenIndex : ∀ id, id < 65536 → 32 * F.seenIndex id ≤ id ∧ id < 32 * F.seenIndex id + 32
  seenMask : ∀ id, id < 65536 → ∃ k, k < 32 ∧ F.seenMask id = 2 ^ k ∧ 32 ∣ id - k ∧ k ≤ id
  sawSlot : ∀ it id, id < 65536 → (F.sawSlot it id = true ↔ Seen it id)
  advance : ∀ it, F.advance it = behind it
  handleFirst : ∀ {O S : Type} (W : World O S) it s, it.seen.length = 4 → it.id < 111 → First W it s (F.handleFirst W it s)
  next : ∀ {O S : Type} (W : World O S) it s r s', (∃ n, F.next W n it s = some (r, s')) ↔ Next W (F.handleFirst W) { it with id := 0xffff } s r s'
end PyLean.CoreLibs.Slt
