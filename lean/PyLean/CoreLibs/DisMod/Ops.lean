import PyLean.CoreLibs.DisMod.Tab

/-! Lib/dis.py, CPython 3.15.2: what is computed from the bytes of a code object alone. Bytes are numbers, `op` and `arg` ints. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

/-- A value, or an exception by its class and text. -/
abbrev R (α : Type) := Except (String × String) α
instance {α : Type} [DecidableEq α] : DecidableEq (R α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse fun e => nomatch e
  | .error _, .ok _ => .isFalse fun e => nomatch e

/-- `l[i]` of a list or tuple, `what`. -/
def pyIdx {α : Type} (what : String) (l : List α) (i : Int) : R α :=
  if i < -2 ^ 63 ∨ 2 ^ 63 ≤ i then .error ("IndexError", "cannot fit 'int' into an index-sized integer")
  else match (if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) with
    | some a => .ok a
    | none => .error ("IndexError", what ++ " index out of range")
theorem pyIdx_nat {α : Type} (what : String) (l : List α) (n : Nat) (h : n < l.length) (hl : l.length < 2 ^ 63) : pyIdx what l n = .ok l[n] := by
  unfold pyIdx
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp [h]

/-! ### Opcodes -/

/-- `_all_opname[op]`, also `opname[op]`, as a text; empty behind the end. -/
def nameOf (op : Nat) : PStr := cs (Tab.allNames.getD op "")
/-- `_deoptop` of an opcode in the table. -/
def dop (op : Nat) : Nat := (Tab.deoptmap.lookup op).getD op
/-- `_get_cache_size(_all_opname[op])`. -/
def cacheN (op : Nat) : Nat := (Tab.cacheEntries.lookup op).getD 0
/-- `_get_cache_size(opname)`, :340-341. -/
def cacheSize (name : PStr) : Nat := match Tab.cacheEntries.find? (fun p => nameOf p.1 = name) with | some p => p.2 | none => 0
/-- The place of `op` in the table, where a negative number counts from the end. -/
def place (op : Int) : R Nat := pyIdx "list" (List.range Tab.allNames.length) op
/-- `_deoptop(op)`, :215-217. -/
def deoptop (op : Int) : R Int := do
  let n ← place op
  pure (match Tab.deoptmap.lookup n with | some b => (b : Int) | none => op)
/-- `_is_backward_jump(op)`, :761-764. -/
def backward (op : Int) : R Bool := do let n ← place op; pure (nameOf n ∈ [cs "JUMP_BACKWARD", cs "JUMP_BACKWARD_NO_INTERRUPT", cs "END_ASYNC_FOR"])
/-- `_get_jump_target(op, arg, offset)`, :343-359. The base of an opcode is in the table. -/
def jumpTarget (op : Int) (arg : Option Int) (offset : Int) : R (Option Int) := do
  let d ← deoptop op
  let caches := cacheN (← place d)
  if d ∈ Tab.hasjrel.map Int.ofNat then
    let b ← backward d
    match arg with
    | none => if b then .error ("TypeError", "bad operand type for unary -: 'NoneType'") else .error ("TypeError", "unsupported operand type(s) for *: 'NoneType' and 'int'")
    | some a => pure (some (offset + 2 + (if b then -a else a) * 2 + 2 * caches))
  else if d ∈ Tab.hasjabs.map Int.ofNat then match arg with
    | none => .error ("TypeError", "unsupported operand type(s) for *: 'NoneType' and 'int'")
    | some a => pure (some (a * 2))
  else pure none
/-- The same for an opcode that is a byte and an argument that is there. -/
def target (op : Nat) (a : Int) (offset : Int) : Option Int :=
  if dop op ∈ Tab.hasjrel then some (offset + 2 + (if dop op ∈ [Tab.JUMP_BACKWARD, Tab.JUMP_BACKWARD_NO_INTERRUPT, Tab.END_ASYNC_FOR] then -a else a) * 2 + 2 * cacheN (dop op)) else none

/-! ### `_unpack_opargs` -/

structure Unp where
  offset : Nat
  start : Nat
  op : Nat
  arg : Option Int
  deriving DecidableEq, Repr
/-- What a generator gives: the items, and the exception that ends it, if one does. -/
abbrev Gen (α : Type) := List α × Option (String × String)
def Gen.cons {α : Type} (a : α) (g : Gen α) : Gen α := (a :: g.1, g.2)
/-- `extended_arg` after the argument `a` of an EXTENDED_ARG, :960-965. -/
def ext (a : Int) : Int := if a * 256 ≥ 2 ^ 31 then a * 256 - 2 ^ 32 else a * 256
/-- The loop of `_unpack_opargs`, :946-975, from the index `i` on; `e` is extended_arg, whose lower eight bits are 0, so that `|` is `+`; `k` the number of EXTENDED_ARG before. -/
def unpackFrom (i : Nat) (e : Int) (k caches : Nat) : List Nat → Gen Unp
  | [] => ([], none)
  | [op] => if caches ≠ 0 then ([], none) else if dop op ∈ Tab.hasarg then ([], some ("IndexError", "index out of range")) else ([⟨i, i - k * 2, op, none⟩], none)
  | op :: b :: l =>
    if caches ≠ 0 then unpackFrom (i + 2) e k (caches - 1) l
    else
      let c := cacheN (dop op)
      if dop op = Tab.EXTENDED_ARG then .cons ⟨i, i, op, some (b + e)⟩ (unpackFrom (i + 2) (ext (b + e)) (k + 1) c l)
      else .cons ⟨i, i - k * 2, op, if dop op ∈ Tab.hasarg then some (b + e) else none⟩ (unpackFrom (i + 2) 0 0 c l)
def unpack (code : List Nat) : Gen Unp := unpackFrom 0 0 0 0 code

/-- An instruction as the assembler writes it: the arguments of its EXTENDED_ARG prefixes, the opcode, the lowest byte of the argument, the bytes of its caches. -/
structure Ins where
  exts : List Nat
  op : Nat
  low : Nat
  caches : List Nat
  deriving DecidableEq, Repr
def Ins.bytes (n : Ins) : List Nat := (n.exts.flatMap fun e => [Tab.EXTENDED_ARG, e]) ++ n.op :: n.low :: n.caches
def Ins.Valid (n : Ins) : Prop := n.op ≠ Tab.EXTENDED_ARG ∧ n.caches.length = 2 * cacheN (dop n.op)
/-- The argument so far, after each prefix. -/
def runs (e : Int) : List Nat → List Int
  | [] => []
  | b :: l => (b + e) :: runs (ext (b + e)) l
def lastE (e : Int) : List Nat → Int
  | [] => e
  | b :: l => lastE (ext (b + e)) l
/-- What is given for an instruction at the index `i`: each prefix, with the argument so far, and then the instruction, which starts at its first prefix. -/
def preUnits (i : Nat) (l : List Int) : List Unp := l.mapIdx fun j a => ⟨i + 2 * j, i + 2 * j, Tab.EXTENDED_ARG, some a⟩
def Ins.units (i : Nat) (n : Ins) : List Unp :=
  preUnits i (runs 0 n.exts) ++ [⟨i + 2 * n.exts.length, i, n.op, if dop n.op ∈ Tab.hasarg then some (n.low + lastE 0 n.exts) else none⟩]
def allUnits (i : Nat) : List Ins → List Unp
  | [] => []
  | n :: l => n.units i ++ allUnits (i + n.bytes.length) l
/-- An end that is no whole instruction, and what is given for it: prefixes, and then nothing, one byte, or an opcode with its byte and too few bytes for its caches. -/
def TailIs (i : Nat) (t : List Nat) (g : Gen Unp) : Prop := ∃ exts : List Nat, ∃ r : List Nat, t = (exts.flatMap fun e => [Tab.EXTENDED_ARG, e]) ++ r ∧
  ((r = [] ∧ g = (preUnits i (runs 0 exts), none)) ∨
   (∃ op, r = [op] ∧ g = if dop op ∈ Tab.hasarg then (preUnits i (runs 0 exts), some ("IndexError", "index out of range")) else (preUnits i (runs 0 exts) ++ [⟨i + 2 * exts.length, i, op, none⟩], none)) ∨
   (∃ op b c, r = op :: b :: c ∧ op ≠ Tab.EXTENDED_ARG ∧ c.length < 2 * cacheN (dop op) ∧ g = ((Ins.mk exts op b c).units i, none)))
/-- The code is a list of whole instructions and an end. -/
def UnpackIs (code : List Nat) (g : Gen Unp) : Prop :=
  ∃ (l : List Ins) (t : List Nat) (g' : Gen Unp), (∀ n ∈ l, n.Valid) ∧ code = l.flatMap Ins.bytes ++ t ∧ TailIs (l.flatMap Ins.bytes).length t g' ∧ g = (allUnits 0 l ++ g'.1, g'.2)

theorem lookup_mem {β : Type} (k : Nat) (v : β) : ∀ l : List (Nat × β), l.lookup k = some v → (k, v) ∈ l
  | [], h => by simp at h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases e : k = a
    · subst e; simp at h; subst h; simp
    · have : (k == a) = false := by simpa using e
      rw [this] at h; exact List.mem_cons_of_mem _ (lookup_mem k v l h)
theorem dop_ext (op : Nat) : dop op = Tab.EXTENDED_ARG ↔ op = Tab.EXTENDED_ARG := by
  constructor
  · intro h; unfold dop at h
    cases hl : Tab.deoptmap.lookup op with
    | none => rw [hl] at h; exact h
    | some b =>
      rw [hl] at h
      have h1 : ∀ p ∈ Tab.deoptmap, p.2 ≠ Tab.EXTENDED_ARG := by decide
      exact absurd h (h1 _ (lookup_mem _ _ _ hl))
  · rintro rfl; decide
theorem cacheN_ext : cacheN (dop Tab.EXTENDED_ARG) = 0 := by decide
theorem hasarg_ext : dop Tab.EXTENDED_ARG ∈ Tab.hasarg := by decide

theorem skip : ∀ (c : List Nat) (n i : Nat) (e : Int) (k : Nat) (l : List Nat), c.length = 2 * n → unpackFrom i e k n (c ++ l) = unpackFrom (i + 2 * n) e k 0 l
  | [], n, i, e, k, l, h => by have : n = 0 := by simp at h; omega
                               subst this; rfl
  | [a], n, i, e, k, l, h => by simp at h; omega
  | a :: b :: c, n, i, e, k, l, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    simp only [List.cons_append]; conv => lhs; unfold unpackFrom
    rw [ite_eq_left (by omega : n + 1 ≠ 0), Nat.add_sub_cancel, skip c n (i + 2) e k l (by simp at h; omega), show i + 2 + 2 * n = i + 2 * (n + 1) by omega]
theorem short : ∀ (c : List Nat) (n i : Nat) (e : Int) (k : Nat), c.length < 2 * n → unpackFrom i e k n c = ([], none)
  | [], n, i, e, k, h => by unfold unpackFrom; rfl
  | [a], n, i, e, k, h => by unfold unpackFrom; rw [ite_eq_left (by simp only [List.length_cons, List.length_nil] at h; omega : n ≠ 0)]
  | a :: b :: c, n, i, e, k, h => by
    unfold unpackFrom; rw [ite_eq_left (by simp only [List.length_cons, List.length_nil] at h; omega : n ≠ 0)]; exact short c _ _ e k (by simp at h ⊢; omega)
theorem preUnits_cons (i : Nat) (a : Int) (l : List Int) : preUnits i (a :: l) = ⟨i, i, Tab.EXTENDED_ARG, some a⟩ :: preUnits (i + 2) l := by
  unfold preUnits; rw [List.mapIdx_cons]
  congr 1; congr 1; funext j a; congr 1 <;> omega
theorem prefixes : ∀ (exts : List Nat) (i : Nat) (e : Int) (k : Nat) (l : List Nat), unpackFrom i e k 0 ((exts.flatMap fun e => [Tab.EXTENDED_ARG, e]) ++ l) =
    (preUnits i (runs e exts) ++ (unpackFrom (i + 2 * exts.length) (lastE e exts) (k + exts.length) 0 l).1, (unpackFrom (i + 2 * exts.length) (lastE e exts) (k + exts.length) 0 l).2)
  | [], i, e, k, l => by simp [runs, lastE, preUnits]
  | b :: exts, i, e, k, l => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    conv => lhs; unfold unpackFrom
    rw [ite_eq_right (fun h => h rfl), ite_eq_left ((dop_ext _).2 rfl), cacheN_ext, prefixes exts (i + 2) _ (k + 1) l]
    have h1 : i + 2 + 2 * exts.length = i + 2 * (b :: exts).length := by simp; omega
    have h2 : k + 1 + exts.length = k + (b :: exts).length := by simp; omega
    rw [h1, h2]
    simp only [runs, lastE, preUnits_cons, Gen.cons, List.cons_append]
theorem whole (n : Ins) (h : n.Valid) (i : Nat) (l : List Nat) : unpackFrom i 0 0 0 (n.bytes ++ l) = (n.units i ++ (unpackFrom (i + n.bytes.length) 0 0 0 l).1, (unpackFrom (i + n.bytes.length) 0 0 0 l).2) := by
  obtain ⟨exts, op, b, c⟩ := n
  obtain ⟨h1, h2⟩ := h; dsimp only at h1 h2
  unfold Ins.bytes Ins.units
  dsimp only
  rw [List.append_assoc, prefixes]
  simp only [List.cons_append]
  have e : ∀ e, unpackFrom (i + 2 * exts.length) e (0 + exts.length) 0 (op :: b :: (c ++ l)) = .cons ⟨i + 2 * exts.length, i, op, if dop op ∈ Tab.hasarg then some (b + e) else none⟩ (unpackFrom (i + 2 * exts.length + 2 + 2 * cacheN (dop op)) 0 0 0 l) := fun e => by
    conv => lhs; unfold unpackFrom
    rw [ite_eq_right (fun h => h rfl), ite_eq_right (fun h => h1 ((dop_ext _).1 h)), skip c _ _ _ _ _ h2]
    congr 2; omega
  rw [e]
  have hl : i + ((exts.flatMap fun e => [Tab.EXTENDED_ARG, e]) ++ op :: b :: c).length = i + 2 * exts.length + 2 + 2 * cacheN (dop op) := by
    have : ∀ l : List Nat, (l.flatMap fun e => [Tab.EXTENDED_ARG, e]).length = 2 * l.length := fun l => by induction l with | nil => rfl | cons a l ih => simp [ih]; omega
    simp [this, h2]; omega
  rw [hl]; simp [Gen.cons]
theorem wholes : ∀ (l : List Ins), (∀ n ∈ l, n.Valid) → ∀ (i : Nat) (t : List Nat), unpackFrom i 0 0 0 (l.flatMap Ins.bytes ++ t) =
    (allUnits i l ++ (unpackFrom (i + (l.flatMap Ins.bytes).length) 0 0 0 t).1, (unpackFrom (i + (l.flatMap Ins.bytes).length) 0 0 0 t).2)
  | [], _, i, t => by simp [allUnits]
  | n :: l, h, i, t => by
    rw [List.flatMap_cons, List.append_assoc, whole n (h n (by simp)), wholes l (fun m hm => h m (by simp [hm]))]
    simp only [allUnits, List.append_assoc, List.length_append, Nat.add_assoc]
theorem tail_is (i : Nat) (t : List Nat) (g : Gen Unp) (h : TailIs i t g) : g = unpackFrom i 0 0 0 t := by
  obtain ⟨exts, r, rfl, h⟩ := h
  rw [prefixes]
  rcases h with ⟨rfl, rfl⟩ | ⟨op, rfl, rfl⟩ | ⟨op, b, c, rfl, h1, h2, rfl⟩
  · simp [unpackFrom]
  · have e : unpackFrom (i + 2 * exts.length) (lastE 0 exts) (0 + exts.length) 0 [op] = if dop op ∈ Tab.hasarg then ([], some ("IndexError", "index out of range")) else ([⟨i + 2 * exts.length, i + 2 * exts.length - (0 + exts.length) * 2, op, none⟩], none) := by
      conv => lhs; unfold unpackFrom
      rw [ite_eq_right (fun h => h rfl)]
    rw [e]; split
    · simp
    · simp; omega
  · conv => rhs; unfold unpackFrom
    rw [ite_eq_right (fun h => h rfl), ite_eq_right (fun h => h1 ((dop_ext _).1 h)), short c _ _ _ _ h2]
    simp [Ins.units, Gen.cons]; omega
theorem split_ext : ∀ (n : Nat) (code : List Nat), code.length ≤ n → ∃ exts r : List Nat, code = (exts.flatMap fun e => [Tab.EXTENDED_ARG, e]) ++ r ∧ (r = [] ∨ (∃ op, r = [op]) ∨ ∃ op b c, r = op :: b :: c ∧ op ≠ Tab.EXTENDED_ARG)
  | _, [], _ => ⟨[], [], rfl, .inl rfl⟩
  | _, [op], _ => ⟨[], [op], rfl, .inr (.inl ⟨op, rfl⟩)⟩
  | 0, op :: b :: c, h => by simp at h
  | n + 1, op :: b :: c, h => by
    by_cases e : op = Tab.EXTENDED_ARG
    · obtain ⟨exts, r, h1, h2⟩ := split_ext n c (by simp at h; omega)
      exact ⟨b :: exts, r, by rw [e, h1]; simp, h2⟩
    · exact ⟨[], _, rfl, .inr (.inr ⟨op, b, c, rfl, e⟩)⟩
theorem split_all : ∀ (n : Nat) (code : List Nat), code.length ≤ n → ∀ i, ∃ (l : List Ins) (t : List Nat) (g : Gen Unp), (∀ n ∈ l, n.Valid) ∧ code = l.flatMap Ins.bytes ++ t ∧ TailIs (i + (l.flatMap Ins.bytes).length) t g := by
  intro n
  induction n with
  | zero => intro code h i; obtain rfl : code = [] := by simpa using h
            exact ⟨[], [], _, by simp, rfl, ⟨[], [], rfl, .inl ⟨rfl, rfl⟩⟩⟩
  | succ n ih =>
    intro code h i
    obtain ⟨exts, r, h1, h2⟩ := split_ext _ code (Nat.le_refl _)
    rcases h2 with rfl | ⟨op, rfl⟩ | ⟨op, b, c, rfl, hop⟩
    · exact ⟨[], code, _, by simp, rfl, ⟨exts, [], h1, .inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨[], code, _, by simp, rfl, ⟨exts, [op], h1, .inr (.inl ⟨op, rfl, rfl⟩)⟩⟩
    · by_cases hc : c.length < 2 * cacheN (dop op)
      · exact ⟨[], code, _, by simp, rfl, ⟨exts, _, h1, .inr (.inr ⟨op, b, c, rfl, hop, hc, rfl⟩)⟩⟩
      · let m : Ins := ⟨exts, op, b, c.take (2 * cacheN (dop op))⟩
        have hm : m.Valid := ⟨hop, by simp [m]; omega⟩
        have hb : code = m.bytes ++ c.drop (2 * cacheN (dop op)) := by rw [h1]; simp [m, Ins.bytes]
        have hlen : (c.drop (2 * cacheN (dop op))).length ≤ n := by
          have := congrArg List.length hb; simp [m, Ins.bytes] at this; simp; omega
        obtain ⟨l, t, g, h3, h4, h5⟩ := ih _ hlen (i + m.bytes.length)
        refine ⟨m :: l, t, g, fun x hx => ?_, ?_, ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hm
          · exact h3 x hx
        · rw [hb, h4]; simp
        · simpa [Nat.add_assoc] using h5
theorem unpackE : OnlyP UnpackIs unpack := by
  intro code g
  have key : ∀ g, UnpackIs code g → g = unpack code := by
    rintro g ⟨l, t, g', h1, rfl, h3, rfl⟩
    rw [tail_is _ _ _ h3]; unfold unpack; rw [wholes l h1]; simp
  refine ⟨key g, ?_⟩
  rintro rfl
  obtain ⟨l, t, g', h1, h2, h3⟩ := split_all _ code (Nat.le_refl _) 0
  have h : UnpackIs code (allUnits 0 l ++ g'.1, g'.2) := ⟨l, t, g', h1, h2, by simpa using h3, rfl⟩
  rw [← key _ h]; exact h

end PyLean.CoreLibs.DisMod
