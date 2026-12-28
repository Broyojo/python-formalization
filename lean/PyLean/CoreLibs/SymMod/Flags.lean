import PyLean.CoreLibs.SymMod.Model

/-! The laws of Symbol and of the queries of a table: what each bit of the flags says. -/

namespace PyLean.CoreLibs.SymMod
open PyLean.CoreLibs.PstatsMod

/-! ### Symbol -/

/-- The bits that each word stands for, in the order of `_flags` -/
def words : List (Txt × List Nat) := [(tx "USE", [4]), (tx "DEF_GLOBAL", [0]), (tx "DEF_NONLOCAL", [3]), (tx "DEF_LOCAL", [1]), (tx "DEF_PARAM", [2]), (tx "DEF_TYPE_PARAM", [10]), (tx "DEF_FREE_CLASS", [6]),
  (tx "DEF_IMPORT", [7]), (tx "DEF_BOUND", [1, 2, 7]), (tx "DEF_ANNOT", [8]), (tx "DEF_COMP_ITER", [9]), (tx "DEF_COMP_CELL", [11])]
structure Queries where
  scopeStr : Sym → Txt := Sym.scopeStr
  flagsStr : Sym → List Txt := Sym.flagsStr
  repr : Sym → Txt := Sym.repr
  getName : Sym → Txt := Sym.getName
  isReferenced : Sym → Bool := Sym.isReferenced
  isParameter : Sym → Bool := Sym.isParameter
  isTypeParameter : Sym → Bool := Sym.isTypeParameter
  isGlobal : Sym → Bool := Sym.isGlobal
  isNonlocal : Sym → Bool := Sym.isNonlocal
  isDeclaredGlobal : Sym → Bool := Sym.isDeclaredGlobal
  isLocal : Sym → Bool := Sym.isLocal
  isAnnotated : Sym → Bool := Sym.isAnnotated
  isFree : Sym → Bool := Sym.isFree
  isCell : Sym → Bool := Sym.isCell
  isFreeClass : Sym → Bool := Sym.isFreeClass
  isImported : Sym → Bool := Sym.isImported
  isAssigned : Sym → Bool := Sym.isAssigned
  isCompIter : Sym → Bool := Sym.isCompIter
  isCompCell : Sym → Bool := Sym.isCompCell
  isNamespace : Sym → Bool := Sym.isNamespace
  getNamespaces : Sym → Spaces := Sym.getNamespaces
  getNamespace : Sym → R Nat := Sym.getNamespace
abbrev InitFn := Txt → Nat → Option (List Nat) → Bool → Sym
/-- For a symbol as the constructor makes it. The scope is the number in the bits 12 to 15 of the flags. -/
def SymLaw (init : InitFn) (Q : Queries) : Prop := ∀ (name : Txt) (flags : Nat) (spaces : Option (List Nat)) (top : Bool),
  let s := init name flags spaces top
  let scope := flags / 4096 % 16
  let bit := flags.testBit
  let bound := bit 1 || bit 2 || bit 7
  let given := spaces.getD []
  (s.name = name ∧ s.flags = flags ∧ s.scope = scope ∧ s.moduleScope = top) ∧ Q.getName s = name ∧
  (Q.isReferenced s = bit 4 ∧ Q.isParameter s = bit 2 ∧ Q.isTypeParameter s = bit 10 ∧ Q.isNonlocal s = bit 3 ∧ Q.isAnnotated s = bit 8 ∧ Q.isFreeClass s = bit 6 ∧ Q.isImported s = bit 7 ∧
    Q.isAssigned s = bit 1 ∧ Q.isCompIter s = bit 9 ∧ Q.isCompCell s = bit 11) ∧
  (Q.isGlobal s = true ↔ scope = 2 ∨ scope = 3 ∨ top = true ∧ bound = true) ∧ (Q.isLocal s = true ↔ scope = 1 ∨ scope = 5 ∨ top = true ∧ bound = true) ∧
  (Q.isDeclaredGlobal s = true ↔ scope = 2) ∧ (Q.isFree s = true ↔ scope = 4) ∧ (Q.isCell s = true ↔ scope = 5) ∧
  ((scope = 1 → Q.scopeStr s = tx "LOCAL") ∧ (scope = 2 → Q.scopeStr s = tx "GLOBAL_EXPLICIT") ∧ (scope = 3 → Q.scopeStr s = tx "GLOBAL_IMPLICIT") ∧ (scope = 4 → Q.scopeStr s = tx "FREE") ∧
    (scope = 5 → Q.scopeStr s = tx "CELL") ∧ (scope = 0 ∨ 5 < scope → Q.scopeStr s = dec scope)) ∧
  Q.flagsStr s = (words.filter fun p => p.2.all bit).map (·.1) ∧
  Q.repr s = tx "<symbol " ++ reprT name ++ tx ": " ++ Q.scopeStr s ++ tx ", " ++ joinT (tx "|") (Q.flagsStr s) ++ tx ">" ∧
  (Q.isNamespace s = true ↔ given ≠ []) ∧ (given = [] → Q.getNamespaces s = .unit) ∧ (given ≠ [] → Q.getNamespaces s = .list given) ∧
  (given = [] → Q.getNamespace s = .error (.raised (tx "ValueError") (tx "name is not bound to any namespaces"))) ∧ (∀ a, given = [a] → Q.getNamespace s = .ok a) ∧
  (∀ a b l, given = a :: b :: l → Q.getNamespace s = .error (.raised (tx "ValueError") (tx "name is bound to multiple namespaces")))

theorem scope_eq (n : Nat) : getScope n = n / 4096 % 16 := by
  unfold getScope SCOPE_OFF SCOPE_MASK
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
theorem bit_eq (n i : Nat) : (n &&& 2 ^ i) = (n.testBit i).toNat * 2 ^ i := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; cases n.testBit i <;> simp
  · cases n.testBit i <;> simp [h]
theorem bound_eq (n : Nat) : n &&& 134 = ((n &&& 2 ^ 1) ||| (n &&& 2 ^ 2)) ||| (n &&& 2 ^ 7) := by
  rw [← Nat.and_or_distrib_left, ← Nat.and_or_distrib_left]; rfl
theorem names_cons {A : Type} (p : Txt × A → Bool) (a : Txt) (x : A) (l : List (Txt × A)) :
    (((a, x) :: l).filter p).map (·.1) = if p (a, x) = true then a :: (l.filter p).map (·.1) else (l.filter p).map (·.1) := by
  rw [List.filter_cons]; split <;> rfl
theorem sym_law : SymLaw @symInit {} := by
  intro name flags spaces top s scope bit bound given
  have hs : s.scope = scope := scope_eq flags
  have hf : s.flags = flags := rfl
  have ht : s.moduleScope = top := rfl
  have b (i : Nat) : (flags &&& 2 ^ i) = (bit i).toNat * 2 ^ i := bit_eq flags i
  have bb : flags &&& 134 = ((bit 1).toNat * 2 ^ 1 ||| (bit 2).toNat * 2 ^ 2) ||| (bit 7).toNat * 2 ^ 7 := by rw [bound_eq, b, b, b]
  have hb : Sym.bool (flags &&& DEF_BOUND) = bound := by
    show ((flags &&& 134) != 0) = _
    rw [bb]; show _ = (bit 1 || bit 2 || bit 7)
    cases bit 1 <;> cases bit 2 <;> cases bit 7 <;> decide
  have one (i : Nat) (hi : i < 12) : Sym.bool (flags &&& 2 ^ i) = bit i := by
    unfold Sym.bool; rw [b]; cases bit i
    · simp
    · simp
  have hlt : scope < 16 := Nat.mod_lt _ (by decide)
  have hsp : s.spaces = if given = [] then .unit else .list given := by
    show (match spaces with | none => Spaces.unit | some l => if l.isEmpty then .unit else .list l) = _
    rcases spaces with _ | _ | ⟨a, l⟩ <;> rfl
  refine ⟨⟨rfl, rfl, hs, rfl⟩, rfl, ⟨one 4 (by decide), one 2 (by decide), one 10 (by decide), one 3 (by decide), one 8 (by decide), one 6 (by decide), one 7 (by decide), one 1 (by decide), one 9 (by decide), one 11 (by decide)⟩,
    ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (([3, 2].contains s.scope || (s.moduleScope && Sym.bool (s.flags &&& DEF_BOUND))) = true) ↔ _
    rw [hs, hf, ht, hb]; simp; grind
  · show (([1, 5].contains s.scope || (s.moduleScope && Sym.bool (s.flags &&& DEF_BOUND))) = true) ↔ _
    rw [hs, hf, ht, hb]; simp; grind
  · show ((s.scope == 2) = true) ↔ _
    rw [hs]; simp
  · show ((s.scope == 4) = true) ↔ _
    rw [hs]; simp
  · show ((s.scope == 5) = true) ↔ _
    rw [hs]; simp
  · intro h; show Sym.scopeStr s = _; unfold Sym.scopeStr; rw [hs, h]; decide
  · intro h; show Sym.scopeStr s = _; unfold Sym.scopeStr; rw [hs, h]; decide
  · intro h; show Sym.scopeStr s = _; unfold Sym.scopeStr; rw [hs, h]; decide
  · intro h; show Sym.scopeStr s = _; unfold Sym.scopeStr; rw [hs, h]; decide
  · intro h; show Sym.scopeStr s = _; unfold Sym.scopeStr; rw [hs, h]; decide
  · intro h; show Sym.scopeStr s = _; unfold Sym.scopeStr; rw [hs]
    clear_value scope
    have : ∀ n : Fin 16, (n.1 = 0 ∨ 5 < n.1) → (match scopeNames.get n.1 with | some t => if t.isEmpty then digits n.1 else t | none => digits n.1) = dec n.1 := by decide
    exact this ⟨scope, hlt⟩ h
  · show (flagTable.filter fun p => s.flags &&& p.2 == p.2).map (·.1) = _
    rw [hf]
    have e (i : Nat) : ((flags &&& 2 ^ i) == 2 ^ i) = bit i := by
      rw [b]; cases bit i
      · have : 0 < 2 ^ i := Nat.two_pow_pos i
        simp; omega
      · simp
    have eb : ((flags &&& 134) == 134) = (bit 1 && (bit 2 && (bit 7 && true))) := by
      rw [bb]; cases bit 1 <;> cases bit 2 <;> cases bit 7 <;> decide
    have h4 := e 4; have h0 := e 0; have h3 := e 3; have h1 := e 1; have h2 := e 2; have h10 := e 10; have h6 := e 6; have h7 := e 7; have h8 := e 8; have h9 := e 9; have h11 := e 11
    simp only [show 2 ^ 0 = 1 from rfl, show 2 ^ 1 = 2 from rfl, show 2 ^ 2 = 4 from rfl, show 2 ^ 3 = 8 from rfl, show 2 ^ 4 = 16 from rfl, show 2 ^ 6 = 64 from rfl, show 2 ^ 7 = 128 from rfl, show 2 ^ 8 = 256 from rfl,
      show 2 ^ 9 = 512 from rfl, show 2 ^ 10 = 1024 from rfl, show 2 ^ 11 = 2048 from rfl, Bool.and_true] at h4 h0 h3 h1 h2 h10 h6 h7 h8 h9 h11 eb
    simp only [flagTable, words, USE, DEF_GLOBAL, DEF_NONLOCAL, DEF_LOCAL, DEF_PARAM, DEF_TYPE_PARAM, DEF_FREE_CLASS, DEF_IMPORT, DEF_BOUND, DEF_ANNOT, DEF_COMP_ITER, DEF_COMP_CELL, names_cons, List.filter_nil, List.map_nil,
      List.all_cons, List.all_nil, Bool.and_true, h0, h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, eb]
  · show ((!s.spaces.items.isEmpty) = true) ↔ _
    rw [hsp]; split
    · rename_i h; simp [Spaces.items, h]
    · rename_i h; simp [Spaces.items, h]
  · intro h; show s.spaces = _; rw [hsp, if_pos h]
  · intro h; show s.spaces = _; rw [hsp, if_neg h]
  · intro h; show Sym.getNamespace s = _; rw [if_pos h] at hsp; unfold Sym.getNamespace; rw [hsp]; rfl
  · intro a h; show Sym.getNamespace s = _; rw [if_neg (by simp [h]), h] at hsp; unfold Sym.getNamespace; rw [hsp]; rfl
  · intro a c l h; show Sym.getNamespace s = _; rw [if_neg (by simp [h]), h] at hsp; unfold Sym.getNamespace; rw [hsp]; simp [Spaces.items]; rfl
/-- A symbol made with a name and flags only has no namespaces and is not of the module. -/
def SymDefault (init : InitFn) : Prop := ∀ n f, symInit n f = init n f none false
theorem symDefault : SymDefault @symInit := fun _ _ => rfl

/-! ### Table -/

structure TabQueries where
  init : ∀ {F : Type}, Cls → Raw → F → Tab F := @tabInit
  repr : ∀ {F : Type}, Names F → Tab F → R Txt := @tabRepr
  getType : Raw → R TableType := getType
  getId : ∀ {F : Type}, Tab F → Int := @getId
  getName : ∀ {F : Type}, Tab F → Txt := @getName
  getLineno : ∀ {F : Type}, Tab F → Int := @getLineno
  isOptimized : ∀ {F : Type}, Tab F → Bool := @isOptimized
  isNested : ∀ {F : Type}, Tab F → Bool := @isNested
  hasChildren : ∀ {F : Type}, Tab F → Bool := @hasChildren
  getIdentifiers : ∀ {F : Type}, Tab F → List Txt := @getIdentifiers
def types : List (Int × TableType × Txt) := [(0, .function, tx "function"), (1, .class, tx "class"), (2, .module, tx "module"), (3, .annotation, tx "annotation"), (4, .typeAlias, tx "type alias"),
  (5, .typeParameters, tx "type parameters"), (6, .typeVariable, tx "type variable")]
/-- For any table object: no query changes it (they give no new object). -/
def TabLaw (Q : TabQueries) : Prop :=
  (∀ (F : Type) (c : Cls) (r : Raw) (f : F), let t := Q.init c r f
    t.cls = c ∧ t.raw = r ∧ t.file = f ∧ t.symbols = [] ∧ [t.params, t.locals, t.globals, t.nonlocals, t.frees, t.cells, t.methods] = List.replicate 7 none) ∧
  (∀ r : Raw, (∀ p ∈ types, r.type = p.1 → Q.getType r = .ok p.2.1 ∧ p.2.1.value = p.2.2) ∧
    (r.type < 0 ∨ 6 < r.type → (Long r.type → Q.getType r = .error tooLong) ∧ (¬Long r.type → Q.getType r = .error (.raised (tx "AssertionError") (tx "unexpected type: " ++ dec r.type))))) ∧
  ∀ (F : Type) (N : Names F) (t : Tab F),
  (∀ e, N.fmt t.file = .error e → Q.repr N t = .error e) ∧
  (∀ f, N.fmt t.file = .ok f → ∃ kind, (t.cls.plain = true → kind = []) ∧ (t.cls.plain = false → kind = t.cls.name ++ tx " ") ∧
    (t.raw.name = tx "top" → Q.repr N t = .ok ([tx "<", kind, tx "SymbolTable for module ", f, tx ">"].flatten)) ∧
    (t.raw.name ≠ tx "top" → Q.repr N t = .ok ([tx "<", kind, tx "SymbolTable for ", t.raw.name, tx " in ", f, tx ">"].flatten))) ∧
  Q.getId t = t.raw.id ∧ Q.getName t = t.raw.name ∧ Q.getLineno t = t.raw.lineno ∧ (Q.isOptimized t = true ↔ t.raw.type = 0) ∧ (Q.isNested t = true ↔ t.raw.nested ≠ 0) ∧
  (Q.hasChildren t = true ↔ ∃ c, c ∈ t.raw.children) ∧ Q.getIdentifiers t = t.raw.symbols.map Prod.fst
theorem tab_law : TabLaw {} := by
  refine ⟨fun F c r f => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r => ⟨?_, ?_⟩, fun F N t => ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩⟩
  · intro p hp h
    show getType r = _ ∧ _
    unfold getType
    simp only [types, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only at h; rw [h]; exact ⟨by decide, rfl⟩)
  · intro h
    have e : getType r = match decR r.type with | .error e => .error e | .ok d => .error (.raised (tx "AssertionError") (tx "unexpected type: " ++ d)) := by
      unfold getType
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      cases decR r.type <;> rfl
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · show getType r = _
      rw [e]; unfold decR; rw [if_pos hl]
    · show getType r = _
      rw [e]; unfold decR; rw [if_neg hl]
  · intro e h; show tabRepr N t = _; unfold tabRepr; simp [h]
  · intro f h
    refine ⟨if t.cls.plain then [] else t.cls.name ++ [32], fun c => by simp [c], fun c => by simp [c]; rfl, fun c => ?_, fun c => ?_⟩
    · show tabRepr N t = _; unfold tabRepr; simp [h, c]
    · show tabRepr N t = _; unfold tabRepr; simp [h, c]
  · show ((t.raw.type == 0) = true) ↔ _; simp
  · show ((t.raw.nested != 0) = true) ↔ _; simp
  · show ((!t.raw.children.isEmpty) = true) ↔ _
    cases t.raw.children <;> simp
end PyLean.CoreLibs.SymMod
