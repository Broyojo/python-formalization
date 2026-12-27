import PyLean.CoreLibs.DisMod.Pure

/-! Lib/dis.py, CPython 3.15.2: the map of labels, widths, constants and names by number, stores and imports, the fields of an instruction. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

/-! ### `l[i]` -/

/-- From the front, or for a negative number from the end; IndexError if there is no such place. -/
def IdxIs {α : Type} (what : String) (i : List α × Int) (r : R α) : Prop :=
  (∀ (n : Nat) x, i.1[n]? = some x → (i.2 = n ∨ i.2 = (n : Int) - i.1.length) → r = .ok x) ∧
  ((i.2 < -i.1.length ∨ (i.1.length : Int) ≤ i.2) → r = .error ("IndexError", if -2 ^ 63 ≤ i.2 ∧ i.2 < 2 ^ 63 then what ++ " index out of range" else "cannot fit 'int' into an index-sized integer"))
/-- A list has fewer than 2^63 items. -/
theorem idx_ok {α : Type} (what : String) (l : List α) (i : Int) (hl : l.length < 2 ^ 63) (n : Nat) (x : α) (hx : l[n]? = some x) (h : i = n ∨ i = (n : Int) - l.length) : pyIdx what l i = .ok x := by
  have hn : n < l.length := by
    by_cases h1 : n < l.length
    · exact h1
    · rw [List.getElem?_eq_none (by omega)] at hx; cases hx
  unfold pyIdx; rw [ite_eq_right (by omega)]
  have : (if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) = some x := by
    rcases h with rfl | rfl
    · rw [ite_eq_left (by omega)]; exact hx
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ← hx]; congr 1; omega
  rw [this]
theorem idx_err {α : Type} (what : String) (l : List α) (i : Int) (h : i < -l.length ∨ (l.length : Int) ≤ i) : pyIdx what l i = .error ("IndexError", if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then what ++ " index out of range" else "cannot fit 'int' into an index-sized integer") := by
  unfold pyIdx
  by_cases h1 : i < -2 ^ 63 ∨ 2 ^ 63 ≤ i
  · rw [ite_eq_left h1, ite_eq_right (show ¬ (-2 ^ 63 ≤ i ∧ i < 2 ^ 63) by omega)]
  · rw [ite_eq_right h1, ite_eq_left (show -2 ^ 63 ≤ i ∧ i < 2 ^ 63 by omega)]
    have : (if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none) = none := by
      by_cases h2 : 0 ≤ i
      · rw [ite_eq_left h2]; exact List.getElem?_eq_none (by omega)
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
    rw [this]
theorem idxE {α : Type} (what : String) (l : List α) (i : Int) (hl : l.length < 2 ^ 63) (r : R α) : IdxIs what (l, i) r ↔ r = pyIdx what l i := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : i < -l.length ∨ (l.length : Int) ≤ i
    · rw [idx_err what l i h]; exact h2 h
    · have hn : ∃ n : Nat, n < l.length ∧ (i = n ∨ i = (n : Int) - l.length) := by
        by_cases h3 : 0 ≤ i
        · exact ⟨i.toNat, by omega, .inl (by omega)⟩
        · exact ⟨(i + l.length).toNat, by omega, .inr (by omega)⟩
      obtain ⟨n, h3, h4⟩ := hn
      have hx : l[n]? = some l[n] := List.getElem?_eq_getElem h3
      rw [idx_ok what l i hl n _ hx h4]; exact h1 n _ hx h4
  · rintro rfl; exact ⟨fun n x hx h => idx_ok what l i hl n x hx h, fun h => idx_err what l i h⟩

/-! ### A generator that stops at the first exception -/

/-- One item for each of `l`; `e` is how `l` itself ends. -/
def mapStop {α β : Type} (f : α → R β) (e : Option (String × String)) : List α → Gen β
  | [] => ([], e)
  | a :: l => match f a with | .ok b => .cons b (mapStop f e l) | .error e => ([], some e)
/-- All of `l` give an item, or the first that raises ends the generator. -/
def StopIs {α β : Type} (f : α → R β) (e : Option (String × String)) (l : List α) (g : Gen β) : Prop :=
  (l.map f = g.1.map .ok ∧ g.2 = e) ∨ ∃ p a t e', l = p ++ a :: t ∧ p.map f = g.1.map .ok ∧ f a = .error e' ∧ g.2 = some e'
theorem stopE {α β : Type} (f : α → R β) (e : Option (String × String)) : OnlyP (StopIs f e) (mapStop f e) := by
  intro l
  induction l with
  | nil =>
    rintro ⟨g1, g2⟩
    constructor
    · rintro (⟨h1, h2⟩ | ⟨p, a, t, e', h, _⟩)
      · have : g1 = [] := by simpa using h1.symm
        subst this; exact Prod.ext rfl h2
      · simp at h
    · intro h; cases h; exact .inl ⟨rfl, rfl⟩
  | cons a l ih =>
    rintro ⟨g1, g2⟩
    unfold mapStop
    cases hf : f a with
    | error e1 =>
      constructor
      · rintro (⟨h1, h2⟩ | ⟨p, b, t, e', h, h1, h2, h3⟩)
        · cases g1 with
          | nil => simp at h1
          | cons b g1 => rw [List.map_cons, List.map_cons, hf] at h1; cases h1
        · cases p with
          | nil => simp only [List.nil_append, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                   have : g1 = [] := by simpa using h1.symm
                   subst this; rw [hf] at h2; cases h2; exact Prod.ext rfl h3
          | cons c p => simp only [List.cons_append, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                        cases g1 with
                        | nil => simp at h1
                        | cons b g1 => rw [List.map_cons, List.map_cons, hf] at h1; cases h1
      · intro h; cases h; exact .inr ⟨[], a, l, e1, rfl, rfl, hf, rfl⟩
    | ok b =>
      constructor
      · intro h
        have hg : ∃ g', g1 = b :: g' ∧ StopIs f e l (g', g2) := by
          rcases h with ⟨h1, h2⟩ | ⟨p, c, t, e', h, h1, h2, h3⟩
          · cases g1 with
            | nil => simp at h1
            | cons c g1 => rw [List.map_cons, List.map_cons, hf] at h1; simp only [List.cons.injEq, Except.ok.injEq] at h1; exact ⟨g1, by rw [h1.1], .inl ⟨h1.2, h2⟩⟩
          · cases p with
            | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [← h.1, hf] at h2; cases h2
            | cons d p =>
              simp only [List.cons_append, List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              cases g1 with
              | nil => simp at h1
              | cons c g1 => rw [List.map_cons, List.map_cons, hf] at h1; simp only [List.cons.injEq, Except.ok.injEq] at h1; exact ⟨g1, by rw [h1.1], .inr ⟨p, _, t, e', rfl, h1.2, h2, h3⟩⟩
        obtain ⟨g', rfl, h1⟩ := hg
        have := (ih _).1 h1; dsimp only; rw [← this]; rfl
      · intro h; dsimp only at h
        have h1 := (ih _).2 (rfl : mapStop f e l = _)
        rw [h]; unfold Gen.cons
        rcases h1 with ⟨h1, h2⟩ | ⟨p, c, t, e', h2, h3, h4, h5⟩
        · exact .inl ⟨by simp [hf, h1], h2⟩
        · exact .inr ⟨a :: p, c, t, e', by rw [h2]; rfl, by simp [hf, h3], h4, h5⟩

/-! ### Stores and imports -/

/-- `_find_store_names`, :1033-1046. -/
def storeNames (i : List PStr × List Nat) : Gen PStr := let g := unpack i.2
  mapStop (fun u => pyIdx "tuple" i.1 (u.arg.getD 0)) g.2 (g.1.filter fun u => u.op = Tab.STORE_NAME ∨ u.op = Tab.STORE_GLOBAL)
/-- For each STORE_NAME and STORE_GLOBAL in the order of the code, the name with the number of its argument. -/
def StoresIs (i : List PStr × List Nat) (r : Gen PStr) : Prop := ∃ us e, UnpackIs i.2 (us, e) ∧ StopIs (fun a : Int => pyIdx "tuple" i.1 a) e (us.filterMap fun u => if u.op = 115 ∨ u.op = 114 then u.arg else none) r
theorem unpack_arg : ∀ (l : List Nat) (i : Nat) (e : Int) (k c : Nat), ∀ u ∈ (unpackFrom i e k c l).1, u.arg.isSome = decide (dop u.op ∈ Tab.hasarg)
  | [], i, e, k, c => by unfold unpackFrom; simp
  | [op], i, e, k, c => by
    unfold unpackFrom; split
    · simp
    · split
      · simp
      · rename_i h; intro u hu; simp at hu; subst hu; simp [h]
  | op :: b :: l, i, e, k, c => by
    unfold unpackFrom; split
    · exact unpack_arg l _ _ _ _
    · dsimp only; split
      · rename_i h; intro u hu; simp only [Gen.cons, List.mem_cons] at hu
        rcases hu with rfl | hu
        · rw [h]; rfl
        · exact unpack_arg l _ _ _ _ u hu
      · intro u hu; simp only [Gen.cons, List.mem_cons] at hu
        rcases hu with rfl | hu
        · dsimp only; split <;> simp [*]
        · exact unpack_arg l _ _ _ _ u hu
theorem mapStop_filter {α β γ : Type} (f : γ → R β) (h : α → γ) (e : Option (String × String)) (l : List α) : mapStop (fun a => f (h a)) e l = mapStop f e (l.map h) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, mapStop, ih]
theorem storesE : OnlyP StoresIs storeNames := by
  rintro ⟨names, code⟩ r
  have hu := unpackE code
  have e : ∀ us : List Unp, (∀ u ∈ us, u.arg.isSome = decide (dop u.op ∈ Tab.hasarg)) → (us.filterMap fun u => if u.op = 115 ∨ u.op = 114 then u.arg else none) = (us.filter fun u => u.op = Tab.STORE_NAME ∨ u.op = Tab.STORE_GLOBAL).map fun u => u.arg.getD 0 := by
    intro us h
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.filterMap_cons, List.filter_cons]
      have h1 := h u (by simp); have ih := ih fun v hv => h v (by simp [hv])
      by_cases h2 : u.op = 115 ∨ u.op = 114
      · have h3 : dop u.op ∈ Tab.hasarg := by rcases h2 with h2 | h2 <;> rw [h2] <;> decide
        simp only [h3, decide_true, Option.isSome_iff_exists] at h1; obtain ⟨a, ha⟩ := h1
        rw [ite_eq_left h2, ha, ih]; simp [Tab.STORE_NAME, Tab.STORE_GLOBAL, h2, ha]
      · rw [ite_eq_right h2, ih, ite_eq_right (by intro h3; exact h2 (of_decide_eq_true h3))]
  have ha : ∀ u ∈ (unpack code).1, u.arg.isSome = decide (dop u.op ∈ Tab.hasarg) := unpack_arg code 0 0 0 0
  unfold StoresIs storeNames
  dsimp only
  rw [mapStop_filter (fun a => pyIdx "tuple" names a), ← e _ ha]
  constructor
  · rintro ⟨us, e, h1, h2⟩; have := (hu _).1 h1; rw [← this]; exact (stopE _ _ _ _).1 h2
  · intro h; exact ⟨_, _, (hu _).2 rfl, (stopE _ _ _ _).2 h⟩

/-- What the resolution of an argument can give. `common` and `conv` are the numbers of a constant of `_common_constants` and of `(None, str, repr, ascii)`. -/
inductive Val (U : Type) where
  | none
  | unknown
  | int (i : Int)
  | str (s : PStr)
  | pair (a b : Val U)
  | const (u : U)
  | common (i : Nat)
  | conv (i : Nat)
  deriving DecidableEq, Repr
variable {U : Type}
/-- `_get_const_value`, :689-708; `consts` is None or a tuple. -/
def constValue (i : Int × Int × Option (List U)) : R (Val U) :=
  if ¬ (i.1 ∈ Tab.hasconst.map Int.ofNat ∨ i.1 = Tab.LOAD_SMALL_INT ∨ i.1 = Tab.LOAD_COMMON_CONSTANT) then .error ("AssertionError", "")
  else if i.1 = Tab.LOAD_SMALL_INT then .ok (.int i.2.1)
  else if i.1 = Tab.LOAD_COMMON_CONSTANT then if 7 ≤ i.2.1 ∧ i.2.1 ≤ 11 then .ok (.common i.2.1.toNat) else .ok .unknown
  else match i.2.2 with | none => .ok .unknown | some l => match pyIdx "tuple" l i.2.1 with | .ok u => .ok (.const u) | .error e => .error e
/-- LOAD_SMALL_INT (93): the number itself; LOAD_COMMON_CONSTANT (Tab): the constants 7 to 11, and UNKNOWN for the rest; LOAD_CONST (81): the constant with this number, or UNKNOWN without constants. Any other opcode is an AssertionError. -/
def ConstIs (i : Int × Int × Option (List U)) (r : R (Val U)) : Prop :=
  (i.1 = 93 → r = .ok (.int i.2.1)) ∧
  (i.1 = Tab.LOAD_COMMON_CONSTANT → (∀ n : Nat, 7 ≤ n → n ≤ 11 → i.2.1 = n → r = .ok (.common n)) ∧ (i.2.1 < 7 ∨ 11 < i.2.1 → r = .ok .unknown)) ∧
  (i.1 = 81 → (i.2.2 = none → r = .ok .unknown) ∧ ∀ l, i.2.2 = some l → (∀ u, pyIdx "tuple" l i.2.1 = .ok u → r = .ok (.const u)) ∧ ∀ e, pyIdx "tuple" l i.2.1 = .error e → r = .error e) ∧
  (i.1 ≠ 93 → i.1 ≠ Tab.LOAD_COMMON_CONSTANT → i.1 ≠ 81 → r = .error ("AssertionError", ""))
theorem constE : OnlyP (ConstIs (U := U)) constValue := by
  rintro ⟨op, a, c⟩ r
  unfold ConstIs constValue; dsimp only
  have hc : (Tab.LOAD_COMMON_CONSTANT : Int) ≠ 93 ∧ (Tab.LOAD_COMMON_CONSTANT : Int) ≠ 81 := by decide
  have hm : op ∈ Tab.hasconst.map Int.ofNat ↔ op = 81 := by simp [Tab.hasconst]
  simp only [hm, show ((Tab.LOAD_SMALL_INT : Nat) : Int) = 93 from rfl]
  by_cases h1 : op = 93
  · subst h1; simp [hc.1.symm]
  by_cases h2 : op = Tab.LOAD_COMMON_CONSTANT
  · subst h2; simp only [hc.1, hc.2, false_implies, true_implies, true_and, false_or, or_true, not_true, ite_false, ite_true, ne_eq, not_false_eq_true, and_true]
    by_cases h3 : 7 ≤ a ∧ a ≤ 11
    · rw [ite_eq_left h3]
      exact ⟨fun h => h.1 a.toNat (by omega) (by omega) (by omega), fun e => ⟨fun n _ _ h => by rw [e, h]; rfl, fun h => by omega⟩⟩
    · rw [ite_eq_right h3]
      exact ⟨fun h => h.2 (by omega), fun e => ⟨fun n _ _ h => by omega, fun _ => e⟩⟩
  by_cases h3 : op = 81
  · subst h3; simp only [h1, h2, false_implies, true_implies, true_and, true_or, not_true, ite_false, ne_eq, and_true]
    cases c with
    | none => simp
    | some l => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']; cases pyIdx "tuple" l a <;> simp
  · simp [h1, h2, h3]

/-- `opargs`: the instructions without EXTENDED_ARG, :1019-1020. -/
def opargs (us : List Unp) : List (Nat × Int) := (us.filter fun u => u.op ≠ Tab.EXTENDED_ARG).map fun u => (u.op, u.arg.getD 0)
def isFrom (op : Nat) : Prop := op ∈ Tab.hasconst ∨ op = Tab.LOAD_COMMON_CONSTANT
def isLevel (op : Nat) : Prop := op ∈ Tab.hasconst ∨ op = Tab.LOAD_SMALL_INT ∨ op = Tab.LOAD_COMMON_CONSTANT
instance (op : Nat) : Decidable (isFrom op) := inferInstanceAs (Decidable (_ ∨ _))
instance (op : Nat) : Decidable (isLevel op) := inferInstanceAs (Decidable (_ ∨ _))
/-- The loop :1021-1031: `a` and `b` are `opargs[i-2]` and `opargs[i-1]`. -/
def triples (a b : Option (Nat × Int)) : List (Nat × Int) → List ((Nat × Int) × (Nat × Int) × Int)
  | [] => []
  | c :: l => (if c.1 = Tab.IMPORT_NAME then match a, b with | some a, some b => if isFrom b.1 ∧ isLevel a.1 then [(a, b, c.2)] else [] | _, _ => [] else []) ++ triples b (some c) l
/-- The two constants, then the name, in this order. -/
def importOf (consts : List U) (names : List PStr) (t : (Nat × Int) × (Nat × Int) × Int) : R (PStr × Val U × Val U) := do
  let level ← constValue ((t.1.1 : Int), t.1.2, some consts)
  let froml ← constValue ((t.2.1.1 : Int), t.2.1.2, some consts)
  let n ← pyIdx "tuple" names (t.2.2 / 4)
  pure (n, level, froml)
/-- `_find_imports`, :1007-1031; an exception of `_unpack_opargs` comes before anything is given. -/
def imports (i : List U × List PStr × List Nat) : Gen (PStr × Val U × Val U) := let g := unpack i.2.2
  match g.2 with | some e => ([], some e) | none => mapStop (importOf i.1 i.2.1) none (triples none none (opargs g.1))
/-- `a`, `b`, `c` are a level, a fromlist and an IMPORT_NAME. -/
def pick : Option (Nat × Int) → Option (Nat × Int) → Option (Nat × Int) → Option ((Nat × Int) × (Nat × Int) × Int)
  | some a, some b, some c => if c.1 = 72 ∧ (b.1 = 81 ∨ b.1 = Tab.LOAD_COMMON_CONSTANT) ∧ (a.1 = 81 ∨ a.1 = 93 ∨ a.1 = Tab.LOAD_COMMON_CONSTANT) then some (a, b, c.2) else none
  | _, _, _ => none
/-- Every IMPORT_NAME with a constant as the fromlist right before it and a constant as the level before that. EXTENDED_ARG is not looked at. -/
def ImportsIs (i : List U × List PStr × List Nat) (r : Gen (PStr × Val U × Val U)) : Prop := ∃ us e, UnpackIs i.2.2 (us, e) ∧ match e with
  | some e => r = ([], some e)
  | none => StopIs (importOf i.1 i.2.1) none ((List.range (opargs us).length).filterMap fun k => pick (opargs us)[k]? (opargs us)[k + 1]? (opargs us)[k + 2]?) r
theorem triples_two : ∀ (l : List (Nat × Int)) (a b : Nat × Int), triples (some a) (some b) l = (List.range (a :: b :: l).length).filterMap fun k => pick (a :: b :: l)[k]? (a :: b :: l)[k + 1]? (a :: b :: l)[k + 2]?
  | [], a, b => by simp [triples, List.range_succ, pick]
  | c :: l, a, b => by
    have e1 : isFrom b.1 ↔ (b.1 = 81 ∨ b.1 = Tab.LOAD_COMMON_CONSTANT) := by simp [isFrom, Tab.hasconst]
    have e2 : isLevel a.1 ↔ (a.1 = 81 ∨ a.1 = 93 ∨ a.1 = Tab.LOAD_COMMON_CONSTANT) := by simp [isLevel, Tab.hasconst, Tab.LOAD_SMALL_INT]
    have e3 : triples (some a) (some b) (c :: l) = (pick (some a) (some b) (some c)).toList ++ triples (some b) (some c) l := by
      show (if c.1 = Tab.IMPORT_NAME then (if isFrom b.1 ∧ isLevel a.1 then [(a, b, c.2)] else []) else []) ++ _ = _
      congr 1; unfold pick
      simp only [e1, e2, show Tab.IMPORT_NAME = 72 from rfl]
      by_cases h1 : c.1 = 72
      · simp only [h1, ite_true, true_and]; split <;> rfl
      · simp only [h1, ite_false, false_and]; rfl
    rw [e3, triples_two l b c, List.length_cons (a := a), List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Function.comp_def, Nat.zero_add, Nat.succ_eq_add_one]
    cases pick (some a) (some b) (some c) <;> rfl
theorem triples_all (l : List (Nat × Int)) : triples none none l = (List.range l.length).filterMap fun k => pick l[k]? l[k + 1]? l[k + 2]? := by
  match l with
  | [] => rfl
  | [a] => simp [triples, List.range_succ, pick]
  | a :: b :: l => rw [← triples_two l a b]; simp [triples]
theorem importsE : OnlyP (ImportsIs (U := U)) imports := by
  rintro ⟨consts, names, code⟩ r
  have hu := unpackE code
  unfold ImportsIs imports; dsimp only
  rcases hg : unpack code with ⟨us, e⟩
  rw [hg] at hu; dsimp only
  have key : ∀ e, (match e with
    | some e => r = ([], some e)
    | none => StopIs (importOf consts names) none (triples none none (opargs us)) r) ↔ r = (match e with | some e => ([], some e) | none => mapStop (importOf consts names) none (triples none none (opargs us))) := fun e => by
    cases e with
    | some e => rfl
    | none => exact stopE _ _ _ _
  refine Iff.trans ?_ (key e)
  constructor
  · rintro ⟨us', e', h1, h2⟩; have := (hu _).1 h1; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this; rw [triples_all]; exact h2
  · intro h; rw [triples_all] at h; exact ⟨_, _, (hu _).2 rfl, h⟩

/-! ### `_make_labels_map`, :862-875 -/

def insertI (x : Int) : List Int → List Int
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: insertI x l
/-- `sorted(set(l))`. -/
def sortSet : List Int → List Int
  | [] => []
  | x :: l => insertI x (sortSet l)
def ends (es : List Entry) : List Int := es.flatMap fun e => [(e.start : Int), e.stop, e.target]
/-- The offsets with a label, in order; the first has the label 1. -/
def labelsMap (i : List Nat × List Entry) : R (List Int) := match labels i.1 with | .error e => .error e | .ok l => .ok (sortSet (l ++ ends i.2))
/-- `labels_map.get(offset)`. -/
def labelAt (L : List Int) (x : Int) : Option Nat := if x ∈ L then some (L.idxOf x + 1) else none
/-- The labels go up with the offset from 1 on; the targets of jumps have one, and the starts, ends and targets of the entries; nothing else has. -/
def LabelsMapIs (i : List Nat × List Entry) (r : R (List Int)) : Prop := (∀ e, LabelsIs i.1 (.error e) → r = .error e) ∧
  ∀ l, LabelsIs i.1 (.ok l) → ∃ L, r = .ok L ∧ L.Pairwise (· < ·) ∧ ∀ x, x ∈ L ↔ x ∈ l ∨ ∃ e ∈ i.2, x = e.start ∨ x = e.stop ∨ x = e.target
theorem insert_mem (x : Int) : ∀ (l : List Int) (y : Int), y ∈ insertI x l ↔ y = x ∨ y ∈ l
  | [], y => by simp [insertI]
  | z :: l, y => by
    unfold insertI; split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, insert_mem x l y]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
theorem insert_sorted (x : Int) : ∀ l : List Int, l.Pairwise (· < ·) → (insertI x l).Pairwise (· < ·)
  | [], _ => by simp [insertI]
  | z :: l, h => by
    rw [List.pairwise_cons] at h
    unfold insertI; split
    · rename_i h1; rw [List.pairwise_cons]; exact ⟨fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact h1; have := h.1 y hy; omega, List.pairwise_cons.2 h⟩
    · split
      · exact List.pairwise_cons.2 h
      · rename_i h1 h2; rw [List.pairwise_cons]; exact ⟨fun y hy => by rcases (insert_mem x l y).1 hy with rfl | hy; omega; exact h.1 y hy, insert_sorted x l h.2⟩
theorem sortSet_mem : ∀ (l : List Int) (x : Int), x ∈ sortSet l ↔ x ∈ l
  | [], x => by simp [sortSet]
  | y :: l, x => by unfold sortSet; rw [insert_mem, sortSet_mem l]; simp
theorem sortSet_sorted : ∀ l : List Int, (sortSet l).Pairwise (· < ·)
  | [] => by simp [sortSet]
  | y :: l => insert_sorted y _ (sortSet_sorted l)
theorem lt_unique : ∀ (A B : List Int), A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x, x ∈ A ↔ x ∈ B) → A = B
  | [], [], _, _, _ => rfl
  | [], b :: B, _, _, h => absurd ((h b).2 (by simp)) (by simp)
  | a :: A, [], _, _, h => absurd ((h a).1 (by simp)) (by simp)
  | a :: A, b :: B, ha, hb, h => by
    rw [List.pairwise_cons] at ha hb
    have e : a = b := by
      rcases List.mem_cons.1 ((h a).1 (by simp)) with h1 | h1
      · exact h1
      · rcases List.mem_cons.1 ((h b).2 (by simp)) with h2 | h2
        · exact h2.symm
        · have := hb.1 a h1; have := ha.1 b h2; omega
    subst e; congr 1
    refine lt_unique A B ha.2 hb.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases List.mem_cons.1 ((h x).1 (by simp [hx])) with rfl | h1
      · have := ha.1 x hx; omega
      · exact h1
    · rcases List.mem_cons.1 ((h x).2 (by simp [hx])) with rfl | h1
      · have := hb.1 x hx; omega
      · exact h1
theorem ends_mem (es : List Entry) (x : Int) : x ∈ ends es ↔ ∃ e ∈ es, x = e.start ∨ x = e.stop ∨ x = e.target := by simp [ends]
theorem labelsMapE : OnlyP LabelsMapIs labelsMap := by
  rintro ⟨code, es⟩ r
  unfold LabelsMapIs labelsMap; dsimp only
  cases hl : labels code with
  | error e =>
    refine ⟨fun h => h.1 e ((labelsE _ _).2 hl.symm), fun e1 => ⟨fun e' h => ?_, fun l h => ?_⟩⟩
    · have := (labelsE _ _).1 h; rw [hl] at this; rw [e1]; exact this.symm ▸ rfl
    · have := (labelsE _ _).1 h; rw [hl] at this; cases this
  | ok l =>
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨L, rfl, h1, h2⟩ := h l ((labelsE _ _).2 hl.symm)
      dsimp only; congr 1
      exact lt_unique _ _ h1 (sortSet_sorted _) fun x => by rw [h2, sortSet_mem, List.mem_append, ends_mem]
    · rintro rfl
      refine ⟨fun e' h => ?_, fun l' h => ?_⟩
      · have := (labelsE _ _).1 h; rw [hl] at this; cases this
      · have := (labelsE _ _).1 h; rw [hl] at this; cases this
        exact ⟨_, rfl, sortSet_sorted _, fun x => by rw [sortSet_mem, List.mem_append, ends_mem]⟩
/-- The labels are the numbers 1, 2, ... in the order of the offsets. -/
theorem labelAt_iff (L : List Int) (hL : L.Pairwise (· < ·)) (x : Int) (n : Nat) : labelAt L x = some n ↔ n ≠ 0 ∧ L[n - 1]? = some x := by
  have hd : L.Nodup := hL.imp fun h => by omega
  unfold labelAt
  constructor
  · intro h; split at h
    · rename_i hx; cases h; have := List.idxOf_lt_length_iff.2 hx
      exact ⟨by omega, by rw [Nat.add_sub_cancel, List.getElem?_eq_getElem this, List.getElem_idxOf this]⟩
    · cases h
  · rintro ⟨h1, h2⟩
    have hx := List.mem_of_getElem? h2
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
    rw [ite_eq_left hx, ← h4, hd.idxOf_getElem]; congr 1; omega
end PyLean.CoreLibs.DisMod
