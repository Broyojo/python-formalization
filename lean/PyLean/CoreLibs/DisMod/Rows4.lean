import PyLean.CoreLibs.DisMod.Rows3

/-! What the registry names for Lib/dis.py, fourth part: the properties of an instruction that ask another function, stated over the instruction; the dict of labels of the resolver; the labels that `_make_labels_map` stores in the entries; `from_traceback` over its class. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type}

/-! ### `baseopcode`, `baseopname`, `jump_target` -/

/-- `Instruction.baseopcode`, :395-401. -/
def Instr.baseOpcode (i : Instr U) : R Int := deoptop i.opcode
/-- `Instruction.baseopname`, :403-409: `opname[self.baseopcode]`; the lists `opname` and `_all_opname` have the same names. -/
def Instr.baseOpname (i : Instr U) : R PStr := do let d ← i.baseOpcode; pure (nameOf (← place d))
/-- `Instruction.jump_target`, :421-427. -/
def Instr.jumpTarget (i : Instr U) : R (Option Int) := DisMod.jumpTarget i.opcode i.arg i.offset
theorem instrBaseE : OnlyP (fun (i : Instr U) r => DeoptIs i.opcode r) Instr.baseOpcode := fun i r => deoptE i.opcode r
theorem instrNameE : OnlyP (fun (i : Instr U) r => BaseNameIs i.opcode r) Instr.baseOpname := fun i r => baseNameE i.opcode r
theorem instrTargetE : OnlyP (fun (i : Instr U) r => TargetIs (i.opcode, i.arg, i.offset) r) Instr.jumpTarget := fun i r => targetE (i.opcode, i.arg, i.offset) r
/-- FOR_ITER_LIST after an EXTENDED_ARG. -/
def exS : Instr Nat := { opname := cs "FOR_ITER_LIST", opcode := 175, arg := some 300, argval := .int 5, argrepr := cs "to L1", offset := 6, start := 4, startsLine := false, line := some 2, label := some 1 }
/-- Wrong `baseopcode`: the base of the argument, of the offset; the opcode itself; the opcode with the name `opname`. Wrong `baseopname`: the field `opname`; the name of the base of the argument; the name of the opcode. Wrong `jump_target`: from `start_offset`; without the argument; the value `argval`; of the opcode 81; of the base of the argument; the label. -/
theorem instrPropWrong : (let S := (fun (i : Instr Nat) r => DeoptIs i.opcode r);
      ¬ OnlyP S (fun i => deoptop (i.arg.getD 0)) ∧ ¬ OnlyP S (fun i => deoptop i.offset) ∧ ¬ OnlyP S (fun i => .ok i.opcode) ∧ ¬ OnlyP S (fun i => do let j ← make i; pure j.opcode)) ∧
    (let S := (fun (i : Instr Nat) r => BaseNameIs i.opcode r);
      ¬ OnlyP S (fun i => .ok i.opname) ∧ ¬ OnlyP S (fun i => baseName (i.arg.getD 0)) ∧ ¬ OnlyP S (fun i => do pure (nameOf (← place i.opcode)))) ∧
    (let S := (fun (i : Instr Nat) r => TargetIs (i.opcode, i.arg, i.offset) r);
      ¬ OnlyP S (fun i => jumpTarget i.opcode i.arg i.start) ∧ ¬ OnlyP S (fun i => jumpTarget i.opcode (some 0) i.offset) ∧ ¬ OnlyP S (fun i => .ok (match i.argval with | .int n => some n | _ => none)) ∧ ¬ OnlyP S (fun i => jumpTarget 81 i.arg i.offset) ∧ ¬ OnlyP S (fun i => jumpTarget (i.arg.getD 0) i.arg i.offset) ∧ ¬ OnlyP S (fun i => .ok i.label)) :=
  ⟨⟨notOnlyP instrBaseE exS (by decide +kernel), notOnlyP instrBaseE exS (by decide +kernel), notOnlyP instrBaseE exS (by decide +kernel), notOnlyP instrBaseE exS (by decide +kernel)⟩,
    ⟨notOnlyP instrNameE exS (by decide +kernel), notOnlyP instrNameE exS (by decide +kernel), notOnlyP instrNameE exS (by decide +kernel)⟩,
    ⟨notOnlyP instrTargetE exS (by decide +kernel), notOnlyP instrTargetE exS (by decide +kernel), notOnlyP instrTargetE exS (by decide +kernel), notOnlyP instrTargetE exS (by decide +kernel), notOnlyP instrTargetE exS (by decide +kernel), notOnlyP instrTargetE exS (by decide +kernel)⟩⟩
def InstrRow : Prop := (∀ U : Type, OnlyP (fun (i : Instr U) r => DeoptIs i.opcode r) Instr.baseOpcode ∧ OnlyP (fun (i : Instr U) r => BaseNameIs i.opcode r) Instr.baseOpname ∧ OnlyP (fun (i : Instr U) r => TargetIs (i.opcode, i.arg, i.offset) r) Instr.jumpTarget) ∧ (type_of% instrPropWrong)
theorem instrRow_proven : InstrRow := ⟨fun _ => ⟨instrBaseE, instrNameE, instrTargetE⟩, instrPropWrong⟩

/-! ### Labels -/

/-- A resolver whose labels are a dict: each key once. -/
abbrev Resolver (U : Type) := { c : Res U // (c.labels.map (·.1)).Nodup }
/-- `ArgResolver.get_label_for_offset`, :575-576. -/
def getLabel (i : Resolver U × Int) : Option Int := i.1.1.labels.lookup i.2
/-- The value that the dict has for the offset; None if the offset is no key. -/
def GetLabelIs (i : Resolver U × Int) (r : Option Int) : Prop := (∀ n, (i.2, n) ∈ i.1.1.labels → r = some n) ∧ ((∀ n, (i.2, n) ∉ i.1.1.labels) → r = none)
theorem lookup_iff {β : Type} (k : Int) : ∀ l : List (Int × β), (l.map (·.1)).Nodup → ∀ b, l.lookup k = some b ↔ (k, b) ∈ l
  | [], _, b => by simp
  | (a, c) :: l, h, b => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.lookup_cons]
    by_cases e : k = a
    · subst e
      have : ∀ b, (k, b) ∉ l := fun b hb => h.1 (List.mem_map.2 ⟨_, hb, rfl⟩)
      simp [this, eq_comm]
    · have h1 : (k == a) = false := by simpa using e
      rw [h1]; simp only [List.mem_cons, Prod.mk.injEq, e, false_and, false_or]; exact lookup_iff k l h.2 b
theorem getLabelE : OnlyP (GetLabelIs (U := U)) getLabel := by
  rintro ⟨⟨c, hc⟩, x⟩ r
  unfold GetLabelIs getLabel; dsimp only
  have h := lookup_iff x c.labels hc
  cases hl : c.labels.lookup x with
  | none =>
    have h1 : ∀ n, (x, n) ∉ c.labels := fun n hn => by have := (h n).2 hn; rw [hl] at this; cases this
    exact ⟨fun k => k.2 h1, fun e => ⟨fun n hn => absurd hn (h1 n), fun _ => e⟩⟩
  | some n =>
    have h1 := (h n).1 hl
    exact ⟨fun k => k.1 n h1, fun e => ⟨fun m hm => by have := (h m).2 hm; rw [hl] at this; rw [e, this], fun k => absurd h1 (k n)⟩⟩
def exR : Resolver Nat := ⟨{ consts := some [7], labels := [(4, 1), (8, 2)] }, by decide⟩
/-- Wrong `get_label_for_offset`: the label of the next offset; 0 for None; the place of the offset in the dict, from 0; the offset itself; the offset for a label. -/
theorem getLabelWrong : let S := GetLabelIs (U := Nat)
    ¬ OnlyP S (fun i => getLabel (i.1, i.2 + 2)) ∧ ¬ OnlyP S (fun i => some ((getLabel i).getD 0)) ∧ ¬ OnlyP S (fun i => (i.1.1.labels.findIdx? (·.1 = i.2)).map Int.ofNat) ∧ ¬ OnlyP S (fun i => (getLabel i).map fun _ => i.2) ∧ ¬ OnlyP S (fun i => (i.1.1.labels.find? (·.2 = i.2)).map (·.1)) :=
  ⟨notOnlyP getLabelE (exR, 4) (by decide +kernel), notOnlyP getLabelE (exR, 5) (by decide +kernel), notOnlyP getLabelE (exR, 4) (by decide +kernel), notOnlyP getLabelE (exR, 4) (by decide +kernel), notOnlyP getLabelE (exR, 1) (by decide +kernel)⟩

/-- An `_ExceptionTableEntry` after the call: its labels of start, end and target, and its five fields. -/
abbrev LEntry := (Int × Int × Int) × Entry
/-- `_make_labels_map`, :862-875, with its effect on the entries: the dict, as its items in their order, and the entries. After an exception of `findlabels` no entry is touched. -/
def makeLabels (i : List Nat × List Entry) : R (List (Int × Int) × List LEntry) := do let L ← labelsMap i; pure (mapOf L, labeled L i.2)
/-- The dict gives 1, 2, ... to the offsets of `LabelsMapIs` in their order; and each entry, in the same order and with the same fields, has the labels that this dict has for its start, its end and its target. -/
def MakeLabelsIs (i : List Nat × List Entry) (r : R (List (Int × Int) × List LEntry)) : Prop := ∀ m, LabelsMapIs i m → After m r fun L => ∃ d es, r = .ok (d, es) ∧
  d.map (·.1) = L ∧ (∀ (k : Nat) (p : Int × Int), d[k]? = some p → p.2 = (k : Int) + 1) ∧ es.map (·.2) = i.2 ∧ ∀ e ∈ es, ((e.2.start : Int), e.1.1) ∈ d ∧ ((e.2.stop : Int), e.1.2.1) ∈ d ∧ ((e.2.target : Int), e.1.2.2) ∈ d
theorem mapOf_keys (L : List Int) : (mapOf L).map (·.1) = L := by
  apply List.ext_getElem? ; intro k; unfold mapOf; simp only [List.getElem?_map, List.getElem?_mapIdx]; cases L[k]? <;> rfl
theorem mapOf_num (L : List Int) (k : Nat) (p : Int × Int) (h : (mapOf L)[k]? = some p) : p.2 = (k : Int) + 1 := by
  unfold mapOf at h; rw [List.getElem?_mapIdx] at h; cases hk : L[k]? with
  | none => rw [hk] at h; cases h
  | some x => rw [hk] at h; simp only [Option.map_some, Option.some.injEq] at h; rw [← h]
theorem mapOf_mem (L : List Int) (x : Nat) (h : (x : Int) ∈ L) : ((x : Int), labelNo L x) ∈ mapOf L := by
  have h1 := List.idxOf_lt_length_iff.2 h
  refine List.mem_of_getElem? (i := L.idxOf (x : Int)) ?_
  unfold mapOf labelNo labelAt
  rw [List.getElem?_mapIdx, List.getElem?_eq_getElem h1, List.getElem_idxOf h1, ite_eq_left h]; simp
theorem dict_eq (L : List Int) (d : List (Int × Int)) (h1 : d.map (·.1) = L) (h2 : ∀ (k : Nat) (p : Int × Int), d[k]? = some p → p.2 = (k : Int) + 1) : d = mapOf L := by
  apply List.ext_getElem?; intro k
  have h3 : (d[k]?).map (·.1) = L[k]? := by rw [← List.getElem?_map, h1]
  unfold mapOf; rw [List.getElem?_mapIdx, ← h3]
  cases hk : d[k]? with
  | none => rfl
  | some p => rw [← h2 k p hk]; rfl
theorem mapOf_one (L : List Int) (hL : L.Nodup) (x a b : Int) (h1 : (x, a) ∈ mapOf L) (h2 : (x, b) ∈ mapOf L) : a = b := by
  have hn : ((mapOf L).map (·.1)).Nodup := by rw [mapOf_keys]; exact hL
  have := (lookup_iff x _ hn a).2 h1; rw [(lookup_iff x _ hn b).2 h2] at this; exact (Option.some.inj this).symm
theorem makeLabelsE : OnlyP MakeLabelsIs makeLabels := by
  rintro ⟨code, es⟩ r
  unfold MakeLabelsIs makeLabels
  have hm : ∀ P : R (List Int) → Prop, (∀ m, LabelsMapIs (code, es) m → P m) ↔ P (labelsMap (code, es)) := fun P => ⟨fun h => h _ ((labelsMapE _ _).2 rfl), fun h m hm => (labelsMapE _ _).1 hm ▸ h⟩
  rw [hm]
  cases hl : labelsMap (code, es) with
  | error e => obtain ⟨a, b⟩ := e; simp [After, Bind.bind, Except.bind]
  | ok L =>
    have hS := ((labelsMapE (code, es) (.ok L)).2 hl.symm).2
    have hf : labels code ≠ labels code ∨ ∃ l, labels code = .ok l := by
      cases h : labels code with
      | error e => unfold labelsMap at hl; dsimp only at hl; rw [h] at hl; cases hl
      | ok l => exact .inr ⟨l, rfl⟩
    obtain ⟨l, hc⟩ := hf.resolve_left (fun h => h rfl)
    obtain ⟨L', e1, hs, hin⟩ := hS l ((labelsE _ _).2 hc.symm)
    cases e1
    have hn : L.Nodup := hs.imp fun h => by omega
    have hi : ∀ e ∈ es, (e.start : Int) ∈ L ∧ (e.stop : Int) ∈ L ∧ (e.target : Int) ∈ L := fun e he => ⟨(hin _).2 (.inr ⟨e, he, .inl rfl⟩), (hin _).2 (.inr ⟨e, he, .inr (.inl rfl)⟩), (hin _).2 (.inr ⟨e, he, .inr (.inr rfl)⟩)⟩
    show After (.ok L) r _ ↔ r = .ok (mapOf L, labeled L es)
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨d, es', rfl, h1, h2, h3, h4⟩ := h L rfl
      have hd := dict_eq L d h1 h2; subst hd
      congr 2
      dsimp only at h3
      unfold labeled
      rw [← h3, List.map_map]
      refine (List.map_id es').symm.trans (List.map_congr_left fun e he => ?_)
      have h5 : e.2 ∈ es := h3 ▸ List.mem_map.2 ⟨e, he, rfl⟩
      obtain ⟨a, b, c⟩ := h4 e he; obtain ⟨a', b', c'⟩ := hi _ h5
      obtain ⟨⟨x, y, z⟩, q⟩ := e
      have a := mapOf_one L hn _ _ _ a (mapOf_mem L _ a'); have b := mapOf_one L hn _ _ _ b (mapOf_mem L _ b'); have c := mapOf_one L hn _ _ _ c (mapOf_mem L _ c')
      dsimp only at a b c; show ((x, y, z), q) = _; rw [a, b, c]; rfl
    · rintro rfl
      refine ⟨fun e h => (by cases h), fun L' h => ?_⟩
      cases h
      refine ⟨_, _, rfl, mapOf_keys L, mapOf_num L, ?_, ?_⟩
      · unfold labeled; rw [List.map_map]; exact List.map_id es
      · intro e he
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
        obtain ⟨a, b, c⟩ := hi q hq
        exact ⟨mapOf_mem L _ a, mapOf_mem L _ b, mapOf_mem L _ c⟩
/-- A change of the labels of each entry. -/
def onLabels (f : Int × Int × Int → Int × Int × Int) (i : List Nat × List Entry) : R (List (Int × Int) × List LEntry) := do let (d, es) ← makeLabels i; pure (d, es.map fun e => (f e.1, e.2))
/-- Wrong `_make_labels_map`: no label is stored; start and end are swapped; the target has the label of the start; the end that of the offset before; the numbers are from 0; the entries are in the order of their targets; without the targets of jumps in the dict; the labels that are stored are the offsets. -/
theorem makeLabelsWrong : let S := MakeLabelsIs
    ¬ OnlyP S (onLabels fun _ => (0, 0, 0)) ∧ ¬ OnlyP S (onLabels fun t => (t.2.1, t.1, t.2.2)) ∧ ¬ OnlyP S (onLabels fun t => (t.1, t.2.1, t.1)) ∧ ¬ OnlyP S (onLabels fun t => (t.1, t.2.1 - 1, t.2.2)) ∧
    ¬ OnlyP S (fun i => do let (d, es) ← makeLabels i; pure (d.map fun p => (p.1, p.2 - 1), es.map fun e => ((e.1.1 - 1, e.1.2.1 - 1, e.1.2.2 - 1), e.2))) ∧ ¬ OnlyP S (fun i => do let (d, es) ← makeLabels i; pure (d, es.reverse)) ∧
    ¬ OnlyP S (fun i => makeLabels ([], i.2)) ∧ ¬ OnlyP S (fun i => do let (d, es) ← makeLabels i; pure (d, es.map fun e => (((e.2.start : Int), (e.2.stop : Int), (e.2.target : Int)), e.2))) := by
  have h : (∀ g, g ([76, 3], [⟨2, 4, 6, 0, false⟩, ⟨0, 2, 4, 1, true⟩]) ≠ makeLabels ([76, 3], [⟨2, 4, 6, 0, false⟩, ⟨0, 2, 4, 1, true⟩]) → ¬ OnlyP MakeLabelsIs g) := fun g hg => notOnlyP makeLabelsE _ hg
  exact ⟨h _ (by decide +kernel), h _ (by decide +kernel), h _ (by decide +kernel), h _ (by decide +kernel), h _ (by decide +kernel), h _ (by decide +kernel), h _ (by decide +kernel), h _ (by decide +kernel)⟩
/-- The dict that `_make_labels_map` gives is one for `ArgResolver`, and `get_label_for_offset` gives its labels: that of `labelAt`. -/
theorem labels_join (L : List Int) (hL : L.Pairwise (· < ·)) (c : Res U) (x : Int) : ∃ h, getLabel (⟨{ c with labels := mapOf L }, h⟩, x) = (labelAt L x).map Int.ofNat := by
  have hn : L.Nodup := hL.imp fun h => by omega
  have hk : ((mapOf L).map (·.1)).Nodup := by rw [mapOf_keys]; exact hn
  refine ⟨hk, ?_⟩
  unfold getLabel labelAt; dsimp only
  by_cases hx : x ∈ L
  · rw [ite_eq_left hx]
    refine (lookup_iff x _ hk _).2 (List.mem_of_getElem? (i := L.idxOf x) ?_)
    have h1 := List.idxOf_lt_length_iff.2 hx
    unfold mapOf; rw [List.getElem?_mapIdx, List.getElem?_eq_getElem h1, List.getElem_idxOf h1]; rfl
  · rw [ite_eq_right hx]
    cases h : (mapOf L).lookup x with
    | none => rfl
    | some b => exact absurd (by rw [← mapOf_keys L]; exact List.mem_map.2 ⟨_, (lookup_iff x _ hk b).1 h, rfl⟩) hx
def LabelRow : Prop := (∀ U : Type, OnlyP (GetLabelIs (U := U)) getLabel) ∧ OnlyP MakeLabelsIs makeLabels ∧ (∀ (U : Type) (L : List Int), L.Pairwise (· < ·) → ∀ (c : Res U) x, ∃ h, getLabel (⟨{ c with labels := mapOf L }, h⟩, x) = (labelAt L x).map Int.ofNat) ∧ (type_of% getLabelWrong) ∧ (type_of% makeLabelsWrong)
theorem labelRow_proven : LabelRow := ⟨fun _ => getLabelE, makeLabelsE, fun _ => labels_join, getLabelWrong, makeLabelsWrong⟩

/-! ### `Bytecode.from_traceback` -/

/-- What the call of a class gets: the one positional argument and the keyword arguments. A value is a number or a bool. -/
abbrev Kw := List (String × (Int ⊕ Bool))
/-- `from_traceback`, :1093-1100: `cls` is the class that it is called on, any function of the code object and the keywords, with any result. -/
def fromTb {V : Type} (cls : U × Kw → R V) (i : Tb U × Bool × Bool) : R V := cls ((lastTb i.1).1, [("current_offset", .inl (lastTb i.1).2), ("show_caches", .inr i.2.1), ("adaptive", .inr i.2.2)])
/-- The outcome is that of `cls`, called once with the code object of the last frame, and with `current_offset`, which is the `tb_lasti` of the last frame, `show_caches` and `adaptive` as keywords, and no other. -/
def FromTbClsIs {V : Type} (cls : U × Kw → R V) (i : Tb U × Bool × Bool) (r : R V) : Prop := ∀ f, (i.1.1 :: i.1.2).getLast? = some f → r = cls (f.1, [("current_offset", .inl f.2), ("show_caches", .inr i.2.1), ("adaptive", .inr i.2.2)])
theorem fromTbClsE {V : Type} (cls : U × Kw → R V) : OnlyP (FromTbClsIs cls) (fromTb cls) := by
  rintro ⟨⟨a, l⟩, c, d⟩ r; unfold FromTbClsIs fromTb; dsimp only; simp only [last_eq, Option.some.injEq, forall_eq']
/-- `Bytecode` as such a function: an instance has its class; a keyword that is not given has its default. -/
def bytecodeCls (Q : W U) (name : PStr) (i : U × Kw) : R (PStr × BC U) := do
  let b (k : String) : Bool := match i.2.lookup k with | some (.inr b) => b | _ => false
  let n (k : String) : Option Int := match i.2.lookup k with | some (.inl n) => some n | _ => none
  pure (name, ← bcInit Q (i.1, n "first_line", n "current_offset", { caches := b "show_caches", adaptive := b "adaptive", offsets := b "show_offsets", positions := b "show_positions" }))
/-- For `Bytecode` itself, and for a subclass that has its `__init__`, it is an instance of this class with the fields that dis-bytecode states. -/
theorem fromTb_bytecode (Q : W U) (name : PStr) (i : Tb U × Bool × Bool) : fromTb (bytecodeCls Q name) i = (do pure (name, ← bcFromTb Q i)) := rfl
/-- The class that keeps what it gets. -/
def keep (i : Nat × Kw) : R (Nat × Kw) := .ok i
/-- Wrong `from_traceback`: always `Bytecode` (here for the class `S`); the first frame; the options are swapped; `show_offsets` is given too; `current_offset` is left out; the options are left out; an exception of the class is another. -/
theorem fromTbWrong : (∀ Q : W Nat, (∃ b, bcFromTb Q (((1, 0), []), true, false) = .ok b) → ¬ OnlyP (FromTbClsIs (bytecodeCls Q (cs "S"))) (fromTb (bytecodeCls Q (cs "Bytecode")))) ∧
    (let S := FromTbClsIs keep; let f := fromTb keep
      ¬ OnlyP S (fun i => f ((i.1.1, []), i.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.2, i.2.1)) ∧ ¬ OnlyP S (fromTb fun a => keep (a.1, a.2 ++ [("show_offsets", .inr false)])) ∧ ¬ OnlyP S (fromTb fun a => keep (a.1, a.2.tail)) ∧ ¬ OnlyP S (fromTb fun a => keep (a.1, a.2.take 1))) ∧
    ¬ OnlyP (FromTbClsIs (V := Nat) fun _ => .error ("ValueError", "x")) (fun (_ : Tb Nat × Bool × Bool) => .error ("TypeError", "x")) := by
  refine ⟨fun Q ⟨b, hb⟩ => notOnlyP (fromTbClsE _) (((1, 0), []), true, false) ?_, ⟨notOnlyP (fromTbClsE _) (((1, 0), [(12, 2)]), true, false) (by decide +kernel), notOnlyP (fromTbClsE _) (((1, 0), [(12, 2)]), true, false) (by decide +kernel), notOnlyP (fromTbClsE _) (((1, 0), [(12, 2)]), true, false) (by decide +kernel), notOnlyP (fromTbClsE _) (((1, 0), [(12, 2)]), true, false) (by decide +kernel), notOnlyP (fromTbClsE _) (((1, 0), [(12, 2)]), true, false) (by decide +kernel)⟩,
    notOnlyP (fromTbClsE _) (((1, 0), []), true, false) (by decide +kernel)⟩
  rw [fromTb_bytecode, fromTb_bytecode, hb]
  intro h; have h : cs "Bytecode" = cs "S" := congrArg Prod.fst (Except.ok.inj h); revert h; decide +kernel
/-- The hypothesis of the first wrong function holds for the example of dis-bytecode. -/
theorem fromTb_ex : ∃ b, bcFromTb Ql (((1, 0), []), true, false) = .ok b := ⟨_, rfl⟩
def FromTbRow : Prop := (∀ (U V : Type) (cls : U × Kw → R V), OnlyP (FromTbClsIs cls) (fromTb cls)) ∧ (∀ (U : Type) (Q : W U) name, OnlyP (fun i r => ∀ m, FromTbIs Q i m → r = (do pure (name, ← m))) (fromTb (bytecodeCls Q name))) ∧ (type_of% fromTbWrong) ∧ (type_of% fromTb_ex)
theorem fromTbRow_proven : FromTbRow := ⟨fun _ _ => fromTbClsE, fun _ Q name i r => by rw [fromTb_bytecode]; exact ⟨fun h => h _ ((fromTbE Q i _).2 rfl), fun h m hm => by rw [(fromTbE Q i m).1 hm]; exact h⟩, fromTbWrong, fromTb_ex⟩
end PyLean.CoreLibs.DisMod
