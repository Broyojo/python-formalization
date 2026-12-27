import PyLean.CoreLibs.DisMod.Args

/-! Lib/dis.py, CPython 3.15.2: `_get_instructions_bytes`, :766-819, and the fields of an `Instruction`, :286-432. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type}
/-- `Positions`: lineno, end_lineno, col_offset, end_col_offset. -/
structure Pos where
  line : Option Int := none
  endLine : Option Int := none
  col : Option Int := none
  endCol : Option Int := none
  deriving DecidableEq, Repr
/-- `Instruction`. An entry of `cache` has a name, a size in code units, and the bytes. -/
structure Instr (U : Type) where
  opname : PStr
  opcode : Int
  arg : Option Int
  argval : Val U
  argrepr : PStr
  offset : Int
  start : Int
  startsLine : Bool
  line : Option Int
  label : Option Int := none
  positions : Option Pos := none
  cache : Option (List (PStr × Nat × List Nat)) := none
  deriving DecidableEq, Repr

/-- What `_get_instructions_bytes` is given. `starts` and the labels are dicts, given by their items; `orig` is `original_code`, empty for None. -/
structure GC (U : Type) where
  code : List Nat
  starts : Option (List (Nat × Option Int)) := none
  off : Int := 0
  poss : List Pos := []
  orig : List Nat := []
  res : Option (Res U) := none
/-- `original_code or code`. -/
def GC.walk (c : GC U) : List Nat := if c.orig = [] then c.code else c.orig
/-- :800-808 from `cache_offset` on. -/
def cacheGo (code : List Nat) (o : Nat) : List (String × Nat) → List (PStr × Nat × List Nat)
  | [] => []
  | (n, s) :: l => (cs n, s, (code.drop (o + 2)).take (2 * s)) :: cacheGo code (o + s * 2) l
def cacheOf (code : List Nat) (d o : Nat) : Option (List (PStr × Nat × List Nat)) := if cacheN d ≠ 0 then some (cacheGo code o ((Tab.cacheFormat.lookup d).getD [])) else none
/-- The body of the loop after the lines, for the line `loc`. -/
def mk (rep : U → R PStr) (c : GC U) (loc : Option Int) (starts : Bool) (p : Pos) (u : Unp) : R (Instr U) := do
  let op ← match c.code[u.offset]? with | some b => (.ok b : R Nat) | none => .error ("IndexError", "index out of range")
  let (v, r) ← match c.res with
    | some q => resolve rep q ((op : Int), u.arg, (u.offset : Int))
    | none => .ok (match u.arg with | some a => .int a | none => .none, match u.arg with | some a => dec a | none => cs "None")
  pure { opname := nameOf op, opcode := op, arg := u.arg, argval := v, argrepr := r, offset := u.offset, start := u.start, startsLine := starts, line := loc.map (· + c.off),
         label := c.res.bind fun q => q.label (some (u.offset : Int)), positions := some p, cache := cacheOf c.code (dop u.op) u.offset }
/-- The loop, :784-819, with `local_line_number` and what is left of `co_positions`. -/
def genGo (rep : U → R PStr) (c : GC U) (e : Option (String × String)) (loc : Option Int) (poss : List Pos) : List Unp → Gen (Instr U)
  | [] => ([], e)
  | u :: us =>
    let st := c.starts.bind fun m => m.lookup u.offset
    let loc := st.getD loc
    match mk rep c loc st.isSome (poss.head?.getD {}) u with
    | .error e => ([], some e)
    | .ok i => .cons i (genGo rep c e loc ((poss.drop 1).drop (cacheN (dop u.op))) us)
/-- `_get_instructions_bytes`. -/
def genInstrs (rep : U → R PStr) (c : GC U) : Gen (Instr U) := let g := unpack c.walk; genGo rep c g.2 none c.poss g.1

/-- The line that the last of these instructions with an entry in `starts` has there; None also without any. -/
def lineAt (c : GC U) (p : List Unp) : Option Int := (p.filterMap fun u => c.starts.bind fun m => m.lookup u.offset).getLast?.join
/-- The caches of an instruction with the base `d` at `o`: for each of its entries the bytes of the code that is shown, behind the entries before. -/
def CacheIs' (code : List Nat) (d o : Nat) (r : Option (List (PStr × Nat × List Nat))) : Prop :=
  (cacheN d = 0 → r = none) ∧ (cacheN d ≠ 0 → ∀ f, Tab.cacheFormat.lookup d = some f → r = some (f.mapIdx fun k p => (cs p.1, p.2, (code.drop (o + 2 + 2 * ((f.take k).map (·.2)).sum)).take (2 * p.2))))
/-- The instruction `u`, after the ones in `p`, which end with it. The opcode is the byte at the offset in the code that is shown, the argument comes from the original code. Its position is the one with the number of its code unit. -/
def InstrIs (rep : U → R PStr) (c : GC U) (i : List Unp × Unp) (r : R (Instr U)) : Prop :=
  (c.code[i.2.offset]? = none → r = .error ("IndexError", "index out of range")) ∧ ∀ op, c.code[i.2.offset]? = some op →
    ∀ vr, (∀ q, c.res = some q → ArgIs rep q ((op : Int), i.2.arg, (i.2.offset : Int)) vr) → (c.res = none → vr = .ok (match i.2.arg with | some a => (.int a, dec a) | none => (.none, cs "None"))) →
      (∀ e, vr = .error e → r = .error e) ∧ ∀ v s, vr = .ok (v, s) → ∀ ca, CacheIs' c.code (dop i.2.op) i.2.offset ca →
        r = .ok { opname := nameOf op, opcode := op, arg := i.2.arg, argval := v, argrepr := s, offset := i.2.offset, start := i.2.start, startsLine := (c.starts.bind fun m => m.lookup i.2.offset).isSome
                  line := (lineAt c i.1).map (· + c.off), label := match c.res with | some q => q.labels.lookup (i.2.offset : Int) | none => none
                  positions := some (c.poss[i.2.offset / 2]?.getD {}), cache := ca }
/-- One instruction for each of `_unpack_opargs` of the original code, EXTENDED_ARG included, up to the first exception. -/
def GenIs (rep : U → R PStr) (c : GC U) (r : Gen (Instr U)) : Prop := ∃ us e f, UnpackIs c.walk (us, e) ∧ OnlyP (InstrIs rep c) f ∧ StopIs f e (us.mapIdx fun i u => (us.take (i + 1), u)) r

/-- Each item begins where the caches of the one before end. -/
def Chain (o : Nat) : List Unp → Prop
  | [] => True
  | u :: l => u.offset = o ∧ Chain (o + 2 + 2 * cacheN (dop u.op)) l
theorem chain_from : ∀ (l : List Nat) (i : Nat) (e : Int) (k c : Nat), Chain (i + 2 * c) (unpackFrom i e k c l).1
  | [], i, e, k, c => by unfold unpackFrom; trivial
  | [op], i, e, k, c => by
    unfold unpackFrom; split
    · trivial
    · rename_i h; obtain rfl : c = 0 := by omega
      split
      · trivial
      · exact ⟨rfl, trivial⟩
  | op :: b :: l, i, e, k, c => by
    unfold unpackFrom; split
    · have := chain_from l (i + 2) e k (c - 1); rwa [show i + 2 + 2 * (c - 1) = i + 2 * c by omega] at this
    · rename_i h; obtain rfl : c = 0 := by omega
      dsimp only; split
      · exact ⟨rfl, chain_from l (i + 2) _ _ _⟩
      · exact ⟨rfl, chain_from l (i + 2) _ _ _⟩
theorem chain_unpack (l : List Nat) : Chain 0 (unpack l).1 := chain_from l 0 0 0 0
/-- The sizes of `_cache_format` add up to the number of caches. -/
theorem format_ok : ∀ d < 267, cacheN d ≠ 0 → ∃ f, Tab.cacheFormat.lookup d = some f := by
  have : ∀ d < 267, cacheN d ≠ 0 → (Tab.cacheFormat.lookup d).isSome = true := by decide +kernel
  exact fun d h h1 => Option.isSome_iff_exists.1 (this d h h1)
theorem cacheGo_eq (code : List Nat) : ∀ (f : List (String × Nat)) (o : Nat), cacheGo code o f = f.mapIdx fun k p => (cs p.1, p.2, (code.drop (o + 2 + 2 * ((f.take k).map (·.2)).sum)).take (2 * p.2))
  | [], o => rfl
  | (n, s) :: f, o => by
    unfold cacheGo; rw [cacheGo_eq code f, List.mapIdx_cons]
    congr 1
    congr 1; funext k p; simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [show o + s * 2 + 2 + 2 * ((f.take k).map (·.2)).sum = o + 2 + 2 * (s + ((f.take k).map (·.2)).sum) by omega]
theorem cacheOf_iff (code : List Nat) (d o : Nat) (r : Option (List (PStr × Nat × List Nat))) (hd : cacheN d ≠ 0 → ∃ f, Tab.cacheFormat.lookup d = some f) : CacheIs' code d o r ↔ r = cacheOf code d o := by
  unfold CacheIs' cacheOf
  by_cases h : cacheN d = 0
  · simp [h]
  · obtain ⟨f, hf⟩ := hd h
    simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, ite_true, hf, Option.some.injEq, forall_eq', Option.getD_some, cacheGo_eq]
theorem format_any (d : Nat) (h : cacheN d ≠ 0) : ∃ f, Tab.cacheFormat.lookup d = some f := by
  by_cases h1 : d < 267
  · exact format_ok d h1 h
  · exfalso; apply h; unfold cacheN
    cases hl : Tab.cacheEntries.lookup d with
    | none => rfl
    | some b => have := lookup_mem _ _ _ hl
                have h2 : ∀ p ∈ Tab.cacheEntries, p.1 < 267 := by decide
                exact absurd (h2 _ this) h1
/-- `mk` where the line, the start and the position are looked up. -/
def instrOf (rep : U → R PStr) (c : GC U) (i : List Unp × Unp) : R (Instr U) := mk rep c (lineAt c i.1) (c.starts.bind fun m => m.lookup i.2.offset).isSome (c.poss[i.2.offset / 2]?.getD {}) i.2
theorem instrE (rep : U → R PStr) (c : GC U) : OnlyP (InstrIs rep c) (instrOf rep c) := by
  rintro ⟨p, u⟩ r
  unfold InstrIs instrOf mk; dsimp only
  cases ho : c.code[u.offset]? with
  | none => simp [Bind.bind, Except.bind]
  | some op =>
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq', cacheOf_iff _ _ _ _ (format_any _), forall_eq]
    cases hr : c.res with
    | none => simp only [reduceCtorEq, false_implies, implies_true, true_implies, forall_eq]
              cases u.arg <;> simp [Bind.bind, Except.bind, pure, Except.pure]
    | some q => simp only [reduceCtorEq, false_implies, implies_true, true_implies, forall_eq', Option.some.injEq, (resolveE rep q _ _), forall_eq]
                cases hq : resolve rep q ((op : Int), u.arg, (u.offset : Int)) with
                | error e => obtain ⟨a, b⟩ := e; simp [hq, Bind.bind, Except.bind]
                | ok p => obtain ⟨v, s⟩ := p; simp [hq, Bind.bind, Except.bind, pure, Except.pure, Res.label]
theorem genGo_eq (rep : U → R PStr) (c : GC U) (e : Option (String × String)) : ∀ (us p : List Unp) (o : Nat), o % 2 = 0 → Chain o us → genGo rep c e (lineAt c p) (c.poss.drop (o / 2)) us =
    mapStop (instrOf rep c) e (us.mapIdx fun i u => (p ++ us.take (i + 1), u))
  | [], p, o, _, _ => rfl
  | u :: us, p, o, ho, h => by
    obtain ⟨h1, h2⟩ := h
    have hl : ((c.starts.bind fun m => m.lookup u.offset).getD (lineAt c p)) = lineAt c (p ++ [u]) := by
      unfold lineAt; rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      cases (c.starts.bind fun m => m.lookup u.offset) with
      | none => simp
      | some x => simp
    have hp : (c.poss.drop (o / 2)).head?.getD {} = c.poss[u.offset / 2]?.getD {} := by rw [List.head?_drop, h1]
    rw [List.mapIdx_cons]
    unfold genGo mapStop; dsimp only
    rw [hl, hp]
    have hd : ((c.poss.drop (o / 2)).drop 1).drop (cacheN (dop u.op)) = c.poss.drop ((o + 2 + 2 * cacheN (dop u.op)) / 2) := by rw [List.drop_drop, List.drop_drop]; congr 1; omega
    rw [hd, genGo_eq rep c e us (p ++ [u]) _ (by omega) h2]
    simp only [List.take_succ_cons, List.take_zero, List.append_assoc, List.cons_append, List.nil_append, Nat.zero_add]
    rw [show instrOf rep c (p ++ [u], u) = mk rep c (lineAt c (p ++ [u])) (c.starts.bind fun m => m.lookup u.offset).isSome (c.poss[u.offset / 2]?.getD {}) u from rfl]
    cases mk rep c (lineAt c (p ++ [u])) (c.starts.bind fun m => m.lookup u.offset).isSome (c.poss[u.offset / 2]?.getD {}) u <;> rfl
theorem genE (rep : U → R PStr) : OnlyP (GenIs rep) (genInstrs rep) := by
  intro c r
  have hg := genGo_eq rep c (unpack c.walk).2 (unpack c.walk).1 [] 0 rfl (chain_unpack _)
  simp only [List.nil_append, Nat.zero_div, List.drop_zero] at hg
  unfold GenIs genInstrs; dsimp only
  rw [show (none : Option Int) = lineAt c [] from rfl, hg]
  constructor
  · rintro ⟨us, e, f, h1, h2, h3⟩
    have hf : f = instrOf rep c := funext fun i => ((instrE rep c i _).1 ((h2 i _).2 rfl))
    subst hf
    have := (unpackE _ _).1 h1; rw [← this]; exact (stopE _ _ _ _).1 h3
  · intro h; exact ⟨_, _, _, (unpackE _ _).2 rfl, instrE rep c, (stopE _ _ _ _).2 h⟩

/-! ### The fields, :383-432 -/

/-- `_all_opmap`: the last opcode with a name; the names are all different but `<n>`, which is no name of an opcode. -/
def opNum (n : PStr) : Option Nat := (List.range 267).find? fun i => nameOf i = n ∧ n.head? ≠ some 60
/-- `Instruction.make`, :383-388: the given fields, and the opcode with the name. -/
def make (i : Instr U) : R (Instr U) := match opNum i.opname with | some n => .ok { i with opcode := n } | none => .error ("KeyError", "~")
def baseName (op : Int) : R PStr := do let d ← deoptop op; pure (nameOf (← place d))
/-- `end_offset`, :417-419. -/
def endOffset (i : Instr U) : R Int := do let n ← place i.opcode; pure (i.offset + 2 + cacheSize (nameOf n) * 2)
end PyLean.CoreLibs.DisMod
