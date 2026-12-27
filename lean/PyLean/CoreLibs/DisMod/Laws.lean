import PyLean.CoreLibs.DisMod.Spec3

/-! Lib/dis.py, CPython 3.15.2: laws that tie `dis` to the assembler, and its functions to each other. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type}
/-! ### EXTENDED_ARG -/

/-- An instruction of the assembler: the opcode, the argument, an unsigned number of 32 bits, and what is in its caches. -/
structure AIns where
  op : Nat
  arg : Nat
  caches : List Nat
/-- `write_instr` and `instr_size`, Python/assemble.c: three, two, one or no EXTENDED_ARG with the higher bytes, then the opcode with the lowest byte and the caches. -/
def AIns.ins (a : AIns) : Ins := ⟨if a.arg ≥ 2 ^ 24 then [a.arg / 2 ^ 24, a.arg / 2 ^ 16 % 256, a.arg / 2 ^ 8 % 256] else if a.arg ≥ 2 ^ 16 then [a.arg / 2 ^ 16, a.arg / 2 ^ 8 % 256] else if a.arg ≥ 2 ^ 8 then [a.arg / 2 ^ 8] else [], a.op, a.arg % 256, a.caches⟩
/-- No EXTENDED_ARG of its own, and the caches of its opcode. -/
def AIns.Ok (a : AIns) : Prop := a.op ≠ 67 ∧ a.arg < 2 ^ 32 ∧ a.caches.length = 2 * cacheN (dop a.op)
/-- The argument as a C int. -/
def cInt (n : Nat) : Int := if n < 2 ^ 31 then n else (n : Int) - 2 ^ 32
/-- The offset of the opcode, its start and its argument, for each instruction; the EXTENDED_ARG are left out. -/
def expect (i : Nat) : List AIns → List Unp
  | [] => []
  | a :: l => ⟨i + 2 * a.ins.exts.length, i, a.op, if dop a.op ∈ Tab.hasarg then some (cInt a.arg) else none⟩ :: expect (i + a.ins.bytes.length) l
theorem ext_sum (a : AIns) (h : a.arg < 2 ^ 32) : (a.ins.low : Int) + lastE 0 a.ins.exts = cInt a.arg := by
  unfold AIns.ins cInt; dsimp only
  split
  · simp only [lastE, ext]
    split <;> split <;> (try split) <;> split <;> omega
  split
  · simp only [lastE, ext]; split <;> split <;> split <;> omega
  split
  · simp only [lastE, ext]; split <;> split <;> omega
  · simp only [lastE]; split <;> omega
theorem pre_filter (i : Nat) (l : List Int) : (preUnits i l).filter (fun u => u.op ≠ 67) = [] := by
  rw [List.filter_eq_nil_iff]; intro u hu; unfold preUnits at hu; rw [List.mem_mapIdx] at hu; obtain ⟨j, _, rfl⟩ := hu; simp [Tab.EXTENDED_ARG]
theorem expect_eq : ∀ (l : List AIns) (i : Nat), (∀ a ∈ l, a.Ok) → (allUnits i (l.map AIns.ins)).filter (fun u => u.op ≠ 67) = expect i l
  | [], i, _ => rfl
  | a :: l, i, h => by
    obtain ⟨h1, h2, _⟩ := h a (by simp)
    rw [List.map_cons]; unfold allUnits expect Ins.units
    rw [List.filter_append, List.filter_append, pre_filter, expect_eq l _ (fun b hb => h b (by simp [hb])), ext_sum a h2]
    have : a.ins.op = a.op := rfl
    simp [this, h1]
/-- `_unpack_opargs` gives back what the assembler wrote: the same opcodes with the same arguments, each at its place. -/
def OpargLaw : Prop := ∀ l : List AIns, (∀ a ∈ l, a.Ok) → (unpack (l.flatMap fun a => a.ins.bytes)).2 = none ∧ (unpack (l.flatMap fun a => a.ins.bytes)).1.filter (fun u => u.op ≠ 67) = expect 0 l
theorem opargLaw_proven : OpargLaw := by
  intro l h
  have h1 := wholes (l.map AIns.ins) (fun n hn => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn; exact ⟨(h a ha).1, (h a ha).2.2⟩) 0 []
  have e : (l.map AIns.ins).flatMap Ins.bytes = l.flatMap fun a => a.ins.bytes := by rw [List.flatMap_map]
  rw [e, List.append_nil] at h1
  have h2 : unpack (l.flatMap fun a => a.ins.bytes) = (allUnits 0 (l.map AIns.ins), none) := by unfold unpack; rw [h1]; simp [unpackFrom]
  rw [h2]; exact ⟨rfl, expect_eq l 0 h⟩

/-! ### No gaps -/

/-- The end of an instruction with its caches, by the original code. -/
def Unp.stop (u : Unp) : Nat := u.offset + 2 + 2 * cacheN (dop u.op)
def Tiles (o : Nat) (us : List Unp) (n : Nat) : Prop := match us with | [] => o = n | u :: l => u.offset = o ∧ Tiles u.stop l n
theorem tiles_append : ∀ (a b : List Unp) (o m n : Nat), Tiles o a m → Tiles m b n → Tiles o (a ++ b) n
  | [], b, o, m, n, h, h' => by have h : o = m := h; subst h; exact h'
  | u :: a, b, o, m, n, h, h' => ⟨h.1, tiles_append a b _ m n h.2 h'⟩
theorem tiles_pre : ∀ (l : List Int) (o : Nat), Tiles o (preUnits o l) (o + 2 * l.length)
  | [], o => rfl
  | a :: l, o => by
    rw [preUnits_cons]; refine ⟨rfl, ?_⟩
    have h := tiles_pre l (o + 2)
    have e : Unp.stop ⟨o, o, Tab.EXTENDED_ARG, some a⟩ = o + 2 := by unfold Unp.stop; dsimp only; rw [cacheN_ext]
    rw [e, List.length_cons, show o + 2 * (l.length + 1) = o + 2 + 2 * l.length by omega]; exact h
theorem runs_len : ∀ (l : List Nat) (e : Int), (runs e l).length = l.length
  | [], _ => rfl
  | a :: l, e => by unfold runs; rw [List.length_cons, runs_len l, List.length_cons]
theorem exts_len (l : List Nat) : (l.flatMap fun e => [Tab.EXTENDED_ARG, e]).length = 2 * l.length := by induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
theorem tiles_ins (n : Ins) (h : n.Valid) (o : Nat) : Tiles o (n.units o) (o + n.bytes.length) := by
  unfold Ins.units
  refine tiles_append _ _ _ _ _ (tiles_pre _ _) ⟨by rw [runs_len], ?_⟩
  show _ = _
  unfold Unp.stop Ins.bytes; rw [List.length_append, exts_len]; simp only [List.length_cons, h.2]; omega
theorem tiles_all : ∀ (l : List Ins) (o : Nat), (∀ n ∈ l, n.Valid) → Tiles o (allUnits o l) (o + (l.flatMap Ins.bytes).length)
  | [], o, _ => by simp [allUnits, Tiles]
  | n :: l, o, h => by
    unfold allUnits; rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc]
    exact tiles_append _ _ _ _ _ (tiles_ins n (h n (by simp)) o) (tiles_all l _ fun m hm => h m (by simp [hm]))
/-- For code of whole instructions, the EXTENDED_ARG included, each item of `_unpack_opargs` begins where the one before ends with its caches, the first at 0, and the last ends where the code ends. -/
def NoGaps : Prop := ∀ l : List Ins, (∀ n ∈ l, n.Valid) → Tiles 0 (unpack (l.flatMap Ins.bytes)).1 (l.flatMap Ins.bytes).length
theorem noGaps_proven : NoGaps := by
  intro l h
  have h1 := wholes l h 0 []
  rw [List.append_nil] at h1
  have h2 : unpack (l.flatMap Ins.bytes) = (allUnits 0 l, none) := by unfold unpack; rw [h1]; simp [unpackFrom]
  rw [h2]; simpa using tiles_all l 0 h

/-! ### `get_instructions`, `Bytecode` and `dis` -/

variable (Q : W U)
/-- For an object whose code has no exception table: `Bytecode(x, first_line=n, adaptive=a)` gives what `get_instructions` gives, and `Bytecode(x, adaptive=a).dis()` prints just these instructions. -/
def AgreeLaw : Prop := ∀ (U : Type) (Q : W U) (x : U) (first : Option Int) (cur : Option Int) (o : Opts) (b : BC U), bcInit Q (x, first, cur, o) = .ok b → b.entries = [] → bcIter Q b = getInstrs Q (x, first, o.adaptive)
theorem agreeLaw_proven : AgreeLaw := by
  intro U Q x first cur o b hb he
  unfold bcInit at hb
  unfold bcIter getInstrs
  cases hg : getCode Q x with
  | error e => rw [hg] at hb; cases hb
  | ok c =>
    rw [hg] at hb; cases hb
    dsimp only at he ⊢
    rw [he]; cases first <;> rfl
/-- What `disassemble` prints for a code object without an exception table is what `print_instructions` makes of `get_instructions`. -/
def PrintLaw : Prop := ∀ (U : Type) (Q : W U) (x : U) (lasti : Int) (o : Opts) (g : Gen (Instr U)), getCode Q x = .ok x → parseTable (Q.code x).exctable = [] → getInstrs Q (x, none, o.adaptive) = .ok g →
  ∃ L, labelsMap ((Q.code x).code, []) = .ok L ∧ disassemble Q (x, lasti, o) = printInstrs (fmtOf o (Q.code x) (startsOf (Q.code x)) (Q.code x).code.length L) lasti [] g
theorem printLaw_proven : PrintLaw := by
  intro U Q x lasti o g hc he hg
  unfold getInstrs at hg; rw [hc] at hg
  unfold disassemble; dsimp only; rw [he]
  have hg : (do let L ← labelsMap ((Q.code x).code, []); let a ← codeArray (Q.code x, o.adaptive); pure (genInstrs Q.rep (cfg (Q.code x) a (startsOf (Q.code x)) 0 (resOf (Q.code x) L))) : R (Gen (Instr U))) = .ok g := hg
  cases hL : labelsMap ((Q.code x).code, []) with
  | error e => rw [hL] at hg; cases hg
  | ok L =>
    rw [hL] at hg
    cases ha : codeArray (Q.code x, o.adaptive) with
    | error e => rw [ha] at hg; cases hg
    | ok a => rw [ha] at hg; cases hg; exact ⟨L, rfl, rfl⟩
end PyLean.CoreLibs.DisMod
