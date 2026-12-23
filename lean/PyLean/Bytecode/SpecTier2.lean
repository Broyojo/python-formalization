import PyLean.Bytecode.LawfulBuiltin
import PyLean.Bytecode.SpecFast

/-!
The unary uops and the arithmetic uops the tier-2 optimizer emits, `Python/bytecodes.c:453-475`,
`:606-614`, `:645-655`, `:711-766`, `:845-943`, CPython 3.15.2.

The tier-2 uops run only in a build configured with `--enable-experimental-jit` (the JIT or the
tier-2 interpreter), inside a trace the optimizer built: `Python/optimizer_bytecodes.c` replaces
`_BINARY_OP_ADD_INT` and friends by their `_INPLACE` forms when an operand is a uniquely
referenced temporary, and `_BINARY_OP` for `/` on two known floats by `_BINARY_OP_TRUEDIV_FLOAT*`.
A trace exit restarts the instruction in tier 1 from the state before it, so an exit (`.deopt`)
means the generic form runs.

Identity. The `_INPLACE` forms write the result into one operand object and push that object as
the result. The optimizer emits them only when that operand is uniquely referenced (the asserts
`_PyObject_IsUniquelyReferenced`), so no other reference can see the old value change, and the
object that comes out is one no other code holds, just as a freshly allocated result would be. The
reuse is therefore visible only through `id()` of the result compared with an `id()` taken from
the operand before (which needs a reference to it, so it was not uniquely referenced): the model,
whose ints and floats are values without identity, states the value, which is all that Python can
observe here. For the int forms, a small-int result is never written in place (`FUNC` returns the
cached singleton, as the generic path does), so identity of small ints is unchanged.
-/

namespace PyLean.Bytecode

open Uop

/-! ## `_UNARY_NEGATIVE`, `_UNARY_INVERT` -/

/-- `_UNARY_NEGATIVE` (`Python/bytecodes.c:453-461`) and `_UNARY_INVERT` (`:606-614`), for every
object model and every operand: on success the result of `PyNumber_Negative`/`PyNumber_Invert` is
pushed with the operand above it (`(value -- res, v)`); when the call raises, the exception
propagates with the operand still on the stack (`ERROR_NO_POP`) and the runtime as the call left
it; and `UNARY_NEGATIVE`/`UNARY_INVERT` are each that uop followed by `POP_TOP` (`:451`, `:604`)
on every stack. -/
def UnaryUopRules : Prop := ∀ (e : Env) (regs : Regs) (v : Val) (rest : List Val),
    (∀ r rt, e.om.negative e.ctx v regs.rt = .ok r rt →
      _UNARY_NEGATIVE e ⟨regs, v :: rest⟩ = .ok () ⟨{ regs with rt := rt }, v :: r :: rest⟩) ∧
    (∀ x rt, e.om.negative e.ctx v regs.rt = .error x rt →
      _UNARY_NEGATIVE e ⟨regs, v :: rest⟩ = .error x ⟨{ regs with rt := rt }, v :: rest⟩) ∧
    (∀ r rt, e.om.invert e.ctx v regs.rt = .ok r rt →
      _UNARY_INVERT e ⟨regs, v :: rest⟩ = .ok () ⟨{ regs with rt := rt }, v :: r :: rest⟩) ∧
    (∀ x rt, e.om.invert e.ctx v regs.rt = .error x rt →
      _UNARY_INVERT e ⟨regs, v :: rest⟩ = .error x ⟨{ regs with rt := rt }, v :: rest⟩) ∧
    (∀ s : St, UNARY_NEGATIVE e s = (do _UNARY_NEGATIVE e; POP_TOP) s) ∧
    (∀ s : St, UNARY_INVERT e s = (do _UNARY_INVERT e; POP_TOP) s)

theorem unaryUopRules_proven : UnaryUopRules := by
  intro e regs v rest
  refine ⟨fun r rt h => ?_, fun x rt h => ?_, fun r rt h => ?_, fun x rt h => ?_, fun s => ?_,
    fun s => ?_⟩
  · bc_simp [_UNARY_NEGATIVE, h]
  · bc_simp [_UNARY_NEGATIVE, h]
  · bc_simp [_UNARY_INVERT, h]
  · bc_simp [_UNARY_INVERT, h]
  · obtain ⟨regs', stack⟩ := s
    cases stack with
    | nil => bc_simp [UNARY_NEGATIVE, _UNARY_NEGATIVE]
    | cons v rest =>
      cases hg : e.om.negative e.ctx v regs'.rt <;> bc_simp [UNARY_NEGATIVE, _UNARY_NEGATIVE, POP_TOP, hg]
  · obtain ⟨regs', stack⟩ := s
    cases stack with
    | nil => bc_simp [UNARY_INVERT, _UNARY_INVERT]
    | cons v rest =>
      cases hg : e.om.invert e.ctx v regs'.rt <;> bc_simp [UNARY_INVERT, _UNARY_INVERT, POP_TOP, hg]

/-! ## `_UNARY_NEGATIVE_FLOAT_INPLACE` -/

/-- `_UNARY_NEGATIVE_FLOAT_INPLACE` (`Python/bytecodes.c:465-475`, tier 2): on an exact float `x`
it pushes `-x` (the sign bit flipped, so `-0.0` for `0.0` and a NaN keeps its payload) with
`NULL` above it, and nothing can fail; followed by the `POP_TOP` the optimizer leaves after it,
it gives exactly what `_UNARY_NEGATIVE` + `POP_TOP` gives for every object model whose
`PyNumber_Negative` on a float is `float_neg` (`Objects/floatobject.c:807-812`, `-v->ob_fval`),
which the builtin model is. -/
def NegFloatInplaceRules : Prop :=
  (∀ (regs : Regs) (rest : List Val) (x : UInt64),
    _UNARY_NEGATIVE_FLOAT_INPLACE ⟨regs, .float x :: rest⟩ =
      .ok () ⟨regs, .null :: .float (fneg x) :: rest⟩) ∧
  (∀ (e : Env) (regs : Regs) (rest : List Val) (x : UInt64),
    (∀ rt, e.om.negative e.ctx (.float x) rt = .ok (.float (fneg x)) rt) →
    (do _UNARY_NEGATIVE_FLOAT_INPLACE; POP_TOP) ⟨regs, .float x :: rest⟩ =
      (do _UNARY_NEGATIVE e; POP_TOP) ⟨regs, .float x :: rest⟩) ∧
  (∀ (P : Program) ctx (x : UInt64) rt,
    (Proto.builtinOM P).negative ctx (.float x) rt = .ok (.float (fneg x)) rt)

theorem negFloatInplaceRules_proven : NegFloatInplaceRules := by
  refine ⟨fun regs rest x => ?_, fun e regs rest x h => ?_, fun P ctx x rt => rfl⟩
  · bc_simp [_UNARY_NEGATIVE_FLOAT_INPLACE]
  · bc_simp [_UNARY_NEGATIVE_FLOAT_INPLACE, _UNARY_NEGATIVE, POP_TOP, h]

/-! ## `_GUARD_NOS_OVERFLOWED`, `_GUARD_TOS_OVERFLOWED` -/

/-- `_GUARD_NOS_OVERFLOWED` (`Python/bytecodes.c:645-649`) and `_GUARD_TOS_OVERFLOWED`
(`:651-655`), on the exact int their `assert` requires (the optimizer emits them in place of
`_GUARD_NOS_INT`/`_GUARD_TOS_INT` for a value it knows to be an exact int,
`Python/optimizer_bytecodes.c:207-229`): each passes, changing nothing, exactly when the int is
compact (one 30-bit digit) and otherwise exits with the state unchanged; so on an exact int each
behaves as the guard it replaces. -/
def OverflowedGuardRules : Prop := ∀ (regs : Regs) (rest : List Val) (i : Int) (y : Val),
  (Compact i → _GUARD_TOS_OVERFLOWED ⟨regs, .int i :: rest⟩ = .ok () ⟨regs, .int i :: rest⟩) ∧
  (¬ Compact i → _GUARD_TOS_OVERFLOWED ⟨regs, .int i :: rest⟩ = .error .deopt ⟨regs, .int i :: rest⟩) ∧
  (Compact i → _GUARD_NOS_OVERFLOWED ⟨regs, y :: .int i :: rest⟩ = .ok () ⟨regs, y :: .int i :: rest⟩) ∧
  (¬ Compact i →
    _GUARD_NOS_OVERFLOWED ⟨regs, y :: .int i :: rest⟩ = .error .deopt ⟨regs, y :: .int i :: rest⟩) ∧
  _GUARD_TOS_OVERFLOWED ⟨regs, .int i :: rest⟩ = _GUARD_TOS_INT ⟨regs, .int i :: rest⟩ ∧
  _GUARD_NOS_OVERFLOWED ⟨regs, y :: .int i :: rest⟩ = _GUARD_NOS_INT ⟨regs, y :: .int i :: rest⟩

theorem overflowedGuardRules_proven : OverflowedGuardRules := by
  intro regs rest i y
  have ht := guardTop_one regs rest (fun l => match l with
    | [.int v] => pure !(isCompact v) | [_] => fault "_GUARD_TOS_OVERFLOWED on a non-int"
    | _ => fault "arity") (.int i) (!(isCompact i)) rfl
  have hn := guardTop_two regs rest (fun l => match l with
    | [.int l, _] => pure !(isCompact l) | [_, _] => fault "_GUARD_NOS_OVERFLOWED on a non-int"
    | _ => fault "arity") (.int i) y (!(isCompact i)) rfl
  have ht' := intKind.tos_eval regs rest (.int i)
  have hn' := intKind.nos_eval regs rest (.int i) y
  have hT : _GUARD_TOS_OVERFLOWED ⟨regs, .int i :: rest⟩ = _ := ht
  have hN : _GUARD_NOS_OVERFLOWED ⟨regs, y :: .int i :: rest⟩ = _ := hn
  simp only [intKind] at ht' hn'
  rw [hT, hN, ht', hn']
  by_cases hc : Compact i
  · have := (isCompact_iff i).2 hc
    simp [this, hc, notCompactInt]
  · have := (isCompact_false i).2 hc
    simp [this, hc, notCompactInt]

/-! ## The compact-int `_INPLACE` uops -/

/-- The 64-bit one-digit test of `INT_INPLACE_OP` is `_PyLong_IsCompact`'s range on every value a
`Py_ssize_t` sum, difference or product of two compact ints can take. -/
theorem oneDigit_eq (x : Int) (h1 : -(2 ^ 62 : Int) < x) (h2 : x < 2 ^ 62) :
    oneDigit x = isCompact x := by
  have p30 : (2 : Int) ^ 30 = 1073741824 := rfl
  have p62 : (2 : Int) ^ 62 = 4611686018427387904 := rfl
  rw [p62] at h1 h2
  unfold oneDigit isCompact
  rw [p30]
  by_cases hx : 0 ≤ x
  · have e : x % 18446744073709551616 = x := Int.emod_eq_of_lt hx (by omega)
    rw [e]
    have e2 : (x + 1073741823) % 18446744073709551616 = x + 1073741823 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [e2]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h; exact ⟨by omega, by omega⟩
    · intro h; omega
  · have e : x % 18446744073709551616 = x + 18446744073709551616 := by omega
    rw [e]
    by_cases hm : -1073741823 ≤ x
    · have e2 : (x + 18446744073709551616 + 1073741823) % 18446744073709551616 = x + 1073741823 := by
        omega
      rw [e2]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · intro h; exact ⟨by omega, by omega⟩
      · intro h; omega
    · have e2 : (x + 18446744073709551616 + 1073741823) % 18446744073709551616 =
          x + 18446744073709551616 + 1073741823 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [e2]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · intro h; omega
      · intro h; omega

theorem compact_bound {a : Int} (h : Compact a) : -(2 ^ 30 : Int) < a ∧ a < 2 ^ 30 := h

theorem natAbs_lt_of_compact {a : Int} (h : Compact a) : a.natAbs < 2 ^ 30 := by
  obtain ⟨h1, h2⟩ := h
  have p30 : (2 : Int) ^ 30 = 1073741824 := rfl
  have q30 : (2 : Nat) ^ 30 = 1073741824 := rfl
  rw [p30] at h1 h2
  rw [q30]
  omega

theorem mul_bound {a b : Int} (ha : Compact a) (hb : Compact b) :
    -(2 ^ 62 : Int) < a * b ∧ a * b < 2 ^ 62 := by
  have h1 := natAbs_lt_of_compact ha
  have h2 := natAbs_lt_of_compact hb
  have h3 : (a * b).natAbs < 2 ^ 60 := by
    rw [Int.natAbs_mul]
    calc a.natAbs * b.natAbs < 2 ^ 30 * 2 ^ 30 :=
          Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ 60 := rfl
  have p62 : (2 : Int) ^ 62 = 4611686018427387904 := rfl
  have q60 : (2 : Nat) ^ 60 = 1152921504606846976 := rfl
  rw [q60] at h3
  rw [p62]
  omega

/-- An operator whose value on compact ints stays within `Py_ssize_t` with room to spare. -/
def SmallOp (op : Int → Int → Int) : Prop :=
  ∀ a b, Compact a → Compact b → -(2 ^ 62 : Int) < op a b ∧ op a b < 2 ^ 62

theorem smallOp_add : SmallOp (· + ·) := fun a b ha hb => by
  show -(2 ^ 62 : Int) < a + b ∧ a + b < 2 ^ 62
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  have p30 : (2 : Int) ^ 30 = 1073741824 := rfl
  have p62 : (2 : Int) ^ 62 = 4611686018427387904 := rfl
  rw [p30] at h1 h2 h3 h4; rw [p62]; constructor <;> omega
theorem smallOp_sub : SmallOp (· - ·) := fun a b ha hb => by
  show -(2 ^ 62 : Int) < a - b ∧ a - b < 2 ^ 62
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb
  have p30 : (2 : Int) ^ 30 = 1073741824 := rfl
  have p62 : (2 : Int) ^ 62 = 4611686018427387904 := rfl
  rw [p30] at h1 h2 h3 h4; rw [p62]; constructor <;> omega
theorem smallOp_mul : SmallOp (· * ·) := fun _ _ ha hb => mul_bound ha hb

/-- A compact-int `_INPLACE` uop `m imm` (`imm` being `_Py_IsImmortal(target)`), its tier-1
counterpart `base` (with the two `_POP_TOP_INT` folded in), the operator, and which operand is the
target. On compact operands `a` (left) and `b` (right):
* the in-place branch: a target that is not immortal, a result that is not a small int and fits
  one digit leaves `res` = the result and the target's slot reading the result (the object was
  overwritten), the other slot its operand;
* the `FUNC` branch: an immortal target or a small-int result leaves the result with both operands
  as they were;
* a result outside one digit exits (`EXIT_IF(PyStackRef_IsNull(res))`);
* with the two pops the optimizer leaves after it (`_POP_TOP_NOP`), the uop is its tier-1
  counterpart whenever the result is compact, and both exit otherwise. -/
def IntInplace (m : Bool → M Unit) (base : M Unit) (op : Int → Int → Int) (right : Bool) : Prop :=
  ∀ (imm : Bool) (regs : Regs) (rest : List Val) (a b : Int), Compact a → Compact b →
    (imm = false → isSmallInt (op a b) = false → Compact (op a b) →
      m imm ⟨regs, .int b :: .int a :: rest⟩ =
        .ok () ⟨regs, .int (if right then op a b else b) :: .int (if right then a else op a b) ::
          .int (op a b) :: rest⟩) ∧
    ((imm = true ∨ isSmallInt (op a b) = true) → Compact (op a b) →
      m imm ⟨regs, .int b :: .int a :: rest⟩ =
        .ok () ⟨regs, .int b :: .int a :: .int (op a b) :: rest⟩) ∧
    (¬ Compact (op a b) → Deopts (m imm ⟨regs, .int b :: .int a :: rest⟩)) ∧
    (Compact (op a b) →
      (do m imm; POP_TOP; POP_TOP) ⟨regs, .int b :: .int a :: rest⟩ =
        base ⟨regs, .int b :: .int a :: rest⟩) ∧
    (¬ Compact (op a b) → Deopts (base ⟨regs, .int b :: .int a :: rest⟩))

theorem intInplace_of (op : Int → Int → Int) (hop : SmallOp op) (right : Bool)
    (m : Bool → M Unit) (hm : ∀ imm, m imm = stk 2 3 (intInplaceBody op right imm))
    (base : M Unit) (hb : base = stk 2 1 fun
      | [.int l, .int r] => compactResult (op l r)
      | _ => fault "not ints") :
    IntInplace m base op right := by
  intro imm regs rest a b ha hb'
  have hd : oneDigit (op a b) = isCompact (op a b) :=
    oneDigit_eq _ (hop a b ha hb').1 (hop a b ha hb').2
  refine ⟨fun himm hsm hc => ?_, fun hor hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · have hc' := (isCompact_iff _).2 hc
    rw [hm]
    cases right <;> bc_simp [intInplaceBody, himm, hsm, hd, hc']
  · have hc' := (isCompact_iff _).2 hc
    rw [hm]
    rcases hor with h | h
    · subst h
      cases right <;> bc_simp [intInplaceBody, compactResult, hc']
    · cases right <;> bc_simp [intInplaceBody, compactResult, hc', h]
  · have hc' := (isCompact_false _).2 hc
    rw [hm]
    refine ⟨⟨regs, rest⟩, ?_⟩
    cases right <;> cases imm <;> bc_simp [intInplaceBody, compactResult, hc', hd]
  · have hc' := (isCompact_iff _).2 hc
    rw [hm, hb]
    cases right <;> cases imm <;> cases hs : isSmallInt (op a b) <;>
      bc_simp [intInplaceBody, compactResult, hc', hd, hs, POP_TOP]
  · have hc' := (isCompact_false _).2 hc
    rw [hb]
    exact ⟨⟨regs, rest⟩, by bc_simp [compactResult, hc']⟩

/-- The six compact-int `_INPLACE` uops, `Python/bytecodes.c:711-766` with `INT_INPLACE_OP`,
`Python/ceval_macros.h:650-679`: `_BINARY_OP_ADD_INT_INPLACE`, `_SUBTRACT_`, `_MULTIPLY_` write
into the left operand, the `_RIGHT` forms into the right one; each is stated by `IntInplace`
against `_BINARY_OP_ADD_INT`, `_SUBTRACT_INT`, `_MULTIPLY_INT` (`:657-700`), for both answers of
`_Py_IsImmortal`. -/
def IntInplaceRules : Prop :=
  IntInplace _BINARY_OP_ADD_INT_INPLACE _BINARY_OP_ADD_INT (· + ·) false ∧
  IntInplace _BINARY_OP_SUBTRACT_INT_INPLACE _BINARY_OP_SUBTRACT_INT (· - ·) false ∧
  IntInplace _BINARY_OP_MULTIPLY_INT_INPLACE _BINARY_OP_MULTIPLY_INT (· * ·) false ∧
  IntInplace _BINARY_OP_ADD_INT_INPLACE_RIGHT _BINARY_OP_ADD_INT (· + ·) true ∧
  IntInplace _BINARY_OP_SUBTRACT_INT_INPLACE_RIGHT _BINARY_OP_SUBTRACT_INT (· - ·) true ∧
  IntInplace _BINARY_OP_MULTIPLY_INT_INPLACE_RIGHT _BINARY_OP_MULTIPLY_INT (· * ·) true

theorem intInplaceRules_proven : IntInplaceRules :=
  ⟨intInplace_of _ smallOp_add false _ (fun _ => rfl) _ rfl,
   intInplace_of _ smallOp_sub false _ (fun _ => rfl) _ rfl,
   intInplace_of _ smallOp_mul false _ (fun _ => rfl) _ rfl,
   intInplace_of _ smallOp_add true _ (fun _ => rfl) _ rfl,
   intInplace_of _ smallOp_sub true _ (fun _ => rfl) _ rfl,
   intInplace_of _ smallOp_mul true _ (fun _ => rfl) _ rfl⟩

/-! ## The float `_INPLACE` uops -/

/-- A float `_INPLACE` uop on two exact floats `a` (left) and `b` (right): it leaves
`res` = `f a b` with `NULL` in the target's slot and the other operand as it was; with the two pops
after it, it is its tier-1 counterpart `base` (`f` being `fadd`, `fsub`, `fmul`: the binary64
operation, `left` first).

Scope: NaN sign and payload are outside the model (`Binary64.F64.add` and `mul` give the canonical
quiet NaN for any NaN operand, and the difftest compares floats by `repr`). On x86-64 GCC compiles
`right->ob_fval = left + right` of the `_RIGHT` forms of `+` and `*` with the operands of the
machine instruction swapped, so `nan + (-nan)` there returns the right operand's NaN where the
tier-1 uop returns the left one's (observed on 3.15.2 built with
`--enable-experimental-jit=interpreter`); C and Python leave that choice unspecified. -/
def FloatInplace (m base : M Unit) (f : UInt64 → UInt64 → UInt64) (right : Bool) : Prop :=
  ∀ (regs : Regs) (rest : List Val) (a b : UInt64),
    m ⟨regs, .float b :: .float a :: rest⟩ =
      .ok () ⟨regs, (if right then .null else .float b) :: (if right then .float a else .null) ::
        .float (f a b) :: rest⟩ ∧
    (do m; POP_TOP; POP_TOP) ⟨regs, .float b :: .float a :: rest⟩ = base ⟨regs, .float b :: .float a :: rest⟩

theorem floatInplace_of (f : UInt64 → UInt64 → UInt64) (right : Bool) (m base : M Unit)
    (hm : m = stk 2 3 (floatInplaceBody f right))
    (hb : base = stk 2 1 fun
      | [.float l, .float r] => pure [.float (f l r)]
      | _ => fault "not floats") : FloatInplace m base f right := by
  intro regs rest a b
  subst hm hb
  cases right <;> exact ⟨by bc_simp [floatInplaceBody], by bc_simp [floatInplaceBody, POP_TOP]⟩

/-- The six float `_INPLACE` uops, `Python/bytecodes.c:845-896` with `FLOAT_INPLACE_OP`,
`Python/ceval_macros.h:599-613`: the left-target forms of `+`, `-`, `*` and the right-target forms,
each against `_BINARY_OP_ADD_FLOAT`, `_SUBTRACT_FLOAT`, `_MULTIPLY_FLOAT` (`:778-836`). -/
def FloatInplaceRules : Prop :=
  FloatInplace _BINARY_OP_ADD_FLOAT_INPLACE _BINARY_OP_ADD_FLOAT fadd false ∧
  FloatInplace _BINARY_OP_SUBTRACT_FLOAT_INPLACE _BINARY_OP_SUBTRACT_FLOAT fsub false ∧
  FloatInplace _BINARY_OP_MULTIPLY_FLOAT_INPLACE _BINARY_OP_MULTIPLY_FLOAT fmul false ∧
  FloatInplace _BINARY_OP_ADD_FLOAT_INPLACE_RIGHT _BINARY_OP_ADD_FLOAT fadd true ∧
  FloatInplace _BINARY_OP_SUBTRACT_FLOAT_INPLACE_RIGHT _BINARY_OP_SUBTRACT_FLOAT fsub true ∧
  FloatInplace _BINARY_OP_MULTIPLY_FLOAT_INPLACE_RIGHT _BINARY_OP_MULTIPLY_FLOAT fmul true

theorem floatInplaceRules_proven : FloatInplaceRules :=
  ⟨floatInplace_of _ _ _ _ rfl rfl, floatInplace_of _ _ _ _ rfl rfl, floatInplace_of _ _ _ _ rfl rfl,
   floatInplace_of _ _ _ _ rfl rfl, floatInplace_of _ _ _ _ rfl rfl, floatInplace_of _ _ _ _ rfl rfl⟩

/-! ## `_BINARY_OP_TRUEDIV_FLOAT*` -/

/-- The environment of a generic `BINARY_OP` for `/` (`NB_TRUE_DIVIDE` = 11) on the builtin
object model. -/
def divEnv (P : Program) (ctx : Ctx) (op : Op) (ti : Nat) (cache : List Val) : Env :=
  { P := P, om := Proto.builtinOM P, ctx := ctx, opcode := op, oparg := 11, this := ti, cache := cache }

/-- The three float division uops on two exact floats `a` (left) and `b` (right):
* a divisor that is not zero (`F64.eq` with `0.0` false: a NaN, an infinity or any non-zero value)
  leaves the binary64 quotient `a / b` as `res`, with `l`, `r` as in `floatInplaceBody` (both
  operands for `_BINARY_OP_TRUEDIV_FLOAT`);
* a zero divisor (`0.0` or `-0.0`) raises `ZeroDivisionError` with the core's message and keeps both
  operands on the stack (`ERROR_NO_POP`), the runtime as the raise left it;
* on a non-zero divisor, with the two pops after it, each is the generic `BINARY_OP` for `/` of the
  builtin object model (`float_div`, `Objects/floatobject.c:572-584`). -/
def TruedivTier2Rules : Prop := ∀ (regs : Regs) (rest : List Val) (a b : UInt64),
  (Binary64.F64.eq (toF b) Binary64.d0 = false →
    _BINARY_OP_TRUEDIV_FLOAT ⟨regs, .float b :: .float a :: rest⟩ =
      .ok () ⟨regs, .float b :: .float a :: .float (fdiv a b) :: rest⟩ ∧
    _BINARY_OP_TRUEDIV_FLOAT_INPLACE ⟨regs, .float b :: .float a :: rest⟩ =
      .ok () ⟨regs, .float b :: .null :: .float (fdiv a b) :: rest⟩ ∧
    _BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT ⟨regs, .float b :: .float a :: rest⟩ =
      .ok () ⟨regs, .null :: .float a :: .float (fdiv a b) :: rest⟩ ∧
    ∀ (P : Program) (ctx : Ctx) (op : Op) (ti : Nat) (cache : List Val),
      let e := divEnv P ctx op ti cache
      (do _BINARY_OP_TRUEDIV_FLOAT; POP_TOP; POP_TOP) ⟨regs, .float b :: .float a :: rest⟩ =
        BINARY_OP e ⟨regs, .float b :: .float a :: rest⟩ ∧
      (do _BINARY_OP_TRUEDIV_FLOAT_INPLACE; POP_TOP; POP_TOP) ⟨regs, .float b :: .float a :: rest⟩ =
        BINARY_OP e ⟨regs, .float b :: .float a :: rest⟩ ∧
      (do _BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT; POP_TOP; POP_TOP) ⟨regs, .float b :: .float a :: rest⟩ =
        BINARY_OP e ⟨regs, .float b :: .float a :: rest⟩) ∧
  (Binary64.F64.eq (toF b) Binary64.d0 = true → ∀ x rt,
    (raiseS "ZeroDivisionError" "float division by zero" : RM (List Val)) regs.rt = .error x rt →
    _BINARY_OP_TRUEDIV_FLOAT ⟨regs, .float b :: .float a :: rest⟩ =
      .error x ⟨{ regs with rt := rt }, .float b :: .float a :: rest⟩ ∧
    _BINARY_OP_TRUEDIV_FLOAT_INPLACE ⟨regs, .float b :: .float a :: rest⟩ =
      .error x ⟨{ regs with rt := rt }, .float b :: .float a :: rest⟩ ∧
    _BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT ⟨regs, .float b :: .float a :: rest⟩ =
      .error x ⟨{ regs with rt := rt }, .float b :: .float a :: rest⟩)

theorem floatDiv_ok (P : Program) (ctx : Ctx) (a b : UInt64) (rt : Rt)
    (hz : Binary64.F64.eq (toF b) Binary64.d0 = false) :
    (Proto.builtinOM P).binaryOp ctx 11 (.float a) (.float b) rt = .ok (.float (fdiv a b)) rt :=
  binary_float (Proto.mkOM P 23) ctx 11 a b rt _ (by decide) (by
    show Proto.floatBinary 11 a b rt = _
    unfold Proto.floatBinary
    simp [hz, fdiv, pure, EStateM.pure])

theorem truedivTier2Rules_proven : TruedivTier2Rules := by
  intro regs rest a b
  constructor
  · intro hz
    have hc : truedivCore a b = .ok (fdiv a b) := by simp [truedivCore, hz]
    refine ⟨by bc_simp [_BINARY_OP_TRUEDIV_FLOAT, hc],
      by bc_simp [_BINARY_OP_TRUEDIV_FLOAT_INPLACE, floatInplaceDivBody, hc],
      by bc_simp [_BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT, floatInplaceDivBody, hc],
      fun P ctx op ti cache => ?_⟩
    have hd := floatDiv_ok P ctx a b regs.rt hz
    refine ⟨?_, ?_, ?_⟩ <;>
      bc_simp [_BINARY_OP_TRUEDIV_FLOAT, _BINARY_OP_TRUEDIV_FLOAT_INPLACE,
        _BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT, floatInplaceDivBody, hc, POP_TOP, BINARY_OP,
        _SPECIALIZE_BINARY_OP, _BINARY_OP, divEnv, hd]
  · intro hz x rt hr
    have hc : truedivCore a b = .error "float division by zero" := by simp [truedivCore, hz]
    refine ⟨?_, ?_, ?_⟩ <;>
      bc_simp [_BINARY_OP_TRUEDIV_FLOAT, _BINARY_OP_TRUEDIV_FLOAT_INPLACE,
        _BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT, floatInplaceDivBody, hc, hr]

end PyLean.Bytecode

namespace PyLean.Bytecode

open Uop

/-! ## The zero-divisor message of the tier-2 division uops (refuted agreement) -/

open Proto in

theorem binary_float_err (om : ObjModel) (ctx : Ctx) (nb : Nat) (a b : UInt64) (rt : Rt) (x : Err)
    (rt' : Rt) (hnb : nb < 13)
    (h : Proto.floatBinary nb a b rt = .error x rt') :
    Proto.binaryOpImpl om ctx nb (.float a) (.float b) rt = .error x rt' := by
  have h26 : (nb == 26) = false := by simp; omega
  have hi : ¬ nb ≥ 13 := by omega
  simp only [binaryOpImpl, h26]
  simp [hi, typeOf, immType, userLookup_cls, isSubtype, mroOf, payload, bind, EStateM.bind,
    pure, EStateM.pure, builtinBinary, intOf, h]

/-- `raiseS` does the same at every result type. -/
theorem raiseS_cast {α β : Type} (c m : String) (rt : Rt) (x : Err) (rt' : Rt)
    (h : (raiseS c m : RM α) rt = .error x rt') : (raiseS c m : RM β) rt = .error x rt' := by
  unfold raiseS raiseVal at *
  show EStateM.bind (newExc (.cls c) [.str m]) (fun v => EStateM.bind (setObject v)
    (fun e => (throw (Err.exc e) : RM β))) rt = _
  change EStateM.bind (newExc (.cls c) [.str m]) (fun v => EStateM.bind (setObject v)
    (fun e => (throw (Err.exc e) : RM α))) rt = _ at h
  simp only [EStateM.bind] at h ⊢
  split at h
  · split at h
    · simp only [throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw,
        EStateM.Result.error.injEq] at h ⊢
      exact h
    · simp only [EStateM.Result.error.injEq] at h ⊢; exact h
  · simp only [EStateM.Result.error.injEq] at h ⊢; exact h

theorem eq_zero_zero : Binary64.F64.eq (toF 0) Binary64.d0 = true := by
  simp [toF, Binary64.d0, Binary64.F64.zero, Binary64.F64.eq, Binary64.F64.isNaN, Binary64.F64.isInf,
    Binary64.F64.ofBits, Binary64.F64.bexp, Binary64.F64.frac]

/-- `float_div` on a zero divisor, as the builtin model runs it: `ZeroDivisionError("division by
zero")` (`Objects/floatobject.c:577-581`). -/
theorem floatDiv_zero (P : Program) (ctx : Ctx) (a : UInt64) (rt : Rt) :
    (Proto.builtinOM P).binaryOp ctx 11 (.float a) (.float 0) rt =
      (raiseS "ZeroDivisionError" "division by zero" : RM Val) rt := by
  cases hr : (raiseS "ZeroDivisionError" "division by zero" : RM Val) rt with
  | ok v rt' =>
    simp [raiseS, raiseVal, bind, EStateM.bind, throw, throwThe, MonadExcept.throw, EStateM.throw,
      MonadExceptOf.throw] at hr
    split at hr <;> (try split at hr) <;> simp_all
  | error x rt' =>
    refine binary_float_err (Proto.mkOM P 23) ctx 11 a 0 rt x rt' (by decide) ?_
    unfold Proto.floatBinary
    simp only [eq_zero_zero, ite_true, Binary64.zeroDiv]
    exact raiseS_cast _ _ _ _ _ hr

/-- On every pair of floats, `_BINARY_OP_TRUEDIV_FLOAT` (`Python/bytecodes.c:900-921`) followed by
the two pops behaves as the generic `BINARY_OP` for `/` on the builtin object model. Refuted: on a
zero divisor the tier-2 uop raises `ZeroDivisionError('float division by zero')` (`:908-909`)
where `float_div` raises `ZeroDivisionError('division by zero')`. -/
def TruedivFloatAgrees : Prop := ∀ (P : Program) (ctx : Ctx) (op : Op) (ti : Nat) (cache : List Val)
    (regs : Regs) (rest : List Val) (a b : UInt64),
  (do _BINARY_OP_TRUEDIV_FLOAT; POP_TOP; POP_TOP) ⟨regs, .float b :: .float a :: rest⟩ =
    BINARY_OP (divEnv P ctx op ti cache) ⟨regs, .float b :: .float a :: rest⟩

/-- As `TruedivFloatAgrees`, for `_BINARY_OP_TRUEDIV_FLOAT_INPLACE` (`:923-932`, whose
`FLOAT_INPLACE_DIVOP` has the same literal, `Python/ceval_macros.h:629-630`). Refuted. -/
def TruedivFloatInplaceAgrees : Prop := ∀ (P : Program) (ctx : Ctx) (op : Op) (ti : Nat)
    (cache : List Val) (regs : Regs) (rest : List Val) (a b : UInt64),
  (do _BINARY_OP_TRUEDIV_FLOAT_INPLACE; POP_TOP; POP_TOP) ⟨regs, .float b :: .float a :: rest⟩ =
    BINARY_OP (divEnv P ctx op ti cache) ⟨regs, .float b :: .float a :: rest⟩

/-- As `TruedivFloatAgrees`, for `_BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT` (`:934-943`). Refuted. -/
def TruedivFloatInplaceRightAgrees : Prop := ∀ (P : Program) (ctx : Ctx) (op : Op) (ti : Nat)
    (cache : List Val) (regs : Regs) (rest : List Val) (a b : UInt64),
  (do _BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT; POP_TOP; POP_TOP) ⟨regs, .float b :: .float a :: rest⟩ =
    BINARY_OP (divEnv P ctx op ti cache) ⟨regs, .float b :: .float a :: rest⟩

/-- The two raises leave different exception objects: their argument tuples differ. -/
theorem raise_msgs_differ (P : Program) (ctx : Ctx) (op : Op) (ti : Nat) (cache : List Val)
    (m : M Unit)
    (hm : m ⟨{}, [.float 0, .float 0x3ff0000000000000]⟩ =
      (match (raiseS "ZeroDivisionError" "float division by zero" : RM (List Val)) ({} : Rt) with
        | .error x rt => .error x ⟨{ ({} : Regs) with rt := rt }, [.float 0, .float 0x3ff0000000000000]⟩
        | .ok _ _ => .error (.fault "") {})) :
    m ⟨{}, [.float 0, .float 0x3ff0000000000000]⟩ ≠
      BINARY_OP (divEnv P ctx op ti cache) ⟨{}, [.float 0, .float 0x3ff0000000000000]⟩ := by
  rw [hm]
  have hd := floatDiv_zero P ctx 0x3ff0000000000000 ({} : Rt)
  simp only [BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, divEnv]
  bc_simp [hd, raiseS, raiseVal, newExc, mkTuple, alloc, setObject, topmostExc, topmostExc.go]

theorem truedivFloatAgrees_refuted : ¬ TruedivFloatAgrees := by
  intro h
  refine raise_msgs_differ #[] ⟨fun _ _ => pure .none⟩ .BINARY_OP 0 [] _ ?_
    (h #[] ⟨fun _ _ => pure .none⟩ .BINARY_OP 0 [] {} [] 0x3ff0000000000000 0)
  have hc : truedivCore 0x3ff0000000000000 0 = .error "float division by zero" := by
    simp [truedivCore, eq_zero_zero]
  bc_simp [_BINARY_OP_TRUEDIV_FLOAT, hc, raiseS, raiseVal, newExc, mkTuple, alloc, setObject,
    topmostExc, topmostExc.go]

theorem truedivFloatInplaceAgrees_refuted : ¬ TruedivFloatInplaceAgrees := by
  intro h
  refine raise_msgs_differ #[] ⟨fun _ _ => pure .none⟩ .BINARY_OP 0 [] _ ?_
    (h #[] ⟨fun _ _ => pure .none⟩ .BINARY_OP 0 [] {} [] 0x3ff0000000000000 0)
  have hc : truedivCore 0x3ff0000000000000 0 = .error "float division by zero" := by
    simp [truedivCore, eq_zero_zero]
  bc_simp [_BINARY_OP_TRUEDIV_FLOAT_INPLACE, floatInplaceDivBody, hc, raiseS, raiseVal, newExc,
    mkTuple, alloc, setObject, topmostExc, topmostExc.go]

theorem truedivFloatInplaceRightAgrees_refuted : ¬ TruedivFloatInplaceRightAgrees := by
  intro h
  refine raise_msgs_differ #[] ⟨fun _ _ => pure .none⟩ .BINARY_OP 0 [] _ ?_
    (h #[] ⟨fun _ _ => pure .none⟩ .BINARY_OP 0 [] {} [] 0x3ff0000000000000 0)
  have hc : truedivCore 0x3ff0000000000000 0 = .error "float division by zero" := by
    simp [truedivCore, eq_zero_zero]
  bc_simp [_BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT, floatInplaceDivBody, hc, raiseS, raiseVal, newExc,
    mkTuple, alloc, setObject, topmostExc, topmostExc.go]

end PyLean.Bytecode
