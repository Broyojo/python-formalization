import PyLean.ImportSys.Pyc

/-!
Properties of the pyc header code (`ImportSys/Pyc.lean`): the little-endian helpers invert each
other, a header written by `_code_to_timestamp_pyc` / `_code_to_hash_pyc` is classified and
validated exactly as the source data it records says, and the checks run in source order.
-/

namespace PyLean.ImportSys.Pyc

open PyLean.ImportSys

@[simp] theorem throw_eq {α : Type} (e : Exc) : (throw e : PyE α) = .error e := rfl
@[simp] theorem pure_eq {α : Type} (a : α) : (pure a : PyE α) = .ok a := rfl
@[simp] theorem mask32_zero : mask32 0 = 0 := rfl

theorem toLE_length : ∀ k n, (toLE k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [toLE, toLE_length k]

theorem fromLE_toLE : ∀ k n, fromLE (toLE k n) = n % 256 ^ k
  | 0, n => by simp [toLE, fromLE, Nat.mod_one]
  | k + 1, n => by
    simp only [toLE, fromLE, fromLE_toLE k, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]

theorem toLE_fromLE : ∀ d : Bytes, (∀ b ∈ d, b < 256) → toLE d.length (fromLE d) = d
  | [], _ => rfl
  | b :: bs, h => by
    have hb : b < 256 := h b (by simp)
    have ih := toLE_fromLE bs (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, toLE, fromLE]
    have h1 : (b + 256 * fromLE bs) % 256 = b := by omega
    have h2 : (b + 256 * fromLE bs) / 256 = fromLE bs := by omega
    rw [h1, h2, ih]

theorem fromLE_append : ∀ a b : Bytes, fromLE (a ++ b) = fromLE a + 256 ^ a.length * fromLE b
  | [], b => by simp [fromLE]
  | x :: a, b => by
    simp only [List.cons_append, fromLE, fromLE_append a b, List.length_cons, Nat.pow_succ,
      Nat.mul_add, Nat.add_assoc]
    rw [Nat.mul_comm (256 ^ a.length) 256, Nat.mul_assoc]

theorem fromLE_lt : ∀ d : Bytes, (∀ b ∈ d, b < 256) → fromLE d < 256 ^ d.length
  | [], _ => by simp [fromLE]
  | b :: bs, h => by
    have hb : b < 256 := h b (by simp)
    have ih := fromLE_lt bs (fun x hx => h x (by simp [hx]))
    simp only [fromLE, List.length_cons, Nat.pow_succ]
    have : 256 * fromLE bs + 256 ≤ 256 * 256 ^ bs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    rw [Nat.mul_comm (256 ^ bs.length) 256]; omega

theorem mask32_lt (n : Int) : mask32 n < 2 ^ 32 := by
  unfold mask32
  have h1 : 0 ≤ n % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h2 : n % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- `_pack_uint32` and `_unpack_uint16/32/64`, `Lib/importlib/_bootstrap_external.py:79-97`:
for every `int` `n`, `_unpack_uint32(_pack_uint32(n)) == n & 0xFFFFFFFF` (that is `n mod 2**32`),
and `int(x)`'s exception propagates; for every 4-byte `d`, `_pack_uint32(_unpack_uint32(d)) == d`;
each unpacker refuses a wrong length with `AssertionError` and reads its bytes little-endian, so
`_unpack_uint64(a + b) == _unpack_uint32(a) + 2**32 * _unpack_uint32(b)` and
`_unpack_uint32(a + b) == _unpack_uint16(a) + 2**16 * _unpack_uint16(b)`, and its value is
below `2**(8k)`. -/
def PycUint : Prop :=
  (∀ n : Int, (packUint32 (.ok n) >>= unpackUint32) = .ok (mask32 n) ∧
    (mask32 n : Int) = n % 2 ^ 32) ∧
  (∀ e, packUint32 (.error e) = .error e) ∧
  (∀ d : Bytes, d.length = 4 → (∀ b ∈ d, b < 256) →
    (unpackUint32 d >>= fun v => packUint32 (.ok v)) = .ok d) ∧
  (∀ (k : Nat) (d : Bytes), d.length ≠ k → unpackUint k d = .error Exc.assertion) ∧
  (∀ a b : Bytes, a.length = 4 → b.length = 4 →
    unpackUint64 (a ++ b) = (do
      let x ← unpackUint32 a; let y ← unpackUint32 b; pure (x + 2 ^ 32 * y))) ∧
  (∀ a b : Bytes, a.length = 2 → b.length = 2 →
    unpackUint32 (a ++ b) = (do
      let x ← unpackUint16 a; let y ← unpackUint16 b; pure (x + 2 ^ 16 * y))) ∧
  (∀ (k : Nat) (d : Bytes) (v : Nat), (∀ b ∈ d, b < 256) → unpackUint k d = .ok v →
    v < 2 ^ (8 * k))

theorem pycUint_proven : PycUint := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun e => rfl, fun d hd hb => ?_, fun k d hk => ?_,
    fun a b ha hb => ?_, fun a b ha hb => ?_, fun k d v hb hv => ?_⟩
  · have := mask32_lt n
    simp [packUint32, unpackUint32, unpackUint, toLE_length, fromLE_toLE, bind, Except.bind,
      pure, Except.pure]
    omega
  · unfold mask32
    have : 0 ≤ n % 2 ^ 32 := Int.emod_nonneg _ (by decide)
    omega
  · have hlt := fromLE_lt d hb
    rw [hd] at hlt
    simp [unpackUint32, unpackUint, hd, packUint32, bind, Except.bind, pure, Except.pure, mask32]
    have h1 : ((fromLE d : Int) % 4294967296).toNat = fromLE d := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
    rw [h1, ← hd, toLE_fromLE d hb]
  · simp [unpackUint, hk]
  · simp [unpackUint64, unpackUint32, unpackUint, ha, hb, fromLE_append, bind, Except.bind,
      pure, Except.pure]
  · simp [unpackUint16, unpackUint32, unpackUint, ha, hb, fromLE_append, bind, Except.bind,
      pure, Except.pure]
  · unfold unpackUint at hv
    split at hv
    · rename_i hl
      simp [pure, Except.pure] at hv
      subst hv
      have := fromLE_lt d hb
      rw [hl, show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul] at this
      exact this
    · cases hv

/-- The 16-byte header `_code_to_timestamp_pyc` writes for `mtime` and `source_size`. -/
def tsHeader (m s : Int) : Bytes := MAGIC ++ toLE 4 0 ++ toLE 4 (mask32 m) ++ toLE 4 (mask32 s)

theorem tsHeader_length (m s : Int) : (tsHeader m s).length = 16 := by
  simp [tsHeader, MAGIC, toLE_length]

/-- The pyc timestamp header, `Lib/importlib/_bootstrap_external.py:413-471, 511-518`, for every
`int` `mtime`, `source_size`, marshalled body, module name and `exc_details`:
`_code_to_timestamp_pyc` writes `MAGIC_NUMBER`, zero flags, `mtime & 0xFFFFFFFF`,
`source_size & 0xFFFFFFFF` and the body (an exception of `int()` or `marshal.dumps` propagates,
in that order); `_classify_pyc` answers flags 0 for it; and `_validate_timestamp_pyc(data, m',
s')` accepts exactly when `m' ≡ mtime` and (`s'` is `None` or `s' ≡ source_size`) modulo
`2**32`, else raises `ImportError('bytecode is stale for NAME')`. Failure paths: fewer than 12
bytes is an `AssertionError` before `mtime` is touched; a non-`int` `mtime` is a `TypeError`
from `&`. `_classify_pyc` on any data checks the magic number first (`ImportError`, even for
fewer than 4 bytes), then the length (`EOFError` below 16 bytes), then the flags (`ImportError`
for flags with a bit above the low two). -/
def PycTimestamp : Prop :=
  (∀ (m s : Int) (body : Bytes) (name : String) (det : Option String),
    let data := tsHeader m s ++ body
    codeToTimestampPyc (.ok m) (.ok s) (.ok body) = .ok data ∧
    classifyPyc data name det = .ok 0 ∧
    (∀ (m' : Int) (s' : Option Int),
      validateTimestampPyc data (.int m') (s'.map .int) name det =
        if m % 2 ^ 32 = m' % 2 ^ 32 ∧ (∀ z, s' = some z → s % 2 ^ 32 = z % 2 ^ 32) then .ok ()
        else .error (importErr s!"bytecode is stale for {reprStr name}" det)) ∧
    (∀ (tp : String) (s' : Option Arg), validateTimestampPyc data (.other tp) s' name det =
      .error (.typeError s!"unsupported operand type(s) for &: '{tp}' and 'int'"))) ∧
  (∀ (e : Exc) (s : PyE Int) (d : PyE Bytes), codeToTimestampPyc (.error e) s d = .error e) ∧
  (∀ (m : Int) (e : Exc) (d : PyE Bytes), codeToTimestampPyc (.ok m) (.error e) d = .error e) ∧
  (∀ (m s : Int) (e : Exc), codeToTimestampPyc (.ok m) (.ok s) (.error e) = .error e) ∧
  (∀ (data : Bytes) (m : Arg) (s : Option Arg) (name : String) (det : Option String),
    data.length < 12 → validateTimestampPyc data m s name det = .error Exc.assertion) ∧
  (∀ (data : Bytes) (name : String) (det : Option String),
    (data.take 4 ≠ MAGIC → classifyPyc data name det =
      .error (importErr s!"bad magic number in {reprStr name}: {bytesRepr (data.take 4)}" det)) ∧
    (data.take 4 = MAGIC → data.length < 16 → classifyPyc data name det =
      .error { cls := "EOFError", msg := s!"reached EOF while reading pyc header of {reprStr name}" }) ∧
    (data.take 4 = MAGIC → 16 ≤ data.length →
      classifyPyc data name det =
        let f := fromLE (slice data 4 8)
        if f < 4 then .ok f else .error (importErr s!"invalid flags {f} in {reprStr name}" det)))

theorem tsHeader_eq (m s : Int) (body : Bytes) :
    tsHeader m s ++ body =
      MAGIC ++ (toLE 4 0 ++ (toLE 4 (mask32 m) ++ (toLE 4 (mask32 s) ++ body))) := by
  simp [tsHeader, List.append_assoc]

theorem pycTimestamp_proven : PycTimestamp := by
  refine ⟨fun m s body name det => ?_, fun e s d => rfl, fun m e d => rfl, fun m s e => rfl,
    fun data m s name det hl => ?_,
    fun data name det => ⟨fun h => ?_, fun h hl => ?_, fun h hl => ?_⟩⟩
  · have hA : slice (tsHeader m s ++ body) 8 12 = toLE 4 (mask32 m) := by
      rw [tsHeader_eq]; simp [slice, MAGIC, toLE, List.take_left', toLE_length]
    have hB : slice (tsHeader m s ++ body) 12 16 = toLE 4 (mask32 s) := by
      rw [tsHeader_eq]; simp [slice, MAGIC, toLE, List.take_left', toLE_length]
    have hF : slice (tsHeader m s ++ body) 4 8 = toLE 4 0 := by
      rw [tsHeader_eq]; simp [slice, MAGIC, toLE]
    have hM : (tsHeader m s ++ body).take 4 = MAGIC := by
      rw [tsHeader_eq]; simp [MAGIC, toLE]
    have hLen : (tsHeader m s ++ body).length = 16 + body.length := by
      simp [tsHeader, MAGIC, toLE_length]; omega
    have hm := mask32_lt m
    have hs := mask32_lt s
    have um : unpackUint32 (toLE 4 (mask32 m)) = .ok (mask32 m) := by
      simp [unpackUint32, unpackUint, toLE_length, fromLE_toLE, pure, Except.pure]; omega
    have us : unpackUint32 (toLE 4 (mask32 s)) = .ok (mask32 s) := by
      simp [unpackUint32, unpackUint, toLE_length, fromLE_toLE, pure, Except.pure]; omega
    have eqm : ∀ a b : Int, (mask32 a = mask32 b) ↔ a % 2 ^ 32 = b % 2 ^ 32 := by
      intro a b; unfold mask32
      have := Int.emod_nonneg a (show (2:Int) ^ 32 ≠ 0 by decide)
      have := Int.emod_nonneg b (show (2:Int) ^ 32 ≠ 0 by decide)
      omega
    refine ⟨?_, ?_, fun m' s' => ?_, fun tp s' => ?_⟩
    · simp [codeToTimestampPyc, packUint32, tsHeader, bind, Except.bind, List.append_assoc]
    · have hn : ¬ (tsHeader m s ++ body).length < 16 := by
        rw [List.length_append, tsHeader_length]; omega
      simp [classifyPyc, hM, hn, hF, unpackUint32, unpackUint, toLE, fromLE, bind, Except.bind,
        tsHeader_length]
    · have e1 := eqm m m'
      simp only [show (2 : Int) ^ 32 = 4294967296 from rfl] at e1
      cases s' with
      | none =>
        simp only [validateTimestampPyc, hA, um, Arg.and32, bind, Except.bind, pure_eq,
          Option.map]
        by_cases h : mask32 m = mask32 m'
        · simp [h, e1.mp h]
        · have h' : ¬ m % 4294967296 = m' % 4294967296 := fun x => h (e1.mpr x)
          simp [h, h']
      | some z =>
        have e2 := eqm s z
        simp only [show (2 : Int) ^ 32 = 4294967296 from rfl] at e2
        simp only [validateTimestampPyc, hA, hB, um, us, Arg.and32, bind, Except.bind, pure_eq,
          Option.map]
        by_cases h : mask32 m = mask32 m'
        · by_cases h2 : mask32 s = mask32 z
          · simp [h, e1.mp h, h2, e2.mp h2]
          · have h2' : ¬ s % 4294967296 = z % 4294967296 := fun x => h2 (e2.mpr x)
            simp [h, e1.mp h, h2, h2']
        · have h' : ¬ m % 4294967296 = m' % 4294967296 := fun x => h (e1.mpr x)
          simp [h, h']
    · simp [validateTimestampPyc, hA, um, Arg.and32, bind, Except.bind]
  · have : (slice data 8 12).length ≠ 4 := by simp [slice]; omega
    simp [validateTimestampPyc, unpackUint32, unpackUint, this, bind, Except.bind]
  · have : (data.take 4 != MAGIC) = true := by simpa using h
    simp [classifyPyc, this, bind, Except.bind]
  · have : (data.take 4 != MAGIC) = false := by simpa using h
    simp [classifyPyc, this, hl, bind, Except.bind]
  · have hn : ¬ data.length < 16 := by omega
    have : (data.take 4 != MAGIC) = false := by simpa using h
    have hs : (slice data 4 8).length = 4 := by simp [slice]; omega
    simp [classifyPyc, this, hn, unpackUint32, unpackUint, hs, bind, Except.bind]
    by_cases hf : fromLE (slice data 4 8) < 4
    · have : ¬ 4 ≤ fromLE (slice data 4 8) := by omega
      simp [this, hf]
    · have : 4 ≤ fromLE (slice data 4 8) := by omega
      simp [this, hf]

/-- The hash-based pyc header, `Lib/importlib/_bootstrap_external.py:474-495, 521-529`, for every
`int` (or `bool`) `checked`, 8-byte `source_hash` and body: `_code_to_hash_pyc` writes
`MAGIC_NUMBER`, flags `(0b1 | checked << 1) & 0xFFFFFFFF`, the hash and the body;
`_classify_pyc` returns those flags when they fit in the two defined bits and raises
`ImportError('invalid flags F in NAME')` otherwise (so `checked=False/True` give 1 and 3);
`_validate_hash_pyc(data, h)` accepts exactly the recorded hash; a hash that is not 8 bytes long
is an `AssertionError` and a non-`int` `checked` a `TypeError`, both before anything is written. -/
def PycHash : Prop :=
  ∀ (c : Int) (h body : Bytes) (name : String) (det : Option String),
    let f := mask32 (c * 2 + 1)
    let data := MAGIC ++ toLE 4 f ++ h ++ body
    (h.length = 8 →
      codeToHashPyc (.int c) h (.ok body) = .ok data ∧
      classifyPyc data name det =
        (if f < 4 then .ok f else .error (importErr s!"invalid flags {f} in {reprStr name}" det)) ∧
      (∀ h', validateHashPyc data h' name det = if h' = h then .ok () else
        .error (importErr s!"hash in bytecode doesn't match hash of source {reprStr name}" det))) ∧
    (h.length ≠ 8 → codeToHashPyc (.int c) h (.ok body) = .error Exc.assertion) ∧
    (∀ tp, codeToHashPyc (.other tp) h (.ok body) =
      .error (.typeError s!"unsupported operand type(s) for <<: '{tp}' and 'int'")) ∧
    ((c = 0 → f = 1) ∧ (c = 1 → f = 3))

theorem pycHash_proven : PycHash := by
  intro c h body name det
  have hf := mask32_lt (c * 2 + 1)
  refine ⟨fun hl => ⟨?_, ?_, fun h' => ?_⟩, fun hl => ?_, fun tp => rfl, ?_, ?_⟩
  · simp [codeToHashPyc, hashFlags, packUint32, hl, bind, Except.bind, pure, Except.pure,
      List.append_assoc]
  · have hM : (MAGIC ++ toLE 4 (mask32 (c * 2 + 1)) ++ h ++ body).take 4 = MAGIC := by
      simp [List.append_assoc, MAGIC]
    have hLen : 16 ≤ (MAGIC ++ toLE 4 (mask32 (c * 2 + 1)) ++ h ++ body).length := by
      simp [MAGIC, toLE_length, hl]; omega
    have hS : slice (MAGIC ++ toLE 4 (mask32 (c * 2 + 1)) ++ h ++ body) 4 8 =
        toLE 4 (mask32 (c * 2 + 1)) := by
      simp [slice, List.append_assoc, MAGIC, List.take_left', toLE_length]
    have hn : ¬ (MAGIC ++ toLE 4 (mask32 (c * 2 + 1)) ++ h ++ body).length < 16 := by omega
    have : ((MAGIC ++ toLE 4 (mask32 (c * 2 + 1)) ++ h ++ body).take 4 != MAGIC) = false := by
      rw [hM]; decide
    simp only [classifyPyc, this, hn, hS, unpackUint32, unpackUint, toLE_length, fromLE_toLE,
      bind, Except.bind, pure, Except.pure]
    have e : mask32 (c * 2 + 1) % 256 ^ 4 = mask32 (c * 2 + 1) := Nat.mod_eq_of_lt (by omega)
    simp only [e]
    by_cases hf4 : mask32 (c * 2 + 1) < 4
    · have : mask32 (c * 2 + 1) / 4 = 0 := by omega
      simp [this, hf4]
    · have : mask32 (c * 2 + 1) / 4 ≠ 0 := by omega
      simp [this, hf4]
  · have hS : slice (MAGIC ++ toLE 4 (mask32 (c * 2 + 1)) ++ h ++ body) 8 16 = h := by
      simp [slice, List.append_assoc, MAGIC, toLE, List.take_left', hl]
    simp only [validateHashPyc, hS]
    by_cases e : h' = h
    · subst e; simp
    · have e' : ¬ h = h' := fun x => e x.symm
      simp [e, e']
  · simp [codeToHashPyc, hashFlags, packUint32, hl, bind, Except.bind]
  · intro h0; subst h0; decide
  · intro h1; subst h1; decide

/-- `_compile_bytecode(data, name, bytecode_path, source_path)`,
`Lib/importlib/_bootstrap_external.py:498-508`, for every outcome of `marshal.loads(data)`: its
exception propagates; a code object is returned with `co_filename` set to `source_path` when one
is given and unchanged otherwise; any other object raises
`ImportError('Non-code object in BYTECODE_PATH', name=name)`. -/
def CompileBytecode : Prop :=
  ∀ (name bp sp : Option String),
    (∀ e, compileBytecode (.error e) name bp sp = .error e) ∧
    (∀ fn, compileBytecode (.ok (.code fn)) name bp sp = .ok (.code (sp.getD fn))) ∧
    (∀ tp, compileBytecode (.ok (.other tp)) name bp sp = .error (Exc.importError
      s!"Non-code object in {match bp with | some p => reprStr p | none => "None"}" name))

theorem compileBytecode_proven : CompileBytecode := by
  intro name bp sp
  refine ⟨fun e => rfl, fun fn => ?_, fun tp => rfl⟩
  cases sp <;> rfl

end PyLean.ImportSys.Pyc
