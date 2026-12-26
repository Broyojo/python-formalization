import PyLean.CoreLibs.Rand.MtWords
import PyLean.MathInt.IntArgSpec

/-!
The entry points of `Modules/_randommodule.c` (CPython 3.15.2) on arbitrary Python objects: `random_seed`, `seed`,
`__init__`, `setstate` and `getrandbits`, with the state they leave when they raise.

The state of a program is a pair: the `RandomObject`, and `σ`, everything else. Python code that an entry point runs (a
`__hash__`, an `__index__`, a warning filter) is any function of the pair, so it can raise any exception and can use or seed
the same generator again. The clocks, `getpid`, the system's entropy and the allocator see and change `σ` only.
Conversions of an object to an int are those of MathInt/IntArg.lean.

Scope: `int` objects are always allocated; the only allocations that can fail are the key buffer of `random_seed` and the
words of `getrandbits`. `_PyLong_NumBits` counts in `int64_t`, which no `int` in memory can overflow.
-/

namespace PyLean.CoreLibs.Rand

open PyLean
open PyLean.MathInt (Eff Warn Conv pyIndexRaw pyIndexRaw_conv asLongAndOverflow conv_total eff_bind_ok eff_bind_err)

section
variable {σ α β : Type}

/-- An object that is converted to an int. -/
abbrev PObj (σ : Type) := MathInt.IntArg σ

/-- The operating system, the allocator and `PyErr_WarnFormat(PyExc_DeprecationWarning, 1, ...)`. -/
structure RWorld (σ : Type) where
  /-- `_PyOS_URandomNonblock(key, sizeof(key))`. -/
  urandom : Eff σ (Array UInt32)
  /-- `PyTime_Time` and `PyTime_Monotonic`. -/
  time : Eff σ Int
  monotonic : Eff σ Int
  /-- `getpid()`, as `uint32_t`. -/
  pid : σ → UInt32
  /-- `PyMem_Malloc(n)` is not `NULL`. -/
  malloc : Nat → σ → Bool
  warn : Warn (State × σ)

/-- A step that cannot touch the `RandomObject`. -/
def outside (m : Eff σ α) : Eff (State × σ) α := fun s => ((m s.2).1, (s.1, (m s.2).2))

/-- A write to the `RandomObject`. -/
def writeSelf (g : State → State) : Eff (State × σ) Unit := fun s => (.ok (), (g s.1, s.2))

/-- `PyErr_NoMemory()`. -/
def noMemory : PyExc := .named "MemoryError" ""

/-- `getpid()`. -/
def getPid (W : RWorld σ) : Eff (State × σ) UInt32 := fun s => (.ok (W.pid s.2), s)

/-! ### The bodies -/

/-- `random_seed_time_pid`, _randommodule.c:264-291. -/
def timePidE (W : RWorld σ) : Eff (State × σ) Unit := do
  let now ← outside W.time
  let (k0, k1) := timeWords now
  let k2 ← getPid W
  let now ← outside W.monotonic
  let (k3, k4) := timeWords now
  writeSelf fun self => initByArray self #[k0, k1, k2, k3, k4]

/-- The argument of `random_seed`. -/
inductive SArg (σ : Type) where
  /-- `NULL`: `__init__` without an argument. -/
  | null
  | none
  /-- `PyLong_CheckExact(arg)`. -/
  | int (n : Int)
  /-- `PyLong_Check(arg)`, an instance of a strict subclass, a `bool` too; its `__abs__` is not called. -/
  | sub (n : Int)
  /-- Any other object, with what `PyObject_Hash` does for it. Its value is a `Py_hash_t` and never -1. -/
  | other (hash : Eff σ Int)

/-- `random_seed` from the split into chunks on, _randommodule.c:337-379, for the value of `n`. -/
def seedChunks (W : RWorld σ) (n : Nat) : Eff (State × σ) Unit := fun s =>
  let keyused := keyUsed (bitLength n)
  if W.malloc (4 * keyused) s.2 then writeSelf (fun self => initByArray self (keyWords n keyused)) s
  else (.error noMemory, s)

/-- `random_seed`, _randommodule.c:294-379. -/
def seedE (W : RWorld σ) (arg : SArg (State × σ)) : Eff (State × σ) Unit :=
  match arg with
  | .null | .none => fun s =>
    match outside W.urandom s with
    | (.ok key, s) => writeSelf (fun self => initByArray self key) s
    | (.error _, s) => timePidE W s
  | .int n | .sub n => seedChunks W n.natAbs
  | .other hash => do
    let hash ← hash
    seedChunks W (hash % 2 ^ 64).toNat

/-- `_PyArg_CheckPositional(name, nargs, 0, 1)`, Python/getargs.c:2836-2877, for `nargs > 1`. -/
def atMostOne (name : String) (nargs : Nat) : PyExc := .typeError s!"{name} expected at most 1 argument, got {nargs}"

/-- `_random.Random.seed(*args)`: clinic/_randommodule.c.h:48-68, then `_random_Random_seed_impl`,
_randommodule.c:396-403. -/
def seedMethodE (W : RWorld σ) (args : List (SArg (State × σ))) : Eff (State × σ) Unit :=
  match args with
  | [] => seedE W .none
  | [n] => seedE W n
  | args => Eff.throw (atMostOne "seed" args.length)

/-- `_random.Random.__init__(self, *args, **kwargs)`: `random_init`, clinic/_randommodule.c.h:150-176, then
`random_init_impl`, _randommodule.c:562-566. `ownNew` is true when the class of `self` has another `tp_new` than
`_random.Random`: keyword arguments are then for its `__new__`, and pass here. `nkw` counts them. -/
def initE (W : RWorld σ) (ownNew : Bool) (nkw : Nat) (args : List (SArg (State × σ))) : Eff (State × σ) Unit :=
  if !ownNew && nkw != 0 then Eff.throw (.typeError "Random() takes no keyword arguments")
  else match args with
    | [] => seedE W .null
    | [seed] => seedE W seed
    | args => Eff.throw (atMostOne "Random" args.length)

/-- `PyLong_AsUnsignedLong`, Objects/longobject.c:757-804: `__index__` is not called. -/
def asULong : PObj σ → Py Nat
  | .int n | .sub _ n =>
    if n < 0 then .error (.overflowError "can't convert negative value to unsigned int")
    else if n ≥ 2 ^ 64 then .error (.overflowError "Python int too large to convert to C unsigned long")
    else .ok n.toNat
  | _ => .error (.typeError "an integer is required")

/-- `PyLong_AsLong`, Objects/longobject.c:673-685. -/
def asLongE (warn : Warn σ) (o : PObj σ) : Eff σ Int := do
  let (result, overflow) ← asLongAndOverflow warn o
  if overflow ≠ 0 then Eff.throw (.overflowError "Python int too large to convert to C long")
  else pure result

/-- The loop over the words, _randommodule.c:475-480. -/
def readWords : List (PObj σ) → Py (List UInt32)
  | [] => .ok []
  | x :: xs => do
    let element ← asULong x
    let rest ← readWords xs
    return element.toUInt32 :: rest

/-- The argument of `setstate`. -/
inductive TupleArg (σ : Type) where
  | notTuple
  | tuple (xs : List (PObj σ))

/-- `_random_Random_setstate_impl`, _randommodule.c:455-493. -/
def setstateE (W : RWorld σ) (state : TupleArg (State × σ)) : Eff (State × σ) Unit :=
  match state with
  | .notTuple => Eff.throw (.typeError "state vector must be a tuple")
  | .tuple xs =>
    if xs.length ≠ N + 1 then Eff.throw (.valueError "state vector is the wrong size")
    else do
      let newState ← Eff.lift (readWords (xs.take N))
      let index ← asLongE W.warn (xs.getD N .none)
      if index < 0 ∨ index > (N : Int) then Eff.throw (.valueError "invalid state")
      else writeSelf fun _ => { mt := newState.toArray, index := index.toNat }

/-- `_random_Random_getrandbits_impl` on the `RandomObject` of the state. -/
def drawBits (W : RWorld σ) (k : Nat) : Eff (State × σ) Nat := fun s =>
  let r := getrandbitsImpl (fun n => W.malloc n s.2) k s.1
  (r.1, (r.2, s.2))

/-- `_random.Random.getrandbits(k)`: `_PyLong_UInt64_Converter`, Objects/longobject.c:1812-1830 with
`PyLong_AsNativeBytes`, :1282-1463, then `_random_Random_getrandbits_impl`, _randommodule.c:507-550. -/
def getrandbitsE (W : RWorld σ) (k : PObj (State × σ)) : Eff (State × σ) Nat := do
  let v ← pyIndexRaw W.warn k
  if v.val < 0 then Eff.throw (.valueError "Cannot convert negative int")
  else if v.val ≥ 2 ^ 64 then Eff.throw (.overflowError "Python int too large for C uint64_t")
  else drawBits W v.val.toNat

/-! ### What they do -/

/-- The `i`-th 32-bit word of a clock's value in two's complement. -/
def clockWord (now : Int) (i : Nat) : UInt32 := (now / 2 ^ (32 * i) % 2 ^ 32).toNat.toUInt32

/-- `R` is the outcome of seeding by the clocks and the process id: the exception of `time` or, after it, of `monotonic`,
with the generator as it was; else the key is the two words of the time, the pid, and the two words of the monotonic
clock, low words first. -/
def ClockOut (W : RWorld σ) (s : State × σ) (R : Py Unit × (State × σ)) : Prop :=
  (∀ e w1, W.time s.2 = (.error e, w1) → R = (.error e, (s.1, w1))) ∧
  ∀ now w1, W.time s.2 = (.ok now, w1) →
    (∀ e w2, W.monotonic w1 = (.error e, w2) → R = (.error e, (s.1, w2))) ∧
    ∀ mono w2, W.monotonic w1 = (.ok mono, w2) →
      R = (.ok (), (initByArray s.1 #[clockWord now 0, clockWord now 1, W.pid w1, clockWord mono 0, clockWord mono 1], w2))

/-- The key of a non-negative int: its 32-bit words, the lowest first, as many as its bits need, and one for 0. -/
def seedWords (n : Nat) : Array UInt32 :=
  Array.ofFn (n := max 1 ((bitLength n + 31) / 32)) fun i => (n / 2 ^ (32 * i.val)).toUInt32

/-- `R` is the outcome of seeding with the words of `n`: `MemoryError` with nothing changed when there is no memory for
them, else the state that `init_by_array` makes of them. -/
def WordsOut (W : RWorld σ) (n : Nat) (s : State × σ) (R : Py Unit × (State × σ)) : Prop :=
  (W.malloc (4 * (seedWords n).size) s.2 = false → R = (.error (.named "MemoryError" ""), s)) ∧
  (W.malloc (4 * (seedWords n).size) s.2 = true → R = (.ok (), (initByArray s.1 (seedWords n), s.2)))

/-- `R` is the outcome of seeding with `arg` in state `s`. No argument and `None`: the system's entropy, or when that fails,
whatever its exception, the clocks. An `int`, of a subclass too: the words of its absolute value. Any other object: its hash
as an unsigned 64-bit number, and an exception of the hash is the outcome, in the state that the hash left. -/
def SeedOut (W : RWorld σ) (arg : SArg (State × σ)) (s : State × σ) (R : Py Unit × (State × σ)) : Prop :=
  (arg = .null ∨ arg = .none →
    (∀ key w, W.urandom s.2 = (.ok key, w) → R = (.ok (), (initByArray s.1 key, w))) ∧
    (∀ e w, W.urandom s.2 = (.error e, w) → ClockOut W (s.1, w) R)) ∧
  (∀ n, arg = .int n ∨ arg = .sub n → WordsOut W n.natAbs s R) ∧
  (∀ hash, arg = .other hash →
    (∀ e s', hash s = (.error e, s') → R = (.error e, s')) ∧
    (∀ h s', hash s = (.ok h, s') → WordsOut W (h % 2 ^ 64).toNat s' R))

/-- `random_seed_time_pid`. -/
def SeedTimePidIs (f : {σ : Type} → RWorld σ → Eff (State × σ) Unit) : Prop :=
  ∀ (σ : Type) (W : RWorld σ) (s : State × σ), ClockOut W s (f W s)

/-- `random_seed`. -/
def SeedIs (f : {σ : Type} → RWorld σ → SArg (State × σ) → Eff (State × σ) Unit) : Prop :=
  ∀ (σ : Type) (W : RWorld σ) (arg : SArg (State × σ)) (s : State × σ), SeedOut W arg s (f W arg s)

/-- `seed(*args)`: no argument is `None`, one argument is the seed, more are a `TypeError` that changes nothing. -/
def SeedMethodIs (f : {σ : Type} → RWorld σ → List (SArg (State × σ)) → Eff (State × σ) Unit) : Prop :=
  ∀ (σ : Type) (W : RWorld σ) (args : List (SArg (State × σ))) (s : State × σ),
    (args.length ≤ 1 → SeedOut W (args.headD .none) s (f W args s)) ∧
    (1 < args.length → f W args s = (.error (.typeError s!"seed expected at most 1 argument, got {args.length}"), s))

/-- `__init__(*args, **kwargs)` on any instance, new or in use: keyword arguments are refused first, unless the class has its
own `__new__`, then more than one argument is, both with nothing changed; otherwise the outcome is that of seeding. -/
def InitIs (f : {σ : Type} → RWorld σ → Bool → Nat → List (SArg (State × σ)) → Eff (State × σ) Unit) : Prop :=
  ∀ (σ : Type) (W : RWorld σ) (ownNew : Bool) (nkw : Nat) (args : List (SArg (State × σ))) (s : State × σ),
    (ownNew = false → 0 < nkw → f W ownNew nkw args s = (.error (.typeError "Random() takes no keyword arguments"), s)) ∧
    (ownNew = true ∨ nkw = 0 →
      (args.length ≤ 1 → SeedOut W (args.headD .null) s (f W ownNew nkw args s)) ∧
      (1 < args.length →
        f W ownNew nkw args s = (.error (.typeError s!"Random expected at most 1 argument, got {args.length}"), s)))

/-- `x` is an `int`, of a subclass or not, with the value `n`. -/
def HasInt (x : PObj σ) (n : Int) : Prop := x = .int n ∨ ∃ fq, x = .sub fq n

/-- `x` cannot be a word of the state, and `e` says why. An object with an `__index__` that is no `int` cannot either, and its
`__index__` is not called. -/
def WordFails (x : PObj σ) (e : PyExc) : Prop :=
  ((∀ n, ¬ HasInt x n) ∧ e = .typeError "an integer is required") ∨
  (∃ n, HasInt x n ∧ n < 0 ∧ e = .overflowError "can't convert negative value to unsigned int") ∨
  (∃ n, HasInt x n ∧ 2 ^ 64 ≤ n ∧ e = .overflowError "Python int too large to convert to C unsigned long")

/-- `setstate(state)`. What is no tuple, or a tuple of another length than 625, is refused. Of the first 624 items the first
one that is no `int` in `[0, 2^64)` is the outcome, whatever comes after it, the index included. Then the last item is
converted, by its `__index__` if it is no `int`: the exception of that is the outcome, as is an `OverflowError` for a value
beyond a C `long` and a `ValueError` for one outside `[0, 624]`. All of these leave the generator as it was, but for what
`__index__` itself did. Otherwise the state is the 624 values modulo `2^32` and that index. -/
def SetstateIs (f : {σ : Type} → RWorld σ → TupleArg (State × σ) → Eff (State × σ) Unit) : Prop :=
  ∀ (σ : Type) (W : RWorld σ) (s : State × σ),
    f W .notTuple s = (.error (.typeError "state vector must be a tuple"), s) ∧
    ∀ xs : List (PObj (State × σ)),
      (xs.length ≠ 625 → f W (.tuple xs) s = (.error (.valueError "state vector is the wrong size"), s)) ∧
      (xs.length = 625 →
        (∀ i e, i < 624 → (∀ j, j < i → ∃ n : Nat, HasInt (xs.getD j .none) n ∧ n < 2 ^ 64) →
          WordFails (xs.getD i .none) e → f W (.tuple xs) s = (.error e, s)) ∧
        (∀ w : Nat → Nat, (∀ i, i < 624 → HasInt (xs.getD i .none) (w i) ∧ w i < 2 ^ 64) →
          ∀ r s', Conv W.warn (xs.getD 624 .none) s r s' →
            (∀ e, r = .error e → f W (.tuple xs) s = (.error e, s')) ∧
            (∀ n, r = .ok n →
              (n < -2 ^ 63 ∨ 2 ^ 63 ≤ n →
                f W (.tuple xs) s = (.error (.overflowError "Python int too large to convert to C long"), s')) ∧
              (-2 ^ 63 ≤ n → n < 2 ^ 63 → n < 0 ∨ 624 < n →
                f W (.tuple xs) s = (.error (.valueError "invalid state"), s')) ∧
              (0 ≤ n → n ≤ 624 → f W (.tuple xs) s =
                (.ok (), ({ mt := Array.ofFn (n := 624) fun i => (w i).toUInt32, index := n.toNat }, s'.2))))))

/-- `getrandbits(k)` for any object `k`: its conversion to an int first, whose exception is the outcome; a negative int and
one that needs more than 64 bits are refused, with nothing drawn; for the others it is `getrandbits` of the `uint64_t`
(`GetrandbitsIs`), on the generator as `__index__` left it. -/
def GetrandbitsObjIs (f : {σ : Type} → RWorld σ → PObj (State × σ) → Eff (State × σ) Nat) : Prop :=
  ∀ (σ : Type) (W : RWorld σ) (k : PObj (State × σ)) (s : State × σ) (r : Py Int) (s' : State × σ),
    Conv W.warn k s r s' →
      (∀ e, r = .error e → f W k s = (.error e, s')) ∧
      (∀ n, r = .ok n →
        (n < 0 → f W k s = (.error (.valueError "Cannot convert negative int"), s')) ∧
        (2 ^ 64 ≤ n → f W k s = (.error (.overflowError "Python int too large for C uint64_t"), s')) ∧
        (0 ≤ n → n < 2 ^ 64 →
          let q := getrandbitsImpl (fun b => W.malloc b s'.2) n.toNat s'.1
          f W k s = (q.1, (q.2, s'.2))))

/-- `random_seed_time_pid`. -/
def SeedTimePidBody : Prop := SeedTimePidIs timePidE
/-- `random_seed`. -/
def SeedBody : Prop := SeedIs seedE
/-- `_random.Random.seed`. -/
def SeedMethodBody : Prop := SeedMethodIs seedMethodE
/-- `_random.Random.__init__`. -/
def InitBody : Prop := InitIs initE
/-- `_random.Random.setstate`. -/
def SetstateBody : Prop := SetstateIs setstateE
/-- `_random.Random.getrandbits`. -/
def GetrandbitsBody : Prop := GetrandbitsObjIs getrandbitsE

/-! ### Proofs -/

theorem timeWords_eq (now : Int) : timeWords now = (clockWord now 0, clockWord now 1) := by
  simp [timeWords, clockWord]

theorem seedTimePidBody_proven : SeedTimePidBody := by
  intro σ W s
  refine ⟨fun e w1 h => ?_, fun now w1 h => ⟨fun e w2 h2 => ?_, fun mono w2 h2 => ?_⟩⟩
  · exact eff_bind_err (by simp only [outside, h])
  · unfold timePidE
    refine (eff_bind_ok (a := now) (s' := (s.1, w1)) (by simp only [outside, h])).trans ?_
    refine (eff_bind_ok (m := getPid W) (a := W.pid w1) (s' := (s.1, w1)) rfl).trans ?_
    exact eff_bind_err (by simp only [outside, h2])
  · unfold timePidE
    refine (eff_bind_ok (a := now) (s' := (s.1, w1)) (by simp only [outside, h])).trans ?_
    refine (eff_bind_ok (m := getPid W) (a := W.pid w1) (s' := (s.1, w1)) rfl).trans ?_
    refine (eff_bind_ok (a := mono) (s' := (s.1, w2)) (by simp only [outside, h2])).trans ?_
    simp only [writeSelf, timeWords, clockWord, Nat.mul_zero, Nat.mul_one, Int.pow_zero, Int.ediv_one]

theorem keyWords_seedWords (n : Nat) : keyWords n (keyUsed (bitLength n)) = seedWords n := by
  have h : keyUsed (bitLength n) = max 1 ((bitLength n + 31) / 32) := by unfold keyUsed; split <;> omega
  rw [h]
  apply Array.ext
  · simp [keyWords, seedWords]
  · intro i h1 h2
    simp [keyWords, seedWords, Nat.shiftRight_eq_div_pow]

theorem size_seedWords (n : Nat) : (seedWords n).size = keyUsed (bitLength n) := by
  rw [← keyWords_seedWords]; simp [keyWords]

theorem seedChunks_out (W : RWorld σ) (n : Nat) (s : State × σ) : WordsOut W n s (seedChunks W n s) := by
  constructor <;> intro h <;> rw [size_seedWords] at h <;>
    simp only [seedChunks, h, writeSelf, keyWords_seedWords, noMemory, if_true, Bool.false_eq_true, if_false]

theorem seedE_out (W : RWorld σ) (arg : SArg (State × σ)) (s : State × σ) : SeedOut W arg s (seedE W arg s) := by
  refine ⟨fun h => ⟨fun key w hu => ?_, fun e w hu => ?_⟩, fun n h => ?_, fun hash h => ?_⟩
  · rcases h with rfl | rfl <;> simp only [seedE, outside, hu, writeSelf]
  · rcases h with rfl | rfl <;> simp only [seedE, outside, hu] <;> exact seedTimePidBody_proven σ W _
  · rcases h with rfl | rfl <;> exact seedChunks_out W _ s
  · subst h
    refine ⟨fun e s' h => eff_bind_err h, fun v s' h => ?_⟩
    rw [show seedE W (.other hash) s = seedChunks W (v % 2 ^ 64).toNat s' from eff_bind_ok h]
    exact seedChunks_out W _ s'

theorem seedBody_proven : SeedBody := fun _ W arg s => seedE_out W arg s

theorem seedMethodBody_proven : SeedMethodBody := by
  intro σ W args s
  rcases args with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact ⟨fun _ => seedE_out W _ s, fun h => absurd h (by simp)⟩
  · exact ⟨fun _ => seedE_out W _ s, fun h => absurd h (by simp)⟩
  · exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩

theorem initBody_proven : InitBody := by
  intro σ W ownNew nkw args s
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · have : (nkw != 0) = true := by simp; omega
    simp only [initE, h1, this, Bool.not_false, Bool.and_self, if_true]; rfl
  · have : (!ownNew && nkw != 0) = false := by rcases h with rfl | rfl <;> simp
    simp only [initE, this, Bool.false_eq_true, if_false]
    rcases args with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact ⟨fun _ => seedE_out W _ s, fun h => absurd h (by simp)⟩
    · exact ⟨fun _ => seedE_out W _ s, fun h => absurd h (by simp)⟩
    · exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩

theorem asULong_ok {x : PObj σ} {n : Nat} (h : HasInt x n) (hn : n < 2 ^ 64) : asULong x = .ok n := by
  rcases h with rfl | ⟨fq, rfl⟩ <;> simp only [asULong] <;>
    rw [if_neg (by omega), if_neg (by omega), Int.toNat_natCast]

theorem asULong_err {x : PObj σ} {e : PyExc} (h : WordFails x e) : asULong x = .error e := by
  rcases h with ⟨h, rfl⟩ | ⟨n, h, hn, rfl⟩ | ⟨n, h, hn, rfl⟩
  · cases x with
    | int n => exact absurd (.inl rfl) (h n)
    | sub fq n => exact absurd (.inr ⟨fq, rfl⟩) (h n)
    | _ => rfl
  · rcases h with rfl | ⟨fq, rfl⟩ <;> simp only [asULong] <;> rw [if_pos hn]
  · rcases h with rfl | ⟨fq, rfl⟩ <;> simp only [asULong] <;> rw [if_neg (by omega), if_pos hn]

theorem readWords_err : ∀ (xs : List (PObj σ)) (i : Nat) (e : PyExc), i < xs.length →
    (∀ j, j < i → ∃ n : Nat, HasInt (xs.getD j .none) n ∧ n < 2 ^ 64) → WordFails (xs.getD i .none) e →
    readWords xs = .error e
  | [], i, _, h, _, _ => absurd h (by simp)
  | x :: xs, 0, e, _, _, h => by
    simp only [List.getD_cons_zero] at h
    simp only [readWords, asULong_err h]; rfl
  | x :: xs, i + 1, e, hl, hj, h => by
    obtain ⟨n, h1, h2⟩ := hj 0 (by omega)
    simp only [List.getD_cons_zero] at h1
    have := readWords_err xs i e (by simpa using hl) (fun j h => by simpa using hj (j + 1) (by omega)) (by simpa using h)
    simp only [readWords, asULong_ok h1 h2, this]; rfl

theorem readWords_ok : ∀ (xs : List (PObj σ)) (w : Nat → Nat),
    (∀ i, i < xs.length → HasInt (xs.getD i .none) (w i) ∧ w i < 2 ^ 64) →
    readWords xs = .ok ((List.range xs.length).map fun i => (w i).toUInt32)
  | [], _, _ => rfl
  | x :: xs, w, h => by
    obtain ⟨h1, h2⟩ := h 0 (by simp)
    simp only [List.getD_cons_zero] at h1
    have := readWords_ok xs (fun i => w (i + 1)) (fun i hi => by simpa using h (i + 1) (by simpa using hi))
    simp only [readWords, asULong_ok h1 h2, this, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem asLongE_err {warn : Warn σ} {o : PObj σ} {s s' : σ} {e : PyExc} (h : Conv warn o s (.error e) s') :
    asLongE warn o s = (.error e, s') := eff_bind_err (eff_bind_err (pyIndexRaw_conv h))

theorem asLongE_ok {warn : Warn σ} {o : PObj σ} {s s' : σ} {n : Int} (h : Conv warn o s (.ok n) s') :
    asLongE warn o s = (if n < -2 ^ 63 ∨ 2 ^ 63 ≤ n then
      .error (.overflowError "Python int too large to convert to C long") else .ok n, s') := by
  obtain ⟨v, hv, hr⟩ := pyIndexRaw_conv h
  have hL : ((MathInt.llongMax : Nat) : Int) = 9223372036854775807 := by decide
  have hM : MathInt.longMin = -9223372036854775808 := by decide
  have hv' : v.val = n := hv
  by_cases h1 : n > (MathInt.llongMax : Int)
  · have : asLongAndOverflow warn o s = (.ok (-1, 1), s') := by
      refine (eff_bind_ok hr).trans ?_
      rw [hv', if_pos h1]; rfl
    refine (eff_bind_ok this).trans ?_
    rw [if_pos (by omega)]; rfl
  · by_cases h2 : n < MathInt.longMin
    · have : asLongAndOverflow warn o s = (.ok (-1, -1), s') := by
        refine (eff_bind_ok hr).trans ?_
        rw [hv', if_neg h1, if_pos h2]; rfl
      refine (eff_bind_ok this).trans ?_
      rw [if_pos (by omega)]; rfl
    · have : asLongAndOverflow warn o s = (.ok (n, 0), s') := by
        refine (eff_bind_ok hr).trans ?_
        rw [hv', if_neg h1, if_neg h2]; rfl
      refine (eff_bind_ok this).trans ?_
      rw [if_neg (by omega)]; rfl

theorem setstateBody_proven : SetstateBody := by
  intro σ W s
  refine ⟨rfl, fun xs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold setstateE; dsimp only; rw [if_pos (show xs.length ≠ N + 1 from h)]; rfl
  have hb : setstateE W (.tuple xs) = (do
      let newState ← Eff.lift (readWords (xs.take 624))
      let index ← asLongE W.warn (xs.getD 624 .none)
      if index < 0 ∨ index > ((624 : Nat) : Int) then Eff.throw (.valueError "invalid state")
      else writeSelf fun _ => { mt := newState.toArray, index := index.toNat }) := by
    unfold setstateE; dsimp only; rw [if_neg (by unfold N; omega)]; rfl
  have hl : (xs.take 624).length = 624 := by rw [List.length_take]; omega
  have ht : ∀ i, i < 624 → (xs.take 624).getD i .none = xs.getD i .none := by
    intro i hi
    simp [List.getD, List.getElem?_take, hi]
  refine ⟨fun i e hi hj he => ?_, fun w hw r s' hc => ?_⟩
  · show setstateE W (.tuple xs) s = _
    rw [hb]
    refine eff_bind_err ?_
    rw [MathInt.eff_lift, readWords_err _ i e (by omega) (fun j h => by rw [ht j (by omega)]; exact hj j h) (by rw [ht i hi]; exact he)]
  · have hr := readWords_ok (xs.take 624) w (fun i hi => by rw [hl] at hi; rw [ht i hi]; exact hw i hi)
    rw [hl] at hr
    have h1 : setstateE W (.tuple xs) s = (do
        let index ← asLongE W.warn (xs.getD 624 .none)
        if index < 0 ∨ index > ((624 : Nat) : Int) then Eff.throw (.valueError "invalid state")
        else writeSelf fun _ => { mt := ((List.range 624).map fun i => (w i).toUInt32).toArray, index := index.toNat } :
          Eff (State × σ) Unit) s := by
      rw [hb]; exact eff_bind_ok (by rw [MathInt.eff_lift, hr])
    simp only []
    rw [h1]
    refine ⟨fun e he => ?_, fun n hn => ⟨fun ho => ?_, fun h2 h3 h4 => ?_, fun h2 h3 => ?_⟩⟩
    · subst he; exact eff_bind_err (asLongE_err hc)
    · subst hn; exact eff_bind_err (by rw [asLongE_ok hc, if_pos ho])
    · subst hn
      refine (eff_bind_ok (a := n) (by rw [asLongE_ok hc, if_neg (by omega)])).trans ?_
      rw [if_pos (by omega)]; rfl
    · subst hn
      refine (eff_bind_ok (a := n) (by rw [asLongE_ok hc, if_neg (by omega)])).trans ?_
      rw [if_neg (by omega)]
      have : ((List.range 624).map fun i => (w i).toUInt32).toArray = Array.ofFn (n := 624) fun i => (w i).toUInt32 := by
        apply Array.ext
        · simp
        · intro i h1 h2; simp
      rw [this]; rfl

theorem getrandbitsBody_proven : GetrandbitsBody := by
  intro σ W k s r s' h
  refine ⟨fun e he => ?_, fun n hn => ?_⟩
  · subst he; exact eff_bind_err (pyIndexRaw_conv h)
  · subst hn
    obtain ⟨v, hv, hr⟩ := pyIndexRaw_conv h
    have hv' : v.val = n := hv
    refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩ <;> refine (eff_bind_ok hr).trans ?_ <;> rw [hv']
    · rw [if_pos h1]; rfl
    · rw [if_neg (by omega), if_pos (show n ≥ 2 ^ 64 from h1)]; rfl
    · rw [if_neg (by omega), if_neg (by omega)]; rfl

end

end PyLean.CoreLibs.Rand
