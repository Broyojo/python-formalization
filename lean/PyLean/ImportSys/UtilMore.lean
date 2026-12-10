import PyLean.ImportSys.AbcGen
import PyLean.ImportSys.ExtSfflProps
import PyLean.ImportSys.PycProps

/-!
`InspectLoader.is_package`'s default (`Lib/importlib/abc.py:111-117`) and
`importlib.util.source_hash` (`Lib/importlib/util.py:18-20`) with the `_imp.source_hash` it
calls (`Python/clinic/import.c.h:569-624`, `Python/import.c:5562-5581`), CPython 3.15.2.

Scope: `source_hash`'s argument is a C-contiguous bytes-like object (its bytes), a memoryview
that is not C-contiguous, or an object without the buffer protocol (its type name). `_Py_KeyedHash`
(`Python/pyhash.c:471-475`) is an arbitrary function `KeyedHash` in every statement; `keyedHash`
below mirrors it (`siphash13(key, 0, src, len)`, `:370-418`) and is what the difftest runs. C
`long` is 64 bits (LP64), as on the Linux build the difftest runs.
-/

namespace PyLean.ImportSys.UtilMore

open PyLean.ImportSys

abbrev PyE := Except Exc

/-! ## `InspectLoader.is_package` -/

/-- `ImportError()`: what `raise ImportError` (the class) raises: empty message, `name` and
`path` `None`. -/
def impErrBare : Exc := { cls := "ImportError", msg := "", name := none, path := none }

/-- `InspectLoader.is_package(self, fullname)`, `Lib/importlib/abc.py:111-117`: the body is
`raise ImportError` (`:117`); neither `self` nor `fullname` is read. -/
def inspIsPackage {N : Type} (_fullname : N) : PyE Bool := throw impErrBare

/-- A loader whose `is_package` is the default, as `spec_from_file_location` calls it
(`Lib/importlib/_bootstrap_external.py:600-606`, `Ext.SfflEnv.isPackage`: the call, then
`bool()` of its result). -/
def withDefaultIsPackage (E : Ext.SfflEnv) : Ext.SfflEnv :=
  { E with isPackage := fun _ n => match inspIsPackage n with
      | .error e => .error e
      | .ok b => .ok (.ok b) }

/-- The default `InspectLoader.is_package` (`abc.py:111-117`) raises `ImportError()` for every
`fullname` of any type: the class, so no message and `name` `None` (clause 1); and in its caller
`spec_from_file_location(name, location, loader=l)` with `submodule_search_locations` left at
`_POPULATE` (`_bootstrap_external.py:595-606`), for every loader with that default (`hasattr`
true), every name and location, the `ImportError` is caught and the spec gets
`submodule_search_locations = None`: not a package, and no exception (clause 2). A default
returning `False` or raising `ImportError('x')` fails clause 1; one raising any other class
fails clause 2 (`spec_from_file_location` propagates it). -/
def IsPackageDefault : Prop :=
  (∀ (N : Type) (fullname : N), inspIsPackage fullname = .error
    { cls := "ImportError", msg := "", name := none, path := none }) ∧
  (∀ (E : Ext.SfflEnv) (name : String) (location : CachePath.UStr) (l : Nat),
    E.hasIsPackage l = .ok true →
    Ext.sfflRest (withDefaultIsPackage E) name location (some l) .populate =
      .ok (some { name, loader := some l, origin := location, smsl := none }))

theorem isPackageDefault_proven : IsPackageDefault := by
  refine ⟨fun N fullname => rfl, fun E name location l h => ?_⟩
  simp [Ext.sfflRest, withDefaultIsPackage, inspIsPackage, impErrBare, Ext.isImpErr, h, bind,
    Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## `_Py_KeyedHash` (`siphash13`), `Python/pyhash.c:355-418, 471-475` -/

/-- `ROTATE(x, b)`, `:352`. -/
def rotl (x b : UInt64) : UInt64 := (x <<< b) ||| (x >>> (64 - b))

structure SipV where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64

/-- `HALF_ROUND(a,b,c,d,s,t)`, `:355-359`. -/
def halfRound (a b c d s t : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := a + b
  let c := c + d
  let b := rotl b s ^^^ a
  let d := rotl d t ^^^ c
  let a := rotl a 32
  (a, b, c, d)

/-- `SINGLE_ROUND(v0,v1,v2,v3)`, `:361-363`: `HALF_ROUND(v0,v1,v2,v3,13,16)` then
`HALF_ROUND(v2,v1,v0,v3,17,21)`. -/
def singleRound (s : SipV) : SipV :=
  let (v0, v1, v2, v3) := halfRound s.v0 s.v1 s.v2 s.v3 13 16
  let (v2, v1, v0, v3) := halfRound v2 v1 v0 v3 17 21
  ⟨v0, v1, v2, v3⟩

/-- A little-endian word of at most 8 bytes (`memcpy` plus `_le64toh`, and the tail `switch`
of `:394-403`, which fills the low bytes of `t = 0`). -/
def le64 (bs : List Nat) : UInt64 := UInt64.ofNat (Pyc.fromLE bs)

/-- The `while (src_sz >= 8)` loop, `:382-391`: the unprocessed tail and the state. -/
def sipBlocks : List Nat → SipV → List Nat × SipV
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, s =>
    let mi := le64 [b0, b1, b2, b3, b4, b5, b6, b7]
    let s := singleRound { s with v3 := s.v3 ^^^ mi }
    sipBlocks rest { s with v0 := s.v0 ^^^ mi }
  | rest, s => (rest, s)

/-- `siphash13(k0, k1, src, src_sz)`, `:370-418`. -/
def siphash13 (k0 k1 : UInt64) (src : List Nat) : UInt64 :=
  let b : UInt64 := UInt64.ofNat src.length <<< 56
  let s : SipV := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let (tail, s) := sipBlocks src s
  let b := b ||| le64 tail
  let s := singleRound { s with v3 := s.v3 ^^^ b }
  let s := { s with v0 := s.v0 ^^^ b }
  let s := { s with v2 := s.v2 ^^^ 0xff }
  let s := singleRound (singleRound (singleRound s))
  (s.v0 ^^^ s.v1) ^^^ (s.v2 ^^^ s.v3)

/-- `_Py_KeyedHash(key, src, src_sz)`'s type: a key and the bytes. -/
abbrev KeyedHash := UInt64 → List Nat → UInt64

/-- `_Py_KeyedHash`, `:471-475`: `siphash13(key, 0, src, src_sz)`. -/
def keyedHash : KeyedHash := fun key src => siphash13 key 0 src

/-! ## `_imp.source_hash` and `importlib.util.source_hash` -/

/-- The `source` argument as `PyObject_GetBuffer(arg, &source, PyBUF_SIMPLE)` sees it. -/
inductive BufArg where
  /-- A C-contiguous bytes-like object (`bytes`, `bytearray`, a contiguous `memoryview`,
  `array.array`): its bytes, each below 256. -/
  | buf (b : List Nat)
  /-- A `memoryview` that is not C-contiguous. -/
  | noncontig
  /-- An object without the buffer protocol, of type `tp`. -/
  | other (tp : String)
  deriving Repr, DecidableEq

def longMin : Int := -2 ^ 63
def longMax : Int := 2 ^ 63 - 1

/-- `(uint64_t)key` for a C `long`: reduction modulo `2**64`. -/
def u64OfLong (k : Int) : UInt64 := UInt64.ofNat (k % 2 ^ 64).toNat

/-- The 8 bytes of `hash.data` (`Python/import.c:5566-5580`): little-endian (the swap of
`:5571-5579` makes a big-endian host agree). -/
def le8 (x : UInt64) : List Nat := Pyc.toLE 8 x.toNat

/-- `_imp.source_hash(key, source)`: the clinic wrapper `Python/clinic/import.c.h:603-615`
(`PyLong_AsLong(key)` first: `OverflowError` outside a C `long`; then `PyObject_GetBuffer` with
`PyBUF_SIMPLE`: `TypeError` without the buffer protocol, `BufferError` for a non-contiguous
`memoryview`), then `_imp_source_hash_impl`, `Python/import.c:5562-5581`:
`_Py_KeyedHash((uint64_t)key, source->buf, source->len)` as 8 little-endian bytes. -/
def impSourceHash (H : KeyedHash) (key : Int) (source : BufArg) : PyE (List Nat) := do
  if key < longMin ∨ key > longMax then
    throw { cls := "OverflowError", msg := "Python int too large to convert to C long" }
  let b ← match source with
    | .buf b => pure b
    | .noncontig =>
      throw { cls := "BufferError", msg := "memoryview: underlying buffer is not C-contiguous" }
    | .other tp => throw (.typeError s!"a bytes-like object is required, not '{tp}'")
  pure (le8 (H (u64OfLong key) b))

/-- `_imp.pyc_magic_number_token`, `PYC_MAGIC_NUMBER_TOKEN`,
`Include/internal/pycore_magic_number.h:312-317`: `3666 | '\r' << 16 | '\n' << 24`. -/
def pycToken : Nat := 3666 ||| ('\r'.toNat <<< 16) ||| ('\n'.toNat <<< 24)

/-- `importlib.util.source_hash(source_bytes)`, `Lib/importlib/util.py:18-20`:
`_imp.source_hash(_imp.pyc_magic_number_token, source_bytes)`. -/
def utilSourceHash (H : KeyedHash) (source : BufArg) : PyE (List Nat) :=
  impSourceHash H pycToken source

/-! ## Properties of `source_hash` -/

theorem le8_length (x : UInt64) : (le8 x).length = 8 := Pyc.toLE_length _ _

theorem le8_inj {x y : UInt64} (h : le8 x = le8 y) : x = y := by
  have h1 := congrArg Pyc.fromLE h
  simp only [le8, Pyc.fromLE_toLE] at h1
  have hx : x.toNat < 256 ^ 8 := by have := UInt64.toNat_lt x; simpa using this
  have hy : y.toNat < 256 ^ 8 := by have := UInt64.toNat_lt y; simpa using this
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact UInt64.toNat_inj.mp h1

/-- `importlib.util.source_hash(source_bytes)` (`util.py:18-20`) with `_imp.source_hash`
(`Python/clinic/import.c.h:603-615`, `Python/import.c:5562-5581`), for every keyed hash
function `H` (`_Py_KeyedHash`) and every argument:
* the key passed is `_imp.pyc_magic_number_token`, `3666 | 13 << 16 | 10 << 24 = 168627794`,
  whose 4 little-endian bytes are `MAGIC_NUMBER` (clause 1);
* a bytes-like argument: exactly `H(168627794, its bytes)` as 8 little-endian bytes (clause 2), so
  a body passing another key, other bytes or another byte order, or not calling `H`, fails it
  for some `H`;
* a non-contiguous `memoryview`: `BufferError` (clause 3); no buffer protocol: `TypeError('a
  bytes-like object is required, not ' + type name)` (clause 4);
* the result is always 8 bytes (clause 5);
* "as used in hash-based pyc files" (the docstring): `_code_to_hash_pyc(code, source_hash(b),
  checked)` writes it at bytes 8-16 without its `assert len(source_hash) == 8` failing, and
  `_validate_hash_pyc` against `source_hash(b')` accepts exactly when `H` agrees on `b` and
  `b'` (clause 6);
* `_imp.source_hash` itself: a key outside a C `long` is `OverflowError` before the buffer is
  asked for (clause 7), and a negative key is passed to `H` modulo `2**64` (clause 8). -/
def SourceHashRules : Prop :=
  (pycToken = 168627794 ∧ Pyc.toLE 4 pycToken = Pyc.MAGIC) ∧
  ∀ (H : KeyedHash),
    (∀ b, utilSourceHash H (.buf b) = .ok (le8 (H (UInt64.ofNat 168627794) b))) ∧
    (utilSourceHash H .noncontig = .error
      { cls := "BufferError", msg := "memoryview: underlying buffer is not C-contiguous" }) ∧
    (∀ tp, utilSourceHash H (.other tp) =
      .error (.typeError s!"a bytes-like object is required, not '{tp}'")) ∧
    (∀ b hsh, utilSourceHash H (.buf b) = .ok hsh → hsh.length = 8) ∧
    (∀ b b' hsh hsh' (c : Int) body name det,
      utilSourceHash H (.buf b) = .ok hsh → utilSourceHash H (.buf b') = .ok hsh' →
      Pyc.codeToHashPyc (.int c) hsh (.ok body) =
        .ok (Pyc.MAGIC ++ Pyc.toLE 4 (Pyc.mask32 (c * 2 + 1)) ++ hsh ++ body) ∧
      Pyc.validateHashPyc (Pyc.MAGIC ++ Pyc.toLE 4 (Pyc.mask32 (c * 2 + 1)) ++ hsh ++ body) hsh'
          name det =
        if H (UInt64.ofNat 168627794) b' = H (UInt64.ofNat 168627794) b then .ok ()
        else .error (Pyc.importErr
          s!"hash in bytecode doesn't match hash of source {reprStr name}" det)) ∧
    (∀ key src, (key < -2 ^ 63 ∨ 2 ^ 63 ≤ key) → impSourceHash H key src =
      .error { cls := "OverflowError", msg := "Python int too large to convert to C long" }) ∧
    (∀ (key : Int) b, -2 ^ 63 ≤ key → key < 0 →
      impSourceHash H key (.buf b) = .ok (le8 (H (UInt64.ofNat (key + 2 ^ 64).toNat) b)))

theorem sourceHashRules_proven : SourceHashRules := by
  refine ⟨⟨by decide, by decide⟩, fun H => ?_⟩
  have hk : ¬ ((pycToken : Int) < longMin ∨ (pycToken : Int) > longMax) := by
    simp [pycToken, longMin, longMax]
  have hu : u64OfLong pycToken = UInt64.ofNat 168627794 := by decide
  have hbuf : ∀ b, utilSourceHash H (.buf b) = .ok (le8 (H (UInt64.ofNat 168627794) b)) := by
    intro b
    simp only [utilSourceHash, impSourceHash, hk, ite_false, hu]
    rfl
  refine ⟨hbuf, ?_, fun tp => ?_, fun b hsh h => ?_, fun b b' hsh hsh' c body name det h h' => ?_,
    fun key src hkey => ?_, fun key b h1 h2 => ?_⟩
  · simp only [utilSourceHash, impSourceHash, hk, ite_false]; rfl
  · simp only [utilSourceHash, impSourceHash, hk, ite_false]; rfl
  · rw [hbuf] at h; cases h; exact le8_length _
  · rw [hbuf] at h h'; cases h; cases h'
    obtain ⟨h1, -, h3⟩ := (Pyc.pycHash_proven c (le8 (H (UInt64.ofNat 168627794) b)) body name det).1
      (le8_length _)
    refine ⟨h1, ?_⟩
    rw [h3]
    by_cases e : H (UInt64.ofNat 168627794) b' = H (UInt64.ofNat 168627794) b
    · rw [if_pos (by rw [e]), if_pos e]
    · have : le8 (H (UInt64.ofNat 168627794) b') ≠ le8 (H (UInt64.ofNat 168627794) b) :=
        fun x => e (le8_inj x)
      rw [if_neg this, if_neg e]
  · have : key < longMin ∨ key > longMax := by
      simp only [longMin, longMax]; omega
    simp [impSourceHash, this]; rfl
  · have : ¬ (key < longMin ∨ key > longMax) := by
      simp only [longMin, longMax]; omega
    have hm : (key % 2 ^ 64).toNat = (key + 2 ^ 64).toNat := by
      congr 1; omega
    simp only [impSourceHash, this, ite_false, u64OfLong, hm]
    rfl

end PyLean.ImportSys.UtilMore
