import PyLean.PyIO.BaseProps

/-!
`Lib/_pyio.py` abstract base classes, the rest of their bodies: the `_unsupported`
stubs of `RawIOBase` (:640-654), `BufferedIOBase` (:676-700, :742-760) and
`TextIOBase` (:1913-1945); `IOBase.close` (:390-399), `__del__` (:401-418) and
`__exit__` (:487-489); `BufferedIOBase.readinto1`/`_readinto` (:716-740);
`RawIOBase.read`/`readall` (:610-638, 3.15.2 bodies with `take_bytes`).

All over `UObj` (`PyIO/Base.lean`): the class may override `read`, `read1`,
`readinto`, `flush` and the `closed` property with scripted answers that may raise.
`__del__` covers a class with or without a `_dealloc_warn` method (`UObj.deallocWarn`).
Scope: the class does not override `readall`.
-/

namespace PyLean.PyIO

/-- The stubs whose whole body is `self._unsupported(name)`, with the operation of
`UOp` that runs them: `RawIOBase.readinto`/`write` (:640-654), `BufferedIOBase.read`/
`read1`/`write`/`detach` (:676-700, :742-760), `TextIOBase.read`/`readline`/`write`/
`truncate`/`detach` (:1913-1945). -/
def pyStubs : List (UOp × String) :=
  [(.rawReadinto, "readinto"), (.rawWrite, "write"),
   (.bRead, "read"), (.bRead1, "read1"), (.bWrite, "write"), (.bDetach, "detach"),
   (.tRead, "read"), (.tReadline, "readline"), (.tWrite, "write"), (.tTruncate, "truncate"),
   (.tDetach, "detach")]

/-- Every stub, for every class name, leaves the object unchanged (no call, no log
entry) and raises `UnsupportedOperation('<class name>.<method>() not supported')` in
`_pyio`. In C the buffered and text stubs raise `UnsupportedOperation('<method>')` and
`_RawIOBase.readinto`/`write` raise a bare `NotImplementedError` (iobase.c:1023-1034; the
known difference of bpo-9858, where C added them as `NotImplementedError`). -/
def BaseStubs : Prop := ∀ u : UObj,
  (∀ p ∈ pyStubs,
    BP.step u p.1 = (u, .error (.named "UnsupportedOperation" s!"{u.name}.{p.2}() not supported"))) ∧
  (∀ p ∈ pyStubs.drop 2, BC.step u p.1 = (u, .error (.named "UnsupportedOperation" p.2))) ∧
  BC.step u .rawReadinto = (u, .error (.named "NotImplementedError" "")) ∧
  BC.step u .rawWrite = (u, .error (.named "NotImplementedError" ""))

theorem baseStubs_proven : BaseStubs := by
  intro u
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro p hp
    simp only [pyStubs, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [BP.step, BP.unsupported, pyUnsupported, unsupportedOp, String.append_assoc]
  · intro p hp
    simp only [pyStubs, List.drop, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- What `IOBase.close` gives on an object whose `__closed` flag is unset: one call of
`self.flush()` (logged), the flag set whatever it did (`finally`, :396-399), and its
exception propagated or `None`. An overriding `flush` answers from its script; the base
`flush` (:380-385) is `self._checkClosed()`, which reads the `closed` property. -/
def closeOutcome (u : UObj) : UObj × Py Val :=
  match u.flushes with
  | r :: rs =>
    ({ u with log := u.log ++ [Call.flush], flushes := rs, isClosed := true },
     match r with
     | .raise c m => .error (excOf c m)
     | _ => .ok .none)
  | [] =>
    ({ u with log := u.log ++ [Call.flush], isClosed := true },
     (pyClosedOutcome u.readClosed none).map (fun _ => .none))

/-- `IOBase.close`, `__exit__` and `__del__` in `_pyio`, for every object:
* `close()` and `__exit__()` on an object whose private `__closed` flag is set do nothing
  and return `None` (no `flush`, even when the `closed` property says otherwise);
* otherwise they are `closeOutcome`: exactly one `flush()`, the flag set even when it
  raised, its exception propagated;
* `__del__()` reads `closed` once: an `AttributeError` from it means return `None`, any
  other exception propagates (in a real finalizer it is reported as unraisable), a true
  value means return `None` without closing. On a false one, if the class has a
  `_dealloc_warn` method (every concrete `_pyio` stream does: `_BufferedIOMixin`,
  `FileIO`, `TextIOWrapper`), exactly one call `self._dealloc_warn(self)` is logged; its
  exception propagates with no `close()`; otherwise, and when the class has none,
  `close()` runs (`closeOutcome` when the `__closed` flag is unset, nothing when set). -/
def BaseCloseSpec : Prop := ∀ u : UObj,
  (u.isClosed = true → BP.step u .close = (u, .ok .none) ∧ BP.step u .exit = (u, .ok .none)) ∧
  (u.isClosed = false → BP.step u .close = closeOutcome u ∧ BP.step u .exit = closeOutcome u) ∧
  BP.step u .del =
    (match u.readClosed with
     | .raise "AttributeError" _ => (u, .ok .none)
     | .raise c m => (u, .error (excOf c m))
     | r => if r.truthy then (u, .ok .none) else
       let doClose := fun (v : UObj) => if v.isClosed then (v, .ok .none) else closeOutcome v
       match u.deallocWarn with
       | none => doClose u
       | some (.raise c m) => ({ u with log := u.log ++ [Call.deallocWarn] }, .error (excOf c m))
       | some _ => doClose { u with log := u.log ++ [Call.deallocWarn] })

theorem baseCloseSpec_proven : BaseCloseSpec := by
  have hcl : ∀ u : UObj, u.isClosed = false → BP.close u = closeOutcome u := by
    intro u
    intro h
    have hp : BP.checkClosed u none = pyClosedOutcome u.readClosed none := by
      unfold BP.checkClosed pyClosedOutcome; rfl
    unfold BP.close closeOutcome BP.flush
    rw [hp]
    simp only [h]
    rcases u.flushes with _ | ⟨r, rs⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases pyClosedOutcome u.readClosed none <;> rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases r <;> rfl
  have hc2 : ∀ v : UObj, BP.close v = (if v.isClosed then (v, .ok .none) else closeOutcome v) := by
    intro v
    cases hc : v.isClosed
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hcl v hc
    · simp [BP.close, hc]
  intro u
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [BP.step, BP.close, h]
  · intro h; exact ⟨hcl u h, hcl u h⟩
  · simp only [BP.step]
    generalize u.readClosed = r
    rcases hd : u.deallocWarn with _ | a <;> (try cases a) <;> split <;>
      (try split) <;> (try simp_all) <;> (try split) <;> simp_all

/-- `BufferedIOBase.readinto(b)` / `readinto1(b)` over `_readinto` (:702-740), with `b`
a bytearray of `n` bytes `0xff`: exactly one call `self.read(n)` / `self.read1(n)`
(logged, popping its scripted answer; an exhausted script answers `b''`), then
`len(data)` and the slice assignment `b[:len(data)] = data`:
* an exception of the call propagates;
* bytes of length at most `n` are stored at the front, the rest of `b` untouched, and
  their length returned;
* longer bytes raise `ValueError('memoryview assignment: lvalue and rvalue have different
  structures')` with `b` unchanged;
* `None` or an int raise `TypeError("object of type 'NoneType' has no len()")` /
  `TypeError("object of type 'int' has no len()")`.
The result is `[count, contents of b]`. -/
def BReadintoSpec : Prop := ∀ (u : UObj) (n : Nat) (one : Bool),
  let rr : Ret × List Ret := match u.reads with
    | [] => (.bytes [], [])
    | r :: rs => (r, rs)
  let u' := { u with log := u.log ++ [if one then Call.read1 n else Call.read n], reads := rr.2 }
  BP.step u (if one then .bReadinto1 n else .bReadinto n) =
    (u', match rr.1 with
      | .raise c m => .error (excOf c m)
      | .bytes d =>
        if d.length ≤ n then .ok (.list [.int d.length, .bytes (d ++ List.replicate (n - d.length) 255)])
        else .error (.valueError "memoryview assignment: lvalue and rvalue have different structures")
      | .none => .error (.typeError "object of type 'NoneType' has no len()")
      | .int _ => .error (.typeError "object of type 'int' has no len()"))

theorem bReadintoSpec_proven : BReadintoSpec := by
  intro u n one
  cases one <;> rcases hr : u.reads with _ | ⟨r, rs⟩ <;>
    simp only [BP.step, BP.bReadinto, UObj.callRead, UObj.callRead1, hr, Bool.false_eq_true,
      ↓reduceIte] <;>
    first
    | (simp; done)
    | (cases r <;> simp <;> (try split) <;> (try split) <;> simp_all <;> omega)

/-- `RawIOBase.read(size)` (:610-627, 3.15.2), with `readinto` of the class answering
from its script (bytes it stored and a return value; an exhausted script stores nothing
and returns 0; `keepView`: it keeps a view of `b`):
* `None` or a negative size (an int, or a negative float) is `self.readall()`; any other
  float fails `size.__index__` with `AttributeError`;
* `bytearray(size)` refuses a size beyond `Py_ssize_t` with `OverflowError` and one of
  `2 ** 47` bytes or more with `MemoryError`, with no call;
* otherwise exactly one `readinto(b)` with `len(b) = size` (logged), whose exception
  propagates; `None` is returned as is; an int `k` outside `[0, len(b)]`, `len(b)` taken
  after the call (`size`, or `L` when `readinto` resized `b` to `L` bytes), raises
  `ValueError(f"readinto returned {k} outside buffer size {len(b)}")`; a `bytes` answer
  fails the `n < 0` comparison with `TypeError`; else, with a live view, `del b[k:]`
  (or `take_bytes`) raises `BufferError`, and without one the first `k` bytes of `b`
  (what `readinto` stored, then zeros, then what a resize appended) are returned. -/
def RawReadSpec : Prop := ∀ (u : UObj) (n : Int),
  BP.step u (.rawRead none) = BP.step u .rawReadall ∧
  BP.step u .rawReadNone = BP.step u .rawReadall ∧
  BP.step u (.rawReadFloat true) = BP.step u .rawReadall ∧
  BP.step u (.rawReadFloat false) = (u, .error (.named "AttributeError" "'float' object has no attribute '__index__'")) ∧
  (∀ d, 0 ≤ n → (intoBuf u.intoResize (List.replicate n.toNat 0) n.toNat d).length = u.intoResize.getD n.toNat) ∧
  (n < 0 → BP.step u (.rawRead (some n)) = BP.step u .rawReadall) ∧
  (0 ≤ n → ¬InSsize n →
    BP.step u (.rawRead (some n)) = (u, .error (.overflowError "cannot fit 'int' into an index-sized integer"))) ∧
  (0 ≤ n → InSsize n → (memLimit : Int) ≤ n → BP.step u (.rawRead (some n)) = (u, .error memoryError)) ∧
  (0 ≤ n → n < memLimit →
    let x : List Nat × Ret × List (List Nat × Ret) := match u.intos with
      | [] => ([], .int 0, [])
      | (d, r) :: t => (d, r, t)
    let u' := { u with log := u.log ++ [Call.readinto n], intos := x.2.2 }
    BP.step u (.rawRead (some n)) = (u', match x.2.1 with
      | .raise c m => .error (excOf c m)
      | .none => .ok .none
      | .int k =>
        let b := intoBuf u.intoResize (List.replicate n.toNat 0) n.toNat x.1
        if k < 0 ∨ k > b.length then .error (.valueError s!"readinto returned {k} outside buffer size {b.length}")
        else if u.keepView then .error bufferError
        else .ok (.bytes (b.take k.toNat))
      | .bytes _ => .error (.typeError "'<' not supported between instances of 'bytes' and 'int'")))

theorem intoBuf_length (r : Option Nat) (init : List Nat) (n : Nat) (d : List Nat)
    (h : init.length = n) : (intoBuf r init n d).length = r.getD n := by
  have hc : (d.take n ++ init.drop (d.take n).length).length = n := by
    simp only [List.length_append, List.length_drop, List.length_take, h]; omega
  cases r with
  | none => simpa [intoBuf] using hc
  | some L =>
    simp only [intoBuf, Option.getD_some]
    rw [List.length_append, List.length_take, hc, List.length_replicate]; omega

theorem natCast_lt_zero_iff (m : Nat) : ((m : Int) < 0) ↔ False := ⟨fun h => by omega, False.elim⟩

theorem rawReadSpec_proven : RawReadSpec := by
  intro u n
  refine ⟨rfl, rfl, rfl, rfl, fun d _ => intoBuf_length _ _ _ _ (by simp), ?_, ?_, ?_, ?_⟩
  · intro h; simp [BP.step, h]
  · intro h0 hs; simp [BP.step, Int.not_lt.mpr h0, hs]
  · intro h0 hs hm
    have : ¬ n < (memLimit : Int) := by omega
    simp [BP.step, Int.not_lt.mpr h0, hs, hm]
  · intro h0 hm
    have hs : InSsize n := by
      unfold InSsize ssizeMin ssizeMax; unfold memLimit at hm; constructor <;> omega
    have hm' : ¬ (memLimit : Int) ≤ n := by omega
    have hn : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg h0
    simp only [BP.step, Option.getD_some, Int.not_lt.mpr h0, ↓reduceIte, hs, not_true_eq_false,
      decide_false, Bool.not_false]
    simp only [show ¬ (memLimit : Int) ≤ n from hm', ↓reduceIte]
    rcases hi : u.intos with _ | ⟨⟨d, r⟩, t⟩
    · simp [BP.rawReadN, UObj.callInto, hi]
      cases hk : u.keepView <;> simp [hk, natCast_lt_zero_iff, show max n 0 = n by omega]
    · simp only [BP.rawReadN, UObj.callInto, hi]
      cases r <;> simp [hn] <;> split <;> (try split) <;> simp_all

/-- The successive answers of `self.read(DEFAULT_BUFFER_SIZE)` in `readall`'s loop
(`BP.readCall`: an overriding `read`, or `RawIOBase.read` over `readinto`): non-empty
`bytes` chunks `cs`, then the first other answer `t` (a raise, `None`, an int, or
`b''`), leaving the object `u'`. -/
inductive ReadSeq : UObj → List (List Nat) → UObj → Ret → Prop
  | stop (u u' : UObj) (t : Ret) :
    BP.readCall u bufSize = (u', t) → (∀ c, t = .bytes c → c = []) →
    ReadSeq u [] u' t
  | more (u u1 u' : UObj) (c : List Nat) (cs : List (List Nat)) (t : Ret) :
    BP.readCall u bufSize = (u1, .bytes c) → c ≠ [] → ReadSeq u1 cs u' t → ReadSeq u (c :: cs) u' t

/-- What `readall` returns after the chunks `data` (joined) and the stopping answer
(:631-638): the exception; `res.take_bytes()` if anything was read; otherwise the falsy
`data` itself (`None`, `0` or `b''`); a truthy int fails `res += data`. -/
def readallOutcome (data : List Nat) : Ret → Py Val
  | .raise c m => .error (excOf c m)
  | .none => if data ≠ [] then .ok (.bytes data) else .ok .none
  | .int 0 => if data ≠ [] then .ok (.bytes data) else .ok (.int 0)
  | .int _ => .error (.typeError "can't concat int to bytearray")
  | .bytes _ => .ok (.bytes data)

/-- The answers' measure: what is left of the `read` and `readinto` scripts. -/
def scriptLen (u : UObj) : Nat := u.intos.length + u.reads.length

theorem rawReadN_fst (u : UObj) (n : Nat) : (BP.rawReadN u n).1 = (u.callInto n).1 := by
  unfold BP.rawReadN
  generalize u.callInto n = p
  rcases p with ⟨u', d, r⟩
  cases r <;> simp only <;> (repeat' split) <;> rfl

theorem readCall_fst_raw (u : UObj) (n : Nat) (h : u.rawRead = true) :
    (BP.readCall u n).1 = (BP.rawReadN u n).1 := by
  unfold BP.readCall
  simp only [h, ↓reduceIte]
  generalize BP.rawReadN u n = p
  split <;> simp_all

theorem readCall_le (u : UObj) (n : Nat) :
    scriptLen (BP.readCall u n).1 ≤ scriptLen u ∧
    (∀ c, (BP.readCall u n).2 = .bytes c → c ≠ [] → scriptLen (BP.readCall u n).1 < scriptLen u) := by
  cases hrr : u.rawRead
  · unfold BP.readCall scriptLen
    simp only [hrr, Bool.false_eq_true, ↓reduceIte, UObj.callRead]
    rcases hr : u.reads with _ | ⟨r, rs⟩
    · simp
    · simp
  · rw [readCall_fst_raw u n hrr, rawReadN_fst]
    unfold scriptLen
    rcases hi : u.intos with _ | ⟨⟨d, r⟩, t⟩
    · have hn : ¬ ((n : Int) < 0) := by omega
      refine ⟨by simp [UObj.callInto, hi], ?_⟩
      intro c hc hne
      exfalso
      simp only [BP.readCall, hrr, ↓reduceIte, BP.rawReadN, UObj.callInto, hi, hn] at hc
      cases hk : u.keepView <;> simp_all [Val.bytesOf, bufferError, natCast_lt_zero_iff]
    · simp [UObj.callInto, hi]

theorem readSeq_exists : ∀ (k : Nat) (u : UObj), scriptLen u ≤ k →
    ∃ cs u' t, ReadSeq u cs u' t ∧ cs.length ≤ scriptLen u := by
  intro k
  induction k with
  | zero =>
    intro u hu
    obtain ⟨h1, h2⟩ := readCall_le u bufSize
    rcases hrc : BP.readCall u bufSize with ⟨u1, r⟩
    rw [hrc] at h1 h2
    refine ⟨[], u1, r, ReadSeq.stop u u1 r hrc ?_, by simp⟩
    intro c hc
    by_cases hne : c = []
    · exact hne
    · have := h2 c hc hne
      simp at this; omega
  | succ k ih =>
    intro u hu
    obtain ⟨h1, h2⟩ := readCall_le u bufSize
    rcases hrc : BP.readCall u bufSize with ⟨u1, r⟩
    rw [hrc] at h1 h2
    by_cases hb : ∃ c, r = .bytes c ∧ c ≠ []
    · obtain ⟨c, rfl, hne⟩ := hb
      have hlt := h2 c rfl hne
      simp only at hlt
      obtain ⟨cs, u', t, hs, hl⟩ := ih u1 (by omega)
      exact ⟨c :: cs, u', t, ReadSeq.more u u1 u' c cs t hrc hne hs, by simp; omega⟩
    · refine ⟨[], u1, r, ReadSeq.stop u u1 r hrc ?_, by simp⟩
      intro c hc
      by_cases hne : c = []
      · exact hne
      · exact absurd ⟨c, hc, hne⟩ hb

theorem readallLoop_seq : ∀ (u : UObj) (cs : List (List Nat)) (u' : UObj) (t : Ret),
    ReadSeq u cs u' t → ∀ (res : List Nat) (fuel : Nat), cs.length < fuel →
    BP.readallLoop u res fuel = (u', readallOutcome (res ++ cs.flatten) t) := by
  intro u cs u' t h
  induction h with
  | stop u u' t hrc hb =>
    intro res fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [BP.readallLoop, hrc]
    cases t with
    | raise c m => rfl
    | none => by_cases hr : res = [] <;> simp [readallOutcome, hr]
    | int k =>
      by_cases hk : k = 0
      · subst hk; by_cases hr : res = [] <;> simp [readallOutcome, hr]
      · simp [readallOutcome, hk]
    | bytes d =>
      have := hb d rfl; subst this; simp [readallOutcome]
  | more u u1 u' c cs t hrc hne _ ih =>
    intro res fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [BP.readallLoop, hrc, hne, ↓reduceIte]
    rw [ih (res ++ c) f (by simp at hf; omega)]
    simp [List.append_assoc]

/-- `RawIOBase.readall()` (:629-638, 3.15.2) over the successive answers of
`self.read(DEFAULT_BUFFER_SIZE)`: the loop always stops, at the first answer that is not
a non-empty `bytes` (`ReadSeq` exists for every object), having called `read` exactly
once per chunk and once more (the calls and their effects are in `u'`), and returns
`readallOutcome` of the joined chunks and that answer. -/
def RawReadallSpec : Prop := ∀ u : UObj,
  (∃ cs u' t, ReadSeq u cs u' t) ∧
  ∀ cs u' t, ReadSeq u cs u' t → BP.step u .rawReadall = (u', readallOutcome cs.flatten t)

theorem readSeq_unique : ∀ (u : UObj) (cs : List (List Nat)) (u' : UObj) (t : Ret),
    ReadSeq u cs u' t → ∀ cs2 u2 t2, ReadSeq u cs2 u2 t2 → cs = cs2 ∧ u' = u2 ∧ t = t2 := by
  intro u cs u' t h
  induction h with
  | stop u u' t hrc hb =>
    intro cs2 u2 t2 h2
    cases h2 with
    | stop _ _ _ hrc2 _ => rw [hrc] at hrc2; cases hrc2; simp
    | more _ u3 _ c _ _ hrc2 hne _ => rw [hrc] at hrc2; cases hrc2; exact absurd (hb c rfl) hne
  | more u u1 u' c cs t hrc hne _ ih =>
    intro cs2 u2 t2 h2
    cases h2 with
    | stop _ _ _ hrc2 hb2 => rw [hrc] at hrc2; cases hrc2; exact absurd (hb2 c rfl) hne
    | more _ u3 _ c2 cs3 _ hrc2 _ hs2 =>
      rw [hrc] at hrc2; cases hrc2
      obtain ⟨h1, h2, h3⟩ := ih cs3 u2 t2 hs2
      exact ⟨by rw [h1], h2, h3⟩

theorem rawReadallSpec_proven : RawReadallSpec := by
  intro u
  obtain ⟨cs, u', t, hs, hl⟩ := readSeq_exists (scriptLen u) u (Nat.le_refl _)
  refine ⟨⟨cs, u', t, hs⟩, ?_⟩
  intro cs2 u2 t2 h2
  obtain ⟨rfl, rfl, rfl⟩ := readSeq_unique u cs u' t hs cs2 u2 t2 h2
  simp only [BP.step]
  rw [readallLoop_seq u cs u' t hs [] _ (by unfold scriptLen at hl; omega)]
  simp

end PyLean.PyIO
