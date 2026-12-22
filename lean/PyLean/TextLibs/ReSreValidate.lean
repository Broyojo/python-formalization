import PyLean.TextLibs.ReApi

/-!
The code validator of `Modules/_sre/sre.c` (`_validate_charset`, `_validate_inner`,
`_validate_outer`, `_validate`, `:1843-2265`), CPython 3.15.2, against a grammar of valid code.

`Seq c g lo hi r` says that the words `c[lo..hi)` are a sequence of ops in which every skip lands
inside the enclosing block, every `MARK` names one of the `2*g` marks, every group reference one of
the `g` groups, every `IN` set ends with `FAILURE`, every repeat and assertion body with its closing op,
and every branch alternative with a `JUMP` to one common target (`r = 1`: the block ends with a
`JUMP`, which only a `GROUPREF_EXISTS` then-part may). The positions are plain integers: no
`SRE_CODE` wraparound, except `arg * 8` of `BIGCHARSET`, which `sre.c:1886` stores in an `SRE_CODE`
(the refuted `BigcharsetFits` shows the gap it leaves).
-/

namespace PyLean.TextLibs.Re.Validate

open PyLean PyLean.TextLibs.Re

/-- The word at position `i`. -/
def cw (c : Array Nat) (i : Int) : Nat := c.getD i.toNat 0

/-- Byte `i` of the `BIGCHARSET` table at `base`, little-endian. -/
def tblByte (c : Array Nat) (base : Int) (i : Nat) : Nat := cw c (base + (i / 4 : Nat)) / 256 ^ (i % 4) % 256

/-- A set: the items `_validate_charset` accepts, in order, covering `[lo, hi)`. -/
inductive CharsetOK (c : Array Nat) : Int → Int → Prop
  | done {lo hi : Int} : hi ≤ lo → CharsetOK c lo hi
  | negate {lo hi : Int} : lo < hi → csKind (cw c lo) = .negate → CharsetOK c (lo + 1) hi → CharsetOK c lo hi
  | literal {lo hi : Int} : lo + 1 < hi → csKind (cw c lo) = .literal → CharsetOK c (lo + 2) hi →
      CharsetOK c lo hi
  | range {lo hi : Int} : lo + 2 < hi → csKind (cw c lo) = .range → CharsetOK c (lo + 3) hi →
      CharsetOK c lo hi
  | charset {lo hi : Int} : lo + 9 ≤ hi → csKind (cw c lo) = .charset → CharsetOK c (lo + 9) hi →
      CharsetOK c lo hi
  | big {lo hi : Int} : lo + 66 ≤ hi → csKind (cw c lo) = .bigcharset →
      (∀ i < 256, tblByte c (lo + 2) i < cw c (lo + 1)) →
      lo + 66 + word32 ((cw c (lo + 1) : Int) * 8) ≤ hi →
      CharsetOK c (lo + 66 + word32 ((cw c (lo + 1) : Int) * 8)) hi → CharsetOK c lo hi
  | category {lo hi : Int} : lo + 1 < hi → csKind (cw c lo) = .category → cw c (lo + 1) ≤ 17 →
      CharsetOK c (lo + 2) hi → CharsetOK c lo hi

/-! ### Small lemmas -/

theorem ifp {p : Prop} [Decidable p] {α : Sort _} {t e : α} (h : p) : (if p then t else e) = t := by simp [h]
theorem ifn {p : Prop} [Decidable p] {α : Sort _} {t e : α} (h : ¬p) : (if p then t else e) = e := by simp [h]


theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem ok_bind {ε α β : Type} {a : α} {f : α → Except ε β} : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind {ε α β : Type} {e : ε} {f : α → Except ε β} :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl
@[simp] theorem pure_bind' {ε α β : Type} {a : α} {f : α → Except ε β} : (pure a >>= f) = f a := rfl
@[simp] theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp high] theorem failIf_bind {β : Type} {b : Prop} [Decidable b] {k : Unit → V β} {r : β} :
    (failIf b >>= k) = .ok r ↔ ¬b ∧ k () = .ok r := by
  unfold failIf; by_cases h : b <;> simp [h, bind, Except.bind]

theorem failIf_ok {b : Prop} [Decidable b] : failIf b = .ok () ↔ ¬b := by
  unfold failIf; by_cases h : b <;> simp [h]

theorem vRead_ok {c : Array Nat} {i : Int} {v : Nat} :
    vRead c i = .ok v ↔ 0 ≤ i ∧ i < c.size ∧ v = cw c i := by
  unfold vRead cw; by_cases h : i < 0 ∨ i ≥ c.size
  · simp only [h, ite_true]; simp; omega
  · simp only [h, ite_false]; simp; constructor
    · intro e; exact ⟨by omega, by omega, e.symm⟩
    · intro e; exact e.2.2.symm

theorem vGet_ok {c : Array Nat} {code e : Int} {v : Nat} :
    vGet c code e = .ok v ↔ code < e ∧ 0 ≤ code ∧ code < c.size ∧ v = cw c code := by
  unfold vGet; rw [failIf_bind, vRead_ok]; omega

theorem vSkip_ok {c : Array Nat} {code e : Int} {adj v : Nat} :
    vSkip c code e adj = .ok v ↔ code < e ∧ 0 ≤ code ∧ code < c.size ∧
      ¬ (word32 ((cw c code : Int) - adj) : Int) > uptr (e - code) ∧ v = cw c code := by
  unfold vSkip
  simp only [failIf_bind]
  cases hr : vRead c code with
  | error e' =>
    simp only [error_bind, reduceCtorEq]
    rw [vRead] at hr; split at hr <;> simp_all; omega
  | ok w =>
    rw [vRead_ok] at hr
    simp only [ok_bind, failIf_bind, pure_ok]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, hr.1, hr.2.1, hr.2.2 ▸ h2, h3 ▸ hr.2.2⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, hr.2.2 ▸ h4, by rw [hr.2.2, h5]⟩

theorem word32_eq {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : (word32 x : Int) = x := by
  unfold word32; rw [Int.emod_eq_of_lt h0 h1]; omega

theorem word32_neg {x : Int} (h0 : -2 ^ 32 ≤ x) (h1 : x < 0) : (word32 x : Int) = x + 2 ^ 32 := by
  unfold word32
  have : x % 2 ^ 32 = x + 2 ^ 32 := by omega
  rw [this]; omega

theorem uptr_eq {x : Int} (h : 0 ≤ x) : uptr x = x := by unfold uptr; simp; omega

theorem cw_lt {c : Array Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) (i : Int) : cw c i < 2 ^ 32 := by
  unfold cw
  by_cases h : i.toNat < c.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]; exact hc _ (Array.getElem_mem h)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; simp

theorem vRead_eq {c : Array Nat} {i : Int} (h0 : 0 ≤ i) (h1 : i < c.size) : vRead c i = .ok (cw c i) :=
  vRead_ok.2 ⟨h0, h1, rfl⟩

theorem vGet_eq {c : Array Nat} {code e : Int} (h1 : code < e) (h2 : 0 ≤ code) (h3 : code < c.size) :
    vGet c code e = .ok (cw c code) := vGet_ok.2 ⟨h1, h2, h3, rfl⟩

theorem failIf_eq {b : Prop} [Decidable b] (h : ¬b) : failIf b = .ok () := failIf_ok.2 h

theorem vBlocks_ok {c : Array Nat} {code : Int} {arg : Nat} : ∀ (n i : Nat),
    vBlocks c code arg n i = .ok () ↔ ∀ k < n, 0 ≤ code + (((i + k) / 4 : Nat) : Int) ∧
      code + (((i + k) / 4 : Nat) : Int) < c.size ∧ tblByte c code (i + k) < arg
  | 0, i => by simp [vBlocks]
  | n + 1, i => by
    rw [vBlocks]
    cases hr : vRead c (code + ((i / 4 : Nat) : Int)) with
    | error e =>
      simp only [error_bind, reduceCtorEq, false_iff]
      intro hall
      have := hall 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [vRead_eq this.1 this.2.1] at hr; cases hr
    | ok w =>
      rw [vRead_ok] at hr
      simp only [ok_bind, failIf_bind]
      rw [vBlocks_ok n (i + 1)]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        cases k with
        | zero => simp only [Nat.add_zero]; exact ⟨hr.1, hr.2.1, by unfold tblByte; rw [← hr.2.2]; omega⟩
        | succ k =>
          have := h2 k (by omega)
          rw [show i + (k + 1) = i + 1 + k by omega]; exact this
      · intro hall
        refine ⟨?_, fun k hk => ?_⟩
        · have := (hall 0 (by omega)).2.2
          unfold tblByte at this; simp only [Nat.add_zero] at this; rw [hr.2.2]; omega
        · have := hall (k + 1) (by omega)
          rw [show i + (k + 1) = i + 1 + k by omega] at this; exact this

/-! ### `_validate_charset` -/

theorem cs_sound {c : Array Nat} : ∀ (f : Nat) (lo hi : Int), vCharset c f lo hi = .ok () → CharsetOK c lo hi
  | 0, _, _, h => by simp [vCharset] at h
  | f + 1, lo, hi, h => by
    rw [vCharset] at h
    by_cases hlt : lo < hi
    · rw [ifp hlt, bind_ok] at h
      obtain ⟨op, hg, h⟩ := h
      obtain ⟨_, h0, hs, rfl⟩ := vGet_ok.1 hg
      cases hk : csKind (cw c lo) <;> simp only [hk] at h
      · exact .negate hlt hk (cs_sound f _ _ h)
      · obtain ⟨_, hg2, h⟩ := bind_ok.1 h
        have := vGet_ok.1 hg2
        exact .literal (by omega) hk (cs_sound f _ _ h)
      · obtain ⟨_, hg2, h⟩ := bind_ok.1 h
        obtain ⟨_, hg3, h⟩ := bind_ok.1 h
        have := vGet_ok.1 hg2; have := vGet_ok.1 hg3
        exact .range (by omega) hk (cs_sound f _ _ h)
      · rw [failIf_bind, uptr_eq (by omega)] at h
        rw [show lo + 1 + 8 = lo + 9 by omega] at h
        exact .charset (by omega) hk (cs_sound f _ _ h.2)
      · obtain ⟨_, hg2, h⟩ := bind_ok.1 h
        obtain ⟨_, _, _, _, rfl⟩ := vGet_ok.1 hg2
        rw [failIf_bind, uptr_eq (by omega)] at h
        obtain ⟨h64, h⟩ := h
        obtain ⟨_, hb, h⟩ := bind_ok.1 h
        rw [vBlocks_ok] at hb
        simp only [failIf_bind] at h
        rw [uptr_eq (by omega)] at h
        refine .big (by omega) hk (fun i hi => by simpa using (hb i hi).2.2) (by omega) (cs_sound f _ _ h.2)
      · obtain ⟨_, hg2, h⟩ := bind_ok.1 h
        obtain ⟨_, _, _, _, rfl⟩ := vGet_ok.1 hg2
        rw [failIf_bind] at h
        exact .category (by omega) hk (by omega) (cs_sound f _ _ h.2)
      · cases h
    · rw [ifn hlt] at h; exact .done (by omega)

theorem cs_complete {c : Array Nat} : ∀ (f : Nat) (lo hi : Int), CharsetOK c lo hi → 0 ≤ lo →
    hi ≤ c.size → (hi - lo).toNat < f → vCharset c f lo hi = .ok ()
  | 0, _, _, _, _, _, hf => by omega
  | f + 1, lo, hi, h, h0, hs, hf => by
    rw [vCharset]
    cases h with
    | done h => rw [ifn (by omega)]
    | negate h1 hk h =>
      rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind, hk]
      exact cs_complete f _ _ h (by omega) hs (by omega)
    | literal h1 hk h =>
      rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind, hk]
      simp only []
      rw [vGet_eq (by omega) (by omega) (by omega), ok_bind]
      exact cs_complete f _ _ h (by omega) hs (by omega)
    | range h1 hk h =>
      rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind, hk]
      simp only []
      rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, vGet_eq (by omega) (by omega) (by omega), ok_bind]
      exact cs_complete f _ _ h (by omega) hs (by omega)
    | charset h1 hk h =>
      rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind, hk]
      simp only []
      rw [failIf_bind, uptr_eq (by omega), show lo + 1 + 8 = lo + 9 by omega]
      exact ⟨by omega, cs_complete f _ _ h (by omega) hs (by omega)⟩
    | big h1 hk htb h2 h =>
      rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind, hk]
      simp only []
      rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind, uptr_eq (by omega)]
      refine ⟨by omega, ?_⟩
      rw [(vBlocks_ok 256 0).2 (fun k hk => ⟨by omega, by omega, by simpa using htb k hk⟩), ok_bind]
      simp only [failIf_bind]
      rw [uptr_eq (by omega)]
      exact ⟨by omega, cs_complete f _ _ h (by omega) hs (by omega)⟩
    | category h1 hk h3 h =>
      rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind, hk]
      simp only []
      rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
      exact ⟨by omega, cs_complete f _ _ h (by omega) hs (by omega)⟩

/-! ### The grammar of `_validate_inner` -/

/-- The `INFO` block at `lo` (skip at `lo + 1`, flags at `lo + 2`, min and max at `lo + 3`, `lo + 4`):
no flags and nothing more; `PREFIX` (with or without `LITERAL`), a prefix of `plen` words (`plen` at
`lo + 5`) and an overlap table of `plen` entries, each `< plen`, which end exactly at the skip target;
or `CHARSET`, a set ending with `FAILURE` just before the skip target. -/
def InfoOK (c : Array Nat) (lo : Int) : Prop :=
  (cw c (lo + 2) = 0 ∧ cw c (lo + 1) = 4) ∨
  ((cw c (lo + 2) = 1 ∨ cw c (lo + 2) = 3) ∧ cw c (lo + 1) = 6 + 2 * cw c (lo + 5) ∧
    ∀ i < cw c (lo + 5), cw c (lo + 7 + cw c (lo + 5) + i) < cw c (lo + 5)) ∨
  (cw c (lo + 2) = 4 ∧ CharsetOK c (lo + 5) (lo + cw c (lo + 1)) ∧ cw c (lo + cw c (lo + 1)) = OP_FAILURE)

mutual
/-- `Seq c g lo hi r`: `c[lo..hi)` is a sequence of ops that `_validate_inner` accepts (`hi ≤ lo`: the
empty sequence); `r = 1` when it ends with a `JUMP` that ends the block. `skip` is the word after
the op. -/
inductive Seq (c : Array Nat) (g : Nat) : Int → Int → Nat → Prop
  | done {lo hi : Int} : hi ≤ lo → Seq c g lo hi 0
  /-- `MARK n`, `n < 2 * groups`. -/
  | mark {lo hi : Int} {r : Nat} : lo + 1 < hi → opKind (cw c lo) = .mark → cw c (lo + 1) < 2 * g →
      Seq c g (lo + 2) hi r → Seq c g lo hi r
  /-- A literal op and its character. -/
  | literal {lo hi : Int} {r : Nat} : lo + 1 < hi → opKind (cw c lo) = .literal →
      Seq c g (lo + 2) hi r → Seq c g lo hi r
  /-- `SUCCESS`, `FAILURE`, `ANY`, `ANY_ALL`. -/
  | nullary {lo hi : Int} {r : Nat} : lo < hi → (opKind (cw c lo) = .succfail ∨ opKind (cw c lo) = .any) →
      Seq c g (lo + 1) hi r → Seq c g lo hi r
  /-- `AT` one of the 12 positions. -/
  | at {lo hi : Int} {r : Nat} : lo + 1 < hi → opKind (cw c lo) = .at → cw c (lo + 1) ≤ 11 →
      Seq c g (lo + 2) hi r → Seq c g lo hi r
  /-- `IN skip <set> FAILURE`: the set is `[lo + 2, lo + skip)` and the `FAILURE` at `lo + skip`. -/
  | in_ {lo hi : Int} {r : Nat} : opKind (cw c lo) = .in_ → 2 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → CharsetOK c (lo + 2) (lo + cw c (lo + 1)) →
      cw c (lo + cw c (lo + 1)) = OP_FAILURE → Seq c g (lo + 1 + cw c (lo + 1)) hi r → Seq c g lo hi r
  /-- `INFO skip flags min max ...`, then the code at the skip target `lo + 1 + skip`. -/
  | info {lo hi : Int} {r : Nat} : lo + 4 < hi → opKind (cw c lo) = .info → lo + 1 + cw c (lo + 1) ≤ hi →
      InfoOK c lo → Seq c g (lo + 1 + cw c (lo + 1)) hi r → Seq c g lo hi r
  /-- `BRANCH` and its alternatives (`Br`), which end at `out`. -/
  | branch {lo hi out : Int} {r : Nat} : lo < hi → opKind (cw c lo) = .branch → Br c g (lo + 1) hi none out →
      Seq c g out hi r → Seq c g lo hi r
  /-- `REPEAT_ONE skip min max <body> SUCCESS`, `min ≤ max`, the body `[lo + 4, lo + skip)`. -/
  | repeatOne {lo hi : Int} {r : Nat} : lo + 3 < hi → opKind (cw c lo) = .repeatOne → 4 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → cw c (lo + 2) ≤ cw c (lo + 3) →
      Seq c g (lo + 4) (lo + cw c (lo + 1)) 0 → cw c (lo + cw c (lo + 1)) = OP_SUCCESS →
      Seq c g (lo + cw c (lo + 1) + 1) hi r → Seq c g lo hi r
  /-- `REPEAT skip min max <body> UNTIL`, the body `[lo + 4, lo + skip + 1)`; `MAX_UNTIL` or
  `MIN_UNTIL` ends a `REPEAT`, `SUCCESS` a `POSSESSIVE_REPEAT`. -/
  | repeat {lo hi : Int} {r : Nat} : lo + 3 < hi → opKind (cw c lo) = .repeat → 3 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) < hi → cw c (lo + 2) ≤ cw c (lo + 3) →
      Seq c g (lo + 4) (lo + cw c (lo + 1) + 1) 0 →
      (cw c lo = OP_POSSESSIVE_REPEAT → cw c (lo + cw c (lo + 1) + 1) = OP_SUCCESS) →
      (cw c lo ≠ OP_POSSESSIVE_REPEAT → cw c (lo + cw c (lo + 1) + 1) = OP_MAX_UNTIL ∨
        cw c (lo + cw c (lo + 1) + 1) = OP_MIN_UNTIL) →
      Seq c g (lo + cw c (lo + 1) + 2) hi r → Seq c g lo hi r
  /-- `ATOMIC_GROUP skip <body> SUCCESS`, the body `[lo + 2, lo + skip)`. -/
  | atomic {lo hi : Int} {r : Nat} : opKind (cw c lo) = .atomic → 2 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → Seq c g (lo + 2) (lo + cw c (lo + 1)) 0 →
      cw c (lo + cw c (lo + 1)) = OP_SUCCESS → Seq c g (lo + cw c (lo + 1) + 1) hi r → Seq c g lo hi r
  /-- `GROUPREF n`, `n < groups`. -/
  | groupref {lo hi : Int} {r : Nat} : lo + 1 < hi → opKind (cw c lo) = .groupref → cw c (lo + 1) < g →
      Seq c g (lo + 2) hi r → Seq c g lo hi r
  /-- `GROUPREF_EXISTS n skip <then>`, `n < groups`, the then-part `[lo + 3, lo + 1 + skip)` not
  ending with a `JUMP`. -/
  | gexists0 {lo hi : Int} {r : Nat} : opKind (cw c lo) = .groupexists → cw c (lo + 1) < g →
      2 ≤ cw c (lo + 2) → lo + 1 + cw c (lo + 2) ≤ hi →
      Seq c g (lo + 3) (lo + 1 + cw c (lo + 2)) 0 → Seq c g (lo + 1 + cw c (lo + 2)) hi r → Seq c g lo hi r
  /-- `GROUPREF_EXISTS n skip <then> JUMP skip2 <else>`: the then-part ends with the `JUMP`, whose
  skip at `lo + skip` covers the else-part `[lo + skip + 1, lo + skip + skip2)`. -/
  | gexists1 {lo hi : Int} {r : Nat} : opKind (cw c lo) = .groupexists → cw c (lo + 1) < g →
      2 ≤ cw c (lo + 2) → lo + 1 + cw c (lo + 2) ≤ hi →
      Seq c g (lo + 3) (lo + 1 + cw c (lo + 2)) 1 →
      lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2)) ≤ hi → 1 ≤ cw c (lo + cw c (lo + 2)) →
      Seq c g (lo + cw c (lo + 2) + 1) (lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2))) 0 →
      Seq c g (lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2))) hi r → Seq c g lo hi r
  /-- `ASSERT skip width <body> SUCCESS`, the body `[lo + 3, lo + skip)`. -/
  | assert {lo hi : Int} {r : Nat} : opKind (cw c lo) = .assert → 3 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → Seq c g (lo + 3) (lo + cw c (lo + 1)) 0 →
      cw c (lo + cw c (lo + 1)) = OP_SUCCESS → Seq c g (lo + cw c (lo + 1) + 1) hi r → Seq c g lo hi r
  /-- `JUMP skip` as the last two words of the block. -/
  | jump {lo hi : Int} : lo < hi → opKind (cw c lo) = .jump → lo + 2 = hi → Seq c g lo hi 1

/-- `Br c g q hi t out`: the alternatives of a `BRANCH` from the skip at `q`. Each is `skip <body>
JUMP skip2`, the body `[q + 1, q + skip - 2)` and the `JUMP` at `q + skip - 2`, every `JUMP` with
the same target `q + skip - 1 + skip2`; a `0` skip ends the list, at the target. -/
inductive Br (c : Array Nat) (g : Nat) : Int → Int → Option Int → Int → Prop
  | stop {q hi : Int} : q < hi → cw c q = 0 → Br c g q hi (some (q + 1)) (q + 1)
  | alt {q hi out : Int} {t : Option Int} : 3 ≤ cw c q → q + cw c q ≤ hi →
      Seq c g (q + 1) (q + cw c q - 2) 0 → cw c (q + cw c q - 2) = OP_JUMP →
      q + cw c q - 1 < hi → q + cw c q - 1 + cw c (q + cw c q - 1) ≤ hi →
      (t = none ∨ t = some (q + cw c q - 1 + cw c (q + cw c q - 1))) →
      Br c g (q + cw c q) hi (some (q + cw c q - 1 + cw c (q + cw c q - 1))) out → Br c g q hi t out
end

/-- `_validate_outer`'s conditions: `0 ≤ groups ≤ SRE_MAXGROUPS`, a non-empty code ending with
`SUCCESS`, and before it a sequence that does not end with a `JUMP`. -/
def OuterOK (c : Array Nat) (g : Int) : Prop :=
  0 ≤ g ∧ g ≤ SRE_MAXGROUPS ∧ 0 < c.size ∧ cw c (c.size - 1) = OP_SUCCESS ∧
    Seq c g.toNat 0 (c.size - 1) 0

theorem Seq.cast {c : Array Nat} {g : Nat} {lo lo' hi : Int} {r : Nat} (h : Seq c g lo hi r) (e : lo = lo') :
    Seq c g lo' hi r := e ▸ h
theorem Seq.cast2 {c : Array Nat} {g : Nat} {lo lo' hi hi' : Int} {r : Nat} (h : Seq c g lo hi r)
    (e : lo = lo') (e2 : hi = hi') : Seq c g lo' hi' r := e ▸ e2 ▸ h
theorem CharsetOK.cast2 {c : Array Nat} {lo lo' hi hi' : Int} (h : CharsetOK c lo hi)
    (e : lo = lo') (e2 : hi = hi') : CharsetOK c lo' hi' := e ▸ e2 ▸ h

/-! ### `INFO` -/

theorem vOverlap_ok {c : Array Nat} {code : Int} {plen : Nat} : ∀ (n i : Nat),
    vOverlap c code plen n i = .ok () ↔ ∀ k < n, 0 ≤ code + ((i + k : Nat) : Int) ∧
      code + ((i + k : Nat) : Int) < c.size ∧ cw c (code + ((i + k : Nat) : Int)) < plen
  | 0, i => by simp [vOverlap]
  | n + 1, i => by
    rw [vOverlap]
    cases hr : vRead c (code + (i : Int)) with
    | error e =>
      simp only [error_bind, reduceCtorEq, false_iff]
      intro hall
      have := hall 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [vRead_eq this.1 this.2.1] at hr; cases hr
    | ok w =>
      rw [vRead_ok] at hr
      simp only [ok_bind, failIf_bind]
      rw [vOverlap_ok n (i + 1)]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        cases k with
        | zero => simp only [Nat.add_zero]; exact ⟨hr.1, hr.2.1, by rw [← hr.2.2]; omega⟩
        | succ k =>
          have := h2 k (by omega)
          rw [show i + (k + 1) = i + 1 + k by omega]; exact this
      · intro hall
        refine ⟨?_, fun k hk => ?_⟩
        · have := (hall 0 (by omega)).2.2
          simp only [Nat.add_zero] at this; rw [hr.2.2]; omega
        · have := hall (k + 1) (by omega)
          rw [show i + (k + 1) = i + 1 + k by omega] at this; exact this

theorem and_mask_lt8 {n : Nat} (h : n < 2 ^ 32) (hm : n &&& (2 ^ 32 - 1 - 7) = 0) : n < 8 := by
  apply Nat.lt_of_not_le; intro h8
  have hne : n / 2 ^ 3 ≠ 0 := by omega
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_div_two_pow] at hj
  have hj32 : j + 3 < 32 := by
    apply Nat.lt_of_not_le; intro hle
    have : n < 2 ^ (j + 3) := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hle)
    rw [Nat.testBit_lt_two_pow this] at hj; cases hj
  have hb : (2 ^ 32 - 1 - 7 : Nat).testBit (j + 3) = true := by
    have : ∀ j < 29, (4294967288 : Nat).testBit (j + 3) = true := by decide
    exact this j (by omega)
  have : (n &&& (2 ^ 32 - 1 - 7)).testBit (j + 3) = true := by rw [Nat.testBit_and, hj, hb]; rfl
  rw [hm, Nat.zero_testBit] at this; cases this

/-- The three flag checks (`sre.c:2027-2038`) pass exactly for the flags `0`, `PREFIX`,
`PREFIX|LITERAL` and `CHARSET`. -/
theorem flags_ok {n : Nat} (h : n < 2 ^ 32) :
    (¬ n &&& (2 ^ 32 - 1 - 7) ≠ 0 ∧ ¬ (n &&& 1 ≠ 0 ∧ n &&& 4 ≠ 0) ∧ ¬ (n &&& 2 ≠ 0 ∧ n &&& 1 = 0)) ↔
      (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 4) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h8 := and_mask_lt8 h (Classical.byContradiction h1)
    have : ∀ n < 8, ¬ (n &&& 1 ≠ 0 ∧ n &&& 4 ≠ 0) → ¬ (n &&& 2 ≠ 0 ∧ n &&& 1 = 0) →
      (n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 4) := by decide
    exact this n h8 h2 h3
  · rintro (rfl | rfl | rfl | rfl) <;> decide

theorem prefix_sound {c : Array Nat} {code hi nc x : Int} (h : vPrefix c code hi nc = .ok x) (hx : x = nc) :
    0 ≤ code ∧ code + 1 < hi ∧ nc = code + 2 + 2 * cw c code ∧
      ∀ i < cw c code, cw c (code + 2 + cw c code + i) < cw c code := by
  unfold vPrefix at h
  obtain ⟨plen, hp, h⟩ := bind_ok.1 h
  obtain ⟨_, h0, _, rfl⟩ := vGet_ok.1 hp
  obtain ⟨_, hp2, h⟩ := bind_ok.1 h
  have hp2 := vGet_ok.1 hp2
  simp only [failIf_bind] at h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, ho, h⟩ := bind_ok.1 h
  rw [vOverlap_ok] at ho
  simp only [pure_ok] at h
  refine ⟨h0, by omega, by omega, fun i hi => ?_⟩
  have := (ho i hi).2.2
  simp only [Nat.zero_add] at this; exact this

theorem prefix_complete {c : Array Nat} {code hi : Int} (h0 : 0 ≤ code) (h1 : code + 1 < hi)
    (hs : hi ≤ c.size) (hn : code + 2 + 2 * cw c code ≤ hi)
    (ho : ∀ i < cw c code, cw c (code + 2 + cw c code + i) < cw c code) :
    vPrefix c code hi (code + 2 + 2 * cw c code) = .ok (code + 2 + 2 * cw c code) := by
  unfold vPrefix
  rw [vGet_eq (by omega) h0 (by omega), ok_bind, vGet_eq h1 (by omega) (by omega), ok_bind]
  simp only [failIf_bind]
  rw [uptr_eq (by omega), uptr_eq (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  rw [(vOverlap_ok _ 0).2 (fun k hk => ⟨by omega, by omega, by simpa using ho k hk⟩), ok_bind, pure_ok]
  omega

theorem info_sound {c : Array Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) {f : Nat} {lo hi nx : Int}
    (h : vInfo c f (lo + 1) hi = .ok nx) :
    0 ≤ lo + 1 ∧ lo + 4 < hi ∧ lo + 1 + cw c (lo + 1) ≤ hi ∧ InfoOK c lo ∧ nx = lo + 1 + cw c (lo + 1) := by
  unfold vInfo at h
  obtain ⟨skip, hk, h⟩ := bind_ok.1 h
  obtain ⟨hk1, hk0, hk2, hk3, rfl⟩ := vSkip_ok.1 hk
  have hsk := cw_lt hc (lo + 1)
  rw [show ((cw c (lo + 1) : Int) - ((0 : Nat) : Int)) = cw c (lo + 1) by omega,
    word32_eq (by omega) (by omega), uptr_eq (by omega)] at hk3
  obtain ⟨flags, hfl, h⟩ := bind_ok.1 h
  obtain ⟨_, _, _, rfl⟩ := vGet_ok.1 hfl
  obtain ⟨_, h3, h⟩ := bind_ok.1 h
  have h3 := vGet_ok.1 h3
  obtain ⟨_, h4, h⟩ := bind_ok.1 h
  have h4 := vGet_ok.1 h4
  rw [failIf_bind, failIf_bind, failIf_bind] at h
  obtain ⟨f1, f2, f3, h⟩ := h
  have hf := (flags_ok (cw_lt hc _)).1 ⟨f1, f2, f3⟩
  refine ⟨hk0, by omega, by omega, ?_⟩
  simp only [] at h
  rw [show lo + 1 + 1 = lo + 2 by omega] at hf h h3 h4
  rw [show lo + 2 + ↑(cw c (lo + 1)) - 1 - 1 = lo + cw c (lo + 1) by omega,
    show lo + 2 + ↑(cw c (lo + 1)) - 1 = lo + 1 + cw c (lo + 1) by omega, show lo + 2 + 3 = lo + 5 by omega] at h
  rcases hf with hf | hf | hf | hf <;> rw [hf] at h <;> simp (config := {decide := true}) only [ite_true, ite_false] at h
  · simp only [pure_bind', failIf_bind, pure_ok] at h
    exact ⟨Or.inl ⟨hf, by omega⟩, by omega⟩
  all_goals first
    | (obtain ⟨x, hx, h⟩ := bind_ok.1 h
       simp only [failIf_bind, pure_ok] at h
       obtain ⟨p0, p1, p2, p3⟩ := prefix_sound hx (by omega)
       exact ⟨Or.inr (Or.inl ⟨by omega, by omega, fun i hi => by
         have := p3 i hi; rw [show lo + 5 + 2 + ↑(cw c (lo + 5)) + ↑i = lo + 7 + ↑(cw c (lo + 5)) + ↑i by omega] at this
         exact this⟩), by omega⟩)
    | (simp only [pure_bind'] at h
       obtain ⟨_, hcs, h⟩ := bind_ok.1 h
       obtain ⟨_, hr, h⟩ := bind_ok.1 h
       obtain ⟨_, _, _, rfl⟩ := vRead_ok.1 hr
       simp only [failIf_bind, pure_ok] at h
       exact ⟨Or.inr (Or.inr ⟨hf, cs_sound _ _ _ hcs, by simpa using h.1⟩), by omega⟩)

theorem info_complete {c : Array Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) {f : Nat} {lo hi : Int}
    (h0 : 0 ≤ lo) (hs : hi ≤ c.size) (h4 : lo + 4 < hi) (hk : lo + 1 + cw c (lo + 1) ≤ hi)
    (hi_ : InfoOK c lo) (hf : (hi - lo).toNat ≤ f) :
    vInfo c f (lo + 1) hi = .ok (lo + 1 + cw c (lo + 1)) := by
  unfold vInfo
  have hsk := cw_lt hc (lo + 1)
  rw [(vSkip_ok (adj := 0)).2 ⟨by omega, by omega, by omega, by
    rw [show ((cw c (lo + 1) : Int) - ((0 : Nat) : Int)) = cw c (lo + 1) by omega,
      word32_eq (by omega) (by omega), uptr_eq (by omega)]; omega, rfl⟩, ok_bind]
  simp only []
  rw [show lo + 1 + 1 = lo + 2 by omega, vGet_eq (by omega) (by omega) (by omega), ok_bind,
    vGet_eq (by omega) (by omega) (by omega), ok_bind, vGet_eq (by omega) (by omega) (by omega), ok_bind]
  have hfl : cw c (lo + 2) = 0 ∨ cw c (lo + 2) = 1 ∨ cw c (lo + 2) = 3 ∨ cw c (lo + 2) = 4 := by
    unfold InfoOK at hi_; omega
  rw [failIf_bind, failIf_bind, failIf_bind]
  refine ⟨(flags_ok (cw_lt hc _)).2 hfl |>.1, (flags_ok (cw_lt hc _)).2 hfl |>.2.1,
    (flags_ok (cw_lt hc _)).2 hfl |>.2.2, ?_⟩
  rw [show lo + 2 + ↑(cw c (lo + 1)) - 1 - 1 = lo + cw c (lo + 1) by omega,
    show lo + 2 + ↑(cw c (lo + 1)) - 1 = lo + 1 + cw c (lo + 1) by omega, show lo + 2 + 3 = lo + 5 by omega]
  unfold InfoOK at hi_
  rcases hi_ with ⟨hf0, hs4⟩ | ⟨hf1, hs6, hov⟩ | ⟨hf4, hcs, hfa⟩
  · rw [hf0]; simp (config := {decide := true}) only [ite_true, ite_false]
    simp only [pure_bind', failIf_bind, pure_ok]; omega
  · have e : lo + 1 + (cw c (lo + 1) : Int) = lo + 5 + 2 + 2 * cw c (lo + 5) := by omega
    have hp := prefix_complete (c := c) (code := lo + 5) (hi := hi) (by omega) (by omega) hs (by omega)
      (fun i hi => by rw [show lo + 5 + 2 + ↑(cw c (lo + 5)) + ↑i = lo + 7 + ↑(cw c (lo + 5)) + ↑i by omega]; exact hov i hi)
    rcases hf1 with hf1 | hf1 <;> rw [hf1] <;> simp (config := {decide := true}) only [ite_true, ite_false] <;>
      rw [e, hp, ok_bind] <;> simp only [failIf_bind, pure_ok] <;> exact ⟨by simp, trivial⟩
  · rw [hf4]; simp (config := {decide := true}) only [ite_true, ite_false]
    simp only [pure_bind']
    rw [cs_complete f _ _ hcs (by omega) (by omega) (by omega), ok_bind, vRead_eq (by omega) (by omega), ok_bind]
    simp only [failIf_bind, pure_ok]; exact ⟨by simpa using hfa, trivial⟩

/-! ### `_validate_inner`: soundness -/

theorem cw_congr {c : Array Nat} {i j : Int} (e : i = j) : cw c i = cw c j := e ▸ rfl

theorem Br.cast2 {c : Array Nat} {g : Nat} {q q' hi out : Int} {t t' : Option Int} (h : Br c g q hi t out)
    (e : q = q') (e2 : t = t') : Br c g q' hi t' out := e ▸ e2 ▸ h

theorem vSkip0_ok {c : Array Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) {code e : Int} {v : Nat} :
    vSkip c code e 0 = .ok v ↔ code < e ∧ 0 ≤ code ∧ code < c.size ∧ (cw c code : Int) ≤ e - code ∧
      v = cw c code := by
  rw [vSkip_ok]
  have := cw_lt hc code
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [show ((cw c code : Int) - ((0 : Nat) : Int)) = cw c code by omega, word32_eq (by omega) (by omega),
      uptr_eq (by omega)] at h4
    exact ⟨h1, h2, h3, by omega, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, ?_, h5⟩
    rw [show ((cw c code : Int) - ((0 : Nat) : Int)) = cw c code by omega, word32_eq (by omega) (by omega),
      uptr_eq (by omega)]; omega

theorem w32 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : (word32 x : Int) = x := word32_eq h0 h1

theorem sound {c : Array Nat} {g : Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) (hs : c.size < 2 ^ 32) : ∀ f : Nat,
    (∀ lo hi r, vLoop c g f lo hi = .ok r → Seq c g lo hi r) ∧
    (∀ lo hi r, vInner c g f lo hi = .ok r → lo ≤ hi ∧ Seq c g lo hi r) ∧
    (∀ q hi t out, vBranch c g f q hi t = .ok out → Br c g q hi t out)
  | 0 => ⟨fun _ _ _ h => by simp [vLoop] at h, fun _ _ _ h => by simp [vInner] at h,
      fun _ _ _ _ h => by simp [vBranch] at h⟩
  | f + 1 => by
    obtain ⟨ihL, ihI, ihB⟩ := sound hc hs f
    refine ⟨fun lo hi r h => ?_, fun lo hi r h => ?_, fun q hi t out h => ?_⟩
    · rw [vLoop] at h
      by_cases hlt : lo < hi
      · rw [ifp hlt] at h
        obtain ⟨op, hg, h⟩ := bind_ok.1 h
        obtain ⟨_, h0, hsz, rfl⟩ := vGet_ok.1 hg
        have hw1 := cw_lt hc (lo + 1)
        cases hk : opKind (cw c lo) <;> simp only [hk] at h
        · -- MARK
          obtain ⟨a, ha, h⟩ := bind_ok.1 h
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          rw [failIf_bind] at h
          exact .mark (by omega) hk (by omega) ((ihL _ _ _ h.2).cast (by omega))
        · -- literals
          obtain ⟨a, ha, h⟩ := bind_ok.1 h
          obtain ⟨ha1, -, -, -⟩ := vGet_ok.1 ha
          exact .literal (by omega) hk ((ihL _ _ _ h).cast (by omega))
        · exact .nullary hlt (.inl hk) ((ihL _ _ _ h).cast (by omega))
        · -- AT
          obtain ⟨a, ha, h⟩ := bind_ok.1 h
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          rw [failIf_bind] at h
          exact .at (by omega) hk (by omega) ((ihL _ _ _ h.2).cast (by omega))
        · exact .nullary hlt (.inr hk) ((ihL _ _ _ h).cast (by omega))
        · -- IN
          obtain ⟨sk, hsk, h⟩ := bind_ok.1 h
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          obtain ⟨_, hcs, h⟩ := bind_ok.1 h
          obtain ⟨wv, hr, h⟩ := bind_ok.1 h
          obtain ⟨hr0, hr1, rfl⟩ := vRead_ok.1 hr
          have h2 : 2 ≤ cw c (lo + 1) := by
            apply Nat.le_of_not_lt; intro hlt2
            have := word32_neg (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
            omega
          have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
          have e1 := w32 (x := (cw c (lo + 1) : Int) - 1) (by omega) (by omega)
          rw [failIf_bind] at h
          exact .in_ hk h2 (by omega) ((cs_sound _ _ _ hcs).cast2 (by omega) (by omega))
            ((cw_congr (by omega)).trans (Decidable.of_not_not h.1)) ((ihL _ _ _ h.2).cast (by omega))
        · -- INFO
          obtain ⟨nx, hnx, h⟩ := bind_ok.1 h
          obtain ⟨_, h4, hk1, hio, rfl⟩ := info_sound hc hnx
          exact .info h4 hk hk1 hio (ihL _ _ _ h)
        · -- BRANCH
          obtain ⟨nx, hnx, h⟩ := bind_ok.1 h
          exact .branch hlt hk (ihB _ _ _ _ hnx) (ihL _ _ _ h)
        · -- REPEAT_ONE
          obtain ⟨sk, hsk, h⟩ := bind_ok.1 h
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          obtain ⟨mn, hmn, h⟩ := bind_ok.1 h
          obtain ⟨hm1, -, -, rfl⟩ := vGet_ok.1 hmn
          obtain ⟨mx, hmx, h⟩ := bind_ok.1 h
          obtain ⟨hx1, -, -, rfl⟩ := vGet_ok.1 hmx
          simp only [failIf_bind] at h
          obtain ⟨hmm, -, h⟩ := h
          have ea : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
          have eb : cw c (lo + 3) = cw c (lo + 1 + 2) := cw_congr (by omega)
          obtain ⟨rc, hrc, h⟩ := bind_ok.1 h
          obtain ⟨hle, hseq⟩ := ihI _ _ _ hrc
          rw [failIf_bind] at h
          obtain ⟨hrc0, h⟩ := h
          have hrc0 : rc = 0 := Decidable.of_not_not hrc0
          subst hrc0
          have e4 := w32 (x := (cw c (lo + 1) : Int) - 4) (by omega) (by omega)
          obtain ⟨o2, ho2, h⟩ := bind_ok.1 h
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          rw [failIf_bind] at h
          exact .repeatOne (by omega) hk (by omega) (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
            ((cw_congr (by omega)).trans (Decidable.of_not_not h.1)) ((ihL _ _ _ h.2).cast (by omega))
        · -- REPEAT
          obtain ⟨sk, hsk, h⟩ := bind_ok.1 h
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          obtain ⟨mn, hmn, h⟩ := bind_ok.1 h
          obtain ⟨hm1, -, -, rfl⟩ := vGet_ok.1 hmn
          obtain ⟨mx, hmx, h⟩ := bind_ok.1 h
          obtain ⟨hx1, -, -, rfl⟩ := vGet_ok.1 hmx
          simp only [failIf_bind] at h
          obtain ⟨hmm, -, h⟩ := h
          have ea : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
          have eb : cw c (lo + 3) = cw c (lo + 1 + 2) := cw_congr (by omega)
          obtain ⟨rc, hrc, h⟩ := bind_ok.1 h
          obtain ⟨hle, hseq⟩ := ihI _ _ _ hrc
          rw [failIf_bind] at h
          obtain ⟨hrc0, h⟩ := h
          have hrc0 : rc = 0 := Decidable.of_not_not hrc0
          subst hrc0
          have e3 := w32 (x := (cw c (lo + 1) : Int) - 3) (by omega) (by omega)
          obtain ⟨o2, ho2, h⟩ := bind_ok.1 h
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          rw [failIf_bind] at h
          obtain ⟨hu, h⟩ := h
          have ep : cw c (lo + cw c (lo + 1) + 1) = cw c (lo + 1 + 3 + ↑(word32 (↑(cw c (lo + 1)) - 3))) :=
            cw_congr (by omega)
          refine .repeat (by omega) hk (by omega) (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
            (fun hp => ?_) (fun hp => ?_) ((ihL _ _ _ h).cast (by omega))
          · rw [ifp hp] at hu; rw [ep]; exact Decidable.of_not_not hu
          · rw [ifn hp] at hu; rw [ep]; omega
        · -- ATOMIC_GROUP
          obtain ⟨sk, hsk, h⟩ := bind_ok.1 h
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          obtain ⟨rc, hrc, h⟩ := bind_ok.1 h
          obtain ⟨hle, hseq⟩ := ihI _ _ _ hrc
          rw [failIf_bind] at h
          obtain ⟨hrc0, h⟩ := h
          have hrc0 : rc = 0 := Decidable.of_not_not hrc0
          subst hrc0
          have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
          obtain ⟨o2, ho2, h⟩ := bind_ok.1 h
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          rw [failIf_bind] at h
          exact .atomic hk (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
            ((cw_congr (by omega)).trans (Decidable.of_not_not h.1)) ((ihL _ _ _ h.2).cast (by omega))
        · -- GROUPREF
          obtain ⟨a, ha, h⟩ := bind_ok.1 h
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          rw [failIf_bind] at h
          exact .groupref (by omega) hk (by omega) ((ihL _ _ _ h.2).cast (by omega))
        · -- GROUPREF_EXISTS
          obtain ⟨a, ha, h⟩ := bind_ok.1 h
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          rw [failIf_bind] at h
          obtain ⟨hga, h⟩ := h
          obtain ⟨sk, hsk, h⟩ := bind_ok.1 h
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := vSkip_ok.1 hsk
          have hw2 := cw_lt hc (lo + 1 + 1)
          obtain ⟨rc, hrc, h⟩ := bind_ok.1 h
          obtain ⟨hle, hseq⟩ := ihI _ _ _ hrc
          have e1 := w32 (x := (cw c (lo + 1 + 1) : Int) - ((1 : Nat) : Int)) (by omega) (by omega)
          rw [uptr_eq (by omega)] at hs3
          have ew : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
          have e1' := w32 (x := (cw c (lo + 1 + 1) : Int) - 1) (by omega) (by omega)
          by_cases hr1 : rc = 1
          · subst hr1
            rw [ifp rfl] at h
            have e2 := w32 (x := (cw c (lo + 1 + 1) : Int) - 2) (by omega) (by omega)
            obtain ⟨s2, hs2', h⟩ := bind_ok.1 h
            obtain ⟨t1, t0, t2, t3, rfl⟩ := (vSkip0_ok hc).1 hs2'
            have hw3 := cw_lt hc (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2)))
            obtain ⟨rc2, hrc2, h⟩ := bind_ok.1 h
            obtain ⟨hle2, hseq2⟩ := ihI _ _ _ hrc2
            rw [failIf_bind] at h
            obtain ⟨hrc0, h⟩ := h
            have hrc0 : rc2 = 0 := Decidable.of_not_not hrc0
            subst hrc0
            have e3 := w32 (x := (cw c (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2))) : Int) - 1)
              (by omega) (by omega)
            have eq2 : cw c (lo + cw c (lo + 2)) = cw c (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2))) :=
              cw_congr (by omega)
            exact .gexists1 hk (by omega) (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
              (by omega) (by omega) (hseq2.cast2 (by omega) (by omega)) ((ihL _ _ _ h).cast (by omega))
          · rw [ifn hr1] at h
            rw [failIf_bind] at h
            obtain ⟨hrc0, h⟩ := h
            have hrc0 : rc = 0 := Decidable.of_not_not hrc0
            subst hrc0
            exact .gexists0 hk (by omega) (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
              ((ihL _ _ _ h).cast (by omega))
        · -- ASSERT
          obtain ⟨sk, hsk, h⟩ := bind_ok.1 h
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          obtain ⟨a, ha, h⟩ := bind_ok.1 h
          obtain ⟨ha1, -, -, -⟩ := vGet_ok.1 ha
          obtain ⟨rc, hrc, h⟩ := bind_ok.1 h
          obtain ⟨hle, hseq⟩ := ihI _ _ _ hrc
          rw [failIf_bind] at h
          obtain ⟨hrc0, h⟩ := h
          have hrc0 : rc = 0 := Decidable.of_not_not hrc0
          subst hrc0
          have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
          obtain ⟨o2, ho2, h⟩ := bind_ok.1 h
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          rw [failIf_bind] at h
          exact .assert hk (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
            ((cw_congr (by omega)).trans (Decidable.of_not_not h.1)) ((ihL _ _ _ h.2).cast (by omega))
        · -- JUMP
          rw [failIf_bind] at h
          obtain ⟨h1, h⟩ := h
          rw [pure_ok] at h; subst h
          exact .jump hlt hk (by omega)
        · cases h
      · rw [ifn hlt] at h
        simp only [Except.ok.injEq] at h; subst h
        exact .done (by omega)
    · rw [vInner, failIf_bind] at h
      exact ⟨by omega, ihL _ _ _ h.2⟩
    · rw [vBranch] at h
      obtain ⟨sk, hsk, h⟩ := bind_ok.1 h
      obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
      by_cases hz : cw c q = 0
      · rw [ifp hz, failIf_bind] at h
        obtain ⟨ht, h⟩ := h
        rw [pure_ok] at h; subst h
        have ht := Decidable.of_not_not ht; subst ht
        exact .stop hs1 hz
      · rw [ifn hz] at h
        obtain ⟨rc, hrc, h⟩ := bind_ok.1 h
        obtain ⟨hle, hseq⟩ := ihI _ _ _ hrc
        rw [failIf_bind] at h
        obtain ⟨hrc0, h⟩ := h
        have hrc0 : rc = 0 := Decidable.of_not_not hrc0
        subst hrc0
        have hwq := cw_lt hc q
        have e3 := w32 (x := (cw c q : Int) - 3) (by omega) (by omega)
        obtain ⟨o2, ho2, h⟩ := bind_ok.1 h
        obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
        rw [failIf_bind] at h
        obtain ⟨hj, h⟩ := h
        obtain ⟨s2, hs2', h⟩ := bind_ok.1 h
        obtain ⟨t1, t0, t2, t3, rfl⟩ := (vSkip0_ok hc).1 hs2'
        have ej : cw c (q + cw c q - 2) = cw c (q + 1 + ↑(word32 (↑(cw c q) - 3))) := cw_congr (by omega)
        have es : cw c (q + cw c q - 1) = cw c (q + 1 + ↑(word32 (↑(cw c q) - 3)) + 1) := cw_congr (by omega)
        cases t with
        | none =>
          exact .alt (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
            (ej.trans (Decidable.of_not_not hj)) (by omega) (by omega) (.inl rfl)
            ((ihB _ _ _ _ h).cast2 (by omega) (by rw [es]; congr 1; omega))
        | some t0 =>
          rw [failIf_bind] at h
          obtain ⟨ht, h⟩ := h
          have ht := Decidable.of_not_not ht
          exact .alt (by omega) (by omega) (hseq.cast2 (by omega) (by omega))
            (ej.trans (Decidable.of_not_not hj)) (by omega) (by omega) (.inr (by rw [es, ← ht]; congr 1; omega))
            ((ihB _ _ _ _ h).cast2 (by omega) (by rw [es, ← ht]; congr 1; omega))

/-! ### `_validate_inner`: completeness -/

theorem vSkip0_eq {c : Array Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) {code e : Int} (h1 : code < e) (h2 : 0 ≤ code)
    (h3 : code < c.size) (h4 : (cw c code : Int) ≤ e - code) : vSkip c code e 0 = .ok (cw c code) :=
  (vSkip0_ok hc).2 ⟨h1, h2, h3, h4, rfl⟩

theorem Br.out_ge {c : Array Nat} {g : Nat} : ∀ {q hi : Int} {t : Option Int} {out : Int},
    Br c g q hi t out → q + 1 ≤ out
  | _, _, _, _, .stop _ _ => by omega
  | _, _, _, _, .alt h3 _ _ _ _ _ _ hbr => by have := Br.out_ge hbr; omega

theorem complete {c : Array Nat} {g : Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) : ∀ f : Nat,
    (∀ lo hi r, Seq c g lo hi r → 0 ≤ lo → hi ≤ c.size → (hi - lo).toNat < f →
      vLoop c g f lo hi = .ok r) ∧
    (∀ lo hi r, lo ≤ hi → Seq c g lo hi r → 0 ≤ lo → hi ≤ c.size → (hi - lo).toNat + 1 < f →
      vInner c g f lo hi = .ok r) ∧
    (∀ q hi t out, Br c g q hi t out → 0 ≤ q → hi ≤ c.size → (hi - q).toNat < f →
      vBranch c g f q hi t = .ok out)
  | 0 => ⟨fun _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ _ _ h => by omega, fun _ _ _ _ _ _ _ h => by omega⟩
  | f + 1 => by
    obtain ⟨ihL, ihI, ihB⟩ := complete hc f
    refine ⟨fun lo hi r h h0 hs hf => ?_, fun lo hi r hle h h0 hs hf => ?_, fun q hi t out h h0 hs hf => ?_⟩
    · rw [vLoop]
      have hw1 := cw_lt hc (lo + 1)
      cases h with
      | done h => rw [ifn (by omega)]
      | mark h1 hk hm h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        exact ⟨by omega, ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | literal h1 hk h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind]
        exact ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)
      | nullary h1 hk h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        rcases hk with hk | hk <;> simp only [hk] <;>
          exact ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)
      | «at» h1 hk hm h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        exact ⟨by omega, ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | in_ hk h2 hb hcs hfa h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vSkip0_eq hc (by omega) (by omega) (by omega) (by omega), ok_bind]
        have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
        have e1 := w32 (x := (cw c (lo + 1) : Int) - 1) (by omega) (by omega)
        rw [cs_complete f _ _ (hcs.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          vRead_eq (by omega) (by omega), ok_bind, failIf_bind]
        exact ⟨by rw [← cw_congr (by omega : lo + ↑(cw c (lo + 1)) = _), hfa]; simp,
          ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | info h4 hk hb hio h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [info_complete hc h0 hs h4 hb hio (by omega), ok_bind]
        exact ihL _ _ _ h (by omega) hs (by omega)
      | branch h1 hk hbr h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        have hout := hbr.out_ge
        rw [ihB _ _ _ _ hbr (by omega) hs (by omega), ok_bind]
        exact ihL _ _ _ h (by omega) hs (by omega)
      | repeatOne h3 hk h4 hb hmm hseq hsu h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vSkip0_eq hc (by omega) (by omega) (by omega) (by omega), ok_bind,
          vGet_eq (by omega) (by omega) (by omega), ok_bind, vGet_eq (by omega) (by omega) (by omega), ok_bind]
        have ea : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
        have eb : cw c (lo + 3) = cw c (lo + 1 + 2) := cw_congr (by omega)
        have := cw_lt hc (lo + 1 + 2)
        simp only [failIf_bind]
        refine ⟨by omega, by unfold SRE_MAXREPEAT; omega, ?_⟩
        rw [ihI _ _ _ (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          failIf_bind]
        have e4 := w32 (x := (cw c (lo + 1) : Int) - 4) (by omega) (by omega)
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        exact ⟨by simp, by rw [← cw_congr (by omega : lo + ↑(cw c (lo + 1)) = _), hsu]; simp,
          ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | «repeat» h3 hk h4 hb hmm hseq hp hnp h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vSkip0_eq hc (by omega) (by omega) (by omega) (by omega), ok_bind,
          vGet_eq (by omega) (by omega) (by omega), ok_bind, vGet_eq (by omega) (by omega) (by omega), ok_bind]
        have ea : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
        have eb : cw c (lo + 3) = cw c (lo + 1 + 2) := cw_congr (by omega)
        have := cw_lt hc (lo + 1 + 2)
        simp only [failIf_bind]
        refine ⟨by omega, by unfold SRE_MAXREPEAT; omega, ?_⟩
        rw [ihI _ _ _ (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          failIf_bind]
        have e3 := w32 (x := (cw c (lo + 1) : Int) - 3) (by omega) (by omega)
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        have ep : cw c (lo + cw c (lo + 1) + 1) = cw c (lo + 1 + 3 + ↑(word32 (↑(cw c (lo + 1)) - 3))) :=
          cw_congr (by omega)
        refine ⟨by simp, ?_, ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
        by_cases hq : cw c lo = OP_POSSESSIVE_REPEAT
        · rw [ifp hq, ← ep, hp hq]; simp
        · rw [ifn hq, ← ep]; have := hnp hq; omega
      | atomic hk h2 hb hseq hsu h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vSkip0_eq hc (by omega) (by omega) (by omega) (by omega), ok_bind]
        rw [ihI _ _ _ (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          failIf_bind]
        have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        exact ⟨by simp, by rw [← cw_congr (by omega : lo + ↑(cw c (lo + 1)) = _), hsu]; simp,
          ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | groupref h1 hk hm h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        exact ⟨by omega, ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | gexists0 hk hm h2 hb hseq h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        have hw2 := cw_lt hc (lo + 1 + 1)
        have ew : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
        have e1 := w32 (x := (cw c (lo + 1 + 1) : Int) - ((1 : Nat) : Int)) (by omega) (by omega)
        have e1' := w32 (x := (cw c (lo + 1 + 1) : Int) - 1) (by omega) (by omega)
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        refine ⟨by omega, ?_⟩
        rw [(vSkip_ok (adj := 1)).2 ⟨by omega, by omega, by omega, by rw [uptr_eq (by omega)]; omega, rfl⟩, ok_bind,
          ihI _ _ _ (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          ifn (by omega), failIf_bind]
        exact ⟨by omega, ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | gexists1 hk hm h2 hb hseq hb2 hs2 hseq2 h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        have hw2 := cw_lt hc (lo + 1 + 1)
        have ew : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
        have e1 := w32 (x := (cw c (lo + 1 + 1) : Int) - ((1 : Nat) : Int)) (by omega) (by omega)
        have e2 := w32 (x := (cw c (lo + 1 + 1) : Int) - 2) (by omega) (by omega)
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        refine ⟨by omega, ?_⟩
        rw [(vSkip_ok (adj := 1)).2 ⟨by omega, by omega, by omega, by rw [uptr_eq (by omega)]; omega, rfl⟩, ok_bind,
          ihI _ _ _ (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          ifp rfl]
        have eq2 : cw c (lo + cw c (lo + 2)) = cw c (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2))) :=
          cw_congr (by omega)
        have hw3 := cw_lt hc (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2)))
        rw [vSkip0_eq hc (by omega) (by omega) (by omega) (by omega), ok_bind]
        have e3 := w32 (x := (cw c (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2))) : Int) - 1)
          (by omega) (by omega)
        rw [ihI _ _ _ (by omega) (hseq2.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          failIf_bind]
        exact ⟨by omega, ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | «assert» hk h3 hb hseq hsu h =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [vSkip0_eq hc (by omega) (by omega) (by omega) (by omega), ok_bind,
          vGet_eq (by omega) (by omega) (by omega), ok_bind]
        rw [ihI _ _ _ (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          failIf_bind]
        have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        exact ⟨by simp, by rw [← cw_congr (by omega : lo + ↑(cw c (lo + 1)) = _), hsu]; simp,
          ihL _ _ _ (h.cast (by omega)) (by omega) hs (by omega)⟩
      | jump h1 hk h2 =>
        rw [ifp (by omega), vGet_eq (by omega) h0 (by omega), ok_bind]
        simp only [hk]
        rw [failIf_bind, pure_ok]
        exact ⟨by omega, rfl⟩
    · rw [vInner, failIf_bind]
      exact ⟨by omega, ihL _ _ _ h h0 hs (by omega)⟩
    · rw [vBranch]
      have hwq := cw_lt hc q
      cases h with
      | stop h1 hz =>
        rw [vSkip0_eq hc h1 h0 (by omega) (by omega), ok_bind, ifp hz, failIf_bind, pure_ok]
        exact ⟨by simp, rfl⟩
      | alt h3 hb hseq hj hj1 hb2 ht hbr =>
        rw [vSkip0_eq hc (by omega) h0 (by omega) (by omega), ok_bind, ifn (by omega)]
        rw [ihI _ _ _ (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (by omega), ok_bind,
          failIf_bind]
        refine ⟨by simp, ?_⟩
        have e3 := w32 (x := (cw c q : Int) - 3) (by omega) (by omega)
        have ej : cw c (q + cw c q - 2) = cw c (q + 1 + ↑(word32 (↑(cw c q) - 3))) := cw_congr (by omega)
        have es : cw c (q + cw c q - 1) = cw c (q + 1 + ↑(word32 (↑(cw c q) - 3)) + 1) := cw_congr (by omega)
        have hw4 := cw_lt hc (q + cw c q - 1)
        simp only []
        rw [vGet_eq (by omega) (by omega) (by omega), ok_bind, failIf_bind]
        refine ⟨by rw [← ej, hj]; simp, ?_⟩
        rw [vSkip0_eq hc (by omega) (by omega) (by omega) (by omega), ok_bind]
        rcases ht with rfl | rfl
        · exact ihB _ _ _ _ (hbr.cast2 (by omega) (by rw [← es]; congr 1; omega)) (by omega) hs (by omega)
        · simp only []
          rw [failIf_bind]
          exact ⟨by rw [← es]; simp; omega,
            ihB _ _ _ _ (hbr.cast2 (by omega) rfl) (by omega) hs (by omega)⟩

/-! ### The fuel never runs out -/

/-- Not the model's fuel error. -/
def NF {α : Type} (x : V α) : Prop := x ≠ .error .fuel

theorem nf_bind {α β : Type} {x : V α} {k : α → V β} (h1 : NF x) (h2 : ∀ a, x = .ok a → NF (k a)) :
    NF (x >>= k) := by
  cases hx : x with
  | error e => rw [hx] at h1; intro h; cases h; exact h1 rfl
  | ok a => exact h2 a hx

theorem nf_ok {α : Type} {a : α} : NF (.ok a : V α) := by intro h; cases h
theorem nf_pure {α : Type} {a : α} : NF (pure a : V α) := by intro h; cases h
theorem nf_fail {α : Type} : NF (.error .fail : V α) := by intro h; cases h
theorem nf_failIf {b : Prop} [Decidable b] : NF (failIf b) := by
  unfold failIf NF; split <;> intro h <;> cases h
theorem nf_vRead {c : Array Nat} {i : Int} : NF (vRead c i) := by
  unfold vRead NF; split <;> intro h <;> cases h
theorem nf_vGet {c : Array Nat} {code e : Int} : NF (vGet c code e) :=
  nf_bind nf_failIf (fun _ _ => nf_vRead)
theorem nf_vSkip {c : Array Nat} {code e : Int} {adj : Nat} : NF (vSkip c code e adj) :=
  nf_bind nf_failIf (fun _ _ => nf_bind nf_vRead (fun _ _ => nf_bind nf_failIf (fun _ _ => nf_pure)))
theorem nf_vBlocks {c : Array Nat} {code : Int} {arg : Nat} : ∀ n i, NF (vBlocks c code arg n i)
  | 0, _ => nf_ok
  | n + 1, _ => nf_bind nf_vRead (fun _ _ => nf_bind nf_failIf (fun _ _ => nf_vBlocks n _))
theorem nf_vOverlap {c : Array Nat} {code : Int} {plen : Nat} : ∀ n i, NF (vOverlap c code plen n i)
  | 0, _ => nf_ok
  | n + 1, _ => nf_bind nf_vRead (fun _ _ => nf_bind nf_failIf (fun _ _ => nf_vOverlap n _))
theorem nf_vPrefix {c : Array Nat} {code e nc : Int} : NF (vPrefix c code e nc) :=
  nf_bind nf_vGet (fun _ _ => nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ =>
    nf_bind nf_failIf (fun _ _ => nf_bind (nf_vOverlap _ _) (fun _ _ => nf_pure)))))

theorem cs_nf {c : Array Nat} : ∀ (f : Nat) (lo hi : Int), (hi - lo).toNat < f → NF (vCharset c f lo hi)
  | 0, _, _, h => by omega
  | f + 1, lo, hi, h => by
    rw [vCharset]
    by_cases hlt : lo < hi
    · rw [ifp hlt]
      refine nf_bind nf_vGet (fun op hop => ?_)
      have := vGet_ok.1 hop
      cases csKind op
      · exact cs_nf f _ _ (by omega)
      · exact nf_bind nf_vGet (fun _ _ => cs_nf f _ _ (by omega))
      · exact nf_bind nf_vGet (fun _ _ => nf_bind nf_vGet (fun _ _ => cs_nf f _ _ (by omega)))
      · exact nf_bind nf_failIf (fun _ _ => cs_nf f _ _ (by omega))
      · exact nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ => nf_bind (nf_vBlocks _ _)
          (fun _ _ => nf_bind nf_failIf (fun _ _ => cs_nf f _ _ (by omega)))))
      · exact nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ => cs_nf f _ _ (by omega)))
      · exact nf_fail
    · rw [ifn hlt]; exact nf_ok

theorem vPrefix_ge {c : Array Nat} {code e nc x : Int} (h : vPrefix c code e nc = .ok x) : code ≤ x := by
  unfold vPrefix at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  simp only [failIf_bind] at h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  rw [pure_ok] at h; omega

theorem info_nf {c : Array Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) {f : Nat} {lo hi : Int} (hf : (hi - lo).toNat ≤ f) :
    NF (vInfo c f (lo + 1) hi) := by
  unfold vInfo
  refine nf_bind nf_vSkip (fun skip hsk => ?_)
  obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
  refine nf_bind nf_vGet (fun flags _ => nf_bind nf_vGet (fun _ _ => nf_bind nf_vGet (fun _ _ =>
    nf_bind nf_failIf (fun _ _ => nf_bind nf_failIf (fun _ _ => nf_bind nf_failIf (fun _ _ => ?_))))))
  simp only []
  have hk : ∀ code : Int, lo + 1 ≤ code →
      NF (if flags &&& 4 ≠ 0 then do
          vCharset c f code (lo + 1 + 1 + ↑(cw c (lo + 1)) - 1 - 1)
          let w ← vRead c (lo + 1 + 1 + ↑(cw c (lo + 1)) - 1 - 1)
          failIf (w ≠ OP_FAILURE)
          pure (lo + 1 + 1 + ↑(cw c (lo + 1)) - 1)
        else do
          failIf (code ≠ lo + 1 + 1 + ↑(cw c (lo + 1)) - 1)
          pure code) := by
    intro code hcode
    split
    · exact nf_bind (cs_nf f _ _ (by omega)) (fun _ _ => nf_bind nf_vRead (fun _ _ =>
        nf_bind nf_failIf (fun _ _ => nf_pure)))
    · exact nf_bind nf_failIf (fun _ _ => nf_pure)
  split
  · exact nf_bind nf_vPrefix (fun code hc' => hk _ (by have := vPrefix_ge hc'; omega))
  · exact hk _ (by omega)

theorem w32_nonneg (x : Int) : 0 ≤ (word32 x : Int) := Int.natCast_nonneg _

theorem loop_nf {c : Array Nat} {g : Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) (hs : c.size < 2 ^ 32) : ∀ f : Nat,
    (∀ lo hi, (hi - lo).toNat < f → NF (vLoop c g f lo hi)) ∧
    (∀ lo hi, (hi - lo + 1).toNat < f → NF (vInner c g f lo hi)) ∧
    (∀ q hi t, (hi - q).toNat < f → NF (vBranch c g f q hi t))
  | 0 => ⟨fun _ _ h => by omega, fun _ _ h => by omega, fun _ _ _ h => by omega⟩
  | f + 1 => by
    obtain ⟨ihL, ihI, ihB⟩ := loop_nf hc hs f
    refine ⟨fun lo hi hf => ?_, fun lo hi hf => ?_, fun q hi t hf => ?_⟩
    · rw [vLoop]
      by_cases hlt : lo < hi
      · rw [ifp hlt]
        refine nf_bind nf_vGet (fun op hop => ?_)
        obtain ⟨_, h0, _, rfl⟩ := vGet_ok.1 hop
        have hw1 := cw_lt hc (lo + 1)
        cases opKind (cw c lo)
        · exact nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ => ihL _ _ (by omega)))
        · exact nf_bind nf_vGet (fun _ _ => ihL _ _ (by omega))
        · exact ihL _ _ (by omega)
        · exact nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ => ihL _ _ (by omega)))
        · exact ihL _ _ (by omega)
        · refine nf_bind nf_vSkip (fun sk hsk => ?_)
          obtain ⟨_, _, _, _, rfl⟩ := (vSkip0_ok hc).1 hsk
          exact nf_bind (cs_nf f _ _ (by omega)) (fun _ _ => nf_bind nf_vRead (fun _ _ =>
            nf_bind nf_failIf (fun _ _ => ihL _ _ (by have := w32_nonneg (↑(cw c (lo + 1)) - 1); omega))))
        · refine nf_bind (info_nf hc (by omega)) (fun nx hnx => ?_)
          obtain ⟨_, _, _, _, rfl⟩ := info_sound hc hnx
          exact ihL _ _ (by omega)
        · refine nf_bind (ihB _ _ _ (by omega)) (fun out hout => ?_)
          have := ((sound (g := g) hc hs f).2.2 _ _ _ _ hout).out_ge
          exact ihL _ _ (by omega)
        all_goals first
          | exact nf_fail
          | exact nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ => ihL _ _ (by omega)))
          | exact nf_bind nf_failIf (fun _ _ => nf_pure)
          | skip
        · -- REPEAT_ONE
          refine nf_bind nf_vSkip (fun sk hsk => ?_)
          obtain ⟨_, _, _, _, rfl⟩ := (vSkip0_ok hc).1 hsk
          exact nf_bind nf_vGet (fun _ _ => nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ =>
            nf_bind nf_failIf (fun _ _ => nf_bind (ihI _ _ (by omega)) (fun _ _ => nf_bind nf_failIf (fun _ _ =>
            nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ =>
              ihL _ _ (by have := w32_nonneg (↑(cw c (lo + 1)) - 4); omega)))))))))
        · -- REPEAT
          refine nf_bind nf_vSkip (fun sk hsk => ?_)
          obtain ⟨_, _, _, _, rfl⟩ := (vSkip0_ok hc).1 hsk
          exact nf_bind nf_vGet (fun _ _ => nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ =>
            nf_bind nf_failIf (fun _ _ => nf_bind (ihI _ _ (by omega)) (fun _ _ => nf_bind nf_failIf (fun _ _ =>
            nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ =>
              ihL _ _ (by have := w32_nonneg (↑(cw c (lo + 1)) - 3); omega)))))))))
        · -- ATOMIC_GROUP
          refine nf_bind nf_vSkip (fun sk hsk => ?_)
          obtain ⟨_, _, _, _, rfl⟩ := (vSkip0_ok hc).1 hsk
          exact nf_bind (ihI _ _ (by omega)) (fun _ _ => nf_bind nf_failIf (fun _ _ =>
            nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ =>
              ihL _ _ (by have := w32_nonneg (↑(cw c (lo + 1)) - 2); omega)))))
        · -- GROUPREF_EXISTS
          refine nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ => nf_bind nf_vSkip (fun sk hsk => ?_)))
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := vSkip_ok.1 hsk
          have hw2 := cw_lt hc (lo + 1 + 1)
          have hsk' : (cw c (lo + 1 + 1) : Int) ≤ hi - (lo + 1 + 1) + 1 := by
            by_cases h0 : cw c (lo + 1 + 1) = 0
            · omega
            · rw [w32 (by omega) (by omega), uptr_eq (by omega)] at hs3; omega
          refine nf_bind (ihI _ _ (by omega)) (fun rc _ => ?_)
          split
          · refine nf_bind nf_vSkip (fun sk2 hsk2 => ?_)
            obtain ⟨_, _, _, _, rfl⟩ := (vSkip0_ok hc).1 hsk2
            have := w32_nonneg (↑(cw c (lo + 1 + 1)) - 2)
            exact nf_bind (ihI _ _ (by omega)) (fun _ _ => nf_bind nf_failIf (fun _ _ =>
              ihL _ _ (by have := w32_nonneg (↑(cw c (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2)))) - 1); omega)))
          · exact nf_bind nf_failIf (fun _ _ =>
              ihL _ _ (by have := w32_nonneg (↑(cw c (lo + 1 + 1)) - 1); omega))
        · -- ASSERT
          refine nf_bind nf_vSkip (fun sk hsk => ?_)
          obtain ⟨_, _, _, _, rfl⟩ := (vSkip0_ok hc).1 hsk
          exact nf_bind nf_vGet (fun _ _ => nf_bind (ihI _ _ (by omega)) (fun _ _ => nf_bind nf_failIf (fun _ _ =>
            nf_bind nf_vGet (fun _ _ => nf_bind nf_failIf (fun _ _ =>
              ihL _ _ (by have := w32_nonneg (↑(cw c (lo + 1)) - 2); omega))))))
      · rw [ifn hlt]; exact nf_ok
    · rw [vInner]
      exact nf_bind nf_failIf (fun _ h => ihL _ _ (by have := failIf_ok.1 h; omega))
    · rw [vBranch]
      refine nf_bind nf_vSkip (fun sk hsk => ?_)
      obtain ⟨_, _, _, _, rfl⟩ := (vSkip0_ok hc).1 hsk
      have hwq := cw_lt hc q
      split
      · exact nf_bind nf_failIf (fun _ _ => nf_pure)
      · refine nf_bind (ihI _ _ (by omega)) (fun _ _ => nf_bind nf_failIf (fun _ _ => nf_bind nf_vGet (fun _ _ =>
          nf_bind nf_failIf (fun _ _ => nf_bind nf_vSkip (fun _ _ => ?_)))))
        have := w32_nonneg (↑(cw c q) - 3)
        split
        · exact ihB _ _ _ (by omega)
        · exact nf_bind nf_failIf (fun _ _ => ihB _ _ _ (by omega))

/-! ### `_validate_outer` and `_validate` -/

theorem vOuter_nf {c : Array Nat} {g : Int} (hc : ∀ x ∈ c, x < 2 ^ 32) (hs : c.size < 2 ^ 32) :
    NF (vOuter c g) := by
  unfold vOuter
  exact nf_bind nf_failIf (fun _ _ => nf_bind nf_vRead (fun _ _ => nf_bind nf_failIf (fun _ _ =>
    (loop_nf hc hs _).2.1 _ _ (by omega))))

theorem vOuter_ok_iff {c : Array Nat} {g : Int} (hc : ∀ x ∈ c, x < 2 ^ 32) (hs : c.size < 2 ^ 32) :
    vOuter c g = .ok 0 ↔ OuterOK c g := by
  unfold vOuter OuterOK
  rw [failIf_bind]
  constructor
  · rintro ⟨h1, h⟩
    obtain ⟨last, hr, h⟩ := bind_ok.1 h
    obtain ⟨_, _, rfl⟩ := vRead_ok.1 hr
    rw [failIf_bind] at h
    obtain ⟨h2, h⟩ := h
    have := ((sound hc hs _).2.1 _ _ _ h).2
    exact ⟨by omega, by omega, by omega, Decidable.of_not_not h2, this⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by omega, ?_⟩
    rw [vRead_eq (by omega) (by omega), ok_bind, failIf_bind]
    exact ⟨by rw [h4]; simp, (complete hc _).2.1 _ _ _ (by omega) h5 (by omega) (by omega) (by omega)⟩

/-! ### Where the validator reads outside the array

`_validate_inner` reads outside the code array at two places only, both for code that its own
checks let through to the read:

* (a) an `IN` (`IN_IGNORE`, `IN_UNI_IGNORE`, `IN_LOC_IGNORE`) whose skip is `0` or `1`:
  `code[skip-2]` (`sre.c:2008`) with `skip-2` computed in `SRE_CODE` is `code[2^32-2]` or
  `code[2^32-1]`, 16 GiB past the op (`_validate_charset(code, code+skip-2)` at `:2006` returns at
  once, its `end` being before its `code`);
* (b) an `INFO` whose flags are `PREFIX` or `PREFIX|LITERAL` and whose skip is below `6`: then
  `newcode = code+skip-1` (`:2022`) lies before the prefix, `(uintptr_t)(newcode - code)` is huge,
  both length checks (`:2045`, `:2049`) pass, and the overlap loop (`:2052-2055`) reads
  `code[i]` for the `prefix_len` words after the prefix, past the array when the array is shorter
  and no entry inside the array has already failed the `< prefix_len` check.

Both are stated at an op that the validator *reaches*: `Reach c g lo hi p e` is the walk of
`_validate_inner` over the block `[lo, hi)`, defined on the grammar (`Seq`, `Br`, `CharsetOK`,
`InfoOK`), not on the mirror. It gets to the op at `p`, inside the innermost block, which ends at
`e`, when every op before `p` in that block passed all its checks (`Item`, the premises of the
`Seq` constructors) and every enclosing op passed the checks C makes before it descends into its
body. `BadAt c p e` is (a) or (b) at that op, with the reads C makes before the bad read inside
`e` (`GET_*`). -/

/-- `Item c g lo hi m`: the op at `lo`, in a block that ends at `hi`, passes every check of its case
of `_validate_inner` and the walk goes on at `m`. These are the premises of the `Seq` constructors
without the rest of the block; a `JUMP` has none, since it ends the block. -/
inductive Item (c : Array Nat) (g : Nat) : Int → Int → Int → Prop
  | mark {lo hi : Int} : lo + 1 < hi → opKind (cw c lo) = .mark → cw c (lo + 1) < 2 * g →
      Item c g lo hi (lo + 2)
  | literal {lo hi : Int} : lo + 1 < hi → opKind (cw c lo) = .literal → Item c g lo hi (lo + 2)
  | nullary {lo hi : Int} : lo < hi → (opKind (cw c lo) = .succfail ∨ opKind (cw c lo) = .any) →
      Item c g lo hi (lo + 1)
  | at {lo hi : Int} : lo + 1 < hi → opKind (cw c lo) = .at → cw c (lo + 1) ≤ 11 → Item c g lo hi (lo + 2)
  | in_ {lo hi : Int} : opKind (cw c lo) = .in_ → 2 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → CharsetOK c (lo + 2) (lo + cw c (lo + 1)) →
      cw c (lo + cw c (lo + 1)) = OP_FAILURE → Item c g lo hi (lo + 1 + cw c (lo + 1))
  | info {lo hi : Int} : lo + 4 < hi → opKind (cw c lo) = .info → lo + 1 + cw c (lo + 1) ≤ hi →
      InfoOK c lo → Item c g lo hi (lo + 1 + cw c (lo + 1))
  | branch {lo hi out : Int} : lo < hi → opKind (cw c lo) = .branch → Br c g (lo + 1) hi none out →
      Item c g lo hi out
  | repeatOne {lo hi : Int} : lo + 3 < hi → opKind (cw c lo) = .repeatOne → 4 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → cw c (lo + 2) ≤ cw c (lo + 3) →
      Seq c g (lo + 4) (lo + cw c (lo + 1)) 0 → cw c (lo + cw c (lo + 1)) = OP_SUCCESS →
      Item c g lo hi (lo + cw c (lo + 1) + 1)
  | repeat {lo hi : Int} : lo + 3 < hi → opKind (cw c lo) = .repeat → 3 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) < hi → cw c (lo + 2) ≤ cw c (lo + 3) →
      Seq c g (lo + 4) (lo + cw c (lo + 1) + 1) 0 →
      (cw c lo = OP_POSSESSIVE_REPEAT → cw c (lo + cw c (lo + 1) + 1) = OP_SUCCESS) →
      (cw c lo ≠ OP_POSSESSIVE_REPEAT → cw c (lo + cw c (lo + 1) + 1) = OP_MAX_UNTIL ∨
        cw c (lo + cw c (lo + 1) + 1) = OP_MIN_UNTIL) →
      Item c g lo hi (lo + cw c (lo + 1) + 2)
  | atomic {lo hi : Int} : opKind (cw c lo) = .atomic → 2 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → Seq c g (lo + 2) (lo + cw c (lo + 1)) 0 →
      cw c (lo + cw c (lo + 1)) = OP_SUCCESS → Item c g lo hi (lo + cw c (lo + 1) + 1)
  | groupref {lo hi : Int} : lo + 1 < hi → opKind (cw c lo) = .groupref → cw c (lo + 1) < g →
      Item c g lo hi (lo + 2)
  | gexists0 {lo hi : Int} : opKind (cw c lo) = .groupexists → cw c (lo + 1) < g →
      2 ≤ cw c (lo + 2) → lo + 1 + cw c (lo + 2) ≤ hi →
      Seq c g (lo + 3) (lo + 1 + cw c (lo + 2)) 0 → Item c g lo hi (lo + 1 + cw c (lo + 2))
  | gexists1 {lo hi : Int} : opKind (cw c lo) = .groupexists → cw c (lo + 1) < g →
      2 ≤ cw c (lo + 2) → lo + 1 + cw c (lo + 2) ≤ hi →
      Seq c g (lo + 3) (lo + 1 + cw c (lo + 2)) 1 →
      lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2)) ≤ hi → 1 ≤ cw c (lo + cw c (lo + 2)) →
      Seq c g (lo + cw c (lo + 2) + 1) (lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2))) 0 →
      Item c g lo hi (lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2)))
  | assert {lo hi : Int} : opKind (cw c lo) = .assert → 3 ≤ cw c (lo + 1) →
      lo + 1 + cw c (lo + 1) ≤ hi → Seq c g (lo + 3) (lo + cw c (lo + 1)) 0 →
      cw c (lo + cw c (lo + 1)) = OP_SUCCESS → Item c g lo hi (lo + cw c (lo + 1) + 1)

mutual
/-- `Reach c g lo hi p e`: walking the block `[lo, hi)`, `_validate_inner` gets to the op at `p`
(`code < end` holds there, so it reads it) in the innermost block, which ends at `e`, every check
before it having passed. -/
inductive Reach (c : Array Nat) (g : Nat) : Int → Int → Int → Int → Prop
  /-- The first op of the block (`while (code < end)`, `sre.c:1942`). -/
  | here {lo hi : Int} : lo < hi → Reach c g lo hi lo hi
  /-- Past a whole valid op, on to the next one. -/
  | after {lo hi m p e : Int} : Item c g lo hi m → Reach c g m hi p e → Reach c g lo hi p e
  /-- Into the alternatives of a `BRANCH` (`:2073-2098`). -/
  | branch {lo hi p e : Int} : lo < hi → opKind (cw c lo) = .branch → BrReach c g (lo + 1) hi none p e →
      Reach c g lo hi p e
  /-- Into a `REPEAT_ONE` body, after `GET_SKIP`, `GET_ARG` twice and `min <= max` (`:2105-2112`). -/
  | repeatOne {lo hi p e : Int} : lo + 3 < hi → opKind (cw c lo) = .repeatOne → lo + 1 + cw c (lo + 1) ≤ hi →
      cw c (lo + 2) ≤ cw c (lo + 3) → Reach c g (lo + 4) (lo + cw c (lo + 1)) p e → Reach c g lo hi p e
  /-- Into a `REPEAT` body (`:2125-2132`). -/
  | repeat {lo hi p e : Int} : lo + 3 < hi → opKind (cw c lo) = .repeat → lo + 1 + cw c (lo + 1) ≤ hi →
      cw c (lo + 2) ≤ cw c (lo + 3) → Reach c g (lo + 4) (lo + cw c (lo + 1) + 1) p e → Reach c g lo hi p e
  /-- Into an `ATOMIC_GROUP` body (`:2149-2150`). -/
  | atomic {lo hi p e : Int} : lo + 1 < hi → opKind (cw c lo) = .atomic → lo + 1 + cw c (lo + 1) ≤ hi →
      Reach c g (lo + 2) (lo + cw c (lo + 1)) p e → Reach c g lo hi p e
  /-- Into an `ASSERT` body, after `GET_SKIP` and `GET_ARG` (`:2217-2221`). -/
  | assert {lo hi p e : Int} : lo + 2 < hi → opKind (cw c lo) = .assert → lo + 1 + cw c (lo + 1) ≤ hi →
      Reach c g (lo + 3) (lo + cw c (lo + 1)) p e → Reach c g lo hi p e
  /-- Into a `GROUPREF_EXISTS` then-part, after the group check and `GET_SKIP_ADJ(1)` (`:2172-2175`, `:2203`). -/
  | gthen {lo hi p e : Int} : lo + 2 < hi → opKind (cw c lo) = .groupexists → cw c (lo + 1) < g →
      1 ≤ cw c (lo + 2) → lo + 1 + cw c (lo + 2) ≤ hi → Reach c g (lo + 3) (lo + 1 + cw c (lo + 2)) p e →
      Reach c g lo hi p e
  /-- Into a `GROUPREF_EXISTS` else-part: the then-part was valid and ended with a `JUMP`, whose
  skip passed `GET_SKIP` (`:2204-2208`). -/
  | gelse {lo hi p e : Int} : opKind (cw c lo) = .groupexists → cw c (lo + 1) < g →
      2 ≤ cw c (lo + 2) → lo + 1 + cw c (lo + 2) ≤ hi → Seq c g (lo + 3) (lo + 1 + cw c (lo + 2)) 1 →
      lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2)) ≤ hi →
      Reach c g (lo + cw c (lo + 2) + 1) (lo + cw c (lo + 2) + cw c (lo + cw c (lo + 2))) p e →
      Reach c g lo hi p e

/-- `BrReach c g q hi t p e`: the same, for the alternatives of a `BRANCH` from the skip at `q`. -/
inductive BrReach (c : Array Nat) (g : Nat) : Int → Int → Option Int → Int → Int → Prop
  /-- Into the body of the alternative whose non-zero skip at `q` passed `GET_SKIP`. -/
  | body {q hi p e : Int} {t : Option Int} : q < hi → cw c q ≠ 0 → q + cw c q ≤ hi →
      Reach c g (q + 1) (q + cw c q - 2) p e → BrReach c g q hi t p e
  /-- Past a whole valid alternative (the premises of `Br.alt`), on to the next one. -/
  | next {q hi p e : Int} {t : Option Int} : 3 ≤ cw c q → q + cw c q ≤ hi →
      Seq c g (q + 1) (q + cw c q - 2) 0 → cw c (q + cw c q - 2) = OP_JUMP →
      q + cw c q - 1 < hi → q + cw c q - 1 + cw c (q + cw c q - 1) ≤ hi →
      (t = none ∨ t = some (q + cw c q - 1 + cw c (q + cw c q - 1))) →
      BrReach c g (q + cw c q) hi (some (q + cw c q - 1 + cw c (q + cw c q - 1))) p e → BrReach c g q hi t p e
end

/-- The op at `p`, in a block ending at `e`, makes the validator read outside the array: (a) an `IN`
op whose skip (read by `GET_SKIP`, so `p + 1 < e`) is below `2`; or (b) an `INFO` op whose skip,
flags, min, max, prefix length and prefix skip word are read (`p + 6 < e`), with skip below `6`,
flags `PREFIX` or `PREFIX|LITERAL`, every overlap entry inside the array `< prefix_len`, and the
overlap table (words `p + 7 + plen .. p + 6 + 2*plen`) running past the end of the array. -/
def BadAt (c : Array Nat) (p e : Int) : Prop :=
  (opKind (cw c p) = .in_ ∧ p + 1 < e ∧ cw c (p + 1) < 2) ∨
  (opKind (cw c p) = .info ∧ p + 6 < e ∧ cw c (p + 1) < 6 ∧ (cw c (p + 2) = 1 ∨ cw c (p + 2) = 3) ∧
    (∀ j < cw c (p + 5), p + 7 + (cw c (p + 5) : Int) + (j : Int) < (c.size : Int) →
      cw c (p + 7 + cw c (p + 5) + j) < cw c (p + 5)) ∧
    (c.size : Int) < p + 7 + 2 * cw c (p + 5))

/-- `_validate_outer`'s own checks pass (`sre.c:2248-2250`) and the walk of the code before the
final `SUCCESS` reaches a `BadAt` op. -/
def OobReach (c : Array Nat) (g : Int) : Prop :=
  0 ≤ g ∧ g ≤ SRE_MAXGROUPS ∧ 0 < c.size ∧ cw c (c.size - 1) = OP_SUCCESS ∧
    ∃ p e, Reach c g.toNat 0 (c.size - 1) p e ∧ BadAt c p e

theorem Reach.cast2 {c : Array Nat} {g : Nat} {lo lo' hi hi' p e : Int} (h : Reach c g lo hi p e)
    (h1 : lo = lo') (h2 : hi = hi') : Reach c g lo' hi' p e := h1 ▸ h2 ▸ h
theorem BrReach.cast2 {c : Array Nat} {g : Nat} {q q' hi p e : Int} {t t' : Option Int}
    (h : BrReach c g q hi t p e) (h1 : q = q') (h2 : t = t') : BrReach c g q' hi t' p e := h1 ▸ h2 ▸ h

/-- Not the model's out-of-array outcome. -/
def NO {α : Type} (x : V α) : Prop := x ≠ .error .oob

theorem no_bind {α β : Type} {x : V α} {k : α → V β} (h1 : NO x) (h2 : ∀ a, x = .ok a → NO (k a)) :
    NO (x >>= k) := by
  cases hx : x with
  | error e => rw [hx] at h1; intro h; cases h; exact h1 rfl
  | ok a => exact h2 a hx

theorem no_ok {α : Type} {a : α} : NO (.ok a : V α) := by intro h; cases h
theorem no_pure {α : Type} {a : α} : NO (pure a : V α) := by intro h; cases h
theorem no_fail {α : Type} : NO (.error .fail : V α) := by intro h; cases h
theorem no_failIf {b : Prop} [Decidable b] : NO (failIf b) := by
  unfold failIf NO; split <;> intro h <;> cases h
theorem no_vRead {c : Array Nat} {i : Int} (h0 : 0 ≤ i) (h1 : i < c.size) : NO (vRead c i) := by
  unfold vRead NO; rw [ifn (by omega)]; intro h; cases h
theorem no_vGet {c : Array Nat} {code e : Int} (h0 : 0 ≤ code) (he : e ≤ c.size) : NO (vGet c code e) :=
  no_bind no_failIf (fun _ h => no_vRead h0 (by have := failIf_ok.1 h; omega))
theorem no_vSkip {c : Array Nat} {code e : Int} {adj : Nat} (h0 : 0 ≤ code) (he : e ≤ c.size) :
    NO (vSkip c code e adj) :=
  no_bind no_failIf (fun _ h => no_bind (no_vRead h0 (by have := failIf_ok.1 h; omega))
    (fun _ _ => no_bind no_failIf (fun _ _ => no_pure)))
theorem no_vBlocks {c : Array Nat} {code : Int} {arg : Nat} (h0 : 0 ≤ code) (hs : code + 64 ≤ c.size) :
    ∀ n i, i + n ≤ 256 → NO (vBlocks c code arg n i)
  | 0, _, _ => no_ok
  | n + 1, i, h => no_bind (no_vRead (by omega) (by omega)) (fun _ _ => no_bind no_failIf (fun _ _ =>
      no_vBlocks h0 hs n (i + 1) (by omega)))
theorem no_vOverlap {c : Array Nat} {code : Int} {plen : Nat} (h0 : 0 ≤ code) :
    ∀ n i : Nat, code + (i : Int) + (n : Int) ≤ c.size → NO (vOverlap c code plen n i)
  | 0, _, _ => no_ok
  | n + 1, i, h => no_bind (no_vRead (by omega) (by omega)) (fun _ _ => no_bind no_failIf (fun _ _ =>
      no_vOverlap h0 n (i + 1) (by omega)))

/-- The overlap loop stops with `FAIL` at an entry `>= plen` inside the array before it reads past it. -/
theorem no_vOverlap_fail {c : Array Nat} {code : Int} {plen : Nat} (h0 : 0 ≤ code) :
    ∀ n i : Nat, (∃ k : Nat, i ≤ k ∧ k < i + n ∧ code + (k : Int) < c.size ∧ plen ≤ cw c (code + k)) →
    NO (vOverlap c code plen n i)
  | 0, _, ⟨_, h1, h2, _⟩ => absurd h2 (by omega)
  | n + 1, i, ⟨k, h1, h2, h3, h4⟩ => by
    rw [vOverlap]
    refine no_bind (no_vRead (by omega) (by omega)) (fun w hw => no_bind no_failIf (fun _ hf => ?_))
    obtain ⟨_, _, rfl⟩ := vRead_ok.1 hw
    have hf := failIf_ok.1 hf
    by_cases hk : k = i
    · subst hk; exact absurd h4 (by omega)
    · exact no_vOverlap_fail h0 n (i + 1) ⟨k, by omega, by omega, h3, h4⟩

/-- The prefix block reads inside the array when the prefix fits before `newcode`, or the overlap
table ends inside the array, or an entry inside the array fails first (or the prefix length cannot
be read). -/
theorem prefix_no {c : Array Nat} {code e nc : Int} (h0 : 0 ≤ code) (he : e ≤ c.size) (hn : nc ≤ c.size)
    (H : code + 1 < e → code + 2 ≤ nc ∨ code + 2 + 2 * (cw c code : Int) ≤ c.size ∨
      ∃ k < cw c code, code + 2 + (cw c code : Int) + (k : Int) < c.size ∧
        cw c code ≤ cw c (code + 2 + cw c code + k)) :
    NO (vPrefix c code e nc) := by
  unfold vPrefix
  refine no_bind (no_vGet h0 he) (fun plen hp => no_bind (no_vGet (by omega) he) (fun _ hp2 =>
    no_bind no_failIf (fun _ g1 => no_bind no_failIf (fun _ g2 => no_bind ?_ (fun _ _ => no_pure)))))
  obtain ⟨_, _, _, rfl⟩ := vGet_ok.1 hp
  have hp2 := vGet_ok.1 hp2
  have g1 := failIf_ok.1 g1
  have g2 := failIf_ok.1 g2
  unfold uptr at g1 g2
  rcases H (by omega) with hH | hH | ⟨k, hk, hk1, hk2⟩
  · refine no_vOverlap (by omega) _ 0 ?_
    split at g1 <;> split at g2 <;> omega
  · refine no_vOverlap (by omega) _ 0 ?_
    split at g1 <;> split at g2 <;> omega
  · exact no_vOverlap_fail (by omega) _ 0 ⟨k, by omega, by omega, hk1, hk2⟩

theorem cs_no {c : Array Nat} : ∀ (f : Nat) (lo hi : Int), 0 ≤ lo → hi ≤ c.size → NO (vCharset c f lo hi)
  | 0, _, _, _, _ => by simp [vCharset, NO]
  | f + 1, lo, hi, h0, hs => by
    rw [vCharset]
    by_cases hlt : lo < hi
    · rw [ifp hlt]
      refine no_bind (no_vGet h0 hs) (fun op hop => ?_)
      have := vGet_ok.1 hop
      cases csKind op
      · exact cs_no f _ _ (by omega) hs
      · exact no_bind (no_vGet (by omega) hs) (fun _ _ => cs_no f _ _ (by omega) hs)
      · exact no_bind (no_vGet (by omega) hs) (fun _ _ => no_bind (no_vGet (by omega) hs) (fun _ _ =>
          cs_no f _ _ (by omega) hs))
      · exact no_bind no_failIf (fun _ _ => cs_no f _ _ (by omega) hs)
      · refine no_bind (no_vGet (by omega) hs) (fun arg harg => no_bind no_failIf (fun _ h64 => ?_))
        have ha := vGet_ok.1 harg
        have h64' := failIf_ok.1 h64
        rw [uptr_eq (by omega)] at h64'
        exact no_bind (no_vBlocks (by omega) (by omega) 256 0 (by omega)) (fun _ _ => no_bind no_failIf
          (fun _ _ => cs_no f _ _ (by omega) hs))
      · exact no_bind (no_vGet (by omega) hs) (fun _ _ => no_bind no_failIf (fun _ _ => cs_no f _ _ (by omega) hs))
      · exact no_fail
    · rw [ifn hlt]; exact no_ok

/-- Every op past the table (`Lib/re/_constants.py` has 43 opcodes) is `.bad`. -/
theorem opKind_bad {op : Nat} (h : 43 ≤ op) : opKind op = .bad := by
  obtain ⟨k, rfl⟩ : ∃ k, op = k + 43 := ⟨op - 43, by omega⟩
  simp (config := {maxSteps := 1000000}) [opKind, OP_FAILURE, OP_SUCCESS, OP_ANY, OP_ANY_ALL, OP_ASSERT, OP_ASSERT_NOT, OP_AT, OP_BRANCH, OP_GROUPREF, OP_GROUPREF_EXISTS, OP_IN, OP_INFO, OP_JUMP, OP_LITERAL, OP_MARK, OP_NOT_LITERAL, OP_REPEAT, OP_REPEAT_ONE, OP_MIN_REPEAT_ONE, OP_ATOMIC_GROUP, OP_POSSESSIVE_REPEAT, OP_POSSESSIVE_REPEAT_ONE, OP_GROUPREF_IGNORE, OP_IN_IGNORE, OP_LITERAL_IGNORE, OP_NOT_LITERAL_IGNORE, OP_GROUPREF_LOC_IGNORE, OP_IN_LOC_IGNORE, OP_LITERAL_LOC_IGNORE, OP_NOT_LITERAL_LOC_IGNORE, OP_GROUPREF_UNI_IGNORE, OP_IN_UNI_IGNORE, OP_LITERAL_UNI_IGNORE, OP_NOT_LITERAL_UNI_IGNORE]

theorem flags13 {n : Nat} (h : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 4) (h1 : n &&& 1 ≠ 0) : n = 1 ∨ n = 3 := by
  rcases h with rfl | rfl | rfl | rfl <;> revert h1 <;> decide

/-- `INFO` at `lo` reads outside the array only when it is `BadAt` (b). -/
theorem info_no {c : Array Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) {f : Nat} {lo hi : Int}
    (hk : opKind (cw c lo) = .info) (hbad : ¬ BadAt c lo hi) (h0 : 0 ≤ lo) (hs : hi ≤ c.size) :
    NO (vInfo c f (lo + 1) hi) := by
  unfold vInfo
  refine no_bind (no_vSkip (by omega) hs) (fun skip hsk => ?_)
  obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
  refine no_bind (no_vGet (by omega) hs) (fun flags hfl => no_bind (no_vGet (by omega) hs) (fun _ _ =>
    no_bind (no_vGet (by omega) hs) (fun _ _ => no_bind no_failIf (fun _ f1 => no_bind no_failIf (fun _ f2 =>
    no_bind no_failIf (fun _ f3 => ?_))))))
  simp only []
  have hk' : ∀ code : Int, 0 ≤ code →
      NO (if flags &&& 4 ≠ 0 then do
          vCharset c f code (lo + 1 + 1 + ↑(cw c (lo + 1)) - 1 - 1)
          let w ← vRead c (lo + 1 + 1 + ↑(cw c (lo + 1)) - 1 - 1)
          failIf (w ≠ OP_FAILURE)
          pure (lo + 1 + 1 + ↑(cw c (lo + 1)) - 1)
        else do
          failIf (code ≠ lo + 1 + 1 + ↑(cw c (lo + 1)) - 1)
          pure code) := by
    intro code hcode
    split
    · exact no_bind (cs_no f _ _ hcode (by omega)) (fun _ _ => no_bind (no_vRead (by omega) (by omega))
        (fun _ _ => no_bind no_failIf (fun _ _ => no_pure)))
    · exact no_bind no_failIf (fun _ _ => no_pure)
  split
  · next hp =>
    refine no_bind (prefix_no (by omega) hs (by omega) ?_) (fun code hc' => hk' _ (by have := vPrefix_ge hc'; omega))
    intro hlt
    have hfe := (vGet_ok.1 hfl).2.2.2
    have hf := (flags_ok (n := flags) (by rw [hfe]; exact cw_lt hc _)).1
      ⟨failIf_ok.1 f1, failIf_ok.1 f2, failIf_ok.1 f3⟩
    have h13 := flags13 hf hp
    by_cases A : lo + 1 + 1 + 3 + 2 ≤ lo + 1 + 1 + ↑(cw c (lo + 1)) - 1
    · exact .inl A
    by_cases B : lo + 1 + 1 + 3 + 2 + 2 * (cw c (lo + 1 + 1 + 3) : Int) ≤ c.size
    · exact .inr (.inl B)
    by_cases C : ∃ k < cw c (lo + 1 + 1 + 3), lo + 1 + 1 + 3 + 2 + (cw c (lo + 1 + 1 + 3) : Int) + (k : Int) < c.size ∧
        cw c (lo + 1 + 1 + 3) ≤ cw c (lo + 1 + 1 + 3 + 2 + cw c (lo + 1 + 1 + 3) + k)
    · exact .inr (.inr C)
    exfalso
    have e2 : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
    have e5 : cw c (lo + 5) = cw c (lo + 1 + 1 + 3) := cw_congr (by omega)
    refine hbad (Or.inr ⟨hk, by omega, by omega, by rw [e2, ← hfe]; exact h13, fun j hj hjs => ?_,
      by rw [e5]; omega⟩)
    have e7 : cw c (lo + 7 + ↑(cw c (lo + 5)) + ↑j) =
        cw c (lo + 1 + 1 + 3 + 2 + ↑(cw c (lo + 1 + 1 + 3)) + ↑j) := cw_congr (by rw [e5]; omega)
    exact Nat.lt_of_not_le fun hle => C ⟨j, by omega, by rw [← e5]; omega, by omega⟩
  · exact hk' _ (by omega)

/-- If the walk of a block reaches no `BadAt` op, no read of `_validate_inner` on it leaves the
array (`0 ≤ code`, `end ≤ size`). -/
theorem loop_reach {c : Array Nat} {g : Nat} (hc : ∀ x ∈ c, x < 2 ^ 32) (hs : c.size < 2 ^ 32) : ∀ f : Nat,
    (∀ lo hi : Int, 0 ≤ lo → hi ≤ c.size → (∀ p e, Reach c g lo hi p e → ¬ BadAt c p e) →
      NO (vLoop c g f lo hi)) ∧
    (∀ lo hi : Int, 0 ≤ lo → hi ≤ c.size → (∀ p e, Reach c g lo hi p e → ¬ BadAt c p e) →
      NO (vInner c g f lo hi)) ∧
    (∀ (q hi : Int) t, 0 ≤ q → hi ≤ c.size → (∀ p e, BrReach c g q hi t p e → ¬ BadAt c p e) →
      NO (vBranch c g f q hi t))
  | 0 => ⟨fun _ _ _ _ _ => by simp [vLoop, NO], fun _ _ _ _ _ => by simp [vInner, NO],
      fun _ _ _ _ _ _ => by simp [vBranch, NO]⟩
  | f + 1 => by
    obtain ⟨ihL, ihI, ihB⟩ := loop_reach hc hs f
    refine ⟨fun lo hi h0 hs' H => ?_, fun lo hi h0 hs' H => ?_, fun q hi t h0 hs' H => ?_⟩
    · have go : ∀ m m' : Int, m = m' → Item c g lo hi m → ∀ p e, Reach c g m' hi p e → ¬ BadAt c p e := by
        rintro m _ rfl it p e r; exact H p e (.after it r)
      rw [vLoop]
      by_cases hlt : lo < hi
      · rw [ifp hlt]
        refine no_bind (no_vGet h0 hs') (fun op hop => ?_)
        obtain ⟨_, _, hlo, rfl⟩ := vGet_ok.1 hop
        have hw1 := cw_lt hc (lo + 1)
        cases hk : opKind (cw c lo)
        · -- MARK
          refine no_bind (no_vGet (by omega) hs') (fun a ha => no_bind no_failIf (fun _ hf => ?_))
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          have hf := failIf_ok.1 hf
          exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.mark (by omega) hk (by omega)))
        · -- literals
          refine no_bind (no_vGet (by omega) hs') (fun a ha => ?_)
          obtain ⟨ha1, -, -, -⟩ := vGet_ok.1 ha
          exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.literal (by omega) hk))
        · exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.nullary hlt (.inl hk)))
        · -- AT
          refine no_bind (no_vGet (by omega) hs') (fun a ha => no_bind no_failIf (fun _ hf => ?_))
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          have hf := failIf_ok.1 hf
          exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.at (by omega) hk (by omega)))
        · exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.nullary hlt (.inr hk)))
        · -- IN
          refine no_bind (no_vSkip (by omega) hs') (fun sk hsk => ?_)
          obtain ⟨h1, _, h3, h4, rfl⟩ := (vSkip0_ok hc).1 hsk
          by_cases h2 : 2 ≤ cw c (lo + 1)
          · have e2 : (word32 ((cw c (lo + 1) : Int) - 2) : Int) = cw c (lo + 1) - 2 := w32 (by omega) (by omega)
            have e1 : (word32 ((cw c (lo + 1) : Int) - 1) : Int) = cw c (lo + 1) - 1 := w32 (by omega) (by omega)
            refine no_bind (cs_no f _ _ (by omega) (by omega)) (fun _ hcs => no_bind (no_vRead (by omega) (by omega))
              (fun w hr => no_bind no_failIf (fun _ hf => ?_)))
            obtain ⟨_, _, rfl⟩ := vRead_ok.1 hr
            have hf := Decidable.of_not_not (failIf_ok.1 hf)
            exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.in_ hk h2 (by omega)
              ((cs_sound _ _ _ hcs).cast2 (by omega) (by omega)) ((cw_congr (by omega)).trans hf)))
          · exact absurd (Or.inl ⟨hk, by omega, by omega⟩) (H lo hi (.here hlt))
        · -- INFO
          refine no_bind (info_no hc hk (H lo hi (.here hlt)) h0 hs') (fun nx hnx => ?_)
          obtain ⟨_, h4, hk1, hio, rfl⟩ := info_sound hc hnx
          exact ihL _ _ (by omega) hs' (go _ _ rfl (.info h4 hk hk1 hio))
        · -- BRANCH
          refine no_bind (ihB _ _ _ (by omega) hs' (fun p e r => H p e (.branch hlt hk r))) (fun out hout => ?_)
          have hbr := (sound (g := g) hc hs f).2.2 _ _ _ _ hout
          have := hbr.out_ge
          exact ihL _ _ (by omega) hs' (go _ _ rfl (.branch hlt hk hbr))
        · -- REPEAT_ONE
          refine no_bind (no_vSkip (by omega) hs') (fun sk hsk => ?_)
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          refine no_bind (no_vGet (by omega) hs') (fun mn hmn => no_bind (no_vGet (by omega) hs') (fun mx hmx =>
            no_bind no_failIf (fun _ hmm => no_bind no_failIf (fun _ _ => ?_))))
          obtain ⟨hm1, -, -, rfl⟩ := vGet_ok.1 hmn
          obtain ⟨hx1, -, -, rfl⟩ := vGet_ok.1 hmx
          have hmm := failIf_ok.1 hmm
          have ea : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
          have eb : cw c (lo + 3) = cw c (lo + 1 + 2) := cw_congr (by omega)
          refine no_bind (ihI _ _ (by omega) (by omega) (fun p e r => H p e (.repeatOne (by omega) hk (by omega)
            (by omega) (r.cast2 (by omega) (by omega))))) (fun rc hrc => no_bind no_failIf (fun _ hrc0 =>
            no_bind (no_vGet (by omega) hs') (fun o2 ho2 => no_bind no_failIf (fun _ hu => ?_))))
          obtain ⟨hle, hseq⟩ := (sound hc hs f).2.1 _ _ _ hrc
          have hrc0 : rc = 0 := Decidable.of_not_not (failIf_ok.1 hrc0)
          subst hrc0
          have e4 := w32 (x := (cw c (lo + 1) : Int) - 4) (by omega) (by omega)
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          have hu := Decidable.of_not_not (failIf_ok.1 hu)
          exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.repeatOne (by omega) hk (by omega) (by omega)
            (by omega) (hseq.cast2 (by omega) (by omega)) ((cw_congr (by omega)).trans hu)))
        · -- REPEAT
          refine no_bind (no_vSkip (by omega) hs') (fun sk hsk => ?_)
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          refine no_bind (no_vGet (by omega) hs') (fun mn hmn => no_bind (no_vGet (by omega) hs') (fun mx hmx =>
            no_bind no_failIf (fun _ hmm => no_bind no_failIf (fun _ _ => ?_))))
          obtain ⟨hm1, -, -, rfl⟩ := vGet_ok.1 hmn
          obtain ⟨hx1, -, -, rfl⟩ := vGet_ok.1 hmx
          have hmm := failIf_ok.1 hmm
          have ea : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
          have eb : cw c (lo + 3) = cw c (lo + 1 + 2) := cw_congr (by omega)
          refine no_bind (ihI _ _ (by omega) (by omega) (fun p e r => H p e (.repeat (by omega) hk (by omega)
            (by omega) (r.cast2 (by omega) (by omega))))) (fun rc hrc => no_bind no_failIf (fun _ hrc0 =>
            no_bind (no_vGet (by omega) hs') (fun o2 ho2 => no_bind no_failIf (fun _ hu => ?_))))
          obtain ⟨hle, hseq⟩ := (sound hc hs f).2.1 _ _ _ hrc
          have hrc0 : rc = 0 := Decidable.of_not_not (failIf_ok.1 hrc0)
          subst hrc0
          have e3 := w32 (x := (cw c (lo + 1) : Int) - 3) (by omega) (by omega)
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          have hu := failIf_ok.1 hu
          have ep : cw c (lo + cw c (lo + 1) + 1) = cw c (lo + 1 + 3 + ↑(word32 (↑(cw c (lo + 1)) - 3))) :=
            cw_congr (by omega)
          refine ihL _ _ (by omega) hs' (go _ _ (by omega) (.repeat (by omega) hk (by omega) (by omega) (by omega)
            (hseq.cast2 (by omega) (by omega)) (fun hp => ?_) (fun hp => ?_)))
          · rw [ifp hp] at hu; rw [ep]; exact Decidable.of_not_not hu
          · rw [ifn hp] at hu; rw [ep]; omega
        · -- ATOMIC_GROUP
          refine no_bind (no_vSkip (by omega) hs') (fun sk hsk => ?_)
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          refine no_bind (ihI _ _ (by omega) (by omega) (fun p e r => H p e (.atomic (by omega) hk (by omega)
            (r.cast2 (by omega) (by omega))))) (fun rc hrc => no_bind no_failIf (fun _ hrc0 =>
            no_bind (no_vGet (by omega) hs') (fun o2 ho2 => no_bind no_failIf (fun _ hu => ?_))))
          obtain ⟨hle, hseq⟩ := (sound hc hs f).2.1 _ _ _ hrc
          have hrc0 : rc = 0 := Decidable.of_not_not (failIf_ok.1 hrc0)
          subst hrc0
          have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          have hu := Decidable.of_not_not (failIf_ok.1 hu)
          exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.atomic hk (by omega) (by omega)
            (hseq.cast2 (by omega) (by omega)) ((cw_congr (by omega)).trans hu)))
        · -- GROUPREF
          refine no_bind (no_vGet (by omega) hs') (fun a ha => no_bind no_failIf (fun _ hf => ?_))
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          have hf := failIf_ok.1 hf
          exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.groupref (by omega) hk (by omega)))
        · -- GROUPREF_EXISTS
          refine no_bind (no_vGet (by omega) hs') (fun a ha => no_bind no_failIf (fun _ hga =>
            no_bind (no_vSkip (by omega) hs') (fun sk hsk => ?_)))
          obtain ⟨ha1, -, -, rfl⟩ := vGet_ok.1 ha
          have hga := failIf_ok.1 hga
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := vSkip_ok.1 hsk
          have hw2 := cw_lt hc (lo + 1 + 1)
          rw [uptr_eq (by omega)] at hs3
          have hsk1 : 1 ≤ cw c (lo + 1 + 1) := by
            apply Nat.le_of_not_lt; intro hz
            have := word32_neg (x := (cw c (lo + 1 + 1) : Int) - ((1 : Nat) : Int)) (by omega) (by omega)
            omega
          have e1 := w32 (x := (cw c (lo + 1 + 1) : Int) - ((1 : Nat) : Int)) (by omega) (by omega)
          have e1' := w32 (x := (cw c (lo + 1 + 1) : Int) - 1) (by omega) (by omega)
          have ew : cw c (lo + 2) = cw c (lo + 1 + 1) := cw_congr (by omega)
          refine no_bind (ihI _ _ (by omega) (by omega) (fun p e r => H p e (.gthen (by omega) hk (by omega)
            (by omega) (by omega) (r.cast2 (by omega) (by omega))))) (fun rc hrc => ?_)
          obtain ⟨hle, hseq⟩ := (sound hc hs f).2.1 _ _ _ hrc
          by_cases hr1 : rc = 1
          · subst hr1
            rw [ifp rfl]
            have e2 := w32 (x := (cw c (lo + 1 + 1) : Int) - 2) (by omega) (by omega)
            refine no_bind (no_vSkip (by omega) hs') (fun sk2 hsk2 => ?_)
            obtain ⟨t1, t0, t2, t3, rfl⟩ := (vSkip0_ok hc).1 hsk2
            have hw3 := cw_lt hc (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2)))
            have eq2 : cw c (lo + cw c (lo + 2)) = cw c (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2))) :=
              cw_congr (by omega)
            refine no_bind (ihI _ _ (by omega) (by omega) (fun p e r => H p e (.gelse hk (by omega) (by omega)
              (by omega) (hseq.cast2 (by omega) (by omega)) (by omega) (r.cast2 (by omega) (by omega)))))
              (fun rc2 hrc2 => no_bind no_failIf (fun _ hrc0 => ?_))
            obtain ⟨hle2, hseq2⟩ := (sound hc hs f).2.1 _ _ _ hrc2
            have hrc0 : rc2 = 0 := Decidable.of_not_not (failIf_ok.1 hrc0)
            subst hrc0
            have e3 := w32 (x := (cw c (lo + 1 + 1 + ↑(word32 (↑(cw c (lo + 1 + 1)) - 2))) : Int) - 1)
              (by omega) (by omega)
            exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.gexists1 hk (by omega) (by omega) (by omega)
              (hseq.cast2 (by omega) (by omega)) (by omega) (by omega) (hseq2.cast2 (by omega) (by omega))))
          · rw [ifn hr1]
            refine no_bind no_failIf (fun _ hrc0 => ?_)
            have hrc0 : rc = 0 := Decidable.of_not_not (failIf_ok.1 hrc0)
            subst hrc0
            exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.gexists0 hk (by omega) (by omega) (by omega)
              (hseq.cast2 (by omega) (by omega))))
        · -- ASSERT
          refine no_bind (no_vSkip (by omega) hs') (fun sk hsk => ?_)
          obtain ⟨hs1, hs0, hs2, hs3, rfl⟩ := (vSkip0_ok hc).1 hsk
          refine no_bind (no_vGet (by omega) hs') (fun a ha => ?_)
          obtain ⟨ha1, -, -, -⟩ := vGet_ok.1 ha
          refine no_bind (ihI _ _ (by omega) (by omega) (fun p e r => H p e (.assert (by omega) hk (by omega)
            (r.cast2 (by omega) (by omega))))) (fun rc hrc => no_bind no_failIf (fun _ hrc0 =>
            no_bind (no_vGet (by omega) hs') (fun o2 ho2 => no_bind no_failIf (fun _ hu => ?_))))
          obtain ⟨hle, hseq⟩ := (sound hc hs f).2.1 _ _ _ hrc
          have hrc0 : rc = 0 := Decidable.of_not_not (failIf_ok.1 hrc0)
          subst hrc0
          have e2 := w32 (x := (cw c (lo + 1) : Int) - 2) (by omega) (by omega)
          obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
          have hu := Decidable.of_not_not (failIf_ok.1 hu)
          exact ihL _ _ (by omega) hs' (go _ _ (by omega) (.assert hk (by omega) (by omega)
            (hseq.cast2 (by omega) (by omega)) ((cw_congr (by omega)).trans hu)))
        · -- JUMP
          exact no_bind no_failIf (fun _ _ => no_pure)
        · exact no_fail
      · rw [ifn hlt]; exact no_ok
    · rw [vInner]
      exact no_bind no_failIf (fun _ _ => ihL _ _ h0 hs' H)
    · rw [vBranch]
      refine no_bind (no_vSkip h0 hs') (fun sk hsk => ?_)
      obtain ⟨hq1, hq0, hq2, hq3, rfl⟩ := (vSkip0_ok hc).1 hsk
      split
      · exact no_bind no_failIf (fun _ _ => no_pure)
      · next hz =>
        refine no_bind (ihI _ _ (by omega) (by omega) (fun p e r => H p e (.body hq1 hz (by omega)
          (r.cast2 (by omega) (by omega))))) (fun rc hrc => no_bind no_failIf (fun _ hrc0 =>
          no_bind (no_vGet (by omega) hs') (fun o2 ho2 => no_bind no_failIf (fun _ hj =>
          no_bind (no_vSkip (by omega) hs') (fun s2 hs2' => ?_)))))
        obtain ⟨hle, hseq⟩ := (sound hc hs f).2.1 _ _ _ hrc
        have hrc0 : rc = 0 := Decidable.of_not_not (failIf_ok.1 hrc0)
        subst hrc0
        have hwq := cw_lt hc q
        have e3 := w32 (x := (cw c q : Int) - 3) (by omega) (by omega)
        obtain ⟨ho1, -, -, rfl⟩ := vGet_ok.1 ho2
        have hj := Decidable.of_not_not (failIf_ok.1 hj)
        obtain ⟨t1, t0, t2, t3, rfl⟩ := (vSkip0_ok hc).1 hs2'
        have ej : cw c (q + cw c q - 2) = cw c (q + 1 + ↑(word32 (↑(cw c q) - 3))) := cw_congr (by omega)
        have es : cw c (q + cw c q - 1) = cw c (q + 1 + ↑(word32 (↑(cw c q) - 3)) + 1) := cw_congr (by omega)
        cases t with
        | none =>
          exact ihB _ _ _ (by omega) hs' (fun p e r => H p e (.next (by omega) (by omega)
            (hseq.cast2 (by omega) (by omega)) (ej.trans hj) (by omega) (by omega) (.inl rfl)
            (r.cast2 (by omega) (by rw [es]; congr 1; omega))))
        | some t0 =>
          refine no_bind no_failIf (fun _ ht => ?_)
          have ht := Decidable.of_not_not (failIf_ok.1 ht)
          exact ihB _ _ _ (by omega) hs' (fun p e r => H p e (.next (by omega) (by omega)
            (hseq.cast2 (by omega) (by omega)) (ej.trans hj) (by omega) (by omega)
            (.inr (by rw [es, ← ht]; congr 1; omega)) (r.cast2 (by omega) (by rw [es, ← ht]; congr 1; omega))))

/-- The model's out-of-array outcome happens only when the walk reaches a `BadAt` op. -/
theorem vOuter_oob {c : Array Nat} {g : Int} (hc : ∀ x ∈ c, x < 2 ^ 32) (hs : c.size < 2 ^ 32)
    (h : vOuter c g = .error .oob) : OobReach c g := by
  refine Classical.byContradiction fun hno => ?_
  have hn : NO (vOuter c g) := by
    unfold vOuter
    refine no_bind no_failIf (fun _ h1 => ?_)
    have h1 := failIf_ok.1 h1
    refine no_bind (no_vRead (by omega) (by omega)) (fun last hl => no_bind no_failIf (fun _ h2 => ?_))
    obtain ⟨_, _, rfl⟩ := vRead_ok.1 hl
    have h2 := Decidable.of_not_not (failIf_ok.1 h2)
    exact (loop_reach (g := g.toNat) hc hs _).2.1 0 (c.size - 1) (by omega) (by omega)
      (fun p e r bad => hno ⟨by omega, by omega, by omega, h2, p, e, r, bad⟩)
  exact hn h

/-- `[IN 1, SUCCESS]`: the walk reaches the `IN`, its skip `1` passes `GET_SKIP`, and the model stops
at the read `code[skip-2]` outside the array, so `OobReach` is not empty. -/
theorem inOneCode_oob : vOuter #[13, 1, 1] 0 = .error .oob := by rfl

/-! ### `_validate`: the theorem -/

/-- What a validator `v` must do: accept exactly the code of the grammar `OuterOK`, and raise
`RuntimeError("invalid SRE code")` for every other code unless its walk reaches an op at which C
reads outside the array (`OobReach`: an `IN` with skip below `2` or an `INFO` prefix with skip
below `6` whose overlap table runs past the array, reached with every earlier check passing).
Hypotheses: every word is an `SRE_CODE` (`_sre.compile` raises `OverflowError` first otherwise,
`sre.c:1654-1666`), and the code has fewer than `2^32` words (a 16 GiB array; past it
`code[skip-2]` with `skip < 2` lands inside the array instead of outside). On `OobReach` code
nothing is claimed beyond the first conjunct (rejected code is not accepted): C's behaviour there
is undefined. -/
def ValidatorSpec (v : Array Nat → Int → Py Unit) : Prop :=
  ∀ (c : Array Nat) (g : Int), (∀ x ∈ c, x < 2 ^ 32) → c.size < 2 ^ 32 →
    (v c g = .ok () ↔ OuterOK c g) ∧
    (¬ OuterOK c g → ¬ OobReach c g → v c g = .error (.named "RuntimeError" "invalid SRE code"))

/-- `_validate` (with `_validate_outer`, `_validate_inner` and `_validate_charset`) meets
`ValidatorSpec`. The model's fuel never runs out (`vOuter_nf`) and its out-of-array outcome needs
`OobReach` (`vOuter_oob`). -/
def ValidateExact : Prop := ValidatorSpec validate

theorem validateExact_proven : ValidateExact := by
  intro c g hc hs
  have hnf := vOuter_nf (g := g) hc hs
  have hiff := vOuter_ok_iff (g := g) hc hs
  refine ⟨?_, fun hn hno => ?_⟩
  · rw [← hiff]; unfold validate
    cases hv : vOuter c g with
    | ok n => cases n <;> simp
    | error e => cases e <;> simp
  · unfold validate
    cases hv : vOuter c g with
    | ok n =>
      cases n with
      | zero => exact absurd (hiff.1 hv) hn
      | succ n => rfl
    | error e =>
      cases e with
      | fail => rfl
      | oob => exact absurd (vOuter_oob hc hs hv) hno
      | fuel => exact absurd hv hnf

/-! ### Wrong validators the specification rejects -/

theorem words_lit {l : List Nat} (h : ∀ x ∈ l, x < 2 ^ 32) : ∀ x ∈ l.toArray, x < 2 ^ 32 :=
  fun x hx => h x (by simpa using hx)

/-- A walk that starts at a `MARK` naming no mark stays there: C fails at the check `:1951-1953`. -/
theorem reach_mark {c : Array Nat} {g : Nat} {lo hi p e : Int} (r : Reach c g lo hi p e)
    (hk : opKind (cw c lo) = .mark) (hg : 2 * g ≤ cw c (lo + 1)) : p = lo ∧ e = hi := by
  cases r with
  | here _ => exact ⟨rfl, rfl⟩
  | after it _ => cases it <;> first | omega | simp_all
  | _ => simp_all

/-- Code that opens with `MARK n`, `n ≥ 2*groups`, is not `OobReach`, whatever follows. -/
theorem not_oobReach_mark {c : Array Nat} {g : Int} (hk : opKind (cw c 0) = .mark)
    (hg : 2 * g.toNat ≤ cw c 1) : ¬ OobReach c g := by
  rintro ⟨-, -, -, -, p, e, r, bad⟩
  obtain ⟨rfl, -⟩ := reach_mark r hk (by simpa using hg)
  rcases bad with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hk] at h <;> cases h

/-- `[MARK 0, SUCCESS]` with no groups: the mark is out of range. -/
def markCode : Array Nat := #[17, 0, 1]
/-- `[MARK 0, LITERAL 35, SUCCESS]` with no groups (a pattern ending in a literal `#` after a mark):
C fails at the `MARK` check before it reads anything else, although the words `35, 1` look like an
`IN_LOC_IGNORE` with skip `1` (the shape the earlier, position-blind predicate excluded). -/
def hashLitCode : Array Nat := #[17, 0, 16, 35, 1]
/-- `[IN 3, LITERAL 97, FAILURE, SUCCESS]`: the skip `3` is too short for the `LITERAL` item, and
`2 ≤ 3`, so nothing is read outside the array. -/
def inShortCode : Array Nat := #[13, 3, 16, 97, 0, 1]

theorem markCode_not_ok : ¬ OuterOK markCode 0 := fun h => by
  have := (vOuter_ok_iff (words_lit (by decide)) (by decide)).2 h
  exact absurd this (by intro e; rw [show vOuter #[17, 0, 1] 0 = .error .fail by rfl] at e; cases e)

theorem markCode_not_oob : ¬ OobReach markCode 0 := not_oobReach_mark (by decide) (by decide)

theorem hashLitCode_not_ok : ¬ OuterOK hashLitCode 0 := fun h => by
  have := (vOuter_ok_iff (words_lit (by decide)) (by decide)).2 h
  exact absurd this (by intro e; rw [show vOuter #[17, 0, 16, 35, 1] 0 = .error .fail by rfl] at e; cases e)

theorem hashLitCode_not_oob : ¬ OobReach hashLitCode 0 := not_oobReach_mark (by decide) (by decide)

/-- The words `35, 1` at position `3` are an `IN`-kind op with a skip below `2`. -/
theorem hashLitCode_shape : opKind (cw hashLitCode 3) = .in_ ∧ cw hashLitCode 4 < 2 := by decide

theorem inShortCode_not_ok : ¬ OuterOK inShortCode 0 := fun h => by
  have := (vOuter_ok_iff (words_lit (by decide)) (by decide)).2 h
  exact absurd this (by intro e; rw [show vOuter #[13, 3, 16, 97, 0, 1] 0 = .error .fail by rfl] at e; cases e)

theorem successCode_ok : OuterOK #[1] 0 :=
  (vOuter_ok_iff (words_lit (by decide)) (by decide)).1 (by rfl)

/-- Crashes (here: the undefined-behaviour marker) on any code with an `IN`-kind word followed by a
word below `2`, anywhere: the crashing validator the position-blind predicate let through. -/
def crashOnInShape (c : Array Nat) (g : Int) : Py Unit :=
  if (List.range c.size).any (fun i => opKind (c.getD i 0) = .in_ ∧ c.getD (i + 1) 2 < 2) then
    .error (.named "SegmentationFault" "")
  else validate c g

/-- Crashes on a `MARK` at the start that is `≥ 2*groups`. -/
def crashOnMark (c : Array Nat) (g : Int) : Py Unit :=
  if cw c 0 = OP_MARK ∧ 2 * g ≤ (cw c 1 : Int) then .error (.named "SegmentationFault" "") else validate c g

/-- Crashes on every code it rejects. -/
def crashOnInvalid (c : Array Nat) (g : Int) : Py Unit :=
  match validate c g with
  | .ok () => .ok ()
  | .error _ => .error (.named "SegmentationFault" "")

/-- Raises for the valid one-word code `[SUCCESS]`. -/
def raiseOnValid (c : Array Nat) (g : Int) : Py Unit :=
  if c.size = 1 then .error (.named "RuntimeError" "invalid SRE code") else validate c g

/-- Accepts any leading `IN` whose skip is at least `2`, without checking the set inside it. -/
def acceptShortIn (c : Array Nat) (g : Int) : Py Unit :=
  if opKind (cw c 0) = .in_ ∧ 2 ≤ cw c 1 then .ok () else validate c g

theorem crashOnInShape_rejected : ¬ ValidatorSpec crashOnInShape := fun h => by
  have := (h hashLitCode 0 (words_lit (by decide)) (by decide)).2 hashLitCode_not_ok hashLitCode_not_oob
  revert this; decide +kernel

theorem crashOnMark_rejected : ¬ ValidatorSpec crashOnMark := fun h => by
  have := (h markCode 0 (words_lit (by decide)) (by decide)).2 markCode_not_ok markCode_not_oob
  revert this; decide +kernel

theorem crashOnInvalid_rejected : ¬ ValidatorSpec crashOnInvalid := fun h => by
  have := (h markCode 0 (words_lit (by decide)) (by decide)).2 markCode_not_ok markCode_not_oob
  revert this; decide +kernel

theorem raiseOnValid_rejected : ¬ ValidatorSpec raiseOnValid := fun h => by
  have := (h #[1] 0 (words_lit (by decide)) (by decide)).1.2 successCode_ok
  revert this; decide +kernel

theorem acceptShortIn_rejected : ¬ ValidatorSpec acceptShortIn := fun h =>
  inShortCode_not_ok ((h inShortCode 0 (words_lit (by decide)) (by decide)).1.1 (by decide +kernel))

/-! ### Refuted: `BIGCHARSET` blocks inside the set -/

/-- Every `BIGCHARSET` that `_validate_charset` accepts is followed, after its 64-word table, by the
`arg` blocks of 8 words its table entries point to (`sre.c:1880` "Make sure that each byte points to
a valid block"; the engine reads block `b` at `set[b*8 ..]` and then skips `count * 8` words,
`Modules/_sre/sre_lib.h:151-167`). False: `offset = arg * (256/SRE_CODE_BITS)` (`sre.c:1886`) is
stored in an `SRE_CODE`, so `arg = 2^29` gives `offset = 0`. -/
def BigcharsetFits : Prop := ∀ (c : Array Nat) (f : Nat) (lo hi : Int),
  vCharset c f lo hi = .ok () → lo < hi → csKind (cw c lo) = .bigcharset →
    lo + 66 + 8 * (cw c (lo + 1) : Int) ≤ hi

/-- `[BIGCHARSET, 2**29]` and a table of 64 zero words: no block follows. -/
def bigWrapSet : Array Nat := ⟨10 :: 536870912 :: List.replicate 64 0⟩

set_option maxRecDepth 100000 in
theorem bigWrapSet_accepted : vCharset bigWrapSet 2 0 66 = .ok () := by rfl

theorem bigcharsetFits_refuted : ¬ BigcharsetFits := by
  intro h
  have := h bigWrapSet 2 0 66 bigWrapSet_accepted (by omega) (by decide)
  have e : cw bigWrapSet 1 = 536870912 := by decide
  rw [show (0 : Int) + 1 = 1 by rfl, e] at this
  omega

/-- The same set inside a whole pattern, `[IN, 68, BIGCHARSET, 2**29, 0 * 64, FAILURE, SUCCESS]`
(the reproducer of `bugs/textlibs-re-bigcharset-count-wrap.yaml`): `_sre.compile` accepts it, while
with a block count of 1 (one block of 8 words promised, none present) it raises. -/
def bigWrapCode (n : Nat) : Array Nat := ⟨13 :: 68 :: 10 :: n :: List.replicate 64 0 ++ [0, 1]⟩

theorem bigWrapCode_accepted : validate (bigWrapCode 536870912) 0 = .ok () := by decide +kernel
theorem bigWrapCode_one_rejected :
    validate (bigWrapCode 1) 0 = .error (.named "RuntimeError" "invalid SRE code") := by decide +kernel

end PyLean.TextLibs.Re.Validate
