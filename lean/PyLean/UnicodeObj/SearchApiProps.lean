import PyLean.UnicodeObj.SearchApi
import PyLean.UnicodeObj.ObjectKinds

/-!
Whole-body properties of the search functions of `SearchApi`: for every pair of strings, every
`start` and `end` and every allocation outcome, the kind dispatch (the `kind1 < kind2` early exit,
`findchar` and its casts, `unicode_askind`, the `asciilib`/`ucs1lib`/`ucs2lib`/`ucs4lib` choice)
gives exactly the kind-free answer: the first (last) occurrence of the needle inside the
`ADJUST_INDICES` window, or the number of non-overlapping occurrences there. The only other outcome
is the `MemoryError` of `unicode_askind`, exactly when the needle is narrower than the haystack,
reaches the allocation and `PyMem_New` fails.
-/

namespace PyLean.UnicodeObj.SrchApi

open PyLean PyLean.UnicodeObj
open PyLean.StrSearch (adjustIndices window stringlibFind stringlibRFind stringlibCount findL
  rfindL optOff optIdx Occ countAll)

/-! ## Kind lemmas -/

theorem units_id {w : Nat} {b : List Nat} (h : ∀ x ∈ b, x < 2 ^ (8 * w)) : units w b = b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [units, List.map_cons, rd] at ih ⊢
    rw [Nat.mod_eq_of_lt (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]

theorem maxCharOf_lt_iff (s : Str) (n : Nat) (hn : 0 < n) : maxCharOf s < n ↔ ∀ x ∈ s, x < n := by
  constructor
  · intro h x hx
    have := (le_foldl_max s 0).2 x hx
    unfold maxCharOf at h
    omega
  · intro h
    have := foldl_max_le s 0 (n - 1) (Nat.zero_le _) (fun c hc => by have := h c hc; omega)
    unfold maxCharOf
    omega

/-- A string whose characters all fit `w`-byte units has a kind of at most `w` bytes. -/
theorem kindWidth_le_of_fit {s : Str} {w : Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (h : ∀ x ∈ s, x < 2 ^ (8 * w)) : kindWidth s ≤ w := by
  rcases hw with rfl | rfl | rfl
  · have : maxCharOf s < 256 := (maxCharOf_lt_iff s 256 (by decide)).2 (fun x hx => h x hx)
    unfold kindWidth canonicalKind kindOfMax
    by_cases a : maxCharOf s < 128
    · simp [a, Kind.width]
    · simp [a, this, Kind.width]
  · have : maxCharOf s < 65536 := (maxCharOf_lt_iff s 65536 (by decide)).2 (fun x hx => h x hx)
    unfold kindWidth canonicalKind kindOfMax
    by_cases a : maxCharOf s < 128
    · simp [a, Kind.width]
    · by_cases b : maxCharOf s < 256
      · simp [a, b, Kind.width]
      · simp [a, b, this, Kind.width]
  · rcases kindWidth_cases s with h' | h' | h' <;> omega

theorem kindWidth_nil : kindWidth [] = 1 := by decide

theorem pow_kind_mono {k1 k2 : Nat} (h : k2 ≤ k1) : 2 ^ (8 * k2) ≤ 2 ^ (8 * k1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem window_fit {s : Str} (hs : Str.Valid s) (a n : Int) :
    ∀ x ∈ window s a n, x < 2 ^ (8 * kindWidth s) :=
  fun x hx => mem_lt_kindWidth hs (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- A needle of a wider kind than the haystack occurs nowhere in it. -/
theorem no_occ_wider {s1 s2 : Str} (h1 : Str.Valid s1) (h2 : Str.Valid s2)
    (hk : kindWidth s1 < kindWidth s2) (a n : Int) (j : Nat) : ¬ Occ (window s1 a n) s2 j := by
  intro ho
  have := kindWidth_le_of_fit (kindWidth_cases s1)
    (fun x hx => window_fit h1 a n x (ho.mem hx))
  omega

theorem findL_single (c : Nat) (w : List Nat) : w.findIdx? (· == c) = findL [c] w := by
  induction w with
  | nil => simp [findL, List.isPrefixOf]
  | cons x xs ih =>
    rw [List.findIdx?_cons, findL, ← ih]
    by_cases h : x = c
    · subst h; simp [List.isPrefixOf]
    · have h' : ¬ c = x := fun e => h e.symm
      simp [List.isPrefixOf, h, h']

theorem findUnit_eq (w : List Nat) (c : Nat) : findUnit w c = optIdx (findL [c] w) := by
  unfold findUnit
  rw [findL_single]
  cases findL [c] w <;> rfl

theorem rfindUnit_eq (w : List Nat) (c : Nat) : rfindUnit w c = optIdx (rfindL [c] w) := by
  unfold rfindUnit
  rw [findL_single, StrSearch.rfindL_reverse]
  have hr : ([c] : List Nat).reverse = [c] := rfl
  rw [hr]
  cases hf : findL [c] w.reverse with
  | none => rfl
  | some i =>
    have := StrSearch.findL_le hf
    simp only [List.length_reverse, List.length_singleton] at this
    simp only [Option.map_some, optIdx, List.length_singleton]
    omega

theorem sliceLib_w (s1 s2 : Str) : (sliceLib s1 s2).w = kindWidth s1 := by
  unfold sliceLib
  rcases kindWidth_cases s1 with h | h | h <;> simp only [h, ↓reduceIte] <;> try rfl
  split <;> rfl

theorem countLib_w (s : Str) : (countLib s).w = kindWidth s := by
  unfold countLib
  rcases kindWidth_cases s with h | h | h <;> simp only [h, ↓reduceIte] <;> rfl

/-! ## `any_find_slice` -/

/-- The kind-free answer: with `(a, b)` the `ADJUST_INDICES` of `start`, `end` over `len(s1)`,
-1 when the window `s1[a:b]` is shorter than `s2`, otherwise the first (`direction > 0`) or last
occurrence of `s2` in it, counted from the start of `s1`, or -1. -/
def findSpec (s1 s2 : Str) (start «end» direction : Int) : Int :=
  let a := (adjustIndices start «end» s1.length).1
  let b := (adjustIndices start «end» s1.length).2
  if b - a < s2.length then -1
  else optOff a ((if direction > 0 then findL else rfindL) s2 (window s1 a (b - a)))

/-- `any_find_slice` reaches `unicode_askind`: the needle is of a narrower kind, is not one
character, and fits the window. -/
def findWidens (s1 s2 : Str) (start «end» : Int) : Bool :=
  decide (kindWidth s2 < kindWidth s1) && decide (s2.length ≠ 1) &&
    decide ((s2.length : Int) ≤ (adjustIndices start «end» s1.length).2 -
      (adjustIndices start «end» s1.length).1)

/-- `any_find_slice(s1, s2, start, end, direction)`, its whole body, for every pair of strings,
every `start`, `end` and `direction`, and both outcomes of `PyMem_New`: the result is `findSpec`,
which does not mention kinds, unless the allocation of the widened needle fails, which raises
`MemoryError` (the -2 return). So the `kind1 < kind2` early exit, the one-character `findchar`
path with its `(Py_UCS1) ch != ch` casts and the `asciilib`/`ucs1lib`/`ucs2lib`/`ucs4lib`
dispatch never change a result. Type invariants: `Str.Valid` (every character a code point).

Wrong functions this rejects (each disagrees with 3.15.2 on the input given): dropping the
early exit and reading the needle through the haystack's units (`'A'.find('\u0141')` would be 0,
CPython gives -1); always reading through `ucs1lib` (`'\u0141\u0142'.find('AB')` would be 0,
CPython gives -1); clamping a negative `end` to 0 instead of adding `len`
(`'abc'.find('b', 0, -1)` is 1); returning `start` for an empty needle when `start > len`
(`'abc'.find('', 5)` is -1); `rfind` of the empty needle answering `start`
(`'abc'.rfind('', 1)` is 3). -/
def AnyFindSliceExact : Prop :=
  ∀ (s1 s2 : Str) (start «end» direction : Int) (alloc : Bool), Str.Valid s1 → Str.Valid s2 →
    anyFindSlice s1 s2 start «end» direction alloc =
      if alloc = false ∧ findWidens s1 s2 start «end» = true then .error memErr
      else .ok (findSpec s1 s2 start «end» direction)

theorem anyFindSliceExact_proven : AnyFindSliceExact := by
  intro s1 s2 st en dir alloc h1 h2
  have ha := StrSearch.adjust_fst_nonneg st en s1.length
  have hb := StrSearch.adjust_snd_le st en s1.length (by omega)
  unfold anyFindSlice findSpec findWidens
  generalize adjustIndices st en s1.length = ab at *
  obtain ⟨a, b⟩ := ab
  simp only at ha hb ⊢
  by_cases hk : kindWidth s1 < kindWidth s2
  · rw [if_pos hk]
    have hnw : ¬ kindWidth s2 < kindWidth s1 := by omega
    have hnone : ∀ (f : List Nat → List Nat → Option Nat), (f = findL ∨ f = rfindL) →
        f s2 (window s1 a (b - a)) = none := by
      intro f hf
      rcases hf with rfl | rfl
      · exact StrSearch.findL_eq_none.2 (no_occ_wider h1 h2 hk a (b - a))
      · exact StrSearch.rfindL_eq_none.2 (no_occ_wider h1 h2 hk a (b - a))
    have hf : (if dir > 0 then findL else rfindL) s2 (window s1 a (b - a)) = none := by
      split
      · exact hnone _ (Or.inl rfl)
      · exact hnone _ (Or.inr rfl)
    simp only [hnw, decide_false, Bool.false_and, Bool.false_eq_true, and_false, ↓reduceIte, hf,
      optOff, ite_self]
  · rw [if_neg hk]
    have hk' : kindWidth s2 ≤ kindWidth s1 := by omega
    by_cases hlt : b - a < s2.length
    · have : ¬ ((s2.length : Int) ≤ b - a) := by omega
      simp [hlt, this]
    · simp only [hlt, ↓reduceIte]
      have hwl : (window s1 a (b - a)).length = (b - a).toNat :=
        StrSearch.length_window ha (by omega) (by omega)
      have hfit2 : ∀ x ∈ s2, x < 2 ^ (8 * kindWidth s1) :=
        fun x hx => Nat.lt_of_lt_of_le (mem_lt_kindWidth h2 hx) (pow_kind_mono hk')
      by_cases h1l : s2.length = 1
      · rw [if_pos h1l]
        obtain ⟨c, rfl⟩ : ∃ c, s2 = [c] := by
          match s2, h1l with
          | [c], _ => exact ⟨c, rfl⟩
        have hc : c < 2 ^ 32 := by
          have := h2 c (by simp); unfold maxUnicode at this; omega
        have hne : ¬ ([c] : List Nat).length ≠ 1 := by simp
        simp only [List.getD_cons_zero, hne, decide_false, Bool.and_false, Bool.false_eq_true,
          and_false, ↓reduceIte]
        rw [findchar_exact _ _ _ _ (kindWidth_cases s1) (window_fit h1 a (b - a)) hc]
        congr 1
        by_cases hd : dir > 0
        · simp only [hd, ↓reduceIte, findUnit_eq]
          cases findL [c] (window s1 a (b - a)) <;> simp [optIdx, optOff] <;> omega
        · simp only [hd, ↓reduceIte, rfindUnit_eq]
          cases rfindL [c] (window s1 a (b - a)) <;> simp [optIdx, optOff] <;> omega
      · rw [if_neg h1l]
        have hle : s2.length ≤ (window s1 a (b - a)).length := by rw [hwl]; omega
        have hcore : ∀ buf2, buf2 = s2 →
            (if dir > 0 then libFindSlice (sliceLib s1 s2) s1 buf2 a b
              else libRFindSlice (sliceLib s1 s2) s1 buf2 a b) =
            optOff a ((if dir > 0 then findL else rfindL) s2 (window s1 a (b - a))) := by
          intro buf2 hbuf
          subst hbuf
          unfold libFindSlice libRFindSlice libFind libRFind
          rw [sliceLib_w, units_id (window_fit h1 a (b - a)), units_id hfit2]
          by_cases hd : dir > 0
          · simp only [hd, ↓reduceIte]; exact StrSearch.stringlibFind_eq hle a
          · simp only [hd, ↓reduceIte]; exact StrSearch.stringlibRFind_eq hle a
        have hlen2 : ((s2.length : Int) ≤ b - a) := by omega
        by_cases hkk : kindWidth s2 ≠ kindWidth s1
        · have hlt2 : kindWidth s2 < kindWidth s1 := by omega
          rw [if_pos hkk]
          cases alloc
          · simp [askind, hlt2, h1l, hlen2, bind, Except.bind]
          · simp only [askind, ↓reduceIte, bind, Except.bind, pure, Except.pure,
              Bool.true_eq_false, false_and]
            split <;> rename_i hd
            · have := hcore s2 rfl; simp only [hd, ↓reduceIte] at this; rw [this]
            · have := hcore s2 rfl; simp only [hd, ↓reduceIte] at this; rw [this]
        · have heq : kindWidth s2 = kindWidth s1 := by omega
          have hnlt : ¬ kindWidth s2 < kindWidth s1 := by omega
          simp only [hkk, ↓reduceIte, hnlt, decide_false, Bool.false_and, Bool.false_eq_true,
            and_false, pure, Except.pure, bind, Except.bind]
          split <;> rename_i hd
          · have := hcore s2 rfl; simp only [hd, ↓reduceIte] at this; rw [this]
          · have := hcore s2 rfl; simp only [hd, ↓reduceIte] at this; rw [this]

/-! ## `unicode_find_impl`, `unicode_rfind_impl`, `unicode_index_impl`, `unicode_rindex_impl` -/

theorem optOff_ge {a : Int} (ha : 0 ≤ a) (o : Option Nat) : -1 ≤ optOff a o := by
  cases o <;> simp [optOff] <;> omega

theorem findSpec_ge (s1 s2 : Str) (st en dir : Int) : -1 ≤ findSpec s1 s2 st en dir := by
  have ha := StrSearch.adjust_fst_nonneg st en s1.length
  unfold findSpec
  generalize adjustIndices st en s1.length = ab at *
  obtain ⟨a, b⟩ := ab
  dsimp only at ha ⊢
  by_cases h : b - a < s2.length
  · rw [if_pos h]; omega
  · rw [if_neg h]; exact optOff_ge ha _

/-- The four method bodies, for every pair of strings, every `start` and `end` (the `Py_ssize_t`
values the clinic wrapper passes) and both outcomes of `PyMem_New`: `find` (`direction = 1`) and
`rfind` (`-1`) return `findSpec`, `index` and `rindex` return it unless it is -1, which raises
`ValueError("substring not found")`; all four raise `MemoryError` exactly when `any_find_slice`
fails to widen the needle. Type invariants: `Str.Valid`.

Wrong functions this rejects on 3.15.2: `index` raising whenever the result is not positive
(`'ab'.index('a')` is 0), `rfind` searching forward (`'abab'.rfind('ab')` is 2, not 0), `index`
with the message "subsection not found" of `bytes.index` (`'a'.index('b')`), `find` raising
like `index` (`'a'.find('b')` is -1), `index` of a wider needle succeeding through truncated
units (`'A'.index('\u0141')` raises). The `MemoryError` outcome is not reachable from the
difftest. -/
def FindImplExact : Prop :=
  ∀ (s sub : Str) (start «end» : Int) (alloc : Bool), Str.Valid s → Str.Valid sub →
    (∀ d : Int, d = 1 ∨ d = -1 →
      findImpl s sub start «end» d alloc =
        (if alloc = false ∧ findWidens s sub start «end» = true then .error memErr
         else .ok (findSpec s sub start «end» d)) ∧
      indexImpl s sub start «end» d alloc =
        (if alloc = false ∧ findWidens s sub start «end» = true then .error memErr
         else if findSpec s sub start «end» d = -1 then .error (.valueError "substring not found")
         else .ok (findSpec s sub start «end» d)))

theorem findImplExact_proven : FindImplExact := by
  intro s sub st en alloc hs hsub d _
  have hx := anyFindSliceExact_proven s sub st en d alloc hs hsub
  have hge := findSpec_ge s sub st en d
  unfold findImpl indexImpl
  rw [hx]
  constructor
  · split
    · rfl
    · simp only [bind, Except.bind, pure, Except.pure]
      split
      · congr 1; omega
      · rfl
  · split
    · rfl
    · simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## `unicode_count_impl` -/

theorem fastsearch_count {w p : List Nat} (h : p.length ≤ w.length) (hp : p.length ≠ 0) (m : Int)
    (hm : m ≠ 0) : StrSearch.fastsearch w p m .count = min (countAll p w : Int) m := by
  unfold StrSearch.fastsearch
  rw [if_neg (by intro h'; rcases h' with h' | ⟨_, h'⟩ <;> omega), if_neg hp]

/-- The kind-free count: 0 when the window is shorter than the needle; for the empty needle
`b - a + 1` (one more than the window's length), capped at `PY_SSIZE_T_MAX`; otherwise the number
of non-overlapping left-to-right occurrences in the window. -/
def countSpec (s sub : Str) (start «end» : Int) : Int :=
  let a := (adjustIndices start «end» s.length).1
  let b := (adjustIndices start «end» s.length).2
  if b - a < sub.length then 0
  else if sub = [] then min (b - a + 1) ssizeMax
  else min (countAll sub (window s a (b - a))) ssizeMax

/-- `unicode_count_impl` reaches `unicode_askind`: a narrower needle that fits the window (the
empty needle too, whose kind is ASCII). -/
def countWidens (s sub : Str) (start «end» : Int) : Bool :=
  decide (kindWidth sub < kindWidth s) &&
    decide ((sub.length : Int) ≤ (adjustIndices start «end» s.length).2 -
      (adjustIndices start «end» s.length).1)

/-- `unicode_count_impl`, its whole body, for every pair of strings, every `start` and `end`
and both outcomes of `PyMem_New`: `countSpec`, or `MemoryError` (the `onError` path) exactly when
the widening allocation fails. Type invariants: `Str.Valid`.

Wrong functions this rejects on 3.15.2: counting overlapping matches (`'aaa'.count('aa')` is 1),
returning `b - a` for the empty needle (`'abc'.count('')` is 4), 1 for the empty needle past
the end (`'abc'.count('', 5)` is 0), counting a wider needle through the haystack's units
(`'A'.count('\u0141')` is 0), dropping the `start` offset (`'abab'.count('ab', 1)` is 1). -/
def CountImplExact : Prop :=
  ∀ (s sub : Str) (start «end» : Int) (alloc : Bool), Str.Valid s → Str.Valid sub →
    countImpl s sub start «end» alloc =
      if alloc = false ∧ countWidens s sub start «end» = true then .error memErr
      else .ok (countSpec s sub start «end»)

theorem countImplExact_proven : CountImplExact := by
  intro s sub st en alloc hs hsub
  have ha := StrSearch.adjust_fst_nonneg st en s.length
  have hb := StrSearch.adjust_snd_le st en s.length (by omega)
  unfold countImpl countSpec countWidens
  generalize adjustIndices st en s.length = ab at *
  obtain ⟨a, b⟩ := ab
  simp only at ha hb ⊢
  by_cases hk : kindWidth s < kindWidth sub
  · rw [if_pos hk]
    have hnw : ¬ kindWidth sub < kindWidth s := by omega
    have hne : sub ≠ [] := by rintro rfl; rw [kindWidth_nil] at hk; have := kindWidth_cases s; omega
    have h0 : countAll sub (window s a (b - a)) = 0 :=
      StrSearch.countAll_none (StrSearch.findL_eq_none.2 (no_occ_wider hs hsub hk a (b - a)))
    have hm0 : min ((0 : Nat) : Int) ssizeMax = 0 := by unfold ssizeMax; omega
    simp only [hnw, decide_false, Bool.false_and, Bool.false_eq_true, and_false, ↓reduceIte, hne,
      h0, hm0]
    split <;> rfl
  · rw [if_neg hk]
    have hk' : kindWidth sub ≤ kindWidth s := by omega
    by_cases hlt : b - a < sub.length
    · have : ¬ ((sub.length : Int) ≤ b - a) := by omega
      simp [hlt, this]
    · simp only [hlt, ↓reduceIte]
      have hwl : (window s a (b - a)).length = (b - a).toNat :=
        StrSearch.length_window ha (by omega) (by omega)
      have hfit2 : ∀ x ∈ sub, x < 2 ^ (8 * kindWidth s) :=
        fun x hx => Nat.lt_of_lt_of_le (mem_lt_kindWidth hsub hx) (pow_kind_mono hk')
      have hcore : libCount (countLib s) (window s a (b - a)) (b - a) sub ssizeMax =
          (if sub = [] then min (b - a + 1) ssizeMax
           else min (countAll sub (window s a (b - a))) ssizeMax) := by
        unfold libCount
        rw [countLib_w, units_id (window_fit hs a (b - a)), units_id hfit2]
        unfold stringlibCount
        rw [if_neg (by omega)]
        by_cases he : sub = []
        · subst he
          simp only [List.length_nil, ↓reduceIte]
          split <;> omega
        · have hl0 : sub.length ≠ 0 := by simpa using he
          have hle : sub.length ≤ (window s a (b - a)).length := by rw [hwl]; omega
          simp only [hl0, ↓reduceIte, he]
          rw [fastsearch_count hle hl0 _ (by unfold ssizeMax; omega)]
          have hsm : ssizeMax = 9223372036854775807 := rfl
          split <;> omega
      have hlen2 : ((sub.length : Int) ≤ b - a) := by omega
      by_cases hkk : kindWidth sub ≠ kindWidth s
      · have hlt2 : kindWidth sub < kindWidth s := by omega
        rw [if_pos hkk]
        cases alloc
        · simp [askind, hlt2, hlen2, bind, Except.bind]
        · simp only [askind, ↓reduceIte, bind, Except.bind, pure, Except.pure,
            Bool.true_eq_false, false_and, hcore]
      · have hnlt : ¬ kindWidth sub < kindWidth s := by omega
        simp only [hkk, ↓reduceIte, hnlt, decide_false, Bool.false_and, Bool.false_eq_true,
          and_false, pure, Except.pure, bind, Except.bind, hcore]

/-! ## `PyUnicode_Find` and `PyUnicode_Count` -/

/-- The `TypeError` of `_PyUnicode_EnsureUnicode`, Include/internal/pycore_unicodeobject.h:96-105:
"must be str, not %T", the fully qualified name (`Arg.fqName`, `TpN.full`), uncut. -/
def mustBeStrBy (N : Arg → String) (a : Arg) : PyExc := .typeError s!"must be str, not {N a}"

def mustBeStr : Arg → PyExc := mustBeStrBy Arg.fqName

/-- `PyUnicode_Find(str, substr, start, end, direction)`, its whole body, for every pair of
arguments: a first argument that is not a `str` raises `TypeError("must be str, not T")` (the
-2 return) whatever the second is; then the same for the second; for two strings the result is
that of `any_find_slice` (`AnyFindSliceExact`): `findSpec`, or `MemoryError`. Type invariants:
`Str.Valid`.

Wrong functions this rejects on 3.15.2 (through `_testlimitedcapi.unicode_find`): checking
`substr` first (`PyUnicode_Find(1.5, 2, ...)` names `float`, not `int`), returning -1 for a type
error (it is -2 with `TypeError` set: the test module raises), treating `direction = 0` as
forward (`PyUnicode_Find('abab', 'ab', 0, 4, 0)` is 2: `direction > 0` is the test). -/
def PyUnicodeFindExactBy (N : Arg → String) : Prop :=
  ∀ (str substr : Arg) (start «end» direction : Int) (alloc : Bool),
    ((∀ t, str ≠ .str t) →
      pyUnicodeFind str substr start «end» direction alloc = .error (mustBeStrBy N str)) ∧
    (∀ s, (∀ t, substr ≠ .str t) →
      pyUnicodeFind (.str s) substr start «end» direction alloc = .error (mustBeStrBy N substr)) ∧
    (∀ s sub, Str.Valid s → Str.Valid sub →
      pyUnicodeFind (.str s) (.str sub) start «end» direction alloc =
        if alloc = false ∧ findWidens s sub start «end» = true then .error memErr
        else .ok (findSpec s sub start «end» direction))

/-- `PyUnicodeFindExactBy` with `%T` (`mustBeStr`), as CPython 3.15.2 names the type. -/
def PyUnicodeFindExact : Prop := PyUnicodeFindExactBy Arg.fqName

theorem pyUnicodeFindExact_proven : PyUnicodeFindExact := by
  intro str substr st en dir alloc
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases str with
    | str t => exact absurd rfl (h t)
    | _ => rfl
  · intro s h
    cases substr with
    | str t => exact absurd rfl (h t)
    | _ => rfl
  · intro s sub hs hsub
    exact anyFindSliceExact_proven s sub st en dir alloc hs hsub

/-- `PyUnicode_Count(str, substr, start, end)`, its whole body, for every pair of arguments: the
`TypeError("must be str, not T")` of the first argument, then of the second, then
`unicode_count_impl` (`CountImplExact`). Type invariants: `Str.Valid`.

Wrong functions this rejects on 3.15.2: checking `substr` first (`PyUnicode_Count(1.5, b'')`
names `float`), reporting a missing needle as -1 (`PyUnicode_Count('ab', 'c', 0, 2)` is 0),
counting the empty needle once (`PyUnicode_Count('ab', '', 0, 2)` is 3). -/
def PyUnicodeCountExactBy (N : Arg → String) : Prop :=
  ∀ (str substr : Arg) (start «end» : Int) (alloc : Bool),
    ((∀ t, str ≠ .str t) →
      pyUnicodeCount str substr start «end» alloc = .error (mustBeStrBy N str)) ∧
    (∀ s, (∀ t, substr ≠ .str t) →
      pyUnicodeCount (.str s) substr start «end» alloc = .error (mustBeStrBy N substr)) ∧
    (∀ s sub, Str.Valid s → Str.Valid sub →
      pyUnicodeCount (.str s) (.str sub) start «end» alloc =
        if alloc = false ∧ countWidens s sub start «end» = true then .error memErr
        else .ok (countSpec s sub start «end»))

/-- `PyUnicodeCountExactBy` with `%T` (`mustBeStr`), as CPython 3.15.2 names the type. -/
def PyUnicodeCountExact : Prop := PyUnicodeCountExactBy Arg.fqName

theorem pyUnicodeCountExact_proven : PyUnicodeCountExact := by
  intro str substr st en alloc
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases str with
    | str t => exact absurd rfl (h t)
    | _ => rfl
  · intro s h
    cases substr with
    | str t => exact absurd rfl (h t)
    | _ => rfl
  · intro s sub hs hsub
    exact countImplExact_proven s sub st en alloc hs hsub

/-! ## `anylib_find` and `anylib_count` -/

/-- `anylib_find` and `anylib_count`, their whole bodies, for every kind their callers pass (1, 2
or 4: `PyUnicode_KIND` of a string, `replace`'s `rkind`) and all buffers of that kind (every unit
fits: the type invariant of a buffer of that kind, the string's own data or one widened by
`unicode_askind`), and every ASCII flag: the result is the kind-free `STRINGLIB(find)` /
`STRINGLIB(count)` over the values, so neither the `asciilib`/`ucs1lib` choice nor the width
changes it. A kind other than 1, 2, 4 is `Py_UNREACHABLE()` (`none`).

Wrong functions this rejects (reached through `str.replace`, which calls both): dispatching every
kind to `ucs1lib` (`'\u0141'.replace('A', 'x')` would replace the truncated unit), asking
`asciilib` for a Latin-1 haystack with an ASCII needle (equal here: the flag pair is checked),
`anylib_count` not capping at `maxcount` (`'aaa'.replace('a', 'b', 2)` is `'bba'`). -/
def AnylibExact : Prop :=
  ∀ (kind : Nat) (a1 a2 : Bool) (buf1 buf2 : List Nat) (offset maxcount : Int),
    (kind = 1 ∨ kind = 2 ∨ kind = 4) →
    (∀ x ∈ buf1, x < 2 ^ (8 * kind)) → (∀ x ∈ buf2, x < 2 ^ (8 * kind)) →
      anylibFind kind a1 buf1 a2 buf2 offset = some (stringlibFind buf1 buf2 offset) ∧
      anylibCount kind buf1 buf2 maxcount = some (stringlibCount buf1 buf1.length buf2 maxcount)

theorem anylibExact_proven : AnylibExact := by
  intro kind a1 a2 b1 b2 off mc hk h1 h2
  rcases hk with rfl | rfl | rfl
  · simp only [anylibFind, anylibCount, libFind, libCount, Lib.w, units_id h1, units_id h2]
    split <;> simp
  · simp [anylibFind, anylibCount, libFind, libCount, Lib.w, units_id h1, units_id h2]
  · simp [anylibFind, anylibCount, libFind, libCount, Lib.w, units_id h1, units_id h2]

end PyLean.UnicodeObj.SrchApi
