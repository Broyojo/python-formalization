import PyLean.Pickle.DecColl

/-!
The memo opcodes `BINGET`, `LONG_BINGET`, `MEMOIZE` (`_Unpickler_MemoGet`,
`_Unpickler_MemoPut`, `Modules/_pickle.c:1663-1736`, :6570-6609, :6775-6784;
`Lib/pickle.py:1759-1774`, :1798-1800) and `ADDITEMS` (:6927-6978; :1843-1851),
in step from related states.
-/

namespace PyLean.Pickle

open PyLean

theorem lookup_cast (l : List (Nat × DV)) (i : Nat) :
    (l.map (fun kv => ((kv.1 : Int), kv.2))).lookup (i : Int) = l.lookup i := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨k, v⟩ := kv
    simp only [List.map, List.lookup]
    by_cases hk : i = k
    · subst hk; simp
    · have h1 : ((i : Int) == (k : Int)) = false := by simp; omega
      have h2 : (i == k) = false := by simp; omega
      rw [h1, h2]; exact ih

theorem lookup_none_big {l : List (Nat × DV)} {n i : Nat} (h : ∀ kv ∈ l, kv.1 < n) (hi : n ≤ i) :
    l.lookup i = none := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    obtain ⟨k, v⟩ := kv
    have hk := h (k, v) (by simp)
    simp only [List.lookup]
    have : (i == k) = false := by simp at hk ⊢; omega
    rw [this]
    exact ih (fun kv hm => h kv (by simp [hm]))

theorem memo_sel {p : PySt} {c : CSt} (h : DR p c) (i : Nat) :
    (if i < c.memoSize then c.memo.lookup i else none) = c.memo.lookup i := by
  split
  · rfl
  · exact (lookup_none_big h.memoKeys (by omega)).symm

theorem pyMemo_lookup {p : PySt} {c : CSt} (h : DR p c) (i : Nat) :
    p.memo.lookup (i : Int) = c.memo.lookup i := by
  rw [h.memo, lookup_cast]

theorem sim_memoGet (i : Nat) (shown : Int) : HSim (discard (memoGetPy i)) (cMemoGetD i shown) := by
  intro p c h
  rw [pyRun_discard]
  unfold memoGetPy cMemoGetD
  rw [pyRun_get_bind, cRun_get_bind, memo_sel h, pyMemo_lookup h]
  cases hl : c.memo.lookup i with
  | some v =>
    have := sim_push v p c h
    rw [pyRun_bind] at *
    revert this
    cases (push v).run p with
    | ok r => intro hh; exact hh
    | error e => intro hh; exact hh
  | none =>
    have hd : c.memoDict.lookup i = none := by rw [h.memoDict]; rfl
    simp only [hd]
    exact dout_cerr ⟨_, rfl⟩ ⟨_, rfl⟩

theorem sim_binget : HSim pyLoadBinget cLoadBinget := by
  unfold pyLoadBinget cLoadBinget
  refine MSim.bind sim_read1 (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, _⟩ := hab
  exact sim_memoGet _ _

theorem sim_longBinget : HSim pyLoadLongBinget cLoadLongBinget := by
  unfold pyLoadLongBinget cLoadLongBinget
  refine MSim.bind (sim_unpack 4) (fun a b hab => ?_) (fun _ => by keeps_tac)
  obtain ⟨rfl, _⟩ := hab
  exact sim_memoGet _ _

/-! ## Storing -/

theorem any_cast (l : List (Nat × DV)) (i : Nat) :
    (l.map (fun kv => ((kv.1 : Int), kv.2))).any (·.1 == (i : Int)) = l.any (·.1 == i) := by
  induction l with
  | nil => rfl
  | cons kv l ih =>
    rw [List.map_cons, List.any_cons, List.any_cons, ih]
    congr 1
    cases kv with
    | mk k w =>
      show ((k : Int) == (i : Int)) = (k == i)
      by_cases hk : k = i
      · subst hk; simp
      · have h1 : ((k : Int) == (i : Int)) = false := by simp; omega
        have h2 : (k == i) = false := by simp; omega
        rw [h1, h2]

/-- `_Unpickler_MemoPut` against `self.memo[i] = v` when the key goes to the
array: below `MEMO_SIZE` or at most twice `memo_len`. -/
theorem sim_memoPut (i : Nat) (v : DV) (p : PySt) (c : CSt) (h : DR p c)
    (hi : i < 32 ∨ i ≤ p.memo.length * 2) :
    DOut (fun _ _ => True) ((cMemoPutD i v).run c) ((memoPutPy i v).run p) := by
  have hnd : ¬ (i ≥ c.memoSize ∧ i > c.memoLen * 2) := by
    have := h.memoSize32; rw [h.memoLen]; omega
  show True ∧ DR _ _
  refine ⟨trivial, ?_⟩
  simp only [if_neg hnd]
  have hany := any_cast c.memo i
  rw [← h.memo] at hany
  refine ⟨h.inp, h.rr, h.stack, h.marks, ?_, h.memoDict, ?_, ?_, ?_, h.heap, h.proto, h.size⟩
  · dsimp only
    rw [hany]
    unfold memoCell
    split
    · rw [h.memo, List.map_map, List.map_map]
      congr 1; funext q
      simp only [Function.comp]
      by_cases hq : q.1 = i
      · simp [hq]
      · have : ((q.1 : Int) == (i : Int)) = false := by simp; omega
        simp [hq, this]
    · rw [h.memo, List.map_append]; rfl
  · dsimp only
    rw [hany, h.memoLen]
    split
    · simp
    · simp
  · intro kv hkv
    have hk := h.memoKeys
    have h32 := h.memoSize32
    show kv.1 < (if i ≥ c.memoSize then i * 2 else c.memoSize)
    have hbound : ∀ q ∈ c.memo, q.1 < (if i ≥ c.memoSize then i * 2 else c.memoSize) := by
      intro q hq; have := hk q hq; split <;> omega
    have hib : i < (if i ≥ c.memoSize then i * 2 else c.memoSize) := by split <;> omega
    unfold memoCell at hkv
    split at hkv
    · simp only [List.mem_map] at hkv
      obtain ⟨q, hq, rfl⟩ := hkv
      cases hq' : (q.1 == i)
      · simp only [hq', Bool.false_eq_true, if_false]; exact hbound q hq
      · simp only [hq', if_true]; exact hib
    · simp only [List.mem_append, List.mem_singleton] at hkv
      rcases hkv with hkv | rfl
      · exact hbound kv hkv
      · exact hib
  · show 32 ≤ (if i ≥ c.memoSize then i * 2 else c.memoSize)
    have := h.memoSize32
    split <;> omega

theorem sim_memoize : HSim pyLoadMemoize cLoadMemoize := by
  unfold pyLoadMemoize cLoadMemoize
  refine MSim.bind sim_top (fun a b hab => ?_) (fun _ => by keeps_tac)
  subst hab
  intro p c h
  rw [pyRun_get_bind, cRun_get_bind, h.memoLen]
  exact sim_memoPut _ a p c h (Or.inr (by omega))

/-! ## ADDITEMS -/

theorem sim_additems : HSim pyLoadAdditems cLoadAdditems := by
  intro p c h
  unfold pyLoadAdditems cLoadAdditems
  rw [pyRun_bind, cRun_bind]
  cases hm : p.metastack with
  | nil =>
    obtain ⟨e, he⟩ := pyPopMark_err hm
    obtain ⟨e2, he2⟩ := marker_err h hm
    rw [he, he2]; trivial
  | cons m r =>
    rw [pyPopMark_ok hm, marker_ok h hm]
    dsimp only
    have hdr := h.popMark hm
    have hcs : c.stack = p.stack ++ (m ++ r.flatten) := by rw [h.stack, hm]; simp
    have hfn : cFence { c with marks := marksOf r } = r.flatten.length := by
      unfold cFence; cases r with
      | nil => rfl
      | cons a b => simp [marksOf]
    rw [cRun_get_bind, pyRun_bind]
    dsimp only
    cases m with
    | nil =>
      obtain ⟨e, he⟩ := pyTop_err (p := { p with stack := [], metastack := r }) rfl
      rw [he]
      refine dout_cerr ?_ ⟨e, rfl⟩
      obtain ⟨e2, he2⟩ := cUnderflow_err (α := Unit) { c with marks := marksOf r }
      refine ⟨e2, ?_⟩
      rw [if_pos (by right; rw [hfn]; simp)]
      exact he2
    | cons l m' =>
      rw [pyTop_ok rfl]
      dsimp only
      have hc : ¬ ((l :: m' ++ r.flatten).length > c.stack.length ∨
          (l :: m' ++ r.flatten).length ≤ cFence { c with marks := marksOf r }) := by
        rw [hfn, hcs]; simp only [List.length_append, List.length_cons]; omega
      rw [if_neg hc]
      have hgd : c.stack.getD (c.stack.length - (l :: m' ++ r.flatten).length) .none = l := by
        rw [hcs, List.length_append]
        rw [show p.stack.length + (l :: m' ++ r.flatten).length - (l :: m' ++ r.flatten).length = p.stack.length
          by omega]
        simp
      rw [hgd, pyRun_get_bind]
      dsimp only
      rw [← h.heap]
      cases hs : isSetRef c.heap l with
      | false =>
        exact dout_cerr ⟨_, rfl⟩ ⟨_, rfl⟩
      | true =>
        rw [if_pos rfl, if_pos rfl, cRun_bind, cPopTuple_mark h hm]
        dsimp only
        rw [cRun_get_bind]
        dsimp only
        have := sim_liftHeap (setUpdate c.heap l p.stack.reverse) _ _ hdr
        rw [← h.heap] at this
        exact this

end PyLean.Pickle
