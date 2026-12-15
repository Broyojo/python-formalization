import PyLean.TextLibs.ReModuleBind

/-! `_compile`, `Lib/re/__init__.py:332-374`, case by case: what it returns and what its two caches hold
afterwards. -/

namespace PyLean.TextLibs.Re.Mod

open PyLean PyLean.TextLibs.Re

/-- The dict invariant of a cache: each key once. -/
def CacheOk (d : List (Key × PObj)) : Prop := (d.map Prod.fst).Nodup

theorem find_none_iff (k : Key) (d : List (Key × PObj)) :
    d.find? (fun q => decide (q.1 = k)) = none ↔ ∀ q ∈ d, q.1 ≠ k := by
  simp [List.find?_eq_none]

theorem setK_absent (k : Key) (p : PObj) (d : List (Key × PObj)) (h : ∀ q ∈ d, q.1 ≠ k) :
    setK k p d = d ++ [(k, p)] := by
  unfold setK
  have : (d.any fun q => decide (q.1 = k)) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq]; exact h
  rw [this]; rfl

theorem evict_sub (m : Nat) (d : List (Key × PObj)) : ∀ q ∈ evict m d, q ∈ d := by
  intro q hq
  unfold evict at hq
  split at hq
  · exact List.mem_of_mem_drop hq
  · exact hq

theorem eraseP_absent (k : Key) (d : List (Key × PObj)) (h : CacheOk d) :
    ∀ q ∈ d.eraseP (fun q => decide (q.1 = k)), q.1 ≠ k := by
  unfold CacheOk at h
  induction d with
  | nil => simp
  | cons x d ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    intro q hq
    by_cases hx : x.1 = k
    · rw [List.eraseP_cons_of_pos (by simpa using hx)] at hq
      intro hqk
      exact h.1 (List.mem_map.mpr ⟨q, hq, by rw [hqk, hx]⟩)
    · rw [List.eraseP_cons_of_neg (by simpa using hx)] at hq
      simp only [List.mem_cons] at hq
      rcases hq with hq | hq
      · rw [hq]; exact hx
      · exact ih h.2 q hq

/-- `_compile(pattern, flags)`, every path, for caches that hold each key once (a `dict` invariant).
`flags` is first replaced by its `.value` if it is a `RegexFlag`. Then the key
`(type(pattern), pattern, flags)` is hashed item by item: a failing hash raises (a `TypeError` as
`cannot use 'tuple' as a dict key (...)`). A `str` or `bytes` pattern is looked up in `_cache2`, and a
hit returns with nothing changed; then popped from `_cache`, and a hit there moves to the end of
`_cache` and is appended to `_cache2` (whose oldest entry goes when it has `_MAXCACHE2` entries); on a
miss `_compiler.compile` runs: its exception propagates, and its result is a new object, returned
uncached under `DEBUG` (`flags & 128`, which may raise for a non-`int`), and otherwise appended to both
caches after each drops its oldest entry when full. A compiled pattern is returned as it is when
`flags` is false and is a `ValueError` when it is true; any other object is a `TypeError`. -/
def CompileLaw : Prop :=
  (∀ v, flagsValue (.int v) = .int v ∧ flagsValue (.rflag v) = .int v ∧
    truthF (.int v) = .ok (decide (v ≠ 0)) ∧ debugF (.int v) = .ok (decide (v / 128 % 2 = 1)) ∧
    fkey (.int v) = .inl v ∧ fhash (.int v) = none) ∧
  (∀ o, flagsValue (.obj o) = .obj o ∧ truthF (.obj o) = o.truth ∧ debugF (.obj o) = o.band ∧
    fkey (.obj o) = o.ecls ∧ fhash (.obj o) = o.hashErr) ∧
  ∀ (cc : Src → FV → Py Pat) (st : St) (pattern : MArg) (flags : FArg),
    CacheOk st.c1 → CacheOk st.c2 →
    let f := flagsValue flags
    (∀ e, phash pattern = some e → compileM cc st pattern flags = (.error (dictErr e), st)) ∧
    (phash pattern = none → ∀ e, fhash f = some e → compileM cc st pattern flags = (.error (dictErr e), st)) ∧
    (fhash f = none →
      (∀ o, pattern = .pat o →
        (∀ e, truthF f = .error e → compileM cc st pattern flags = (.error e, st)) ∧
        (truthF f = .ok true → compileM cc st pattern flags =
          (.error (.valueError "cannot process flags argument with a compiled pattern"), st)) ∧
        (truthF f = .ok false → compileM cc st pattern flags = (.ok o, st))) ∧
      (∀ c, pattern = .obj c none → compileM cc st pattern flags =
          (.error (.typeError "first argument must be string or compiled pattern"), st)) ∧
      (∀ c s (b : Bool), pattern = (if b then .bytes c s else .str c s) →
        let k : Key := ⟨c, b, s, fkey f⟩
        let ev2 := if st.c2.length ≥ st.max2 then st.c2.drop 1 else st.c2
        (∀ q ∈ st.c2, q.1 = k → compileM cc st pattern flags = (.ok q.2, st)) ∧
        ((∀ q ∈ st.c2, q.1 ≠ k) →
          (∀ q ∈ st.c1, q.1 = k → compileM cc st pattern flags =
            (.ok q.2, { st with c1 := st.c1.eraseP (fun q => decide (q.1 = k)) ++ [(k, q.2)],
                                c2 := ev2 ++ [(k, q.2)] })) ∧
          ((∀ q ∈ st.c1, q.1 ≠ k) →
            (∀ e, cc ⟨c, b, s⟩ f = .error e → compileM cc st pattern flags = (.error e, st)) ∧
            (∀ q, cc ⟨c, b, s⟩ f = .ok q →
              (∀ e, debugF f = .error e →
                compileM cc st pattern flags = (.error e, { st with next := st.next + 1 })) ∧
              (debugF f = .ok true →
                compileM cc st pattern flags = (.ok ⟨st.next, q⟩, { st with next := st.next + 1 })) ∧
              (debugF f = .ok false →
                compileM cc st pattern flags = (.ok ⟨st.next, q⟩,
                  { st with next := st.next + 1,
                            c1 := (if st.c1.length ≥ st.max1 then st.c1.drop 1 else st.c1) ++ [(k, ⟨st.next, q⟩)],
                            c2 := ev2 ++ [(k, ⟨st.next, q⟩)] })))))))

theorem find_some_of (d : List (Key × PObj)) (k : Key) (q : Key × PObj) (hd : CacheOk d)
    (hq : q ∈ d) (hk : q.1 = k) : d.find? (fun x => decide (x.1 = k)) = some q := by
  unfold CacheOk at hd
  induction d with
  | nil => simp at hq
  | cons x d ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [List.mem_cons] at hq
    rcases hq with hq | hq
    · subst hq; simp [hk]
    · have hx : x.1 ≠ k := by
        intro h; exact hd.1 (List.mem_map.mpr ⟨q, hq, by rw [hk, h]⟩)
      rw [List.find?_cons_of_neg (by simpa using hx)]
      exact ih hd.2 hq

theorem compileLaw_proven : CompileLaw := by
  refine ⟨fun v => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun o => ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro cc st pattern flags h1 h2
  refine ⟨fun e he => ?_, fun hp e he => ?_, fun hf => ⟨fun o ho => ?_, fun c ho => ?_, fun c s b ho => ?_⟩⟩
  · simp [compileM, keyOf, he]
  · simp [compileM, keyOf, hp, he]
  · subst ho
    have hk : keyOf (.pat o) (flagsValue flags) = .ok none := by simp [keyOf, phash, hf]
    refine ⟨fun e he => ?_, fun he => ?_, fun he => ?_⟩ <;>
      simp [compileM, hk, lookupK, popK, he]
  · subst ho
    have hk : keyOf (.obj c none) (flagsValue flags) = .ok none := by simp [keyOf, phash, hf]
    simp [compileM, hk, lookupK, popK, isstring]
  · intro k ev2
    have hk : keyOf pattern (flagsValue flags) = .ok (some k) := by
      subst ho; cases b <;> simp [keyOf, phash, hf, k]
    have hstr : isstring pattern = true := by subst ho; cases b <;> rfl
    have hsrc : srcOf pattern = ⟨c, b, s⟩ := by subst ho; cases b <;> rfl
    have hnp : ∀ o, pattern ≠ .pat o := by intro o h; subst ho; cases b <;> cases h
    refine ⟨fun q hq hqk => ?_, fun hm2 => ⟨fun q hq hqk => ?_, fun hm1 => ⟨fun e he => ?_, fun q hq => ?_⟩⟩⟩
    · have := find_some_of st.c2 k q h2 hq hqk
      simp [compileM, hk, lookupK, this]
    · have hn2 : st.c2.find? (fun x => decide (x.1 = k)) = none := (find_none_iff k _).mpr hm2
      have hs1 := find_some_of st.c1 k q h1 hq hqk
      have ha1 := setK_absent k q.2 _ (eraseP_absent k st.c1 h1)
      have ha2 := setK_absent k q.2 (evict st.max2 st.c2) (fun x hx => hm2 x (evict_sub _ _ x hx))
      simp only [compileM, hk, lookupK, hn2, popK, hs1, store, ha1, ha2]
      rfl
    · have hn2 : st.c2.find? (fun x => decide (x.1 = k)) = none := (find_none_iff k _).mpr hm2
      have hn1 : st.c1.find? (fun x => decide (x.1 = k)) = none := (find_none_iff k _).mpr hm1
      cases pattern with
      | pat o => exact absurd rfl (hnp o)
      | _ => simp [compileM, hk, lookupK, hn2, popK, hn1, hstr, hsrc, he]
    · have hn2 : st.c2.find? (fun x => decide (x.1 = k)) = none := (find_none_iff k _).mpr hm2
      have hn1 : st.c1.find? (fun x => decide (x.1 = k)) = none := (find_none_iff k _).mpr hm1
      have ha1 := setK_absent k ⟨st.next, q⟩ (evict st.max1 st.c1) (fun x hx => hm1 x (evict_sub _ _ x hx))
      have ha2 := setK_absent k ⟨st.next, q⟩ (evict st.max2 st.c2) (fun x hx => hm2 x (evict_sub _ _ x hx))
      refine ⟨fun e he => ?_, fun he => ?_, fun he => ?_⟩
      all_goals cases pattern with
      | pat o => exact absurd rfl (hnp o)
      | obj c' e' => cases hstr
      | _ => ?_
      all_goals simp only [compileM, hk, lookupK, hn2, popK, hn1, hstr, hsrc, hq, he,
          Bool.not_true, Bool.false_eq_true, ite_false, store]
      all_goals first | rfl | (rw [ha1, ha2]; simp [evict, ev2, List.drop_one])

end PyLean.TextLibs.Re.Mod
