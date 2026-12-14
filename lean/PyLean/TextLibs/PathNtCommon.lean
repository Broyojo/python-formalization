import PyLean.TextLibs.PathNtSplit

/-! `ntpath.commonpath`, whole body. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-- `_check_arg_types(fn, *paths)` of `str` and `bytes` values: the mixing error if both kinds are
there. -/
theorem argCheck_vals (fn : String) (l : List PV) :
    argCheck fn (l.map .val) = if l.any (·.isb) && l.any (!·.isb) then .error mixErr else .ok () := by
  have key : ∀ (l : List PV) hs hb, argCheck.go fn (l.map .val) hs hb =
      if (hs || l.any (!·.isb)) && (hb || l.any (·.isb)) then .error mixErr else .ok () := by
    intro l
    induction l with
    | nil => intro hs hb; simp [argCheck.go]
    | cons v r ih =>
      intro hs hb
      cases hv : v.isb <;> simp [argCheck.go, hv, ih, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  rw [argCheck, key]
  simp [Bool.and_comm]

/-- What `commonpath` does with an exception from its `try` body (`Lib/ntpath.py:866-868`):
`TypeError` and `AttributeError` become the mixing error when the paths mix `str` and `bytes`. -/
def ntCommonCatch (paths : List PV) (e : PyExc) : Py PV :=
  match e with
  | .typeError _ | .named "AttributeError" _ =>
    if paths.any (·.isb) && paths.any (!·.isb) then .error mixErr else .error e
  | _ => .error e

theorem cutLoop_spec (pre r1 r2 : List (List Nat)) :
    ∀ A : List (List Nat),
      (r1 = [] → cutLoop (A ++ pre ++ r2) (pre ++ r1) A.length = .ok none) ∧
      (∀ x y t1 t2, r1 = x :: t1 → r2 = y :: t2 → x ≠ y →
        cutLoop (A ++ pre ++ r2) (pre ++ r1) A.length = .ok (some (A.length + pre.length))) ∧
      (∀ x t1, r1 = x :: t1 → r2 = [] →
        cutLoop (A ++ pre ++ r2) (pre ++ r1) A.length = .error (.indexError "list index out of range")) := by
  induction pre with
  | nil =>
    intro A
    refine ⟨fun h => by subst h; rfl, fun x y t1 t2 h1 h2 hne => ?_, fun x t1 h1 h2 => ?_⟩
    · subst h1; subst h2
      have : (A ++ [] ++ y :: t2)[A.length]? = some y := by simp
      simp [cutLoop, this, hne]
    · subst h1; subst h2
      have : (A ++ [] ++ ([] : List (List Nat)))[A.length]? = none := by simp
      simp [cutLoop, this]
  | cons c pre ih =>
    intro A
    have e : A ++ c :: pre ++ r2 = (A ++ [c]) ++ pre ++ r2 := by simp
    have hc : (A ++ c :: pre ++ r2)[A.length]? = some c := by simp
    have hl : (A ++ [c]).length = A.length + 1 := by simp
    obtain ⟨i1, i2, i3⟩ := ih (A ++ [c])
    rw [hl, ← e] at i1 i2 i3
    refine ⟨fun h => ?_, fun x y t1 t2 h1 h2 hne => ?_, fun x t1 h1 h2 => ?_⟩
    · simp only [List.cons_append, cutLoop, hc, bne_self_eq_false, Bool.false_eq_true, if_false]
      exact i1 h
    · simp only [List.cons_append, cutLoop, hc, bne_self_eq_false, Bool.false_eq_true, if_false]
      rw [i2 x y t1 t2 h1 h2 hne]
      simp only [List.length_cons]
      congr 2
      omega
    · simp only [List.cons_append, cutLoop, hc, bne_self_eq_false, Bool.false_eq_true, if_false]
      exact i3 x t1 h1 h2

theorem mapM_lower_ok (isb : Bool) (paths : List PV) (ls : List (List Nat))
    (hk : ∀ p ∈ paths, p.isb = isb)
    (h : paths.mapM (fun p => lowerPV ⟨isb, toBack p.s⟩) = .ok ls) :
    paths.mapM (lowerSplit isb) = .ok (ls.map splitrootN) := by
  induction paths generalizing ls with
  | nil => simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | cons p r ih =>
    have hp : p.isb = isb := hk p (by simp)
    have hr : ∀ q ∈ r, q.isb = isb := fun q hq => hk q (by simp [hq])
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hl : lowerPV ⟨isb, toBack p.s⟩ with
    | error e => rw [hl] at h; cases h
    | ok l =>
      rw [hl] at h
      simp only at h
      cases hm : r.mapM (fun p => lowerPV ⟨isb, toBack p.s⟩) with
      | error e => rw [hm] at h; cases h
      | ok ls' =>
        rw [hm] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [List.mapM_cons, lowerSplit, hp, bne_self_eq_false, Bool.false_eq_true, if_false,
          bind, Except.bind, hl, Except.map, ih ls' hr hm, pure, Except.pure, List.map_cons]

theorem mapM_lower_stop (isb : Bool) (pre post : List PV) (x : PV) (ls : List (List Nat))
    (hk : ∀ p ∈ pre, p.isb = isb)
    (h : pre.mapM (fun p => lowerPV ⟨isb, toBack p.s⟩) = .ok ls) :
    (x.isb ≠ isb → (pre ++ x :: post).mapM (lowerSplit isb) =
        .error (.typeError "~replace() argument of the other kind")) ∧
    (∀ e, x.isb = isb → lowerPV ⟨isb, toBack x.s⟩ = .error e →
      (pre ++ x :: post).mapM (lowerSplit isb) = .error e) := by
  induction pre generalizing ls with
  | nil =>
    refine ⟨fun hx => ?_, fun e hx he => ?_⟩
    · have : (x.isb != isb) = true := by simpa using hx
      simp [List.mapM_cons, lowerSplit, this, bind, Except.bind]
    · simp [List.mapM_cons, lowerSplit, hx, he, bind, Except.bind, Except.map]
  | cons p r ih =>
    have hp : p.isb = isb := hk p (by simp)
    have hr : ∀ q ∈ r, q.isb = isb := fun q hq => hk q (by simp [hq])
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hl : lowerPV ⟨isb, toBack p.s⟩ with
    | error e => rw [hl] at h; cases h
    | ok l =>
      rw [hl] at h
      simp only at h
      cases hm : r.mapM (fun p => lowerPV ⟨isb, toBack p.s⟩) with
      | error e => rw [hm] at h; cases h
      | ok ls' =>
        obtain ⟨i1, i2⟩ := ih ls' hr hm
        have hs : lowerSplit isb p = .ok (splitrootN l) := by
          simp [lowerSplit, hp, hl, Except.map]
        refine ⟨fun hx => ?_, fun e hx he => ?_⟩
        · simp only [List.cons_append, List.mapM_cons, bind, Except.bind, hs, i1 hx]
        · simp only [List.cons_append, List.mapM_cons, bind, Except.bind, hs, i2 e hx he]

theorem commonCatch_eq (paths : List PV) (e : PyExc) : commonCatch paths e = ntCommonCatch paths e := by
  cases e with
  | typeError m =>
    simp only [commonCatch, ntCommonCatch, argCheck_vals, bind, Except.bind]
    by_cases hmix : ((paths.any fun x => x.isb) && paths.any fun x => !x.isb) = true
    · simp only [hmix, ite_true]
    · simp only [hmix, Bool.false_eq_true, ite_false]
  | named c m =>
    by_cases hc : c = "AttributeError"
    · subst hc
      simp only [commonCatch, ntCommonCatch, argCheck_vals, bind, Except.bind]
      by_cases hmix : ((paths.any fun x => x.isb) && paths.any fun x => !x.isb) = true
      · simp only [hmix, ite_true]
      · simp only [hmix, Bool.false_eq_true, ite_false]
    · unfold commonCatch ntCommonCatch
      split <;> simp_all
  | valueError m => rfl
  | indexError m => rfl
  | keyError m => rfl
  | overflowError m => rfl
  | zeroDivisionError m => rfl
  | assertionError m => rfl
  | stopIteration => rfl
  | modelFuel => rfl

/-- `ntpath.commonpath`: the error of reading the iterable or of `os.fspath` on an item (in
order); `ValueError` for no paths; else every path, with `/` made `\` and lower-cased (ASCII for
`bytes`, `str.lower` for `str`), is split by `splitroot`, in order: the first path of the other kind
than the first gives the mixing `TypeError`, and the first lowering error is passed on (through the
`except` of :866). With all of one kind: `ValueError` when the lowered drives differ, then when the
roots differ (the message naming absolute paths if the first path has a drive); else the drive and
root of the first path (case kept) and its components (empty ones and `.` dropped), as many as the
smallest and the largest component lists (by Python list order) share, joined with `\`. -/
def NtCommonpathSpec : Prop :=
  ∀ it : PIter,
    (∀ e, fspathAll it.items it.stop = .error e → commonpathNt it = .error e) ∧
    (fspathAll it.items it.stop = .ok [] →
      commonpathNt it = .error (.valueError "commonpath() arg is an empty iterable")) ∧
    (∀ p0 ps, fspathAll it.items it.stop = .ok (p0 :: ps) →
      (∀ pre x post ls, p0 :: ps = pre ++ x :: post → (∀ p ∈ pre, p.isb = p0.isb) →
        pre.mapM (fun p => lowerPV ⟨p0.isb, toBack p.s⟩) = .ok ls →
        (x.isb ≠ p0.isb → commonpathNt it = .error mixErr) ∧
        (∀ e, x.isb = p0.isb → lowerPV ⟨p0.isb, toBack x.s⟩ = .error e →
          commonpathNt it = ntCommonCatch (p0 :: ps) e)) ∧
      (∀ ls, (∀ p ∈ ps, p.isb = p0.isb) →
        (p0 :: ps).mapM (fun p => lowerPV ⟨p0.isb, toBack p.s⟩) = .ok ls →
        ((∃ x ∈ ls.map splitrootN, x.1 ≠ ((ls.map splitrootN).headD default).1) →
          commonpathNt it = .error (.valueError "Paths don't have the same drive")) ∧
        ((∀ x ∈ ls.map splitrootN, x.1 = ((ls.map splitrootN).headD default).1) →
          (∃ x ∈ ls.map splitrootN, x.2.1 ≠ ((ls.map splitrootN).headD default).2.1) →
          commonpathNt it = .error (.valueError (if (splitrootN (toBack p0.s)).1 ≠ []
            then "Can't mix absolute and relative paths" else "Can't mix rooted and not-rooted paths"))) ∧
        ((∀ x ∈ ls.map splitrootN, x.1 = ((ls.map splitrootN).headD default).1 ∧
            x.2.1 = ((ls.map splitrootN).headD default).2.1) →
          ∀ pre r1 r2,
            minL ((ls.map splitrootN).map fun x => dropDots (x.2.2.splitOn 92)) = pre ++ r1 →
            maxL ((ls.map splitrootN).map fun x => dropDots (x.2.2.splitOn 92)) = pre ++ r2 →
            ((r1 = [] ∨ ∃ x y t1 t2, r1 = x :: t1 ∧ r2 = y :: t2 ∧ x ≠ y) →
              commonpathNt it = .ok ⟨p0.isb, (splitrootN (toBack p0.s)).1 ++ (splitrootN (toBack p0.s)).2.1 ++
                List.intercalate [92] ((dropDots ((splitrootN (toBack p0.s)).2.2.splitOn 92)).take pre.length)⟩) ∧
            (∀ x t1, r1 = x :: t1 → r2 = [] →
              commonpathNt it = .error (.indexError "list index out of range")))))

theorem ntCommonpathSpec_proven : NtCommonpathSpec := by
  intro it
  refine ⟨fun e h => ?_, fun h => ?_, fun p0 ps h => ⟨fun pre x post ls he hk hl => ⟨fun hx => ?_, fun e hx hle => ?_⟩,
    fun ls hk hl => ⟨fun hd => ?_, fun hd hr => ?_, fun hall pre r1 r2 h1 h2 => ⟨fun hc => ?_, fun x t1 e1 e2 => ?_⟩⟩⟩⟩
  · simp [commonpathNt, h, bind, Except.bind]
  · simp [commonpathNt, h, bind, Except.bind]
  · -- mixed kinds
    obtain ⟨i1, _⟩ := mapM_lower_stop p0.isb pre post x ls hk hl
    have hm := i1 hx
    rw [← he] at hm
    have hmix : ((p0 :: ps).any (·.isb) && (p0 :: ps).any (!·.isb)) = true := by
      have hxm : x ∈ p0 :: ps := by rw [he]; simp
      cases hb : p0.isb
      · have : x.isb = true := by rw [hb] at hx; simpa using hx
        simp only [List.any_cons, hb, Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_true]
        rcases List.mem_cons.1 hxm with h' | h'
        · subst h'; rw [hb] at this; cases this
        · exact List.any_eq_true.2 ⟨x, h', this⟩
      · have : x.isb = false := by rw [hb] at hx; simpa using hx
        simp only [List.any_cons, hb, Bool.true_or, Bool.not_true, Bool.false_or, Bool.true_and]
        rcases List.mem_cons.1 hxm with h' | h'
        · subst h'; rw [hb] at this; cases this
        · exact List.any_eq_true.2 ⟨x, h', by simp [this]⟩
    simp only [commonpathNt, h, bind, Except.bind, commonBody, hm, commonCatch_eq, ntCommonCatch,
      if_pos hmix]
  · -- a lowering error
    obtain ⟨_, i2⟩ := mapM_lower_stop p0.isb pre post x ls hk hl
    have hm := i2 e hx hle
    rw [← he] at hm
    simp only [commonpathNt, h, bind, Except.bind, commonBody, hm, commonCatch_eq]
  all_goals
    have hk' : ∀ p ∈ p0 :: ps, p.isb = p0.isb := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hk p hp
    have hm := mapM_lower_ok p0.isb (p0 :: ps) ls hk' hl
  · have hn : (ls.map splitrootN).all (fun x => x.1 == ((ls.map splitrootN).headD default).1) = false := by
      obtain ⟨x, hx, hne⟩ := hd
      rw [Bool.eq_false_iff]
      intro ha
      exact hne (by simpa using List.all_eq_true.1 ha x hx)
    simp only [commonpathNt, h, bind, Except.bind, commonBody, hm, hn]
    rfl
  · have hy : (ls.map splitrootN).all (fun x => x.1 == ((ls.map splitrootN).headD default).1) = true := by
      apply List.all_eq_true.2
      intro x hx
      simpa using hd x hx
    have hn : (ls.map splitrootN).all (fun x => x.2.1 == ((ls.map splitrootN).headD default).2.1) = false := by
      obtain ⟨x, hx, hne⟩ := hr
      rw [Bool.eq_false_iff]
      intro ha
      exact hne (by simpa using List.all_eq_true.1 ha x hx)
    simp only [commonpathNt, h, bind, Except.bind, commonBody, hm, hy, hn]
    by_cases hd0 : (splitrootN (toBack p0.s)).1 = []
    · simp [hd0, commonCatch]
    · simp [hd0, commonCatch]
  all_goals
    have hy : (ls.map splitrootN).all (fun x => x.1 == ((ls.map splitrootN).headD default).1) = true := by
      apply List.all_eq_true.2
      intro x hx
      simpa using (hall x hx).1
    have hy2 : (ls.map splitrootN).all (fun x => x.2.1 == ((ls.map splitrootN).headD default).2.1) = true := by
      apply List.all_eq_true.2
      intro x hx
      simpa using (hall x hx).2
    obtain ⟨c1, c2, c3⟩ := cutLoop_spec pre r1 r2 []
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at c1 c2 c3
    rw [← h1, ← h2] at c1 c2 c3
    simp only [List.map_map, Function.comp_def] at c1 c2 c3 h1 h2
    simp only [commonpathNt, h, bind, Except.bind, commonBody, hm, hy, hy2, Bool.not_true,
      Bool.false_eq_true, if_false, List.map_map, Function.comp_def]
  · rcases hc with hc | ⟨x, y, t1, t2, e1, e2, hne⟩
    · rw [c1 hc, h1, hc]
      simp [pure, Except.pure]
    · rw [c2 x y t1 t2 e1 e2 hne]
      rfl
  · rw [c3 x t1 e1 e2]
    rfl

end PyLean.TextLibs.Path
