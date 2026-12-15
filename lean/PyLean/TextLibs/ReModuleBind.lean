import PyLean.TextLibs.ReModule

/-! How the public `re` functions bind their arguments: `initialize_locals`, `Python/ceval.c:1738-1984`,
stated in the order CPython checks. -/

namespace PyLean.TextLibs.Re.Mod

open PyLean

/-- Keywords that pass the keyword loop: each names a parameter, none names one of the first `npos`
positional parameters, and no name repeats. -/
def KwGood {α : Type} (sg : Sig) (npos : Nat) (kws : List (String × α)) : Prop :=
  (∀ x ∈ kws, x.1 ∈ sg.names ∧ x.1 ∉ sg.params.take npos) ∧ (kws.map Prod.fst).Nodup

theorem kwLoop_pre {α : Type} (sg : Sig) (npos : Nat) :
    ∀ (pre rest : List (String × α)) (seen : List String), KwGood sg npos pre →
      (∀ x ∈ pre, x.1 ∉ seen) →
      kwLoop sg npos (pre ++ rest) seen = kwLoop sg npos rest ((pre.map Prod.fst).reverse ++ seen) := by
  intro pre
  induction pre with
  | nil => intro rest seen _ _; rfl
  | cons x pre ih =>
    intro rest seen hg hs
    obtain ⟨k, v⟩ := x
    have h1 := (hg.1 (k, v) (by simp)).1
    have h2 := (hg.1 (k, v) (by simp)).2
    have h3 := hs (k, v) (by simp)
    have hnd := hg.2
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hif1 : (!sg.names.contains k) = false := by simp [List.contains_iff_mem, h1]
    have hif2 : ((sg.params.take npos).contains k || seen.contains k) = false := by
      simp [List.contains_iff_mem, h2, h3]
    show kwLoop sg npos ((k, v) :: (pre ++ rest)) seen = _
    rw [kwLoop, hif1, hif2]
    simp only [Bool.false_eq_true, if_false]
    rw [ih rest (k :: seen) ⟨fun y hy => hg.1 y (by simp [hy]), hnd.2⟩ ?_]
    · simp
    · intro y hy hm
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hnd.1 (List.mem_map.mpr ⟨y, hy, hm⟩)
      · exact hs y (by simp [hy]) hm

theorem kwLoop_good {α : Type} (sg : Sig) (npos : Nat) (kws : List (String × α)) (h : KwGood sg npos kws) :
    kwLoop sg npos kws [] = .ok () := by
  have := kwLoop_pre sg npos kws [] [] h (by simp)
  rw [List.append_nil] at this; rw [this]; rfl

/-- `initialize_locals` for the `re` functions, in CPython's order: the first keyword (in call order)
that names no parameter, or names one a positional argument or an earlier keyword bound, gives its
error; with every keyword good, too many positional arguments (without `*args`) is the
`too_many_positional` error, else a parameter without default that nothing bound is the
`missing_arguments` error, else the call binds. -/
def BindLaw : Prop :=
  ∀ (sg : Sig) (α : Type) (args : List α) (kws : List (String × α)),
    (∀ (pre post : List (String × α)) (k : String) (v : α), kws = pre ++ (k, v) :: post →
      KwGood sg (min args.length sg.params.length) pre →
      (k ∉ sg.names → bindArgs sg args kws = .error (.typeError (unexpectedMsg sg k))) ∧
      (k ∈ sg.names → (k ∈ sg.params.take (min args.length sg.params.length) ∨ k ∈ pre.map Prod.fst) →
        bindArgs sg args kws = .error (.typeError (multipleMsg sg.qual k)))) ∧
    (KwGood sg (min args.length sg.params.length) kws →
      bindArgs sg args kws =
        if args.length > sg.params.length ∧ sg.varargs = false then
          .error (.typeError (tooManyMsg sg args.length (kws.filter (fun k => sg.kwonly.contains k.1)).length))
        else if args.length < sg.params.length ∧ missingNames sg args kws ≠ [] then
          .error (.typeError (missingMsg sg.qual (missingNames sg args kws)))
        else .ok ())

theorem bindLaw_proven : BindLaw := by
  intro sg α args kws
  refine ⟨fun pre post k v hk hg => ?_, fun hg => ?_⟩
  · have hs : ∀ x ∈ pre, x.1 ∉ ([] : List String) := by simp
    have hl := kwLoop_pre sg (min args.length sg.params.length) pre ((k, v) :: post) [] hg hs
    refine ⟨fun hn => ?_, fun hn hm => ?_⟩
    · have hc : (!sg.names.contains k) = true := by simp [List.contains_iff_mem, hn]
      have : kwLoop sg (min args.length sg.params.length) kws [] = .error (.typeError (unexpectedMsg sg k)) := by
        rw [hk, hl, kwLoop, hc]; rfl
      simp only [bindArgs, this]; rfl
    · have hc : (!sg.names.contains k) = false := by simp [List.contains_iff_mem, hn]
      have hc2 : ((sg.params.take (min args.length sg.params.length)).contains k ||
          ((pre.map Prod.fst).reverse ++ []).contains k) = true := by
        simp only [List.append_nil, Bool.or_eq_true, List.contains_iff_mem, List.mem_reverse]
        exact hm
      have : kwLoop sg (min args.length sg.params.length) kws [] =
          .error (.typeError (multipleMsg sg.qual k)) := by
        rw [hk, hl, kwLoop, hc, hc2]; rfl
      simp only [bindArgs, this]; rfl
  · have hk := kwLoop_good sg _ kws hg
    simp only [bindArgs, hk]
    by_cases h1 : args.length > sg.params.length ∧ sg.varargs = false
    · rw [if_pos h1]
      have : (args.length > sg.params.length ∧ (!sg.varargs) = true) := by simpa using h1
      simp [this]; rfl
    · rw [if_neg h1]
      have : ¬(args.length > sg.params.length ∧ (!sg.varargs) = true) := by simpa using h1
      simp only [this, if_false]
      by_cases h2 : args.length < sg.params.length ∧ missingNames sg args kws ≠ []
      · rw [if_pos h2]; simp [h2]; rfl
      · rw [if_neg h2]; simp only [h2, if_false]; rfl

/-- After a successful binding, a parameter without a default is bound, by position or keyword. -/
theorem pick_bound {α : Type} (sg : Sig) (args : List α) (kws : List (String × α))
    (h : bindArgs sg args kws = .ok ()) (j : Nat) (hj : j < sg.params.length - sg.ndef) :
    ∃ a, pick args kws j (sg.params.getD j "") = some a := by
  unfold pick
  cases ha : args[j]? with
  | some a => exact ⟨a, rfl⟩
  | none =>
    simp only
    have hlen : args.length ≤ j := by
      rcases Nat.lt_or_ge j args.length with h' | h'
      · simp [List.getElem?_eq_getElem h'] at ha
      · exact h'
    -- the missing check did not fire
    have hmiss : missingNames sg args kws = [] := by
      unfold bindArgs at h
      cases hk : kwLoop sg (min args.length sg.params.length) kws [] with
      | error e => simp [hk] at h; cases h
      | ok u =>
        simp only [hk] at h
        by_cases h1 : args.length > sg.params.length ∧ (!sg.varargs) = true
        · simp [h1] at h; cases h
        · simp only [h1, if_false] at h
          by_cases h2 : args.length < sg.params.length ∧ missingNames sg args kws ≠ []
          · simp [h2] at h; cases h
          · have : args.length < sg.params.length := by omega
            exact Classical.byContradiction fun hne => h2 ⟨this, hne⟩
    unfold missingNames at hmiss
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hmiss
    have hjt : j < (sg.params.take (sg.params.length - sg.ndef)).length := by
      simp [List.length_take]; omega
    have hmem : ((sg.params.take (sg.params.length - sg.ndef))[j], j) ∈
        (sg.params.take (sg.params.length - sg.ndef)).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hjt]
    have := hmiss _ hmem
    simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, not_and] at this
    have hl := this hlen
    have hget : sg.params.getD j "" = (sg.params.take (sg.params.length - sg.ndef))[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take]
      have hj2 : j < sg.params.length := by omega
      simp [List.getElem?_eq_getElem hj2, hj]
    rw [hget]
    cases hl2 : kws.lookup (sg.params.take (sg.params.length - sg.ndef))[j] with
    | none => exact absurd hl2 hl
    | some a => exact ⟨a, rfl⟩

end PyLean.TextLibs.Re.Mod
