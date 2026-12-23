import PyLean.UnicodeObj.CapiFs

/-!
`PyUnicode_EncodeFSDefault` with the UTF-8 filesystem codec and `surrogateescape` and every
allocation succeeding (`encodeFSCore`, CapiFs.lean), in closed form over every string: Table 3-6 of every character that is not a surrogate, the byte
`c - 0xDC00` of every surrogate U+DC80..U+DCFF (PEP 383), and at the first other surrogate
`UnicodeEncodeError` from it to the end of its run of surrogates.
-/

namespace PyLean.UnicodeObj.CapiFs

open PyLean PyLean.UnicodeObj

/-- A character `surrogateescape` refuses: a surrogate outside U+DC80..U+DCFF. -/
def seBad (c : Nat) : Bool := isSurrogate c && !escapable c

/-- The index of the first character `surrogateescape` refuses. -/
def firstBad : List Nat → Option Nat
  | [] => none
  | c :: r => if seBad c then some 0 else (firstBad r).map (· + 1)

/-- The byte a surrogate U+DC80..U+DCFF stands for. -/
def escByte (c : Nat) : Bytes := [c - 0xdc00]

/-- The `surrogateescape` encoding of a string (PEP 383): Table 3-6 of each character, the byte
of each escaped surrogate; at the first other surrogate, the `UnicodeEncodeError` from it to the
end of its run of surrogates. -/
def seEncode (s : Str) : Py Bytes :=
  match firstBad s with
  | some p => .error (encodeError "utf-8" s p (p + 1 + surRunLen (s.drop (p + 1))) "surrogates not allowed")
  | none => .ok (s.flatMap (encG escByte))

theorem firstBad_append_none {l1 : List Nat} (l2 : List Nat) (h : firstBad l1 = none) :
    firstBad (l1 ++ l2) = (firstBad l2).map (· + l1.length) := by
  induction l1 with
  | nil => simp
  | cons a t ih =>
    simp only [firstBad] at h
    split at h
    · cases h
    · rename_i ha
      simp only [Option.map_eq_none_iff] at h
      simp only [List.cons_append, firstBad, ha, Bool.false_eq_true, if_false, ih h,
        Option.map_map, List.length_cons]
      congr 1

theorem firstBad_append_some {l1 : List Nat} (l2 : List Nat) {k : Nat} (h : firstBad l1 = some k) :
    firstBad (l1 ++ l2) = some k := by
  induction l1 generalizing k with
  | nil => simp [firstBad] at h
  | cons a t ih =>
    simp only [firstBad] at h
    simp only [List.cons_append, firstBad]
    split
    · rename_i ha; simp only [ha, if_true] at h; exact h
    · rename_i ha
      simp only [ha, Bool.false_eq_true, if_false] at h
      cases ht : firstBad t with
      | none => rw [ht] at h; cases h
      | some j => rw [ht] at h; simp only [Option.map_some, Option.some.injEq] at h
                  rw [ih ht]; simp [h]

/-- Over a run of surrogates, the first refused one is the first that is not escapable. -/
theorem firstBad_run : ∀ (l : List Nat), (∀ x ∈ l, isSurrogate x = true) →
    firstBad l = if (l.takeWhile escapable).length < l.length
      then some (l.takeWhile escapable).length else none
  | [], _ => by simp [firstBad]
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have ih := firstBad_run t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases he : escapable a = true
    · have hb : seBad a = false := by simp [seBad, he]
      simp only [firstBad, hb, Bool.false_eq_true, if_false, ih, List.takeWhile_cons, he, if_true,
        List.length_cons]
      split <;> split <;> first | rfl | omega | simp
    · have hb : seBad a = true := by simp [seBad, ha, he]
      simp [firstBad, hb, he]

theorem takeWhile_drop (p : Nat → Bool) : ∀ (l : List Nat) (k : Nat), k ≤ (l.takeWhile p).length →
    (l.drop k).takeWhile p = (l.takeWhile p).drop k
  | [], k, _ => by simp
  | a :: t, k, h => by
    by_cases ha : p a = true
    · cases k with
      | zero => simp
      | succ k =>
        simp only [List.takeWhile_cons, ha, if_true, List.length_cons] at h
        simp only [List.drop_succ_cons, List.takeWhile_cons, ha, if_true]
        exact takeWhile_drop p t k (by omega)
    · simp only [List.takeWhile_cons, ha, Bool.false_eq_true, if_false, List.length_nil] at h
      have : k = 0 := by omega
      subst this; simp [List.takeWhile_cons, ha]

theorem esc_mod {l : List Nat} (h : ∀ x ∈ l, escapable x = true) :
    l.map (· - 0xdc00) = l.flatMap (encG escByte) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have hs : isSurrogate a = true := by
      simp only [escapable, Bool.and_eq_true, decide_eq_true_eq] at ha
      simp [isSurrogate]; omega
    simp only [List.map_cons, List.flatMap_cons, encG, hs, if_true, escByte, List.singleton_append]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The loop from any position, by induction on the fuel. -/
theorem se_out (nameOf : Nat → Option Str) (input : Str) (mcs : Nat) :
    ∀ (fuel : Nat) (hist : List EncView) (i : Nat), (input.drop i).length < fuel →
      u8Out (.std .surrogateescape) nameOf input mcs fuel hist i =
        match firstBad (input.drop i) with
        | some k => .error (encodeError "utf-8" input (i + k)
            (i + k + 1 + surRunLen (input.drop (i + k + 1))) "surrogates not allowed")
        | none => .ok ((input.drop i).flatMap (encG escByte)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro hist i hf
    cases hd : input.drop i with
    | nil => rw [out_end _ _ _ _ _ _ _ hd]; rfl
    | cons ch rest =>
      rw [hd] at hf
      simp only [List.length_cons] at hf
      by_cases hs : isSurrogate ch = true
      · -- a run of surrogates
        rw [run_step _ nameOf input mcs fuel hist i ch rest hd hs]
        have hrun := run_eq hd
        have hrs := run_sur (rest := rest) hs
        have hrl : surRunLen rest ≤ rest.length := takeWhile_len_le _ _
        have hsplit : ch :: rest = (ch :: rest.takeWhile isSurrogate) ++ rest.drop (surRunLen rest) := by
          unfold surRunLen
          conv => lhs; rw [← List.take_append_drop (rest.takeWhile isSurrogate).length rest]
          rw [take_takeWhile]; rfl
        have hdrop : input.drop (i + 1 + surRunLen rest) = rest.drop (surRunLen rest) := by
          rw [show i + 1 + surRunLen rest = (i + 1) + surRunLen rest by omega, ← List.drop_drop,
            drop_succ_of hd]
        unfold u8Inline
        dsimp only
        rw [hrun]
        generalize hR : ch :: rest.takeWhile isSurrogate = run at hrs hsplit
        have hlen : run.length = surRunLen rest + 1 := by rw [← hR]; simp [surRunLen]
        have hkl : (run.takeWhile escapable).length ≤ run.length := takeWhile_len_le _ _
        have hfb := firstBad_run run hrs
        by_cases hk : (run.takeWhile escapable).length < run.length
        · -- the first refused surrogate is in this run
          rw [if_pos hk]
          rw [if_pos hk] at hfb
          rw [hsplit, firstBad_append_some _ hfb]
          dsimp only
          congr 2
          -- the end of the run, seen from the refused surrogate
          generalize hk' : (run.takeWhile escapable).length = k at hk hkl
          have hd2 : input.drop (i + k + 1) = rest.drop k := by
            rw [show i + k + 1 = (i + 1) + k by omega, ← List.drop_drop, drop_succ_of hd]
          rw [hd2]
          unfold surRunLen
          rw [takeWhile_drop isSurrogate rest k (by unfold surRunLen at hlen; omega), List.length_drop]
          unfold surRunLen at hlen
          omega
        · -- the whole run is escaped
          rw [if_neg hk]
          have hl : (run.takeWhile escapable).length = run.length := by omega
          have hall := all_takeWhile escapable run hl
          have hall' : ∀ x ∈ run, escapable x = true := by simpa using hall
          have hfb0 : firstBad run = none := by rw [hfb, if_neg hk]
          simp only [u8AfterCall, encHandlerStep, encodeHandlerCall]
          rw [show (input.drop i).take (i + 1 + surRunLen rest - i) = run by rw [hrun, hR]]
          have : (run.all fun c => decide (0xdc80 ≤ c) && decide (c ≤ 0xdcff)) = true := hall
          simp only [this, ↓reduceIte, u8RepOk, u8RepBytes]
          have hfl : (input.drop (i + 1 + surRunLen rest)).length < fuel := by
            rw [hdrop, List.length_drop]; omega
          rw [ih hist (i + 1 + surRunLen rest) hfl, hdrop, hsplit, firstBad_append_none _ hfb0]
          cases hb : firstBad (rest.drop (surRunLen rest)) with
          | some k =>
            simp only [Option.map_some]
            rw [hlen]
            have e1 : i + (k + (surRunLen rest + 1)) = i + 1 + surRunLen rest + k := by omega
            rw [e1]; rfl
          | none =>
            simp only [Option.map_none, Except.map, List.flatMap_append, esc_mod hall']
      · -- a character that is not a surrogate
        have hs' : isSurrogate ch = false := by simpa using hs
        rw [out_plain _ nameOf input mcs fuel hist i ch rest hd hs',
          ih hist (i + 1) (by rw [drop_succ_of hd]; omega), drop_succ_of hd]
        have hb : seBad ch = false := by simp [seBad, hs']
        simp only [firstBad, hb, Bool.false_eq_true, if_false]
        cases firstBad rest with
        | some k =>
          simp only [Option.map_some]
          have e1 : i + (k + 1) = i + 1 + k := by omega
          rw [e1]; rfl
        | none =>
          simp [Except.map, encG, hs', specUtf8_eq]

/-- **`encodeFSCore`: `PyUnicode_EncodeFSDefault` with every allocation succeeding** (the lemma
`fsEncodeExact_proven` builds on; not registered). UTF-8 filesystem codec, `surrogateescape`. For every
object and every UTF-8 cache state: an object that is not a `str` is `TypeError('bad argument type
for built-in operation')`; a non-ASCII string above `PY_SSIZE_T_MAX / max_char_size` characters is
`MemoryError`; otherwise Table 3-6 of every character that is not a surrogate and the byte
`c - 0xDC00` of every surrogate U+DC80..U+DCFF, unless some surrogate is outside that range, and
then `UnicodeEncodeError('utf-8', s, p, e, 'surrogates not allowed')` with `p` the first such
surrogate and `e` the end of its run of surrogates. No hypothesis. -/
def FsEncodeCore : Prop :=
  (encodeFSCore .surrogateescape .nonStr = .error badArgument) ∧
  ∀ (s : Str) (filled : Bool),
    encodeFSCore .surrogateescape (.str s filled) =
      if canonicalKind s ≠ .ascii ∧ u8TooBig s then .error wideMemoryError else seEncode s

theorem firstBad_clean : ∀ (s : Str), (∀ c ∈ s, isSurrogate c = false) → firstBad s = none
  | [], _ => rfl
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    simp [firstBad, seBad, ha, firstBad_clean t (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem fsEncodeCore_proven : FsEncodeCore := by
  refine ⟨rfl, fun s filled => ?_⟩
  unfold encodeFSCore
  dsimp only
  by_cases hsur : ∃ c ∈ s, isSurrogate c = true
  · obtain ⟨pre, c, r, hs, hpre, hc⟩ := first_sur s hsur
    obtain ⟨c0, hc0, hs0⟩ := hsur
    have hna := not_ascii_of_sur hc0 hs0
    rw [encode_loop s filled _ _ _ (by rw [hs]; exact cache_none pre c r filled hpre hc)]
    simp only [hna, ne_eq, not_false_eq_true, true_and]
    split
    · rfl
    · rw [se_out (fun _ => none) s (u8Mcs s) (s.length + 1) [] 0 (by simp)]
      simp only [List.drop_zero, Nat.zero_add, seEncode]
  · have hclean : ∀ c ∈ s, isSurrogate c = false := by
      intro c hc
      cases h : isSurrogate c
      · rfl
      · exact absurd ⟨c, hc, h⟩ hsur
    rw [utf8EncodeExact_proven s filled _ _ _ (by omega) hclean]
    split
    · rfl
    · simp only [seEncode, firstBad_clean s hclean]
      congr 1
      exact flatMap_congr' (fun c hc => by simp [encG, hclean c hc])

end PyLean.UnicodeObj.CapiFs
