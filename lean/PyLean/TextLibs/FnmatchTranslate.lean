import PyLean.TextLibs.FnmatchChunks

/-! `_translate`, `_join_translated_parts` and `translate` compute the structural description of
`FnmatchSpec`, for every pattern. -/

namespace PyLean.TextLibs.Fnmatch

open PyLean

set_option linter.unusedSimpArgs false

/-! ### List helpers -/

theorem take_takeWhile_length (p : Nat → Bool) : ∀ (l : S), l.take (l.takeWhile p).length = l.takeWhile p
  | [] => by simp
  | c :: r => by
    by_cases h : p c
    · simp [List.takeWhile_cons, h, take_takeWhile_length p r]
    · simp [List.takeWhile_cons, h]

theorem drop_takeWhile_length (p : Nat → Bool) : ∀ (l : S), l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => by simp
  | c :: r => by
    by_cases h : p c
    · simp [List.takeWhile_cons, List.dropWhile_cons, h, drop_takeWhile_length p r]
    · simp [List.takeWhile_cons, List.dropWhile_cons, h]

theorem takeWhile_length_le (p : Nat → Bool) (l : S) : (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_prefix p).length_le

/-! ### The inner loops -/

theorem scanClose_spec (pat : S) : ∀ (f j : Nat), j ≤ pat.length → pat.length - j < f →
    scanClose pat f j = .ok (j + ((pat.drop j).takeWhile (fun x => decide (x ≠ 93))).length) := by
  intro f
  induction f with
  | zero => intro j _ h; omega
  | succ f ih =>
    intro j hj hf
    unfold scanClose
    by_cases hc : j < pat.length ∧ pat.getD j 0 ≠ 93
    · rw [if_pos hc, ih (j + 1) (by omega) (by omega), drop_getD pat j hc.1]
      have h2 := hc.2
      generalize pat.getD j 0 = c at h2 ⊢
      simp [List.takeWhile_cons, h2] <;> omega
    · rw [if_neg hc]
      by_cases hj' : j < pat.length
      · have h93 : pat.getD j 0 = 93 := Decidable.byContradiction fun h => hc ⟨hj', h⟩
        rw [drop_getD pat j hj']
        generalize pat.getD j 0 = c at h93 ⊢
        subst h93
        simp [List.takeWhile_cons]
      · have : pat.drop j = [] := by simp; omega
        rw [this]; simp

theorem skipStars_spec (pat : S) : ∀ (f i : Nat), i ≤ pat.length → pat.length - i < f →
    skipStars pat f i = .ok (i + ((pat.drop i).takeWhile (fun x => decide (x = 42))).length) := by
  intro f
  induction f with
  | zero => intro i _ h; omega
  | succ f ih =>
    intro i hi hf
    unfold skipStars
    by_cases hc : i < pat.length ∧ pat.getD i 0 = 42
    · rw [if_pos hc, ih (i + 1) (by omega) (by omega), drop_getD pat i hc.1]
      have h2 := hc.2
      generalize pat.getD i 0 = c at h2 ⊢
      subst h2
      simp [List.takeWhile_cons] <;> omega
    · rw [if_neg hc]
      by_cases hi' : i < pat.length
      · have h42 : pat.getD i 0 ≠ 42 := fun h => hc ⟨hi', h⟩
        rw [drop_getD pat i hi']
        generalize pat.getD i 0 = c at h42 ⊢
        simp [List.takeWhile_cons, h42]
      · have : pat.drop i = [] := by simp; omega
        rw [this]; simp

/-! ### A bracket -/

theorem headIs (pat : S) (k x : Nat) : (k < pat.length ∧ pat.getD k 0 = x) ↔ (pat.drop k).head? = some x := by
  by_cases h : k < pat.length
  · rw [drop_getD pat k h]; simp [h]
  · have : pat.drop k = [] := by simp; omega
    rw [this]; simp [h]

theorem drop_drop' {α : Type} (l : List α) (a b : Nat) : (l.drop a).drop b = l.drop (a + b) := by
  rw [List.drop_drop]

/-- After `[` at index `i - 1`: the two skips of `Lib/fnmatch.py:128-132` end at `i + skipLen`. -/
theorem bracket_j (pat : S) (i : Nat) :
    (let n := pat.length
     let j := i
     let j := if j < n ∧ pat.getD j 0 = 33 then j + 1 else j
     if j < n ∧ pat.getD j 0 = 93 then j + 1 else j) = i + skipLen (pat.drop i) := by
  have hA := headIs pat i 33
  unfold skipLen
  simp only []
  by_cases h1 : (pat.drop i).head? = some 33
  · rw [if_pos (hA.mpr h1), if_pos h1, drop_drop']
    have hB := headIs pat (i + 1) 93
    by_cases h2 : i + 1 < pat.length ∧ pat.getD (i + 1) 0 = 93
    · rw [if_pos h2, if_pos (hB.mp h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (hB.mpr h))]
  · rw [if_neg (fun h => h1 (hA.mp h)), if_neg h1, List.drop_zero]
    have hB := headIs pat i 93
    by_cases h2 : i < pat.length ∧ pat.getD i 0 = 93
    · rw [if_pos h2, if_pos (hB.mp h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (hB.mpr h))]; rfl

theorem skipLen_le (r : S) : skipLen r ≤ r.length := by
  unfold skipLen
  cases r with
  | nil => simp
  | cons c t =>
    by_cases h : c = 33
    · subst h
      cases t with
      | nil => simp
      | cons d u => by_cases h' : d = 93 <;> simp [h']
    · by_cases h' : c = 93 <;> simp [h, h']

/-- The non-`]` run the closing-`]` search crosses. -/
def brW (pat : S) (i : Nat) : S :=
  (pat.drop (i + skipLen (pat.drop i))).takeWhile (fun x => decide (x ≠ 93))

/-- Where the closing-`]` search stops. -/
def brJ (pat : S) (i : Nat) : Nat := i + skipLen (pat.drop i) + (brW pat i).length

theorem brJ_le (pat : S) (i : Nat) (hi : i ≤ pat.length) : brJ pat i ≤ pat.length := by
  unfold brJ brW
  have h1 := takeWhile_length_le (fun x => decide (x ≠ 93)) (pat.drop (i + skipLen (pat.drop i)))
  have h2 := skipLen_le (pat.drop i)
  simp only [List.length_drop] at h1 h2
  omega

theorem drop_brJ (pat : S) (i : Nat) :
    pat.drop (brJ pat i) = (pat.drop (i + skipLen (pat.drop i))).dropWhile (fun x => decide (x ≠ 93)) := by
  unfold brJ brW
  rw [← drop_takeWhile_length, drop_drop']

theorem closeBr_eq (pat : S) (i : Nat) :
    closeBr (pat.drop i) = if pat.drop (brJ pat i) = [] then none
      else some ((pat.drop i).take (skipLen (pat.drop i)) ++ brW pat i, (pat.drop (brJ pat i)).drop 1) := by
  unfold closeBr
  simp only [drop_drop', drop_brJ]
  rfl

theorem bracket_unfold (pat : S) (i : Nat) (hi : i ≤ pat.length) :
    bracket pat i =
      if brJ pat i ≥ pat.length then .ok (i, [92, 91])
      else do
        let stuff := lslice pat i (brJ pat i)
        let stuff ← if ¬ stuff.contains 45 then pure (replace1 stuff 92 [92, 92])
          else hyphenStuff pat i (brJ pat i)
        return (brJ pat i + 1, stuffPart stuff) := by
  have hj := bracket_j pat i
  have hsk := skipLen_le (pat.drop i)
  simp only [List.length_drop] at hsk
  unfold bracket
  simp only at hj ⊢
  rw [hj, scanClose_spec pat (pat.length + 1) _ (by omega) (by omega)]
  rfl

theorem bracket_none (pat : S) (i : Nat) (hi : i ≤ pat.length) (h : closeBr (pat.drop i) = none) :
    bracket pat i = .ok (i, [92, 91]) := by
  rw [closeBr_eq] at h
  split at h
  · rename_i hd
    have hge : brJ pat i ≥ pat.length := by
      have := congrArg List.length hd
      simp at this; omega
    rw [bracket_unfold pat i hi, if_pos hge]
  · exact absurd h (by simp)

theorem bracket_some (pat : S) (i : Nat) (hi : i ≤ pat.length) (st rest : S)
    (h : closeBr (pat.drop i) = some (st, rest)) :
    bracket pat i = .ok (brJ pat i + 1, setPart st) ∧ pat.drop (brJ pat i + 1) = rest ∧
      i < brJ pat i + 1 ∧ brJ pat i + 1 ≤ pat.length := by
  rw [closeBr_eq] at h
  split at h
  · exact absurd h (by simp)
  · rename_i hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hst, hrest⟩ := h
    have hle := brJ_le pat i hi
    have hlt : brJ pat i < pat.length := Decidable.byContradiction fun hc => hd (by simp; omega)
    have hsl : lslice pat i (brJ pat i) = st := by
      rw [← hst]
      unfold lslice brJ
      rw [show i + skipLen (pat.drop i) + (brW pat i).length - i =
        skipLen (pat.drop i) + (brW pat i).length by omega, List.take_add]
      congr 1
      unfold brW
      rw [drop_drop', take_takeWhile_length]
    have hge : i ≤ brJ pat i := by unfold brJ; omega
    refine ⟨?_, by rw [← hrest, drop_drop'], by omega, by omega⟩
    rw [bracket_unfold pat i hi, if_neg (by omega), hsl]
    unfold setPart
    by_cases hc : st.contains 45
    · have hne : st ≠ [] := by intro e; rw [e] at hc; simp at hc
      have hij : i < brJ pat i := Decidable.byContradiction fun hc' =>
        hne (by rw [← hsl]; unfold lslice; simp; omega)
      simp only [hc, not_true_eq_false, if_false]
      rw [hyphenStuff_spec pat i (brJ pat i) hij (by omega), hsl]
      rfl
    · simp only [hc, Bool.false_eq_true, not_false_eq_true, if_true]
      rfl

/-! ### `tokens` equations -/

theorem tokens_nil : tokens [] = [] := by rw [tokens]

theorem tokens_star (r : S) : tokens (42 :: r) = .star :: tokens (r.dropWhile (fun x => decide (x = 42))) := by
  rw [tokens]; simp

theorem tokens_qm (r : S) : tokens (63 :: r) = .qm :: tokens r := by
  rw [tokens]; simp

theorem tokens_br_some (r st rest : S) (h : closeBr r = some (st, rest)) :
    tokens (91 :: r) = .set st :: tokens rest := by
  rw [tokens]
  simp only [show (91 : Nat) ≠ 42 by decide, show (91 : Nat) ≠ 63 by decide, if_false, if_true]
  split
  · rename_i st' rest' h'
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  · rename_i h'
    rw [h] at h'
    exact absurd h' (by simp)

theorem tokens_br_none (r : S) (h : closeBr r = none) : tokens (91 :: r) = .lit 91 :: tokens r := by
  rw [tokens]
  simp only [show (91 : Nat) ≠ 42 by decide, show (91 : Nat) ≠ 63 by decide, if_false, if_true]
  split
  · rename_i st' rest' h'
    rw [h] at h'
    exact absurd h' (by simp)
  · rfl

theorem tokens_lit (c : Nat) (r : S) (h1 : c ≠ 42) (h2 : c ≠ 63) (h3 : c ≠ 91) :
    tokens (c :: r) = .lit c :: tokens r := by
  rw [tokens]; simp [h1, h2, h3]

/-! ### `_translate` -/

theorem tLoop_spec (pat star qm : S) : ∀ (f i : Nat) (res : List S) (si : List Nat),
    i ≤ pat.length → pat.length - i < f →
    tLoop pat star qm f i res si =
      .ok (res ++ (tokens (pat.drop i)).map (partOf star qm),
        si ++ starPosFrom (tokens (pat.drop i)) res.length) := by
  intro f
  induction f with
  | zero => intro i res si _ h; omega
  | succ f ih =>
    intro i res si hi hf
    unfold tLoop
    by_cases hlt : i < pat.length
    · rw [if_pos hlt]
      have hd := drop_getD pat i hlt
      simp only []
      by_cases h42 : pat.getD i 0 = 42
      · rw [if_pos h42]
        have hle := takeWhile_length_le (fun x => decide (x = 42)) (pat.drop (i + 1))
        simp only [List.length_drop] at hle
        rw [skipStars_spec pat _ (i + 1) (by omega) (by omega)]
        simp only [bind, Except.bind]
        rw [ih (i + 1 + ((pat.drop (i + 1)).takeWhile (fun x => decide (x = 42))).length)
          (res ++ [star]) (si ++ [res.length]) (by omega) (by omega)]
        rw [hd, h42, tokens_star, ← drop_takeWhile_length, drop_drop']
        simp [starPosFrom, partOf]
      · rw [if_neg h42]
        by_cases h63 : pat.getD i 0 = 63
        · rw [if_pos h63, ih (i + 1) (res ++ [qm]) si (by omega) (by omega), hd, h63, tokens_qm]
          simp [starPosFrom, partOf]
        · rw [if_neg h63]
          by_cases h91 : pat.getD i 0 = 91
          · rw [if_pos h91]
            cases hcb : closeBr (pat.drop (i + 1)) with
            | none =>
              rw [bracket_none pat (i + 1) (by omega) hcb]
              simp only [bind, Except.bind]
              rw [ih (i + 1) (res ++ [[92, 91]]) si (by omega) (by omega), hd, h91, tokens_br_none _ hcb]
              simp [starPosFrom, partOf, reEscape1, specialChars]
            | some p =>
              obtain ⟨st, rest⟩ := p
              obtain ⟨hb, hdr, h1, h2⟩ := bracket_some pat (i + 1) (by omega) st rest hcb
              rw [hb]
              simp only [bind, Except.bind]
              rw [ih (brJ pat (i + 1) + 1) (res ++ [setPart st]) si (by omega) (by omega), hdr, hd, h91,
                tokens_br_some _ _ _ hcb]
              simp [starPosFrom, partOf]
          · rw [if_neg h91, ih (i + 1) (res ++ [reEscape1 (pat.getD i 0)]) si (by omega) (by omega), hd,
              tokens_lit _ _ h42 h63 h91]
            simp [starPosFrom, partOf]
    · rw [if_neg hlt, if_pos (by omega)]
      have : pat.drop i = [] := by simp; omega
      rw [this, tokens_nil]; simp [starPosFrom]

/-- `_translate(pat, star, question_mark)` for every `str` `pat` and every `star` and
`question_mark`: the parts are the tokens' parts in order, and the star indices are the indices of
the `star` tokens. -/
def TranslatePartsSpec : Prop :=
  ∀ pat star qm : S, translateParts pat star qm =
    .ok ((tokens pat).map (partOf star qm), starPosFrom (tokens pat) 0)

theorem translatePartsSpec_proven : TranslatePartsSpec := by
  intro pat star qm
  unfold translateParts
  rw [tLoop_spec pat star qm (pat.length + 1) 0 [] [] (by omega) (by omega)]
  simp

/-! ### `_join_translated_parts` -/

/-- The start of each `(star, segment)` pair in `seg0 ++ [star, seg1..., star, seg2...]`. -/
def posList : Nat → List (S × List S) → List Nat
  | _, [] => []
  | n, p :: ps => n :: posList (n + 1 + p.2.length) ps

/-- The segments after the first: `(?>.*?seg)` for each but the last, then `.*` and the last. -/
def joinTailS : List (List S) → S
  | [] => []
  | [g] => dotStar ++ g.flatten
  | g :: gs => atomOpen ++ g.flatten ++ [41] ++ joinTailS gs

/-- The step of the loop `for j in iter_star_indices:`, `Lib/fnmatch.py:194-205`. -/
def jstep (parts : List S) : List S × Nat → Nat → List S × Nat :=
  fun st j => (st.1 ++ [atomOpen] ++ lslice parts st.2 j ++ [[41]], j + 1)

theorem joinParts_cons (parts : List S) (j : Nat) (rest : List Nat) :
    joinParts parts (j :: rest) =
      (let r := rest.foldl (jstep parts) (parts.take j, j + 1)
       reOpen ++ (r.1 ++ [dotStar] ++ parts.drop r.2).flatten ++ reClose) := rfl

theorem joinFold (parts : List S) : ∀ (ps : List (S × List S)) (g buf : List S) (i : Nat),
    parts.drop i = g ++ ps.flatMap (fun p => p.1 :: p.2) →
    (((posList (i + g.length) ps).foldl (jstep parts) (buf, i)).1 ++ [dotStar] ++
      parts.drop ((posList (i + g.length) ps).foldl (jstep parts) (buf, i)).2).flatten =
      buf.flatten ++ joinTailS (g :: ps.map (·.2)) := by
  intro ps
  induction ps with
  | nil =>
    intro g buf i hd
    simp [posList, hd, joinTailS]
  | cons p ps ih =>
    intro g buf i hd
    have hsl : lslice parts i (i + g.length) = g := by
      unfold lslice; rw [hd]; simp
    have hd' : parts.drop (i + g.length + 1) = p.2 ++ ps.flatMap (fun p => p.1 :: p.2) := by
      rw [show i + g.length + 1 = i + (g.length + 1) by omega, ← drop_drop' parts i (g.length + 1), hd]
      simp
    simp only [posList, List.foldl_cons, jstep]
    rw [hsl]
    have := ih p.2 (buf ++ [atomOpen] ++ g ++ [[41]]) (i + g.length + 1) hd'
    rw [this]
    cases ps with
    | nil => simp [joinTailS]
    | cons q qs => simp [joinTailS]

/-- `_join_translated_parts(parts, star_indices)` for every list of parts made of a first segment
and `(star, segment)` pairs, with the stars' indices (what `_translate` returns, whatever the star
parts hold): no star gives `(?s:` + the parts + `)\z`; otherwise the first segment, then for each
star but the last an atomic minimal `(?>.*?` + the segment after it + `)`, then `.*` and the last
segment. -/
def JoinSpec : Prop :=
  ∀ (seg0 : List S) (rest : List (S × List S)),
    joinParts (seg0 ++ rest.flatMap (fun p => p.1 :: p.2)) (posList seg0.length rest) =
      reOpen ++ seg0.flatten ++ joinTailS (rest.map (·.2)) ++ reClose

theorem joinSpec_proven : JoinSpec := by
  intro seg0 rest
  cases rest with
  | nil => simp [posList, joinParts, joinTailS]
  | cons p ps =>
    simp only [posList]
    rw [joinParts_cons]
    simp only []
    have ht : (seg0 ++ (p :: ps).flatMap (fun p => p.1 :: p.2)).take seg0.length = seg0 := by simp
    have hd : (seg0 ++ (p :: ps).flatMap (fun p => p.1 :: p.2)).drop (seg0.length + 1) =
        p.2 ++ ps.flatMap (fun p => p.1 :: p.2) := by
      rw [← drop_drop' _ seg0.length 1]; simp
    rw [ht]
    have := joinFold (seg0 ++ (p :: ps).flatMap (fun p => p.1 :: p.2)) ps p.2 seg0 (seg0.length + 1) hd
    rw [this]
    simp

/-! ### `translate` -/

theorem splitStars_ne (ts : List Tok) : ∃ g gs, splitStars ts = g :: gs := by
  cases ts with
  | nil => exact ⟨[], [], rfl⟩
  | cons t ts =>
    unfold splitStars
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

theorem split_decomp : ∀ (ts : List Tok) (n : Nat) (g0 : List Tok) (gs : List (List Tok)),
    splitStars ts = g0 :: gs →
    ts.map (partOf [42] [46]) = g0.map (partOf [42] [46]) ++
      (gs.map (fun g => (([42] : S), g.map (partOf [42] [46])))).flatMap (fun p => p.1 :: p.2) ∧
    starPosFrom ts n = posList (n + g0.length) (gs.map (fun g => (([42] : S), g.map (partOf [42] [46]))))
  | [], n, g0, gs, h => by
    simp only [splitStars, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [starPosFrom, posList]
  | t :: ts, n, g0, gs, h => by
    obtain ⟨h0, hs, hsp⟩ := splitStars_ne ts
    obtain ⟨ih1, ih2⟩ := split_decomp ts (n + 1) h0 hs hsp
    by_cases ht : t = .star
    · subst ht
      simp only [splitStars, if_true, hsp, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · simp [ih1, partOf]
      · simp [starPosFrom, ih2, posList]
    · simp only [splitStars, ht, if_false, hsp, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · simp [ih1]
      · simp only [starPosFrom, ht, if_false, List.nil_append, ih2, List.length_cons]
        congr 1
        omega

theorem tailRe_eq : ∀ gs : List (List Tok), tailRe gs = joinTailS (gs.map (·.map (partOf [42] [46])))
  | [] => rfl
  | [g] => by simp [tailRe, joinTailS, segRe]
  | g :: g' :: gs => by
    have e : tailRe (g :: g' :: gs) = atomOpen ++ segRe g ++ [41] ++ tailRe (g' :: gs) := rfl
    rw [e, tailRe_eq (g' :: gs)]
    simp [joinTailS, segRe]

theorem translateStr_spec (s : S) : translateStr s = .ok (globRe s) := by
  unfold translateStr
  rw [translatePartsSpec_proven]
  simp only [bind, Except.bind, pure, Except.pure]
  obtain ⟨g0, gs, hsp⟩ := splitStars_ne (tokens s)
  obtain ⟨h1, h2⟩ := split_decomp (tokens s) 0 g0 gs hsp
  rw [h1, h2]
  have hl : 0 + g0.length = (g0.map (partOf [42] [46])).length := by simp
  rw [hl]
  rw [joinSpec_proven]
  unfold globRe
  rw [hsp]
  simp [tailRe_eq, segRe, List.map_map, Function.comp_def]

/-- `translate(pat)`: for every `str`, exactly `globRe` (the tokens, each bracket's chunks merged
from the right, the stars' atomic groups); `b''` gives `'(?s:)\z'`; any other `bytes` the
`TypeError` of `re.escape` on an `int`; an object without `__len__` the `TypeError` of `len`. -/
def TranslateSpec : Prop :=
  (∀ s : S, translate (.str s) = .ok (globRe s)) ∧
  translate (.bytes []) = .ok (reOpen ++ reClose) ∧
  (∀ b : S, b ≠ [] →
    translate (.bytes b) = .error (.typeError "decoding to str: need a bytes-like object, int found")) ∧
  (∀ cls h, translate (.other cls h) = .error (.typeError s!"object of type '{cls}' has no len()"))

theorem translateSpec_proven : TranslateSpec := by
  refine ⟨fun s => translateStr_spec s, rfl, fun b hb => ?_, fun _ _ => rfl⟩
  simp [translate, hb]

end PyLean.TextLibs.Fnmatch
