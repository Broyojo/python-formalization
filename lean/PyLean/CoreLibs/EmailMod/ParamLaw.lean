import PyLean.CoreLibs.EmailMod.Findings

/-! `_parseparam` finds a parameter that was written with its value in quotes, if the value does not end in a backslash. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run cs)

/-- The quotes of a text that have no backslash right before them, counted as `_parseparam` does it -/
def net : T → Int
  | [] => 0
  | 92 :: 34 :: r => net r
  | c :: r => (if c = 34 then 1 else 0) + net r
theorem net_other {c : Nat} {r : T} (h : c = 92 → ∀ r', r ≠ 34 :: r') : net (c :: r) = (if c = 34 then 1 else 0) + net r := by
  cases r with
  | nil => simp [net]
  | cons d r => rw [net]; intro r' h1 h2; exact h h1 r' h2
theorem count_net (l : T) : countIn [34] l 0 - countIn [92, 34] l 0 = net l := by
  induction l using net.induct with
  | case1 => rfl
  | case2 r ih => simp [countIn, net, List.isPrefixOf]; omega
  | case3 c r h ih =>
    rw [net_other (fun h1 r' h2 => h r' h1 h2)]
    have h2 : [92, 34].isPrefixOf (c :: r) = false := by
      cases r with
      | nil => simp [List.isPrefixOf]
      | cons d r => simp [List.isPrefixOf]; intro h1 h2; exact h r h1.symm (by rw [← h2])
    by_cases hc : c = 34
    · subst hc; simp only [countIn, h2]; simp [List.isPrefixOf]; omega
    · have h1 : [34].isPrefixOf (c :: r) = false := by simp [List.isPrefixOf]; exact fun h => hc h.symm
      simp only [countIn, h1, h2, if_neg hc]; simp; omega
/-- A text may be cut before a semicolon. -/
theorem net_cut (a b : T) : net (a ++ 59 :: b) = net a + net (59 :: b) := by
  induction a using net.induct with
  | case1 => simp [net]
  | case2 r ih => simp only [List.cons_append, net, ih]
  | case3 c r h ih =>
    rw [List.cons_append, net_other, net_other (fun h1 r' h2 => h r' h1 h2), ih]
    · omega
    · intro h1 r' h2
      cases r with
      | nil => simp at h2
      | cons d r => simp at h2; exact h r h1 (by rw [h2.1])
theorem quoted_head (v r : T) (hr : ∀ r', r ≠ 34 :: r') : ∀ r', quoted v ++ r ≠ 34 :: r' := by
  intro r' h
  cases v with
  | nil => exact hr r' h
  | cons c v =>
    unfold quoted at h; rw [List.flatMap_cons] at h
    split at h
    · simp at h
    · rename_i hc; simp at h hc; exact hc.2 h.1
/-- The quotes in a quoted value do not count. -/
theorem net_quoted (r : T) : ∀ v : T, (v.getLast? = some 92 → ∀ r', r ≠ 34 :: r') → net (quoted v ++ r) = net r
  | [], _ => rfl
  | c :: v, h => by
    have h' : v.getLast? = some 92 → ∀ r', r ≠ 34 :: r' := by
      intro hv; apply h; cases v with
      | nil => simp at hv
      | cons d v => rw [List.getLast?_cons_cons]; exact hv
    have ih := net_quoted r v h'
    unfold quoted at ih ⊢; rw [List.flatMap_cons]
    split
    · rename_i hc; simp at hc
      rcases hc with rfl | rfl
      · show net (92 :: 92 :: (List.flatMap _ v ++ r)) = _
        rw [net_other (by intro _ r' h; simp at h), net_other, ih]
        · simp
        · intro _
          cases v with
          | nil => exact h rfl
          | cons d v => intro r' hq; rw [List.flatMap_cons] at hq; split at hq
                        · simp at hq
                        · rename_i hc; simp at hq hc; exact hc.2 hq.1
      · show net (92 :: 34 :: (List.flatMap _ v ++ r)) = _
        rw [net]; exact ih
    · rename_i hc; simp at hc
      show net (c :: (List.flatMap _ v ++ r)) = _
      rw [net_other (fun h1 => absurd h1 hc.1), ih, if_neg hc.2]; simp
/-- A semicolon of a quoted value is one of the value. -/
theorem quoted_cut {b : T} : ∀ {v a : T}, quoted v = a ++ 59 :: b → ∃ v', a = quoted v'
  | [], a, h => by simp [quoted] at h
  | c :: v, a, h => by
    unfold quoted at h; rw [List.flatMap_cons] at h
    split at h
    · rename_i hc
      cases a with
      | nil => simp at h
      | cons x a => cases a with
        | nil => simp at h; obtain ⟨_, h, _⟩ := h; subst h; simp at hc
        | cons y a =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; obtain ⟨rfl, rfl, h⟩ := h
          obtain ⟨v', rfl⟩ := quoted_cut (v := v) h
          exact ⟨c :: v', by unfold quoted; rw [List.flatMap_cons, if_pos hc]; rfl⟩
    · rename_i hc
      cases a with
      | nil => exact ⟨[], rfl⟩
      | cons x a =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; obtain ⟨rfl, h⟩ := h
        obtain ⟨v', rfl⟩ := quoted_cut (v := v) h
        exact ⟨c :: v', by unfold quoted; rw [List.flatMap_cons, if_neg hc]; rfl⟩

/-! ### Places -/

theorem find_at (c : Nat) (w z : T) (hw : c ∉ w) : ∀ i : Nat, findFrom [c] i (w ++ c :: z) = ((i + w.length : Nat) : Int) := by
  induction w with
  | nil => intro i; simp [findFrom, List.isPrefixOf]
  | cons d w ih =>
    intro i; simp at hw
    have : [c].isPrefixOf (d :: (w ++ c :: z)) = false := by simp [List.isPrefixOf]; exact hw.1
    simp only [List.cons_append, findFrom, this]; rw [if_neg (by simp), ih hw.2]; simp; omega
theorem find_no (c : Nat) (w : T) (hw : c ∉ w) : ∀ i : Nat, findFrom [c] i w = -1 := by
  induction w with
  | nil => intro i; simp [findFrom]
  | cons d w ih =>
    intro i; simp at hw
    have : [c].isPrefixOf (d :: w) = false := by simp [List.isPrefixOf]; exact hw.1
    simp only [findFrom, this]; rw [if_neg (by simp), ih hw.2]
theorem slice_mid (a b c : T) : slice (a ++ (b ++ c)) (a.length : Int) ((a.length + b.length : Nat) : Int) = b := by
  unfold slice; dsimp only
  rw [if_neg (by omega), if_neg (by omega), Int.toNat_natCast, Int.toNat_natCast, ← List.append_assoc, List.take_left' (by simp), List.drop_left' rfl]
theorem slice_back (s : T) {i j : Nat} (h : j ≤ i) : slice s (i : Int) (j : Int) = [] := by
  unfold slice; dsimp only
  rw [if_neg (by omega), if_neg (by omega), Int.toNat_natCast, Int.toNat_natCast]
  apply List.drop_eq_nil_of_le; simp; omega

section
variable (u : Store Unit)
abbrev XW : World (Store Unit) Val := textOut.W
theorem x_find (t x : T) (i : Nat) : XW.num "_.find(_, _)" [.str t, .str x, XW.int (i : Int)] u = (.ok (findFrom x i (t.drop i)), u) := rfl
theorem x_find3 (t x : T) (i j : Int) : XW.num "_.find(_, _, _)" [.str t, .str x, XW.int i, XW.int j] u = (.ok (findFrom x i.toNat (slice t i j)), u) := rfl
theorem x_count (t x : T) (i j : Int) : XW.num "_.count(_, _, _)" [.str t, .str x, XW.int i, XW.int j] u = (.ok (countIn x (slice t i j) 0), u) := rfl
theorem x_len (t : T) : XW.num "len(_)" [.str t] u = (.ok (t.length : Int), u) := rfl
theorem x_call {n : String} (h : n ≠ "iter(_)") (a : List Val) : XW.call n a u = ((textOut.call n a ()).1, u) := by
  rcases u with ⟨s, b⟩; rw [call_eq _ h]
theorem x_slice (t : T) (i j : Int) : XW.call "_[_:_]" [.str t, XW.int i, XW.int j] u = (.ok (.str (slice t i j)), u) := by rw [x_call _ (by decide)]; rfl
theorem x_add (a b : T) : add XW (.str a) (.str b) u = (.ok (.str (a ++ b)), u) := by unfold add; rw [x_call _ (by decide)]; rfl
theorem x_lower (t : T) : XW.call "_.lower()" [.str t] u = (.ok (.str (t.map fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c)), u) := by rw [x_call _ (by decide)]; rfl
theorem x_lstrip (t : T) : XW.call "_.lstrip()" [.str t] u = (.ok (.str (t.dropWhile blank)), u) := by rw [x_call _ (by decide)]; rfl
theorem x_rstrip (t : T) : XW.call "_.rstrip()" [.str t] u = (.ok (.str (t.reverse.dropWhile blank).reverse), u) := by rw [x_call _ (by decide)]; rfl
theorem x_strip (t : T) : XW.call "_.strip()" [.str t] u = (.ok (.str ((t.dropWhile blank).reverse.dropWhile blank).reverse), u) := by rw [x_call _ (by decide)]; rfl
theorem x_s (x : String) : XW.s x = .str (cs x) := rfl
theorem x_text (t : T) : XW.text (.str t) u = (.ok t, u) := rfl

theorem first_semi (R rest : T) : ∃ P Z, R ++ 59 :: rest = P ++ 59 :: Z ∧ 59 ∉ P ∧ P.length ≤ R.length := by
  induction R with
  | nil => exact ⟨[], rest, rfl, by simp, by simp⟩
  | cons c R ih =>
    by_cases hc : c = 59
    · subst hc; exact ⟨[], R ++ 59 :: rest, rfl, by simp, by simp⟩
    · obtain ⟨w, z, a, b, c'⟩ := ih
      exact ⟨c :: w, z, by simp [a], by simp [b, Ne.symm hc], by simpa using c'⟩
/-- One pass of `quotedEnd` -/
theorem end_pass (s : T) (n : Nat) (st e ind d : Int) (g : Int × Int × Int → LM Unit ((Int × Int × Int) ⊕ Int))
    (hg : g = fun (e, ind, diff) => do
      if e > 0 then
        let a ← XW.num "_.count(_, _, _)" [.str s, XW.s "\"", XW.int ind, XW.int e]
        let b ← XW.num "_.count(_, _, _)" [.str s, XW.s "\\\"", XW.int ind, XW.int e]
        let diff := diff + (a - b)
        if diff % 2 = 0 then return .inr e else return .inl (ind, ← XW.num "_.find(_, _)" [.str s, XW.s ";", XW.int (e + 1)], diff)
      else return .inr e) :
    g (e, ind, d) u = (.ok (if e > 0 then if (d + net (slice s ind e)) % 2 = 0 then .inr e else .inl (ind, findFrom [59] (e + 1).toNat (s.drop (e + 1).toNat), d + net (slice s ind e)) else .inr e), u) := by
  rw [hg]; dsimp only
  by_cases h : e > 0
  · rw [if_pos h, if_pos h]
    simp only [bind_run, x_s, x_count]
    rw [show cs "\"" = [34] from rfl, show cs "\\\"" = [92, 34] from rfl, count_net]
    split
    · rfl
    · rfl
  · rw [if_neg h, if_neg h]; rfl
/-- The text R after the first character, which ends at a semicolon, is one piece, if all semicolons in it have an odd number of quotes before them and its end an even one. -/
theorem quotedEnd_finds (R rest : T) (h1 : ∀ P Z, R = P ++ 59 :: Z → net P % 2 = 1) (h2 : net R % 2 = 0) (hne : ∃ c R', R = c :: R' ∧ c ≠ 59) (n : Nat) (hn : 2 * R.length + 3 < n) :
    let s := 59 :: (R ++ 59 :: rest)
    quotedEnd XW n (.str s) 1 (findFrom [59] 1 (s.drop 1)) u = (.ok ((1 + R.length : Nat) : Int), u) := by
  intro s
  unfold quotedEnd
  generalize hg : (fun x : Int × Int × Int => _) = g
  have pass := fun e ind d => end_pass u s n 1 e ind d g hg.symm
  have main : ∀ (k : Nat) (P Z : T) (i : Nat) (d : Int) (n : Nat), R ++ 59 :: rest = P ++ 59 :: Z → P.length ≤ R.length → R.length - P.length ≤ k → 2 * k + 1 < n →
      0 < i → i ≤ 1 + P.length → d + net (slice s i ((1 + P.length : Nat) : Int)) = net P →
      findFrom [59] (i + 1) (s.drop (i + 1)) = ((1 + P.length : Nat) : Int) →
      whileX XW g n (((1 + P.length : Nat) : Int), (i : Int), d) u = (.ok ((1 + R.length : Nat) : Int), u) := by
    intro k; induction k with
    | zero =>
      intro P Z i d n hs hl hk hf hi hi2 hd hfind
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have : P = R := by
        have := congrArg (List.take R.length) hs
        rw [List.take_left' rfl, show R.length = P.length by omega, List.take_left' rfl] at this; exact this.symm
      subst this
      unfold whileX; rw [bind_run, pass, if_pos (by omega), hd, if_pos h2]; rfl
    | succ k ih =>
      intro P Z i d n hs hl hk hf hi hi2 hd hfind
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      by_cases he : P.length = R.length
      · have : P = R := by
          have := congrArg (List.take R.length) hs
          rw [List.take_left' rfl, ← he, List.take_left' rfl] at this; exact this.symm
        subst this
        unfold whileX; rw [bind_run, pass, if_pos (by omega), hd, if_pos h2]; rfl
      · -- one more semicolon
        obtain ⟨Z1, hZ1⟩ : ∃ Z1, R = P ++ 59 :: Z1 := by
          have e1 := congrArg (List.take R.length) hs
          rw [List.take_left' rfl, List.take_append, List.take_of_length_le (by omega)] at e1
          obtain ⟨m, hm⟩ : ∃ m, R.length - P.length = m + 1 := ⟨R.length - P.length - 1, by omega⟩
          rw [hm, List.take_succ_cons] at e1; exact ⟨_, e1⟩
        have hodd := h1 P Z1 hZ1
        have hZ : Z = Z1 ++ 59 :: rest := by rw [hZ1] at hs; simpa using hs.symm
        obtain ⟨w, z, hwz, hw, hwl⟩ := first_semi Z1 rest
        rw [← hZ] at hwz
        have hsP : s = (59 :: P) ++ ((59 :: w) ++ 59 :: z) := by show 59 :: (R ++ 59 :: rest) = _; rw [hs, hwz]; simp
        have hdrop : s.drop (1 + P.length + 1) = w ++ 59 :: z := by
          rw [hsP, show 59 :: P ++ (59 :: w ++ 59 :: z) = (59 :: P ++ [59]) ++ (w ++ 59 :: z) by simp, List.drop_left' (by simp; omega)]
        have hnext : findFrom [59] (1 + P.length + 1) (s.drop (1 + P.length + 1)) = ((1 + (P ++ 59 :: w).length : Nat) : Int) := by
          rw [hdrop, find_at 59 w z hw]; simp; omega
        have hRl : R.length = P.length + 1 + Z1.length := by rw [hZ1]; simp; omega
        unfold whileX; rw [bind_run, pass, if_pos (by omega), hd, if_neg (by omega)]; dsimp only
        rw [show (((1 + P.length : Nat) : Int) + 1).toNat = 1 + P.length + 1 by omega, hnext]
        unfold whileX; rw [bind_run, pass, if_pos (by omega), slice_back s (by simp; omega), show net [] = 0 from rfl, Int.add_zero, if_neg (by omega)]; dsimp only
        rw [show ((i : Int) + 1).toNat = i + 1 by omega, hfind]
        refine ih (P ++ 59 :: w) z (1 + P.length) (net P) n (by rw [hs, hwz]; simp) (by simp; omega) (by simp; omega) (by omega) (by omega) (by simp) ?_ hnext
        rw [net_cut]; congr 1
        have := slice_mid (59 :: P) (59 :: w) (59 :: z)
        rw [← hsP] at this
        rw [show ((1 + P.length : Nat) : Int) = (((59 :: P).length : Nat) : Int) by simp; omega, show ((1 + (P ++ 59 :: w).length : Nat) : Int) = (((59 :: P).length + (59 :: w).length : Nat) : Int) by simp; omega, this]
  obtain ⟨c, R', hR, hc⟩ := hne
  obtain ⟨P, Z, hs, hP, hPl⟩ := first_semi R rest
  obtain ⟨P', rfl⟩ : ∃ P', P = c :: P' := by
    cases P with
    | nil => rw [hR] at hs; simp at hs; exact absurd hs.1 hc
    | cons d P' => rw [hR] at hs; simp at hs; exact ⟨P', by rw [hs.1]⟩
  have hf0 : findFrom [59] 1 (s.drop 1) = ((1 + (c :: P').length : Nat) : Int) := by
    show findFrom [59] 1 (R ++ 59 :: rest) = _
    rw [hs, find_at 59 _ Z hP]
  rw [hf0]
  refine main R.length (c :: P') Z 1 0 n hs hPl (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · rw [Int.zero_add]; congr 1
    have := slice_mid [59] (c :: P') (59 :: Z)
    rw [← hs] at this; exact this
  · show findFrom [59] 2 ((R ++ 59 :: rest).drop 1) = _
    rw [hs]; show findFrom [59] 2 (P' ++ 59 :: Z) = _
    rw [find_at 59 P' Z (by simp at hP; exact hP.2)]; simp; omega

/-! ### Two parameters -/

theorem oneParam_finds (s : T) (a val : T) (i k : Nat) (hs : slice s i k = a ++ 61 :: val) (h1 : slice s i ((i + a.length : Nat) : Int) = a) (h2 : slice s (((i + a.length : Nat) : Int) + 1) k = val) (ha : 61 ∉ a) :
    oneParam XW (.str s) i k u = (.ok (.str ((((((a.reverse.dropWhile blank).reverse.map fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c) ++ cs "=") ++ val.dropWhile blank).dropWhile blank).reverse.dropWhile blank).reverse), u) := by
  unfold oneParam
  simp only [bind_run, x_find3, x_s, hs]
  rw [show cs "=" = [61] from rfl, Int.toNat_natCast, find_at 61 a val ha, if_neg (by omega)]
  simp only [bind_run, x_slice, h1, h2, x_rstrip, x_lower, x_add, x_lstrip, x_strip]
/-- What the value is quoted as has an even number of quotes, and an odd number before each semicolon. -/
theorem written_odd (v : T) (hv : v.getLast? ≠ some 92) : (∀ P Z, written (cs "a") v = P ++ 59 :: Z → net P % 2 = 1) ∧ net (written (cs "a") v) % 2 = 0 := by
  have hw : written (cs "a") v = 97 :: 61 :: 34 :: (quoted v ++ [34]) := by unfold written; simp [cs]
  have n3 : ∀ r, net (97 :: 61 :: 34 :: r) = 1 + net r := by
    intro r; rw [net_other (by intro h; simp at h), net_other (by intro h; simp at h), net_other (by intro h; simp at h)]; simp
  refine ⟨fun P Z h => ?_, ?_⟩
  · rw [hw] at h
    match P, h with
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
    | a :: b :: c :: P, h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨Z', hz⟩ : ∃ Z', quoted v = P ++ 59 :: Z' := by
        have hl := congrArg List.getLast? h
        have hne : Z ≠ [] := by intro h0; subst h0; simp at hl
        obtain ⟨Z', x, rfl⟩ : ∃ Z' x, Z = Z' ++ [x] := ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
        have h := congrArg List.dropLast h
        rw [List.dropLast_concat, show P ++ 59 :: (Z' ++ [x]) = (P ++ 59 :: Z') ++ [x] by simp, List.dropLast_concat] at h
        exact ⟨Z', h⟩
      obtain ⟨v', rfl⟩ := quoted_cut hz
      have := net_quoted [] v' (by simp)
      rw [List.append_nil] at this
      rw [n3, this]; rfl
  · rw [hw, n3, net_quoted [34] v (fun h => absurd h hv)]; rfl
theorem params_two (v : T) (hv : v.getLast? ≠ some 92) (n : Nat) (hn : 2 * (written (cs "a") v).length + 8 < n) : params (two v) n = some [written (cs "a") v, written (cs "b") (cs "y")] := by
  obtain ⟨h1, h2⟩ := written_odd v hv
  have hw : written (cs "a") v = 97 :: 61 :: 34 :: (quoted v ++ [34]) := by unfold written; simp [cs]
  generalize hR : written (cs "a") v = R at h1 h2 hw hn
  have ht : two v = R ++ 59 :: cs " b=\"y\"" := by unfold two; rw [hR]; simp [cs, written, quoted]
  have hs : cs ";" ++ two v = 59 :: (R ++ 59 :: cs " b=\"y\"") := by rw [ht]; rfl
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  generalize hS : 59 :: (R ++ 59 :: cs " b=\"y\"") = S at hs
  have hl : S.length = R.length + 8 := by rw [← hS]; simp [cs]
  have hd : S.drop (1 + R.length) = 59 :: cs " b=\"y\"" := by rw [← hS, show 59 :: (R ++ 59 :: cs " b=\"y\"") = (59 :: R) ++ 59 :: cs " b=\"y\"" from rfl, List.drop_left' (by simp; omega)]
  have hd2 : S.drop (1 + R.length + 1) = cs " b=\"y\"" := by rw [← List.tail_drop, hd]; rfl
  -- the two ends
  have e1 := fun u => quotedEnd_finds u R (cs " b=\"y\"") h1 h2 ⟨97, _, hw, by decide⟩ (n + 3) (by omega)
  rw [hS] at e1; dsimp only at e1
  have e2 : ∀ u, quotedEnd XW (n + 3) (.str S) (((1 + R.length : Nat) : Int) + 1) (-1) u = (.ok (-1), u) := by
    intro u; unfold quotedEnd whileX; rw [bind_run]; rfl
  -- the two parameters
  have p1 : ∀ u, oneParam XW (.str S) ((1 : Nat) : Int) ((1 + R.length : Nat) : Int) u = (.ok (.str R), u) := by
    intro u
    have a1 := slice_mid [59] R (59 :: cs " b=\"y\"")
    have a2 := slice_mid [59] [97] (61 :: 34 :: (quoted v ++ [34]) ++ 59 :: cs " b=\"y\"")
    have a3 := slice_mid [59, 97, 61] (34 :: (quoted v ++ [34])) (59 :: cs " b=\"y\"")
    have b2 : [59] ++ ([97] ++ (61 :: 34 :: (quoted v ++ [34]) ++ 59 :: cs " b=\"y\"")) = S := by rw [← hS, hw]; simp
    have b3 : [59, 97, 61] ++ (34 :: (quoted v ++ [34]) ++ 59 :: cs " b=\"y\"") = S := by rw [← hS, hw]; simp
    rw [show [59] ++ (R ++ 59 :: cs " b=\"y\"") = S from hS] at a1; rw [b2] at a2; rw [b3] at a3
    have hRl : R.length = 3 + (quoted v).length + 1 := by rw [hw]; simp; omega
    rw [oneParam_finds u S [97] (34 :: (quoted v ++ [34])) 1 (1 + R.length) (by rw [show (((1 : Nat)) : Int) = ((([59] : T).length : Nat) : Int) from rfl]; rw [show 1 + R.length = ([59] : T).length + R.length from rfl, a1, hw]; rfl) a2
      (by rw [← a3]; congr 1; simp; omega) (by decide)]
    rw [hw]; congr 2
    show Val.str ((97 :: 61 :: 34 :: (quoted v ++ [34])).reverse.dropWhile blank).reverse = _
    simp [blank]
  have p2 : ∀ u, oneParam XW (.str S) ((1 + R.length + 1 : Nat) : Int) ((S.length : Nat) : Int) u = (.ok (.str (written (cs "b") (cs "y"))), u) := by
    intro u
    have b : ∀ x y : T, cs " b=\"y\"" = x ++ y → S = (59 :: R ++ [59] ++ x) ++ (y ++ []) := by intro x y h; rw [← hS, h]; simp
    have a1 := slice_mid (59 :: R ++ [59]) (cs " b=\"y\"") []
    have a2 := slice_mid (59 :: R ++ [59]) (cs " b") (cs "=\"y\"")
    have a3 := slice_mid (59 :: R ++ [59] ++ cs " b=") (cs "\"y\"") []
    rw [show (59 :: R ++ [59]) ++ (cs " b=\"y\"" ++ []) = S by rw [← hS]; simp] at a1
    rw [show (59 :: R ++ [59]) ++ (cs " b" ++ cs "=\"y\"") = S by rw [← hS]; simp [cs]] at a2
    rw [show (59 :: R ++ [59] ++ cs " b=") ++ (cs "\"y\"" ++ []) = S by rw [← hS]; simp [cs]] at a3
    have l1 : (59 :: R ++ [59]).length = 1 + R.length + 1 := by simp; omega
    have l3 : (59 :: R ++ [59] ++ cs " b=").length = 1 + R.length + 1 + 3 := by simp [cs]; omega
    rw [l1] at a1 a2; rw [l3] at a3
    rw [oneParam_finds u S (cs " b") (cs "\"y\"") (1 + R.length + 1) S.length
      (by rw [show S.length = 1 + R.length + 1 + (cs " b=\"y\"").length by rw [hl]; simp [cs]; omega, a1]; rfl) a2
      (by rw [← a3]; congr 1; rw [hl]; simp [cs]; omega) (by decide)]
    rfl
  unfold params parseParam
  simp only [bind_run, x_text, hs]
  rw [show XW.str S = Val.str S from rfl]
  simp only [x_s]
  have f0 : ∀ u, XW.num "_.find(_, _)" [.str S, .str (cs ";"), XW.int 0] u = (.ok 0, u) := by
    intro u; rw [show XW.int 0 = XW.int ((0 : Nat) : Int) from rfl, x_find, ← hS]; rfl
  have f1 : ∀ u, XW.num "_.find(_, _)" [.str S, .str (cs ";"), XW.int (0 + 1)] u = (.ok (findFrom [59] 1 (S.drop 1)), u) := fun u => x_find u S _ 1
  have f2 : ∀ u, XW.num "_.find(_, _)" [.str S, .str (cs ";"), XW.int ((1 + R.length : Nat) : Int)] u = (.ok ((1 + R.length : Nat) : Int), u) := by
    intro u; rw [x_find, hd]; rfl
  have f3 : ∀ u, XW.num "_.find(_, _)" [.str S, .str (cs ";"), XW.int (((1 + R.length : Nat) : Int) + 1)] u = (.ok (-1), u) := by
    intro u; rw [show (((1 + R.length : Nat) : Int) + 1) = ((1 + R.length + 1 : Nat) : Int) by omega, x_find, hd2]; rfl
  have f4 : ∀ u, XW.num "_.find(_, _)" [.str S, .str (cs ";"), XW.int ((S.length : Nat) : Int)] u = (.ok (-1), u) := by
    intro u; rw [x_find, List.drop_length]; rfl
  generalize hG : (fun x : Int × List Val => _) = G
  have g1 : ∀ u, G (0, []) u = (.ok (.inl (((1 + R.length : Nat) : Int), [.str R])), u) := by
    intro u; rw [← hG]; simp only [bind_run, f0, ite_true, f1]
    rw [show (0 : Int) + 1 = 1 from rfl, e1]; dsimp only
    rw [if_neg (by omega), bind_run, pure_run]; dsimp only; rw [bind_run]
    rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, p1]; rfl
  have g2 : ∀ u, G (((1 + R.length : Nat) : Int), [.str R]) u = (.ok (.inl (((S.length : Nat) : Int), [.str R, .str (written (cs "b") (cs "y"))])), u) := by
    intro u; rw [← hG]; simp only [bind_run, f2, ite_true, f3, e2]
    rw [if_pos (by decide), bind_run, x_len]; dsimp only; rw [bind_run]
    rw [show (((1 + R.length : Nat) : Int) + 1) = ((1 + R.length + 1 : Nat) : Int) by omega, p2]; rfl
  have g3 : ∀ u l, G (((S.length : Nat) : Int), l) u = (.ok (.inr l), u) := by
    intro u l; rw [← hG]; simp only [bind_run, f4]
    rw [if_neg (by omega)]; rfl
  unfold whileX; rw [bind_run, g1]; dsimp only
  unfold whileX; rw [bind_run, g2]; dsimp only
  unfold whileX; rw [bind_run, g3]; rfl
end
/-- For every value that does not end in a backslash: of two parameters written after each other, with their values quoted, `_parseparam` finds these two, with enough passes. -/
def QuotedIsFound : Prop := ∀ (v : T) (n : Nat), v.getLast? ≠ some 92 → 2 * (written (cs "a") v).length + 8 < n → params (two v) n = some [written (cs "a") v, written (cs "b") (cs "y")]
theorem quotedIsFound_proven : QuotedIsFound := fun v n hv hn => params_two v hv n hn
end PyLean.CoreLibs.EmailMod
