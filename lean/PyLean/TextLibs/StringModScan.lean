import PyLean.TextLibs.StringModTplProps

/-! The default scanner (`scanD`) against the documented reading (`piecesD`). -/

namespace PyLean.TextLibs.StringMod

open PyLean

abbrev tw (u : List Nat) : List Nat := u.takeWhile isIdCont
abbrev dw (u : List Nat) : List Nat := u.dropWhile isIdCont

theorem isIdStart_ne36 {d : Nat} (h : isIdStart d = true) : d ≠ 36 := by
  intro e; subst e; simp [isIdStart] at h

/-! ### Equations -/

theorem scanD_lit {p c : Nat} {t : List Nat} (h : c ≠ 36) : scanD p (c :: t) = scanD (p + 1) t := by
  rw [scanD.eq_def]; simp [h]

theorem scanD_end (p : Nat) : scanD p [36] = [invM p] := by
  rw [scanD.eq_def]; simp

theorem scanD_esc (p : Nat) (u : List Nat) : scanD p (36 :: 36 :: u) = escM p :: scanD (p + 2) u := by
  rw [scanD.eq_def]; simp

theorem scanD_named {p d : Nat} {u : List Nat} (h : isIdStart d = true) :
    scanD p (36 :: d :: u) = namedM p (d :: tw u) :: scanD (p + 2 + (tw u).length) (dw u) := by
  rw [scanD.eq_def]; simp [h, isIdStart_ne36 h]

theorem scanD_braced {p : Nat} {u : List Nat} (h : (bracedId u).isSome = true) :
    scanD p (36 :: 123 :: u) = bracedM p (tw u) :: scanD (p + 3 + (tw u).length) (dw u).tail := by
  rw [scanD.eq_def]; simp [h, isIdStart]

theorem scanD_bad {p d : Nat} {u : List Nat} (h1 : d ≠ 36) (h2 : isIdStart d = false)
    (h3 : ¬ (d = 123 ∧ (bracedId u).isSome = true)) :
    scanD p (36 :: d :: u) = invM p :: scanD (p + 1) (d :: u) := by
  rw [scanD.eq_def]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, h1, h2, Bool.false_eq_true, h3]

theorem piecesD_lit {p c : Nat} {t : List Nat} (h : c ≠ 36) :
    piecesD p (c :: t) = .ch c :: piecesD (p + 1) t := by
  rw [piecesD.eq_def]; simp [h]

theorem piecesD_end (p : Nat) : piecesD p [36] = [.bad p] := by
  rw [piecesD.eq_def]; simp

theorem piecesD_esc (p : Nat) (u : List Nat) : piecesD p (36 :: 36 :: u) = .esc :: piecesD (p + 2) u := by
  rw [piecesD.eq_def]; simp

theorem piecesD_named {p d : Nat} {u : List Nat} (h : isIdStart d = true) :
    piecesD p (36 :: d :: u) =
      .ident (d :: tw u) (36 :: d :: tw u) :: piecesD (p + 2 + (tw u).length) (dw u) := by
  rw [piecesD.eq_def]; simp [h, isIdStart_ne36 h]

theorem piecesD_braced {p : Nat} {u : List Nat} (h : (bracedId u).isSome = true) :
    piecesD p (36 :: 123 :: u) =
      .ident (tw u) ([36, 123] ++ tw u ++ [125]) :: piecesD (p + 3 + (tw u).length) (dw u).tail := by
  rw [piecesD.eq_def]; simp [h, isIdStart]

theorem piecesD_bad {p d : Nat} {u : List Nat} (h1 : d ≠ 36) (h2 : isIdStart d = false)
    (h3 : ¬ (d = 123 ∧ (bracedId u).isSome = true)) :
    piecesD p (36 :: d :: u) = .bad p :: piecesD (p + 1) (d :: u) := by
  rw [piecesD.eq_def]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, h1, h2, Bool.false_eq_true, h3]

/-- The braced placeholder spells `u`. -/
theorem braced_split {u : List Nat} (h : (bracedId u).isSome = true) :
    u = tw u ++ 125 :: (dw u).tail := by
  have hb2 := (bracedId_some h).2
  conv => lhs; rw [← List.takeWhile_append_dropWhile (p := isIdCont) (l := u)]
  congr 1
  cases hh : u.dropWhile isIdCont with
  | nil => rw [hh] at hb2; simp at hb2
  | cons x xs => rw [hh] at hb2; simp at hb2; simp [hb2, dw, hh]

/-! ### The sub loop -/

theorem subWith_cons (s : Str) (f : TMatch → Py Str) (pos : Nat) (m : TMatch) (ms : List TMatch) :
    subWith s f pos (m :: ms) =
      (f m >>= fun r => subWith s f m.stop ms >>= fun rest =>
        .ok ((s.drop pos).take (m.start - pos) ++ r ++ rest)) := rfl

theorem joinM_cons (F : Piece → Py Str) (x : Piece) (xs : List Piece) :
    joinM F (x :: xs) = (F x >>= fun a => joinM F xs >>= fun b => .ok (a ++ b)) := rfl

theorem bind_cat (x y : Py Str) (g : Str) :
    (x >>= fun r => y >>= fun rest => (.ok (g ++ r ++ rest) : Py Str)) =
      Except.map (g ++ ·) (x >>= fun a => y >>= fun b => .ok (a ++ b)) := by
  cases x <;> cases y <;> simp [bind, Except.bind, Except.map]

theorem map_nil_append (y : Py Str) : Except.map (([] : Str) ++ ·) y = y := by
  cases y <;> simp [Except.map]

theorem map_lit (y : Py Str) (g : Str) (c : Nat) :
    Except.map ((g ++ [c]) ++ ·) y =
      Except.map (g ++ ·) ((.ok [c] : Py Str) >>= fun a => y >>= fun b => .ok (a ++ b)) := by
  cases y <;> simp [bind, Except.bind, Except.map]

/-- `pattern.sub` over the default matches against the pieces, for any replacement functions
that agree on each kind of match (`g`: the text since the last match). -/
theorem subWith_scanD (s : Str) (f : TMatch → Py Str) (F : Piece → Py Str)
    (hch : ∀ c, F (.ch c) = .ok [c]) (hesc : ∀ pos, f (escM pos) = F .esc)
    (hnamed : ∀ pos d w, f (namedM pos (d :: w)) = F (.ident (d :: w) (36 :: d :: w)))
    (hbraced : ∀ pos w, w ≠ [] → f (bracedM pos w) = F (.ident w ([36, 123] ++ w ++ [125])))
    (hinv : ∀ pos, pos < s.length → f (invM pos) = F (.bad pos)) :
    ∀ (n : Nat) (r : List Nat) (q : Nat) (g : List Nat) (p : Nat), r.length ≤ n →
      s.drop q = g ++ r → p = q + g.length →
      subWith s f q (scanD p r) = (joinM F (piecesD p r)).map (g ++ ·) := by
  intro n
  induction n with
  | zero =>
    intro r q g p hr hs hp
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [scanD.eq_def, piecesD.eq_def]
    simp [subWith, joinM, hs, Except.map]
  | succ n ih =>
    intro r q g p hr hs hp
    cases r with
    | nil =>
      rw [scanD.eq_def, piecesD.eq_def]
      simp [subWith, joinM, hs, Except.map]
    | cons c t =>
      have hle : q ≤ s.length := by
        rcases Nat.lt_or_ge s.length q with h | h
        · rw [List.drop_eq_nil_of_le (by omega)] at hs; simp at hs
        · exact h
      have hq : q + g.length + (t.length + 1) = s.length := by
        have := congrArg List.length hs
        simp at this; omega
      have hgap : (s.drop q).take (p - q) = g := by
        rw [hs, show p - q = g.length by omega]; simp
      have hdrop : ∀ k (rest : List Nat), c :: t = k ++ rest → s.drop (p + k.length) = rest := by
        intro k rest hk
        have e : s.drop (p + k.length) = (s.drop q).drop (g.length + k.length) := by
          rw [List.drop_drop]; congr 1; omega
        rw [e, hs, hk, ← List.append_assoc]
        exact List.drop_left' (by simp)
      simp only [List.length_cons] at hr
      by_cases hc : c ≠ 36
      · rw [scanD_lit hc, piecesD_lit hc, joinM_cons, hch]
        rw [ih t q (g ++ [c]) (p + 1) (by omega) (by rw [hs]; simp) (by simp; omega)]
        exact map_lit _ g c
      · have hc : c = 36 := by omega
        subst hc
        have hpos : p < s.length := by omega
        cases t with
        | nil =>
          rw [scanD_end, piecesD_end, subWith_cons, joinM_cons, hinv _ hpos]
          simp only [invM]
          have h1 := hdrop [36] [] (by simp)
          simp only [List.length_singleton] at h1
          rw [hgap]
          simp only [subWith, joinM]
          rw [h1, bind_cat]
        | cons d u =>
          simp only [List.length_cons] at hr
          by_cases hd : d = 36
          · subst hd
            rw [scanD_esc, piecesD_esc, subWith_cons, joinM_cons, hesc]
            simp only [escM]
            rw [hgap, ih u (p + 2) [] (p + 2) (by omega) (by simpa using hdrop [36, 36] u (by simp))
              (by simp), map_nil_append, bind_cat]
          · by_cases hid : isIdStart d = true
            · rw [scanD_named hid, piecesD_named hid, subWith_cons, joinM_cons, hnamed]
              simp only [namedM, List.length_cons]
              have hl := dropWhile_len_le isIdCont u
              have hd2 := hdrop (36 :: d :: tw u) (dw u) (by simp [tw, dw])
              simp only [List.length_cons] at hd2
              rw [hgap, show p + 1 + ((tw u).length + 1) = p + 2 + (tw u).length by omega,
                ih (dw u) (p + 2 + (tw u).length) [] (p + 2 + (tw u).length) (by simp [dw] at hl ⊢; omega)
                  (by rw [← hd2]; simp; congr 1; omega) (by simp),
                map_nil_append, bind_cat]
            · have hid' : isIdStart d = false := by simpa using hid
              by_cases hb : d = 123 ∧ (bracedId u).isSome = true
              · obtain ⟨hb1, hb2⟩ := hb
                subst hb1
                rw [scanD_braced hb2, piecesD_braced hb2, subWith_cons, joinM_cons, hbraced _ _ (bracedId_ne hb2)]
                simp only [bracedM]
                have hl := dropWhile_len_le isIdCont u
                have htl := List.length_tail (l := u.dropWhile isIdCont)
                have hd2 := hdrop (36 :: 123 :: tw u ++ [125]) (dw u).tail
                  (by conv => lhs; rw [braced_split hb2]
                      simp)
                simp only [List.length_cons, List.length_append, List.length_nil] at hd2
                rw [hgap,
                  ih (dw u).tail (p + 3 + (tw u).length) [] (p + 3 + (tw u).length)
                    (by simp [dw] at hl htl ⊢; omega)
                    (by rw [← hd2]; simp; congr 1; omega) (by simp),
                  map_nil_append, bind_cat]
              · rw [scanD_bad hd hid' hb, piecesD_bad hd hid' hb, subWith_cons, joinM_cons,
                  hinv _ hpos]
                simp only [invM]
                rw [hgap, ih (d :: u) (p + 1) [] (p + 1) (by simp; omega)
                  (by simpa using hdrop [36] (d :: u) (by simp)) (by simp), map_nil_append, bind_cat]

end PyLean.TextLibs.StringMod
