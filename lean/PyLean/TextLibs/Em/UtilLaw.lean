import PyLean.TextLibs.Em.PairLaw
import PyLean.TextLibs.Em.DateLaw
import PyLean.TextLibs.Em.QuoEval2

/-! `unquote` undoes `quote`, and `_parsedate_tz` reads the dates that `_format_timetuple_and_zone` writes. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-! ### `unquote` -/

/-- For every text `t`, `unquote('"' + quote(t) + '"')` is `t`, and so is `unquote('<' + t + '>')`. -/
def UnquoteLaw : Prop := ∀ (F n : Nat) (t : PStr) (s : St), 2 * (t.length : Int) + 2 ≤ ssizeMax →
  (∃ q, quoteStrP emR0 (.str t) s = (.ok (.str q), s) ∧ unquP (utQ F (n + 1)) (.str (cs "\"" ++ q ++ cs "\"")) s = (.ok (.str t), s)) ∧
  unquP (utQ F (n + 1)) (.str (cs "<" ++ t ++ cs ">")) s = (.ok (.str t), s)

theorem quote_esc (t : PStr) (s : St) : quoteStrP emR0 (.str t) s = (.ok (.str (escT2 t)), s) := by
  have e1 : cs "\\" = [92] := by decide
  have e2 : cs "\\\\" = [92, 92] := by decide
  have e3 : cs "\"" = [34] := by decide
  have e4 : cs "\\\"" = [92, 34] := by decide
  show ((.ok (.str (replT (cs "\"") (cs "\\\"") (replT (cs "\\") (cs "\\\\") t.length t).length (replT (cs "\\") (cs "\\\\") t.length t))), s) : Out St V V) = _
  rw [e1, e2, e3, e4, repl1 92 _ _ t (Nat.le_refl _), repl1 34 _ _ _ (Nat.le_refl _), List.flatMap_assoc]
  have : (fun x => List.flatMap (fun x => if x = 34 then [92, 34] else [x]) (if x = 92 then [92, 92] else [x])) = fun c => if c = 92 ∨ c = 34 then [92, c] else [c] := ?_
  · rw [this]; rfl
  funext c
  by_cases a : c = 92
  · subst a; rfl
  · by_cases b : c = 34
    · subst b; rfl
    · simp [a, b]

/-- After the first `replace`. -/
def halfT (t : PStr) : PStr := t.flatMap fun c => if c = 34 then [92, 34] else [c]

theorem un1 : ∀ (t : PStr) (n : Nat), (escT2 t).length ≤ n → replT [92, 92] [92] n (escT2 t) = halfT t
  | [], n, _ => by cases n <;> rfl
  | c :: t, n, h => by
    by_cases a : c = 92
    · subst a
      have e : escT2 (92 :: t) = 92 :: 92 :: escT2 t := by simp [escT2]
      rw [e] at h ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [replT, if_pos (by simp [List.isPrefixOf])]
      show [92] ++ replT [92, 92] [92] n (escT2 t) = _
      rw [un1 t n (by simp at h; omega)]; simp [halfT]
    by_cases b : c = 34
    · subst b
      have e : escT2 (34 :: t) = 92 :: 34 :: escT2 t := by simp [escT2]
      rw [e] at h ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at h; omega⟩
      rw [replT, if_neg (by simp [List.isPrefixOf]), replT, if_neg (by simp [List.isPrefixOf]), un1 t n (by simp at h; omega)]; simp [halfT]
    · have e : escT2 (c :: t) = c :: escT2 t := by simp [escT2, a, b]
      rw [e] at h ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      have a' : ¬ 92 = c := fun h => a h.symm
      rw [replT, if_neg (by simp [List.isPrefixOf, a']), un1 t n (by simp at h; omega)]; simp [halfT, b]

theorem half_head (t : PStr) : ∀ r, halfT t ≠ 34 :: r := by
  cases t with
  | nil => intro r h; cases h
  | cons c t =>
    intro r h
    by_cases b : c = 34
    · subst b; simp [halfT] at h
    · simp only [halfT, List.flatMap_cons, b, ite_false, List.cons_append, List.nil_append, List.cons.injEq] at h
      first | exact b h.1 | exact h.1

theorem un2 : ∀ (t : PStr) (n : Nat), (halfT t).length ≤ n → replT [92, 34] [34] n (halfT t) = t
  | [], n, _ => by cases n <;> rfl
  | c :: t, n, h => by
    by_cases b : c = 34
    · subst b
      have e : halfT (34 :: t) = 92 :: 34 :: halfT t := by simp [halfT]
      rw [e] at h ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [replT, if_pos (by simp [List.isPrefixOf])]
      show [34] ++ replT [92, 34] [34] n (halfT t) = _
      rw [un2 t n (by simp at h; omega)]; rfl
    · have e : halfT (c :: t) = c :: halfT t := by simp [halfT, b]
      rw [e] at h ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      have no : ([92, 34] : PStr).isPrefixOf (c :: halfT t) = false := by
        have hh := half_head t
        generalize halfT t = u at hh
        cases u with
        | nil => simp [List.isPrefixOf]
        | cons d u =>
          have : ¬ 34 = d := fun h => hh u (by rw [h])
          simp [List.isPrefixOf, this]
      rw [replT, no]; simp only [Bool.false_eq_true, ite_false]
      rw [un2 t n (by simp at h; omega)]

theorem inner (a : Nat) (t : PStr) (h : (t.length : Int) + 2 ≤ ssizeMax) (b : Nat) : pySlice (a :: (t ++ [b])) 1 (-1) = t := by
  have := slice_last (a :: (t ++ [b])) 1 (by simp)
  rw [show ((1 : Nat) : Int) = 1 from rfl] at this
  rw [this]; simp

theorem unq_steps (F n : Nat) (T : PStr) (s : St) (h : 1 < T.length) : unquP (utQ F (n + 1)) (.str T) s =
    (.ok (.str (if (cs "\"").isPrefixOf T && (cs "\"").isSuffixOf T then
        replT (cs "\\\"") (cs "\"") (replT (cs "\\\\") (cs "\\") (pySlice T 1 (-1)).length (pySlice T 1 (-1))).length (replT (cs "\\\\") (cs "\\") (pySlice T 1 (-1)).length (pySlice T 1 (-1)))
      else if (cs "<").isPrefixOf T && (cs ">").isSuffixOf T then pySlice T 1 (-1) else T)), s) := by
  have bt : ∀ a b : String, between (utQ F (n + 1)) (.str T) a b s = (.ok ((cs a).isPrefixOf T && (cs b).isSuffixOf T), s) := by
    intro a b
    show ((if (cs a).isPrefixOf T = true then pure ((cs b).isSuffixOf T) else pure false : JM St V Bool) s) = _
    cases (cs a).isPrefixOf T <;> rfl
  have big : ((T.length : Int) > 1) := by omega
  unfold unquP
  rw [bind_run, show g (utQ F (n + 1)) "len" [.str T] s = (.ok (.int T.length), s) from rfl]
  dsimp only
  rw [bind_run, show cmpB (utQ F (n + 1)) ">" (.int T.length) ((utQ F (n + 1)).int 1) s = (.ok (decide ((T.length : Int) > 1)), s) from rfl]
  simp only [big, decide_true, ite_true]
  rw [bind_run, bt]
  dsimp only
  by_cases h1 : ((cs "\"").isPrefixOf T && (cs "\"").isSuffixOf T) = true
  · rw [if_pos h1, if_pos h1]; rfl
  rw [if_neg h1, if_neg h1, bind_run, bt]
  dsimp only
  by_cases h2 : ((cs "<").isPrefixOf T && (cs ">").isSuffixOf T) = true
  · rw [if_pos h2, if_pos h2]; rfl
  · rw [if_neg h2, if_neg h2]; rfl

theorem ends (a b : Nat) (t : PStr) : (([a] : PStr).isPrefixOf (a :: (t ++ [b])) && ([b] : PStr).isSuffixOf (a :: (t ++ [b]))) = true := by
  have : ([b] : PStr).isSuffixOf (a :: (t ++ [b])) = true := by rw [List.isSuffixOf_iff_suffix]; exact ⟨a :: t, rfl⟩
  rw [this]; simp [List.isPrefixOf]

theorem unquoteLaw_proven : UnquoteLaw := by
  intro F n t s hs
  have e3 : cs "\"" = [34] := by decide
  have e5 : cs "<" = [60] := by decide
  have e6 : cs ">" = [62] := by decide
  have len := escT2_len t
  refine ⟨⟨escT2 t, quote_esc t s, ?_⟩, ?_⟩
  · rw [e3, show [34] ++ escT2 t ++ [34] = 34 :: (escT2 t ++ [34]) by simp, unq_steps F n _ s (by simp)]
    rw [e3, ends 34 34, if_pos rfl, inner 34 (escT2 t) (by omega) 34]
    rw [show cs "\\\\" = [92, 92] by decide, show cs "\\" = [92] by decide, show cs "\\\"" = [92, 34] by decide, un1 t _ (Nat.le_refl _), un2 t _ (Nat.le_refl _)]
  · rw [e5, e6, show [60] ++ t ++ [62] = 60 :: (t ++ [62]) by simp, unq_steps F n _ s (by simp)]
    have no : ((cs "\"").isPrefixOf (60 :: (t ++ [62])) && (cs "\"").isSuffixOf (60 :: (t ++ [62]))) = false := by rw [e3]; simp [List.isPrefixOf]
    rw [no, e5, e6, ends 60 62]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [inner 60 t (by omega) 62]

/-! ### Dates -/

/-- For every time tuple with a year from 100 to 9999, a month, a day, an hour, a minute and a second of at most two digits, a day of the week, and every zone
of `Zone`: `_parsedate_tz` reads from what `_format_timetuple_and_zone` writes the same numbers and the offset of the zone. -/
def DateRound : Prop := ∀ (F n y : Nat) (m : Fin 12) (d hh mm ss : Nat) (w : Fin 7) (yd dst : V) (z : PStr) (o : Option Int) (s s' : St),
  100 ≤ y → y < 10000 → d < 100 → hh < 100 → mm < 100 → ss < 100 → Zone z o →
  ∃ t s1, fmtTimeP (utQ F (n + 1)) (.tup (.chain [.int y, .int (m + 1), .int d, .int hh, .int mm, .int ss, .int w, yd, dst]), .str z) s = (.ok (.str t), s) ∧
    parsedateTzP dtQ0 (.str t) s' = (.ok (.list (.chain [.int y, .int (m + 1), .int d, .int hh, .int mm, .int ss, .int 0, .int 1, .int (-1),
      match o with | none => .none | some i => .int i])), s1)

theorem two_ok : ∀ d < 100, (DecObj.decText 4300 (d : Nat)).map (zeros 2) = .ok (dig 2 d) := by decide +kernel
theorem four_all : ∀ a : Fin 100, ∀ b : Fin 100, (DecObj.decText 4300 ((100 * a.val + b.val : Nat) : Int)).map (zeros 4) = .ok (dig 4 (100 * a.val + b.val)) := by decide +kernel
theorem four_ok (d : Nat) (h : d < 10000) : (DecObj.decText 4300 (d : Nat)).map (zeros 4) = .ok (dig 4 d) := by
  have := four_all ⟨d / 100, by omega⟩ ⟨d % 100, by omega⟩
  rwa [show 100 * (d / 100) + d % 100 = d by omega] at this

theorem map_ok {x : Py PStr} {f : PStr → PStr} {t : PStr} (h : x.map f = .ok t) : ∃ u, x = .ok u ∧ f u = t := by
  cases x with
  | error e => cases h
  | ok u => exact ⟨u, rfl, by cases h; rfl⟩

theorem ps (n : Nat) (f : PStr) (t : PStr) (l : List V) (r : PStr) (s : St) : pctU (n + 1) (37 :: 115 :: f) (.str t :: l) r s = pctU n f l (r ++ t) s := rfl
theorem p2 (n : Nat) (f : PStr) (i : Int) (l : List V) (r : PStr) (s : St) {t : PStr} (h : DecObj.decText 4300 i = .ok t) :
    pctU (n + 1) (37 :: 48 :: 50 :: 100 :: f) (.int i :: l) r s = pctU n f l (r ++ zeros 2 t) s := by
  show ((lift (DecObj.decText 4300 i) : JM St V PStr) >>= fun t => pctU n f l (r ++ zeros 2 t)) s = _
  rw [h]; rfl
theorem p4 (n : Nat) (f : PStr) (i : Int) (l : List V) (r : PStr) (s : St) {t : PStr} (h : DecObj.decText 4300 i = .ok t) :
    pctU (n + 1) (37 :: 48 :: 52 :: 100 :: f) (.int i :: l) r s = pctU n f l (r ++ zeros 4 t) s := by
  show ((lift (DecObj.decText 4300 i) : JM St V PStr) >>= fun t => pctU n f l (r ++ zeros 4 t)) s = _
  rw [h]; rfl
theorem pc32 (n : Nat) (f : PStr) (l : List V) (r : PStr) (s : St) : pctU (n + 1) (32 :: f) l r s = pctU n f l (r ++ [32]) s := by cases f <;> cases l <;> rfl
theorem pc44 (n : Nat) (f : PStr) (l : List V) (r : PStr) (s : St) : pctU (n + 1) (44 :: f) l r s = pctU n f l (r ++ [44]) s := by cases f <;> cases l <;> rfl
theorem pc58 (n : Nat) (f : PStr) (l : List V) (r : PStr) (s : St) : pctU (n + 1) (58 :: f) l r s = pctU n f l (r ++ [58]) s := by cases f <;> cases l <;> rfl

theorem month_item (m : Fin 12) (s : St) : itemAt (V.chain (monT.map .str)).items ((m : Int) + 1 - 1) "list" s = (.ok (.str (monthAbbr.getD m [])), s) := by
  have : ∀ m : Fin 12, itemAt (V.chain (monT.map .str)).items ((m : Int) + 1 - 1) "list" { tape := [] } = (.ok (.str (monthAbbr.getD m [])), { tape := [] }) := by decide +kernel
  have h := congrArg Prod.fst (this m)
  rw [items_chain] at h ⊢
  have e : ((m : Int) + 1 - 1) = (m.val : Nat) := by omega
  rw [e] at h ⊢
  rw [itemAt_ok _ m.val (by simp [monT]) (by have := m.2; simp only [ssizeMax]; omega)] at h ⊢
  exact Prod.ext h rfl
theorem day_item (w : Fin 7) (s : St) : itemAt (V.chain (weekT.map .str)).items (w : Int) "list" s = (.ok (.str (dayAbbr.getD w [])), s) := by
  have : ∀ w : Fin 7, itemAt (V.chain (weekT.map .str)).items (w : Int) "list" { tape := [] } = (.ok (.str (dayAbbr.getD w [])), { tape := [] }) := by decide +kernel
  have h := congrArg Prod.fst (this w)
  rw [items_chain] at h ⊢
  have e : ((w : Int)) = (w.val : Nat) := rfl
  rw [e] at h ⊢
  rw [itemAt_ok _ w.val (by simp [weekT]) (by have := w.2; simp only [ssizeMax]; omega)] at h ⊢
  exact Prod.ext h rfl

theorem fmt_ok (F n y : Nat) (m : Fin 12) (d hh mm ss : Nat) (w : Fin 7) (yd dst : V) (z : PStr) (s : St) (h1 : y < 10000) (h2 : d < 100) (h3 : hh < 100) (h4 : mm < 100) (h5 : ss < 100) :
    fmtTimeP (utQ F (n + 1)) (.tup (.chain [.int y, .int (m + 1), .int d, .int hh, .int mm, .int ss, .int w, yd, dst]), .str z) s =
      (.ok (.str (dayAbbr.getD w [] ++ cs ", " ++ dig 2 d ++ [32] ++ monthAbbr.getD m [] ++ [32] ++ dig 4 y ++ [32] ++ dig 2 hh ++ [58] ++ dig 2 mm ++ [58] ++ dig 2 ss ++ [32] ++ z)), s) := by
  obtain ⟨dt, a1, b1⟩ := map_ok (two_ok d h2)
  obtain ⟨ht, a2, b2⟩ := map_ok (two_ok hh h3)
  obtain ⟨mt, a3, b3⟩ := map_ok (two_ok mm h4)
  obtain ⟨st, a4, b4⟩ := map_ok (two_ok ss h5)
  obtain ⟨yt, a5, b5⟩ := map_ok (four_ok y h1)
  unfold fmtTimeP
  dsimp only
  let T : V := .tup (.chain [.int y, .int (m + 1), .int d, .int hh, .int mm, .int ss, .int w, yd, dst])
  rw [bind_run, show (utQ F (n + 1)).op .item [T, (utQ F (n + 1)).int 6] s = (.ok (.int w), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [(utQ F (n + 1)).list (weekT.map (utQ F (n + 1)).str), .int w] s = _ from day_item w s]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [T, (utQ F (n + 1)).int 2] s = (.ok (.int d), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [T, (utQ F (n + 1)).int 1] s = (.ok (.int (m + 1)), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .sub [.int (m + 1), (utQ F (n + 1)).int 1] s = (.ok (.int (m + 1 - 1)), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [(utQ F (n + 1)).list (monT.map (utQ F (n + 1)).str), .int (m + 1 - 1)] s = _ from month_item m s]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [T, (utQ F (n + 1)).int 0] s = (.ok (.int y), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [T, (utQ F (n + 1)).int 3] s = (.ok (.int hh), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [T, (utQ F (n + 1)).int 4] s = (.ok (.int mm), s) from rfl]
  dsimp only
  rw [bind_run, show (utQ F (n + 1)).op .item [T, (utQ F (n + 1)).int 5] s = (.ok (.int ss), s) from rfl]
  dsimp only
  show ((pctU ((cs "%s, %02d %s %04d %02d:%02d:%02d %s").length + 1) (cs "%s, %02d %s %04d %02d:%02d:%02d %s") [.str (dayAbbr.getD w []), .int d, .str (monthAbbr.getD m []), .int y, .int hh, .int mm, .int ss, .str z] []
    >>= fun t => pure (V.str t)) s) = _
  have ef : cs "%s, %02d %s %04d %02d:%02d:%02d %s" = [37, 115, 44, 32, 37, 48, 50, 100, 32, 37, 115, 32, 37, 48, 52, 100, 32, 37, 48, 50, 100, 58, 37, 48, 50, 100, 58, 37, 48, 50, 100, 32, 37, 115] := by decide
  have es : cs ", " = [44, 32] := by decide
  rw [bind_run, ef, es]
  have run : ∀ k, k = 34 + 1 → pctU k [37, 115, 44, 32, 37, 48, 50, 100, 32, 37, 115, 32, 37, 48, 52, 100, 32, 37, 48, 50, 100, 58, 37, 48, 50, 100, 58, 37, 48, 50, 100, 32, 37, 115]
      [.str (dayAbbr.getD w []), .int d, .str (monthAbbr.getD m []), .int y, .int hh, .int mm, .int ss, .str z] [] s = (.ok
      (dayAbbr.getD w [] ++ [44, 32] ++ dig 2 d ++ [32] ++ monthAbbr.getD m [] ++ [32] ++ dig 4 y ++ [32] ++ dig 2 hh ++ [58] ++ dig 2 mm ++ [58] ++ dig 2 ss ++ [32] ++ z), s) := by
    rintro k rfl
    refine (ps _ _ _ _ _ _).trans ((pc44 _ _ _ _ _).trans ((pc32 _ _ _ _ _).trans ((p2 _ _ _ _ _ _ a1).trans ((pc32 _ _ _ _ _).trans ?_))))
    refine (ps _ _ _ _ _ _).trans ((pc32 _ _ _ _ _).trans ((p4 _ _ _ _ _ _ a5).trans ((pc32 _ _ _ _ _).trans ((p2 _ _ _ _ _ _ a2).trans ?_))))
    refine (pc58 _ _ _ _ _).trans ((p2 _ _ _ _ _ _ a3).trans ((pc58 _ _ _ _ _).trans ((p2 _ _ _ _ _ _ a4).trans ((pc32 _ _ _ _ _).trans ((ps _ _ _ _ _ _).trans ?_)))))
    rw [b1, b2, b3, b4, b5]
    show ((.ok _, s) : Out St V PStr) = _
    simp
  rw [run _ (by simp only [List.length_cons, List.length_nil])]; rfl

theorem dateRound_proven : DateRound := by
  intro F n y m d hh mm ss w yd dst z o s s' h1 h2 h3 h4 h5 h6 hz
  obtain ⟨s1, e⟩ := dateLaw_proven (some w) d false m y hh mm (some ss) z o s' h3 (by simp) h1 h2 h4 h5 (fun x h => by cases h; exact h6) hz
  refine ⟨_, s1, fmt_ok F n y m d hh mm ss w yd dst z s h2 h3 h4 h5 h6, ?_⟩
  refine Eq.trans (congrArg (fun t => parsedateTzP dtQ0 (.str t) s') ?_) e
  simp

end PyLean.TextLibs.Em
