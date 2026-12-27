import PyLean.TextLibs.Pl.TextLaws

/-! The laws of paths as texts, Windows: reading the text of a path gives the path back, and what is false there -/

namespace PyLean.TextLibs.Pl.Text

open PyLean
open PyLean.TextLibs.Path

/-- Names of a Windows path: neither slash is in them. -/
def WNames (l : List T) : Prop := ∀ n ∈ l, Name 92 n ∧ 47 ∉ n
theorem WNames.names {l : List T} (h : WNames l) : Names 92 l := fun n m => (h n m).1
theorem noSep_name {n : T} (h : Name 92 n ∧ 47 ∉ n) : NoSep n := fun c m => by
  rw [notSep_iff]; exact ⟨fun e => h.1.2.2 (e ▸ m), fun e => h.2 (e ▸ m)⟩
theorem back_id {s : T} (h : 47 ∉ s) : toBack s = s := by
  unfold toBack; induction s with
  | nil => rfl
  | cons c r ih => simp only [List.mem_cons, not_or] at h; rw [List.map_cons, ih h.2, ite_eq_right]; simpa using fun e : c = 47 => h.1 e.symm
theorem back_no (s : T) : 47 ∉ toBack s := by
  unfold toBack; intro m; rw [List.mem_map] at m; obtain ⟨c, _, e⟩ := m; split at e
  · cases e
  · rename_i h; simp at h; exact h e
theorem join_no {l : List T} (h : WNames l) : 47 ∉ joinT 92 l := by
  induction l with
  | nil => simp [joinT]
  | cons a r ih => cases r with
    | nil => exact (h a List.mem_cons_self).2
    | cons b r =>
      have := ih fun n m => h n (List.mem_cons_of_mem _ m)
      simp only [joinT, List.mem_append, List.mem_cons, not_or]; exact ⟨(h a List.mem_cons_self).2, by decide, this⟩
theorem cut_mem_no {s : T} (h : 47 ∉ s) : ∀ n ∈ cut 92 s, 47 ∉ n := by
  induction s with
  | nil => intro n m k; simp [cut] at m; subst m; cases k
  | cons c r ih =>
    intro n m k
    simp only [List.mem_cons, not_or] at h
    rw [cut_cons] at m; split at m
    · rcases List.mem_cons.1 m with rfl | m
      · cases k
      · exact ih h.2 n m k
    · have := cut_ne 92 r; cases e : cut 92 r with
      | nil => exact this e
      | cons x l =>
        rw [e] at m ih; rcases List.mem_cons.1 m with rfl | m
        · rcases List.mem_cons.1 k with k | k
          · exact h.1 k
          · exact ih h.2 x List.mem_cons_self k
        · exact ih h.2 n (List.mem_cons_of_mem _ m) k
theorem cut_no {s : T} (h : 47 ∉ s) : WNames (names 92 s) := fun n m => ⟨names_ok s n m, cut_mem_no h n (List.mem_filter.1 m).1⟩
/-- The first character of joined names is no slash. -/
theorem join_first {l : List T} (h : WNames l) : ∀ x r, joinT 92 l = x :: r → isSepN x = false := by
  intro x r e; cases l with
  | nil => cases e
  | cons a l =>
    have ha := h a List.mem_cons_self
    have : x ∈ a := by
      cases a with
      | nil => exact absurd rfl ha.1.1
      | cons c a => cases l <;> (simp only [joinT, List.cons_append] at e; cases e; exact List.mem_cons_self)
    exact noSep_name ha x this
/-- Of a text without '/' only what `splitroot` says matters. -/
theorem parse_shape {s D R Z : T} (h : 47 ∉ s) (ne : s ≠ []) (k : NtRootShape s D R Z) : parse true s = (D, uncRoot 92 D R, names 92 Z) := by
  unfold parse; rw [ite_eq_right ne]; simp only [splitroot, ite_true, sepOf, back_id h, root_eq k]
theorem unc_root (D : T) {R : T} (h : R ≠ []) : uncRoot 92 D R = R := by unfold uncRoot; cases R with | nil => exact absurd rfl h | cons a r => rfl
/-- A path with a drive or a root shows both and then the names. -/
theorem show_abs {D R : T} {t : List T} (h : D ++ R ≠ []) : show_ true (D, R, t) = D ++ R ++ joinT 92 t := by
  unfold show_ format
  have : (!D.isEmpty || !R.isEmpty) = true := by cases D <;> cases R <;> simp at h ⊢
  simp only [this, ite_true, sepOf]
  rw [ite_eq_right]; cases D <;> cases R <;> simp at h ⊢

theorem extUnc_form {q : T} (h : ExtUnc q) : ∃ a b c d e f g i, q = [a, b, c, d, e, f, g, i] ∧ isSepN c = false ∧ isSepN d = true ∧ isSepN e = false ∧ isSepN f = false ∧ isSepN g = false ∧ isSepN i = true := by
  have K : ∀ c n, (if 97 ≤ (if (c == 47) = true then 92 else c) ∧ (if (c == 47) = true then 92 else c) ≤ 122 then (if (c == 47) = true then 92 else c) - 32 else (if (c == 47) = true then 92 else c)) = n → (isSepN c = true ↔ n = 92) := by
    intro c n h; rw [isSep_iff]; by_cases e : c = 47
    · subst e; simp at h; simp [← h]
    · have e' : (c == 47) = false := by simpa using e
      simp only [e', Bool.false_eq_true, ite_false] at h; split at h <;> omega
  have hl := congrArg List.length h
  simp only [upperA, toBack, List.length_map, List.length_cons, List.length_nil] at hl
  match q, hl with
  | [a, b, c, d, e, f, g, i], _ =>
    simp only [ExtUnc, upperA, toBack, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    obtain ⟨_, _, h3, h4, h5, h6, h7, h8⟩ := h
    have F : ∀ {c n}, (isSepN c = true ↔ n = 92) → n ≠ 92 → isSepN c = false := fun h k => by rw [← Bool.not_eq_true]; exact fun x => k (h.1 x)
    exact ⟨a, b, c, d, e, f, g, i, rfl, F (K _ _ h3) (by decide), (K _ _ h4).2 rfl, F (K _ _ h5) (by decide), F (K _ _ h6) (by decide), F (K _ _ h7) (by decide), (K _ _ h8).2 rfl⟩
/-- Two slashes stay the prefix if only what comes after the share changes. -/
theorem pre_tail {a b : Nat} {X Y Z Z' : T} (hX : NoSep X) (hY : NoSep Y) (h : ¬∃ q r, a :: b :: (X ++ 92 :: (Y ++ 92 :: Z)) = q ++ r ∧ ExtUnc q) :
    ¬∃ q r, a :: b :: (X ++ 92 :: (Y ++ 92 :: Z')) = q ++ r ∧ ExtUnc q := by
  rintro ⟨q, r, e, hq⟩
  obtain ⟨a', b', c, d, e1, f, g, i, rfl, h1, h2, h3, h4, h5, h6⟩ := extUnc_form hq
  have s92 : isSepN 92 = true := rfl
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨rfl, rfl, e⟩ := e
  match X, hX with
  | [], _ => simp only [List.nil_append, List.cons.injEq] at e; rw [← e.1, s92] at h1; cases h1
  | [x], _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    match Y, hY with
    | [], _ => simp only [List.nil_append, List.cons.injEq] at e; rw [← e.1, s92] at h3; cases h3
    | [_], _ => simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; rw [← e.2.1, s92] at h4; cases h4
    | [_, _], _ => simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; rw [← e.2.2.1, s92] at h5; cases h5
    | [_, _, _], _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, _⟩ := e
      exact h ⟨_, Z, rfl, hq⟩
    | y1 :: y2 :: y3 :: y4 :: Y, hY =>
      simp only [List.cons_append, List.cons.injEq] at e; have := hY y4 (by simp); rw [e.2.2.2.1, h6] at this; cases this
  | x :: y :: X, hX => simp only [List.cons_append, List.cons.injEq] at e; have := hX y (by simp); rw [e.2.1, h2] at this; cases this
theorem share_tail {s pre X Y Z : T} (h : NtPre s pre (X ++ 92 :: (Y ++ 92 :: Z))) (hX : NoSep X) (hY : NoSep Y) (Z' : T) :
    NtRootShape (pre ++ X ++ 92 :: Y ++ 92 :: Z') (pre ++ X ++ 92 :: Y) [92] Z' := by
  refine .share (s := pre ++ X ++ 92 :: Y ++ 92 :: Z') (pre := pre) (c := 92) (d := 92) ⟨by simp, ?_⟩ hX rfl hY rfl
  obtain ⟨rfl, h | ⟨⟨a, b, rfl, ha, hb⟩, n⟩⟩ := h
  · exact .inl h
  · refine .inr ⟨⟨a, b, rfl, ha, hb⟩, ?_⟩
    have := pre_tail (Z' := Z') hX hY (a := a) (b := b) (by simpa using n); simpa using this
theorem noSep_no {l : T} (h : NoSep l) : 92 ∉ l := fun m => by have := h 92 m; cases this
/-- The text is one drive as a whole, and gets the root: then it has a server and a share, and with a separator after it is the same drive with that root. -/
theorem unc_share {s pre rest : T} (hn : 47 ∉ s) (h : NtPre s pre rest) (hr : NoSep rest ∨ ∃ X c Y, rest = X ++ c :: Y ∧ NoSep X ∧ isSepN c = true ∧ NoSep Y) (hu : uncRoot 92 s [] ≠ []) :
    uncRoot 92 s [] = [92] ∧ ∀ Z, NtRootShape (s ++ 92 :: Z) s [92] Z := by
  have sep {c : Nat} (m : c ∈ s) (k : isSepN c = true) : c = 92 := (isSep_iff.1 k).resolve_right fun e => hn (e ▸ m)
  have hc : (cut 92 s).length = 4 ∧ (([[], [63], [46], [63, 46]] : List T).contains ((cut 92 s).getD 2 []) = false) ∨ (cut 92 s).length = 6 := by
    unfold uncRoot at hu; split at hu
    · dsimp only at hu; split at hu
      · rename_i c; exact .inl c
      · split at hu
        · rename_i c; exact .inr c
        · exact absurd rfl hu
    · exact absurd rfl hu
  refine ⟨?_, fun Z => ?_⟩
  · unfold uncRoot at hu ⊢; dsimp only at hu ⊢; split <;> rename_i c1
    · split <;> rename_i c2
      · rfl
      · split <;> rename_i c3
        · rfl
        · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right c3] at hu; exact absurd rfl hu
    · rw [ite_eq_right c1] at hu; exact absurd rfl hu
  · obtain ⟨rfl, hp⟩ := h
    have cr : (cut 92 rest).length ≤ 2 ∧ ((cut 92 rest).length = 2 → ∃ X Y, rest = X ++ 92 :: Y ∧ NoSep X ∧ NoSep Y) := by
      rcases hr with hr | ⟨X, c, Y, rfl, hX, hc, hY⟩
      · rw [cut_plain (noSep_no hr)]; simp
      · have : c = 92 := sep (by simp) hc
        subst this; rw [cut_append, cut_plain (noSep_no hX), cut_plain (noSep_no hY)]; exact ⟨by simp, fun _ => ⟨X, Y, rfl, hX, hY⟩⟩
    rcases hp with hp | ⟨⟨a, b, rfl, ha, hb⟩, n⟩
    · obtain ⟨a, b, c, d, e, f, g, i, rfl, h1, h2, h3, h4, h5, h6⟩ := extUnc_form hp
      obtain ⟨x, y, u, hab, ha, hb⟩ := ntPre_two (s := [a, b, c, d, e, f, g, i] ++ rest) ⟨rfl, .inl hp⟩
      cases hab
      have ha := sep (by simp) ha; have hb := sep (by simp) hb; have hd := sep (by simp) h2; have hi := sep (by simp) h6
      subst ha hb hd hi
      have C : cut 92 ([92, 92, c, 92, e, f, g, 92] ++ rest) = [] :: [] :: [c] :: [e, f, g] :: cut 92 rest := by
        have k1 : 92 ∉ [c] := noSep_no (by intro x m; rw [List.mem_singleton.1 m]; exact h1)
        have k2 : 92 ∉ [e, f, g] := noSep_no (by intro x m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl <;> assumption)
        have : [92, 92, c, 92, e, f, g, 92] ++ rest = [] ++ 92 :: ([] ++ 92 :: ([c] ++ 92 :: ([e, f, g] ++ 92 :: rest))) := rfl
        rw [this, cut_append, cut_append, cut_append, cut_append, cut_plain k1, cut_plain k2]; rfl
      rw [C] at hc; have := List.length_pos_iff.2 (cut_ne 92 rest)
      simp only [List.length_cons] at hc
      obtain ⟨X, Y, rfl, hX, hY⟩ := cr.2 (by omega)
      have := share_tail (Z := Z) ⟨rfl, .inl hp⟩ hX hY Z; simpa using this
    · have ha := sep (by simp) ha; have hb := sep (by simp) hb; subst ha hb
      have C : cut 92 ([92, 92] ++ rest) = [] :: [] :: cut 92 rest := by
        have : [92, 92] ++ rest = [] ++ 92 :: ([] ++ 92 :: rest) := rfl
        rw [this, cut_append, cut_append]; rfl
      rw [C] at hc; simp only [List.length_cons] at hc
      obtain ⟨X, Y, rfl, hX, hY⟩ := cr.2 (by omega)
      have h3 : X ≠ [63] := by
        rintro rfl; rcases hc with ⟨_, hc⟩ | hc
        · rw [cut_append, cut_plain (noSep_no hX)] at hc; simp at hc
        · omega
      have : NtPre ([92, 92] ++ (X ++ 92 :: (Y ++ 92 :: Z))) [92, 92] (X ++ 92 :: (Y ++ 92 :: Z)) := by
        refine ⟨rfl, .inr ⟨⟨92, 92, rfl, rfl, rfl⟩, ?_⟩⟩
        rintro ⟨q, r, e, hq⟩
        have hq' := hq
        obtain ⟨a', b', c, d, e1, f, g, i, rfl, h1, h2, _⟩ := extUnc_form hq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; obtain ⟨rfl, rfl, e⟩ := e
        match X, hX with
        | [], _ => simp only [List.nil_append, List.cons.injEq] at e; rw [← e.1] at h1; cases h1
        | [x], _ =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; obtain ⟨rfl, _⟩ := e
          have : upperA (toBack [x]) = [63] := by simp only [ExtUnc, upperA, toBack, List.map_cons, List.map_nil, List.cons.injEq] at hq ⊢; exact ⟨hq.2.2.1, trivial⟩
          apply h3; simp only [upperA, toBack, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this ⊢
          by_cases k : x = 47
          · subst k; cases h1
          · have k : (x == 47) = false := by simpa using k
            simp only [k, Bool.false_eq_true, ite_false] at this; split at this <;> omega
        | x :: y :: X, hX => simp only [List.cons_append, List.cons.injEq] at e; have := hX y (by simp); rw [e.2.1, h2] at this; cases this
      have := share_tail this hX hY Z; simpa using this

/-- What `_parse_path` gives on Windows, also with other names in place of its own: reading its text gives it back. Only a path that is a drive without a root, such as `//server`, has no place for names. -/
theorem win_good (s : T) (t : List T) (ht : WNames t) (h0 : (parse true s).2.2 = [] → t = []) : parse true (show_ true ((parse true s).1, (parse true s).2.1, t)) = ((parse true s).1, (parse true s).2.1, t) := by
  have E : ∀ t, WNames t → parse true (show_ true ([], [], t)) = ([], [], t) := by
    intro t ht
    cases t with
    | nil => decide +kernel
    | cons a r =>
      have ha := noSep_name (ht a List.mem_cons_self)
      have hne := (ht a List.mem_cons_self).1.1
      have hf := join_first ht
      have ne : joinT 92 (a :: r) ≠ [] := by cases a with | nil => exact absurd rfl hne | cons c a => cases r <;> simp [joinT]
      have sh : show_ true ([], [], a :: r) = if hasDrive true a = true then [46] ++ 92 :: joinT 92 (a :: r) else joinT 92 (a :: r) := by
        unfold show_ format; dsimp only [sepOf]
        have : (!([] : T).isEmpty || !([] : T).isEmpty) = false := rfl
        rw [this]; simp only [Bool.false_eq_true, ite_false, ite_true]
        cases hasDrive true a with
        | true => simp [joinT]
        | false => simp only [Bool.false_eq_true, ite_false]; rw [ite_eq_right]; simpa using ne
      rw [sh]; split
      · have k : NtRootShape ([46] ++ 92 :: joinT 92 (a :: r)) [] [] ([46] ++ 92 :: joinT 92 (a :: r)) := by
          refine .rel ?_ ?_
          · intro x r e; cases e; rfl
          · intro x r e; cases e
        rw [parse_shape (by have := join_no ht; simp [this]) (by simp) k, names_append, names_join ht.names]; rfl
      · rename_i hd
        have k : NtRootShape (joinT 92 (a :: r)) [] [] (joinT 92 (a :: r)) := by
          refine .rel hf ?_
          intro x u e
          apply hd
          match a, hne with
          | [c], _ => cases r <;> simp [joinT] at e
          | c :: c' :: a, _ =>
            have hc := ha c List.mem_cons_self
            have : c' = 58 := by cases r <;> (simp only [joinT, List.cons_append, List.cons.injEq] at e; exact e.2.1)
            subst this
            have : NtRootShape (c :: 58 :: a) [c, 58] [] a := .driveRel hc fun x r e => ha x (by rw [e]; simp)
            unfold hasDrive splitroot; simp only [ite_true, root_eq this]; rfl
        rw [parse_shape (join_no ht) ne k, names_join ht.names]; rfl
  by_cases hs : s = []
  · subst hs; exact E t ht
  · have hn := back_no s
    have bne : toBack s ≠ [] := by unfold toBack; simpa using hs
    generalize hx : toBack s = x at hn bne
    have P : parse true s = parse true x := by unfold parse; rw [ite_eq_right hs, ite_eq_right bne]; simp only [ite_true, hx, back_id hn]
    rw [P] at h0 ⊢
    have K := root_shape x
    generalize hD : (splitrootN x).1 = D at K; generalize hR : (splitrootN x).2.1 = R at K; generalize hZ : (splitrootN x).2.2 = Z at K
    rw [parse_shape hn bne K] at h0 ⊢; dsimp only at h0 ⊢
    have jn := join_no ht
    cases K with
    | rel _ _ => exact E t ht
    | @rooted c T hc hT =>
      have : c = 92 := (isSep_iff.1 hc).resolve_right fun e => hn (e ▸ List.mem_cons_self)
      subst this; rw [unc_root _ (by simp), show_abs (by simp)]
      simp only [List.nil_append, List.cons_append]
      rw [parse_shape (by simp [jn]) (by simp) (.rooted rfl (join_first ht)), unc_root _ (by simp), names_join ht.names]
    | @drive c d T hc hd =>
      have : d = 92 := (isSep_iff.1 hd).resolve_right fun e => hn (by simp [e])
      subst this; rw [unc_root _ (by simp), show_abs (by simp)]
      have hc' : c ≠ 47 := (notSep_iff.1 hc).2
      simp only [List.nil_append, List.cons_append]
      rw [parse_shape (by simp [jn, hc'.symm]) (by simp) (.drive hc rfl), unc_root _ (by simp), names_join ht.names]
    | @driveRel c T hc hT =>
      have hc' := notSep_iff.1 hc
      have U : uncRoot 92 [c, 58] [] = [] := by unfold uncRoot; simp [hc'.1]
      rw [U, show_abs (by simp)]; simp only [List.nil_append, List.cons_append, List.append_nil]
      rw [parse_shape (by simp [jn, hc'.2.symm]) (by simp) (.driveRel hc (join_first ht)), U, names_join ht.names]
    | @share _ pre X Y _ c d hp hX hc hY hd =>
      obtain ⟨e, hp'⟩ := hp
      have : c = 92 := (isSep_iff.1 hc).resolve_right fun k => hn (by rw [e]; simp [k])
      subst this
      have : d = 92 := (isSep_iff.1 hd).resolve_right fun k => hn (by rw [e]; simp [k])
      subst this
      rw [unc_root _ (by simp), show_abs (by simp)]
      have k := share_tail ⟨e, hp'⟩ hX hY (joinT 92 t)
      have : 47 ∉ pre ++ X ++ 92 :: Y := by intro m; apply hn; rw [e]; simp at m ⊢; rcases m with m | m | m <;> simp [m]
      have := parse_shape (by simp only [List.mem_append, List.mem_cons, not_or] at this ⊢; exact ⟨this, by decide, jn⟩) (by simp) k
      rw [List.append_assoc _ [92], List.singleton_append, this, unc_root _ (by simp), names_join ht.names]
    | @noShare _ pre rest hp hr =>
      have : t = [] := h0 rfl
      subst this
      by_cases hu : uncRoot 92 x [] = []
      · rw [hu, show_abs (by simpa using bne)]; simp only [joinT, List.append_nil]
        rw [parse_shape hn bne (.noShare hp hr), hu]; rfl
      · have ⟨u, k⟩ := unc_share hn hp hr hu
        rw [u, show_abs (by simp)]; simp only [joinT, List.append_nil]
        rw [parse_shape (by simp [hn]) (by simp) (k []), unc_root _ (by simp)]; rfl
/-- Reading the text of a Windows path gives the path back. -/
theorem win_parse_show (s : T) : parse true (show_ true (parse true s)) = parse true s := by
  refine win_good s (parse true s).2.2 ?_ id
  by_cases h : s = []
  · subst h; intro n m; cases m
  · have : (parse true s).2.2 = names 92 (splitrootN (toBack s)).2.2 := by unfold parse; rw [ite_eq_right h]; rfl
    rw [this]; apply cut_no
    have := root_concat (root_shape (toBack s)); intro m; refine back_no s ?_
    rw [← this]; simp [m]

/-- What `_parse_path` can give, in either flavour -/
def Real (w : Bool) (p : Parts) : Prop := ∃ s, p = parse w s
theorem real_round {w : Bool} {p : Parts} (h : Real w p) : parse w (show_ w p) = p := by
  obtain ⟨s, rfl⟩ := h; cases w
  · exact parse_show (parse_px s)
  · exact win_parse_show s
theorem real_names {p : Parts} (h : Real true p) : WNames p.2.2 := by
  obtain ⟨s, rfl⟩ := h
  by_cases h : s = []
  · subst h; intro n m; cases m
  · have : (parse true s).2.2 = names 92 (splitrootN (toBack s)).2.2 := by unfold parse; rw [ite_eq_right h]; rfl
    rw [this]; apply cut_no
    have := root_concat (root_shape (toBack s)); intro m; refine back_no s ?_
    rw [← this]; simp [m]
/-- `parent` and `with_name` keep the drive, the root and the names that they compute, and never read their own text: a new path of that text has the same. -/
theorem real_parent {w : Bool} {p : Parts} (h : Real w p) : Real w (parentOf p) ∧ parse w (show_ w (parentOf p)) = parentOf p := by
  suffices k : parse w (show_ w (parentOf p)) = parentOf p from ⟨⟨_, k.symm⟩, k⟩
  cases w
  · obtain ⟨s, rfl⟩ := h; have h := parse_px s; exact parse_show ⟨h.1, h.2.1, fun n m => h.2.2 n (List.dropLast_subset _ m)⟩
  · have n := real_names h; obtain ⟨s, rfl⟩ := h
    exact win_good s _ (fun a m => n a (List.dropLast_subset _ m)) fun e => by rw [e]; rfl
theorem real_withName {w : Bool} {p q : Parts} {n : T} (h : Real w p) (e : withName w p n = some q) : Real w q ∧ parse w (show_ w q) = q ∧ nameOf q = n ∧ parentOf q = parentOf p := by
  suffices k : parse w (show_ w q) = q ∧ nameOf q = n ∧ parentOf q = parentOf p from ⟨⟨_, k.1.symm⟩, k⟩
  unfold withName at e; split at e
  · cases e
  · rename_i c; cases e
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff] at c
    refine ⟨?_, by simp [nameOf], by simp [parentOf]⟩
    cases w
    · obtain ⟨s, rfl⟩ := h; have h := parse_px s
      refine parse_show ⟨h.1, h.2.1, fun a m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact h.2.2 a (List.dropLast_subset _ m)
      · rw [List.mem_singleton.1 m]; exact badName_iff.1 c.1
    · have nm := real_names h; obtain ⟨s, rfl⟩ := h
      refine win_good s _ (fun a m => ?_) fun e => absurd e c.2
      rcases List.mem_append.1 m with m | m
      · exact nm a (List.dropLast_subset _ m)
      · rw [List.mem_singleton.1 m]; have := c.1; simp [badName, sepOf] at this; exact ⟨⟨this.1.1.1, by simpa using this.2, this.1.1.2⟩, this.1.2⟩

/-! What does not hold on Windows, and what does not hold of the suffix -/

/-- `ntpath.join(a, b)` -/
def joinTwoN (a b : T) : T := match joinN (.val ⟨false, a⟩) [.val ⟨false, b⟩] with | .ok v => v.s | .error _ => []
/-- `PureWindowsPath('./c:')` and `PureWindowsPath('c:')` have the same parts, but are two paths. -/
theorem win_parts : ¬∀ p q : Parts, Real true p → Real true q → partsOf p = partsOf q → p = q := fun h => by
  have := h _ _ ⟨[46, 47, 99, 58], rfl⟩ ⟨[99, 58], rfl⟩ (by decide +kernel); revert this; decide +kernel
/-- `PureWindowsPath('/c:')` has the parent '\\' and the name 'c:', and these joined are 'c:'. -/
theorem win_parent_name : ¬∀ p : Parts, Real true p → p.2.2 ≠ [] → parse true (joinTwoN (show_ true (parentOf p)) (nameOf p)) = p := fun h => by
  have := h _ ⟨[47, 99, 58], rfl⟩ (by decide +kernel); revert this; decide +kernel
/-- `PurePath('..').with_suffix('.x')` is `...x`, which has no suffix. -/
theorem suffix_lost : ¬∀ (p q : Parts) (b : T), Real false p → 46 ∉ b → withSuffix false p (46 :: b) = some q → suffixOf (nameOf q) = 46 :: b := fun h => by
  have := h _ _ [120] ⟨[46, 46], rfl⟩ (by decide) (by decide +kernel : _ = some ([], [], [[46, 46, 46, 120]])); revert this; decide +kernel
end PyLean.TextLibs.Pl.Text
