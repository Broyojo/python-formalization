import PyLean.TextLibs.Em.HvMsg

/-! `DisplayName.display_name` and `DisplayName.value` (Lib/email/_header_value_parser.py:583-624) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Dn

open PyLean.UnicodeObj

/-- The values of the elements in a row; the first exception leaves it -/
def joinF (f : Tok → EPy Str) : List Tok → EPy Str
  | [] => .ok []
  | k :: r => match f k with
    | .error e => .error e
    | .ok a => match joinF f r with | .error e => .error e | .ok b => .ok (a ++ b)
/-- A token with the type 'cfws' is a CFWSList, whose value is one blank -/
def CfOk (k : Tok) : Prop := k.ty = "cfws" → ∃ ty ks ds a, k = .node .cfws ty ks ds a
/-- The classes whose value is the values of the elements in a row -/
def Joins : LC → Prop
  | .cfws | .comment | .bareQuotedString | .localPart | .addrSpec | .displayName => False
  | _ => True
/-- What stands in a phrase: comments and white space (a CFWSList), a terminal such as the period, or a list such as an atom or a quoted string -/
def ElOk (k : Tok) : Prop := CfOk k ∧ (∀ c ∈ k.kids, CfOk c) ∧ (k.ty = "cfws" ∨ k.isList = false ∨ ∃ c ty ks ds a, k = .node c ty ks ds a ∧ Joins c)
/-- The first (last) token of the text is comments and white space: the element itself, or its first (last) element -/
def cfF (k : Tok) : Bool := k.ty == "cfws" || (k.isList && (k.kids.head?.map (·.ty)) == some "cfws")
def cfB (k : Tok) : Bool := k.ty == "cfws" || (k.isList && (k.kids.getLast?.map (·.ty)) == some "cfws")
def Hollow (k : Tok) : Prop := k.ty ≠ "cfws" ∧ k.isList = true ∧ k.kids = []
/-- Nothing is left at an end: an empty list there, or comments and white space alone -/
def Bare1 (k : Tok) : Prop := k.ty = "cfws" ∨ (k.isList = true ∧ ∃ c, k.kids = [c] ∧ c.ty = "cfws")
def BadEnds (ks : List Tok) : Prop := (∃ k, ks.head? = some k ∧ Hollow k) ∨ (∃ k, ks.getLast? = some k ∧ Hollow k) ∨ ∃ k, ks = [k] ∧ Bare1 k
def bl (b : Bool) : Str := if b then [32] else []
def Quoted (ks : List Tok) (ds : List Defect) : Prop := ds ≠ [] ∨ ∃ k ∈ ks, k.ty = "quoted-string"
instance (ks : List Tok) (ds : List Defect) : Decidable (Quoted ks ds) := by unfold Quoted; infer_instance
/-- `display_name` and `value` of a DisplayName whose elements have the values J in a row. Without elements both are empty. Else display_name is J without the one blank of comments and white space at the start and without the one at the end; it is an IndexError if nothing is left there (`BadEnds`). value is J itself, unless there is a defect or a quoted string among the elements: then it is display_name between quote marks, with quote marks and backslashes quoted, and the blanks outside of them; or the IndexError. -/
def DispLaw (d v : Tok → EPy Str) : Prop := ∀ ks ds a J, (∀ k ∈ ks, ElOk k) → joinF Tok.value ks = .ok J →
  let x := Tok.node .displayName "display-name" ks ds a
  (ks = [] → d x = .ok [] ∧ v x = .ok []) ∧
  (BadEnds ks → d x = .error listIndexError ∧ v x = if Quoted ks ds then .error listIndexError else .ok J) ∧
  (∀ k l, ks.head? = some k → ks.getLast? = some l → ¬ BadEnds ks → ∃ dn, J = bl (cfF k) ++ dn ++ bl (cfB l) ∧ d x = .ok dn ∧
    v x = .ok (if Quoted ks ds then bl (cfF k) ++ quoteString dn ++ bl (cfB l) else J))

/-! ### Fuel -/
theorem fold_join (f : Tok → EPy Str) : ∀ (ks : List Tok) (b : Str), ks.foldlM (fun acc t => do pure (acc ++ (← f t))) b = (match joinF f ks with | .error e => .error e | .ok s => .ok (b ++ s) : EPy Str)
  | [], b => by simp [joinF, pure, Except.pure]
  | k :: r, b => by
    rw [List.foldlM_cons]
    cases h : f k with
    | error e => simp [joinF, h, bind, Except.bind]
    | ok a =>
      have := fold_join f r (b ++ a)
      simp only [joinF, h, bind, Except.bind, pure, Except.pure] at this ⊢
      rw [this]; cases joinF f r <;> simp
theorem join_congr {f g : Tok → EPy Str} : ∀ {ks : List Tok}, (∀ t ∈ ks, f t = g t) → joinF f ks = joinF g ks
  | [], _ => rfl
  | k :: r, h => by unfold joinF; rw [h k (by simp), join_congr fun t ht => h t (by simp [ht])]
theorem size_mem : ∀ {ks : List Tok} {t : Tok}, t ∈ ks → t.size ≤ sizeL ks
  | k :: r, t, h => by
    unfold sizeL; rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := size_mem h; omega
theorem size_pos (t : Tok) : 1 ≤ t.size := by cases t <;> simp [Tok.size]
theorem sizeL_append : ∀ (a b : List Tok), sizeL (a ++ b) = sizeL a + sizeL b
  | [], b => by simp [sizeL]
  | x :: a, b => by simp [sizeL, sizeL_append a b]; omega
theorem size_kids {k : Tok} (h : k.isList = true) : k.size = sizeL k.kids + 1 := by cases k <;> simp_all [Tok.isList, Tok.size, Tok.kids]
theorem foldlM_congr' {f g : Str → Tok → EPy Str} : ∀ {l : List Tok} {b : Str}, (∀ t ∈ l, ∀ b, f b t = g b t) → l.foldlM f b = l.foldlM g b
  | [], _, _ => rfl
  | k :: r, b, h => by
    rw [List.foldlM_cons, List.foldlM_cons, h k (by simp)]
    congr 1; funext x; exact foldlM_congr' fun t ht => h t (by simp [ht])
/-- The first step of display_name -/
def frontK (ks : List Tok) : EPy (List Tok) := match ks with
    | k :: rest =>
      if k.ty == "cfws" then pure rest
      else if k.isList then
        match k.kids with
        | k0 :: krest => pure (if k0.ty == "cfws" then plainL krest :: rest else ks)
        | [] => throw listIndexError
      else pure ks
    | [] => pure ks
def backK (res : List Tok) : EPy (List Tok) := match res.getLast? with
  | none => throw listIndexError
  | some l =>
    if l.ty == "cfws" then pure res.dropLast
    else if l.isList then
      match l.kids.getLast? with
      | some x => pure (if x.ty == "cfws" then res.dropLast ++ [plainL l.kids.dropLast] else res)
      | none => throw listIndexError
    else pure res
theorem dnr_eq (ks : List Tok) : displayNameRes ks = (match frontK ks with | .error e => .error e | .ok r => backK r : EPy (List Tok)) := by
  unfold displayNameRes frontK
  cases ks with
  | nil => rfl
  | cons k r => cases h1 : k.ty == "cfws" <;> cases h2 : k.isList <;> cases h3 : k.kids <;> simp only [h1, h2, h3] <;> rfl
theorem front_size {ks res : List Tok} (h : frontK ks = .ok res) : sizeL res ≤ sizeL ks := by
  unfold frontK at h
  split at h
  · next k rest =>
    split at h
    · cases h; simp [sizeL]
    · split at h
      · next hl =>
        have := size_kids hl
        split at h
        · next hk =>
          rw [hk] at this; simp only [sizeL] at this
          cases h; split
          · simp [sizeL, plainL, mkL, Tok.size]; omega
          · exact Nat.le_refl _
        · cases h
      · cases h; exact Nat.le_refl _
  · cases h; exact Nat.le_refl _
theorem back_size {ks res : List Tok} (h : backK ks = .ok res) : sizeL res ≤ sizeL ks := by
  unfold backK at h
  split at h
  · cases h
  · next l hl =>
    have e : ks = ks.dropLast ++ [l] := by
      rcases List.eq_nil_or_concat ks with rfl | ⟨K, x, rfl⟩
      · cases hl
      · simp at hl; subst hl; simp
    have s : sizeL ks = sizeL ks.dropLast + l.size := by conv => lhs; rw [e, sizeL_append]
                                                         simp [sizeL]
    split at h
    · cases h; omega
    · split at h
      · next hi =>
        have := size_kids hi
        split at h
        · next x hx =>
          have e2 : l.kids = l.kids.dropLast ++ [x] := by
            rcases List.eq_nil_or_concat l.kids with q | ⟨K, y, q⟩
            · rw [q] at hx; cases hx
            · rw [q] at hx ⊢; simp at hx; subst hx; simp
          have s2 : sizeL l.kids = sizeL l.kids.dropLast + x.size := by conv => lhs; rw [e2, sizeL_append]
                                                                        simp [sizeL]
          cases h; split
          · rw [sizeL_append]; simp [sizeL, plainL, mkL, Tok.size]; omega
          · exact Nat.le_refl _
        · cases h
      · cases h; exact Nat.le_refl _
theorem dnr_size {ks res : List Tok} (h : displayNameRes ks = .ok res) : sizeL res ≤ sizeL ks := by
  rw [dnr_eq] at h; cases q : frontK ks with
  | error e => rw [q] at h; cases h
  | ok r => rw [q] at h; exact Nat.le_trans (back_size h) (front_size q)
theorem fuel_eq : ∀ (n m : Nat) (x : Tok), x.size ≤ n → x.size ≤ m → valueF (n + 1) x = valueF (m + 1) x
  | 0, m, x, h, _ => absurd (size_pos x) (by omega)
  | n + 1, 0, x, _, h => absurd (size_pos x) (by omega)
  | n + 1, m + 1, .term c _ _ _, _, _ => by cases c <;> rfl
  | n + 1, m + 1, .node c ty ks ds a, h1, h2 => by
    simp only [Tok.size] at h1 h2
    have K : ∀ t : Tok, t.size ≤ sizeL ks → valueF (n + 1) t = valueF (m + 1) t := fun t ht => fuel_eq n m t (by omega) (by omega)
    have KJ : ∀ {l : List Tok}, sizeL l ≤ sizeL ks → joinF (valueF (n + 1)) l = joinF (valueF (m + 1)) l := fun h => join_congr fun t ht => K t (Nat.le_trans (size_mem ht) h)
    cases c
    case localPart =>
      cases ks with
      | nil => rfl
      | cons k r =>
        have hk : k.size ≤ sizeL (k :: r) := size_mem (by simp)
        have hk2 : ∀ t ∈ k.kids, valueF (n + 1) t = valueF (m + 1) t := fun t ht => K t (by
          cases k with
          | term => simp [Tok.kids] at ht
          | node c' ty' ks' ds' a' => simp only [Tok.kids] at ht; have := size_mem ht; simp only [Tok.size] at hk; omega)
        simp only [valueF]; rw [K k hk]
        split
        · exact foldlM_congr' fun t ht b => by rw [hk2 t ht]
        · rfl
    case addrSpec =>
      match ks, K with
      | [], _ => rfl
      | [k], K => simp only [valueF]; exact K k (size_mem (by simp))
      | [k, l], K => simp only [valueF]; exact K k (size_mem (by simp))
      | k :: l :: o :: r, K => simp only [valueF]; rw [K k (size_mem (by simp)), K l (size_mem (by simp)), K o (size_mem (by simp))]
    case displayName =>
      cases ks with
      | nil => rfl
      | cons k r =>
        simp only [valueF, fold_join]; rw [KJ (Nat.le_refl _)]
        cases q : displayNameRes (k :: r) with
        | error e => rfl
        | ok res => simp only [bind, Except.bind, KJ (dnr_size q)]
    all_goals first | rfl | (simp only [valueF, fold_join]; rw [KJ (Nat.le_refl _)])
theorem fuel_val {n : Nat} {x : Tok} (h : x.size < n) : valueF n x = x.value := by
  cases n with
  | zero => omega
  | succ n => exact fuel_eq n x.size x (by omega) (Nat.le_refl _)
theorem val_join {c : LC} {ty : String} {ks : List Tok} {ds : List Defect} {a : List (String × AV)} (h : Joins c) : (Tok.node c ty ks ds a).value = joinF Tok.value ks := by
  have : ∀ n, sizeL ks < n → joinF (valueF n) ks = joinF Tok.value ks := fun n hn => join_congr fun t ht => fuel_val (Nat.lt_of_le_of_lt (size_mem ht) hn)
  show valueF (sizeL ks + 1 + 1) _ = _
  cases c <;> first | exact False.elim h | (simp only [valueF, fold_join]; rw [this _ (by omega)]; cases joinF Tok.value ks <;> simp)

/-! ### The ends -/
def fr (k : Tok) : List Tok := if k.ty = "cfws" then [] else if cfF k then [plainL k.kids.tail] else [k]
def bk (k : Tok) : List Tok := if k.ty = "cfws" then [] else if cfB k then [plainL k.kids.dropLast] else [k]
theorem join_app (f : Tok → EPy Str) : ∀ (a b : List Tok), joinF f (a ++ b) = match joinF f a with | .error e => .error e | .ok x => match joinF f b with | .error e => .error e | .ok y => .ok (x ++ y)
  | [], b => by simp only [joinF, List.nil_append]; cases joinF f b <;> rfl
  | k :: r, b => by
    simp only [joinF, List.cons_append, join_app f r b]
    cases f k <;> simp only []
    cases joinF f r <;> simp only []
    cases joinF f b <;> simp
theorem front_ok {k : Tok} (r : List Tok) (h : ¬ Hollow k) : frontK (k :: r) = .ok (fr k ++ r) := by
  unfold frontK fr cfF
  by_cases a : k.ty = "cfws"
  · simp [a, pure, Except.pure]
  · cases b : k.isList with
    | false => simp [a, b, pure, Except.pure]
    | true =>
      cases c : k.kids with
      | nil => exact absurd ⟨a, b, c⟩ h
      | cons x y => by_cases d : x.ty = "cfws" <;> simp [a, b, c, d, pure, Except.pure]
theorem front_no {k : Tok} (r : List Tok) (h : Hollow k) : frontK (k :: r) = .error listIndexError := by
  unfold frontK; simp [h.1, h.2.1, h.2.2]; rfl
theorem back_ok {l : Tok} (R : List Tok) (h : ¬ Hollow l) : backK (R ++ [l]) = .ok (R ++ bk l) := by
  unfold backK bk cfB
  rw [List.getLast?_concat, List.dropLast_concat]
  by_cases a : l.ty = "cfws"
  · simp [a, pure, Except.pure]
  · cases b : l.isList with
    | false => simp [a, b, pure, Except.pure]
    | true =>
      cases c : l.kids.getLast? with
      | none => exact absurd ⟨a, b, by simpa using c⟩ h
      | some x => by_cases d : x.ty = "cfws" <;> simp [a, b, c, d, pure, Except.pure]
theorem back_no {l : Tok} (R : List Tok) (h : Hollow l) : backK (R ++ [l]) = .error listIndexError := by
  unfold backK; rw [List.getLast?_concat]; simp [h.1, h.2.1, h.2.2]; rfl
theorem cf_val {k : Tok} (h : CfOk k) (e : k.ty = "cfws") : k.value = .ok [32] := by obtain ⟨_, _, _, _, rfl⟩ := h e; rfl
theorem kids_val {k : Tok} (h : ElOk k) (a : k.ty ≠ "cfws") (b : k.isList = true) : k.value = joinF Tok.value k.kids := by
  rcases h.2.2 with q | q | ⟨c, ty, ks, ds, at', rfl, q⟩
  · exact absurd q a
  · rw [b] at q; cases q
  · exact val_join q
theorem list_cf {k : Tok} (a : k.ty ≠ "cfws") : (cfF k = true ↔ k.isList = true ∧ ∃ x y, k.kids = x :: y ∧ x.ty = "cfws") ∧ (cfB k = true ↔ k.isList = true ∧ ∃ x y, k.kids = y ++ [x] ∧ x.ty = "cfws") := by
  constructor
  · unfold cfF; cases k.isList <;> cases k.kids <;> simp [a]
  · unfold cfB; rcases List.eq_nil_or_concat k.kids with e | ⟨y, x, e⟩ <;> cases k.isList <;> simp [a, e]
theorem fr_val {k : Tok} {v : Str} (h : ElOk k) (hv : k.value = .ok v) : ∃ w, joinF Tok.value (fr k) = .ok w ∧ v = bl (cfF k) ++ w := by
  unfold fr
  by_cases a : k.ty = "cfws"
  · rw [if_pos a]; rw [cf_val h.1 a] at hv; cases hv; exact ⟨[], rfl, by simp [cfF, a, bl]⟩
  · rw [if_neg a]
    by_cases b : cfF k = true
    · obtain ⟨c, x, y, e, q⟩ := (list_cf a).1.1 b
      rw [if_pos b, b]
      rw [kids_val h a c, e] at hv
      simp only [joinF, cf_val (h.2.1 x (by simp [e])) q] at hv
      simp only [joinF, plainL, mkL, val_join (show Joins .plain from trivial), e, List.tail_cons]
      cases z : joinF Tok.value y with
      | error _ => rw [z] at hv; cases hv
      | ok w => rw [z] at hv; cases hv; exact ⟨w, by simp, rfl⟩
    · rw [if_neg b]; refine ⟨v, by simp [joinF, hv], by simp [b, bl]⟩
theorem bk_val {k : Tok} {v : Str} (h : ElOk k) (hv : k.value = .ok v) : ∃ w, joinF Tok.value (bk k) = .ok w ∧ v = w ++ bl (cfB k) := by
  unfold bk
  by_cases a : k.ty = "cfws"
  · rw [if_pos a]; rw [cf_val h.1 a] at hv; cases hv; exact ⟨[], rfl, by simp [cfB, a, bl]⟩
  · rw [if_neg a]
    by_cases b : cfB k = true
    · obtain ⟨c, x, y, e, q⟩ := (list_cf a).2.1 b
      rw [if_pos b, b]
      rw [kids_val h a c, e, join_app] at hv
      simp only [joinF, cf_val (h.2.1 x (by simp [e])) q] at hv
      simp only [joinF, plainL, mkL, val_join (show Joins .plain from trivial), e, List.dropLast_concat]
      cases z : joinF Tok.value y with
      | error _ => rw [z] at hv; cases hv
      | ok w => rw [z] at hv; cases hv; exact ⟨w, by simp, by simp [bl]⟩
    · rw [if_neg b]; refine ⟨v, by simp [joinF, hv], by simp [b, bl]⟩
theorem edgeF_ok {k : Tok} : (¬ Hollow k → (if k.ty == "cfws" then pure true else listEdgeCfws true k : EPy Bool) = .ok (cfF k)) ∧ (Hollow k → (if k.ty == "cfws" then pure true else listEdgeCfws true k : EPy Bool) = .error listIndexError) := by
  unfold cfF listEdgeCfws Hollow
  by_cases a : k.ty = "cfws" <;> cases b : k.isList <;> cases c : k.kids <;> simp [a, pure, Except.pure] <;> rfl
theorem edgeB_ok {k : Tok} : (¬ Hollow k → (if k.ty == "cfws" then pure true else listEdgeCfws false k : EPy Bool) = .ok (cfB k)) ∧ (Hollow k → (if k.ty == "cfws" then pure true else listEdgeCfws false k : EPy Bool) = .error listIndexError) := by
  unfold cfB listEdgeCfws Hollow
  rcases List.eq_nil_or_concat k.kids with c | ⟨y, x, c⟩ <;> by_cases a : k.ty = "cfws" <;> cases b : k.isList <;> simp [a, c, pure, Except.pure] <;> rfl
theorem dn_eq {k : Tok} {r : List Tok} {ds : List Defect} {a : List (String × AV)} : displayName (.node .displayName "display-name" (k :: r) ds a) = match displayNameRes (k :: r) with | .error e => .error e | .ok s => joinF Tok.value s := by
  unfold displayName valuesJoin; simp only [Tok.kids, List.isEmpty_cons, Bool.false_eq_true, if_false, plainL, mkL, val_join (show Joins .plain from trivial)]; cases displayNameRes (k :: r) <;> rfl
theorem v_eq {k l : Tok} {r : List Tok} {ds : List Defect} {a : List (String × AV)} (hl : (k :: r).getLast? = some l) : (Tok.node .displayName "display-name" (k :: r) ds a).value =
    if Quoted (k :: r) ds then (match (if k.ty == "cfws" then pure true else listEdgeCfws true k : EPy Bool) with
      | .error e => .error e
      | .ok p => match (if l.ty == "cfws" then pure true else listEdgeCfws false l : EPy Bool) with
        | .error e => .error e
        | .ok q => match displayName (.node .displayName "display-name" (k :: r) ds a) with
          | .error e => .error e
          | .ok dn => .ok (bl p ++ quoteString dn ++ bl q)) else joinF Tok.value (k :: r) := by
  have J : ∀ {s : List Tok}, sizeL s ≤ sizeL (k :: r) → joinF (valueF (sizeL (k :: r) + 1)) s = joinF Tok.value s := fun h => join_congr fun t ht => fuel_val (by have := size_mem ht; omega)
  have Q : (!ds.isEmpty || (k :: r).any (·.ty == "quoted-string")) = decide (Quoted (k :: r) ds) := by
    rw [Bool.eq_iff_iff]; simp [Quoted]
  rw [dn_eq]
  show valueF (sizeL (k :: r) + 1 + 1) _ = _
  simp only [valueF, fold_join, Q, hl, Option.getD_some, J (Nat.le_refl _)]
  by_cases q : Quoted (k :: r) ds
  · simp only [q, decide_true, if_true]
    simp only [bind, Except.bind]
    have T : ∀ (u : List Tok), displayNameRes (k :: r) = .ok u → joinF (valueF (sizeL (k :: r) + 1)) u = joinF Tok.value u := fun u h => J (dnr_size h)
    cases h1 : (k.ty == "cfws") <;> cases h2 : (l.ty == "cfws") <;> cases h3 : listEdgeCfws true k <;> cases h4 : listEdgeCfws false l <;>
      cases h5 : displayNameRes (k :: r) <;> first | rfl | (rename_i u; simp only [T u h5]; cases joinF Tok.value u <;> rfl)
  · simp only [q, decide_false, Bool.false_eq_true, if_false]; cases joinF Tok.value (k :: r) <;> rfl
theorem fr_one {k : Tok} (h : ElOk k) (h1 : ¬ Hollow k) (h2 : ¬ Bare1 k) : ∃ k', fr k = [k'] ∧ ElOk k' ∧ ¬ Hollow k' ∧ cfB k' = cfB k := by
  have a : k.ty ≠ "cfws" := fun e => h2 (.inl e)
  unfold fr; rw [if_neg a]
  by_cases b : cfF k = true
  · obtain ⟨c, x, y, e, q⟩ := (list_cf a).1.1 b
    have ny : y ≠ [] := fun e' => h2 (.inr ⟨c, x, by rw [e, e'], q⟩)
    rw [if_pos b, e]
    refine ⟨_, rfl, ⟨fun e' => ?_, fun z hz => h.2.1 z (by rw [e]; exact List.mem_cons_of_mem _ hz), .inr (.inr ⟨_, _, _, _, _, rfl, trivial⟩)⟩, fun hh => ny hh.2.2, ?_⟩
    · exact absurd e' (by simp [plainL, mkL, Tok.ty, LC.defTy])
    · unfold cfB; rw [e, c, List.getLast?_cons_of_ne_nil ny]
      have t : (plainL y).ty = "None" := rfl
      have t2 : (plainL y).isList = true := rfl
      have t3 : (plainL y).kids = y := rfl
      simp [a, t, t2, t3]
  · rw [if_neg b]; exact ⟨k, rfl, h, h1, rfl⟩
theorem fr_bad {k : Tok} (h : ¬ Hollow k) (h2 : Bare1 k) : fr k = [] ∨ ∃ k', fr k = [k'] ∧ Hollow k' := by
  unfold fr
  by_cases a : k.ty = "cfws"
  · left; rw [if_pos a]
  · right; rw [if_neg a]
    obtain ⟨c, x, e, q⟩ := h2.resolve_left a
    rw [if_pos ((list_cf a).1.2 ⟨c, x, [], e, q⟩), e]
    exact ⟨_, rfl, by simp [plainL, mkL, Tok.ty, LC.defTy], rfl, rfl⟩
theorem dispLaw_proven : DispLaw displayName Tok.value := by
  intro ks ds a J ok hJ x
  subst x
  cases ks with
  | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => (by rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h), fun _ _ h => by cases h⟩
  | cons k r =>
    refine ⟨fun h => (by cases h), fun h => ?_, fun k0 l hk hl h => ?_⟩
    · obtain ⟨l, hl⟩ : ∃ l, (k :: r).getLast? = some l := ⟨_, List.getLast?_cons⟩
      have D : displayName (.node .displayName "display-name" (k :: r) ds a) = .error listIndexError := by
        rw [dn_eq, dnr_eq]
        by_cases hk : Hollow k
        · rw [front_no _ hk]
        · rw [front_ok _ hk]; dsimp only
          have : backK (fr k ++ r) = .error listIndexError := by
            rcases h with ⟨_, e, q⟩ | ⟨x, e, q⟩ | ⟨x, e, q⟩
            · cases e; exact absurd q hk
            · rcases List.eq_nil_or_concat r with rfl | ⟨R, y, rfl⟩
              · cases e; exact absurd q hk
              · have : y = x := by rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat] at e; cases e; rfl
                subst this; rw [List.concat_eq_append, ← List.append_assoc]; exact back_no _ q
            · cases e
              rcases fr_bad hk q with e | ⟨k', e, q'⟩
              · rw [e]; rfl
              · rw [e]; exact back_no [] q'
          rw [this]
      refine ⟨D, ?_⟩
      rw [v_eq hl, D]
      split
      · by_cases h1 : Hollow k
        · rw [edgeF_ok.2 h1]
        · rw [edgeF_ok.1 h1]; dsimp only
          by_cases h2 : Hollow l
          · rw [edgeB_ok.2 h2]
          · rw [edgeB_ok.1 h2]
      · exact hJ
    · cases hk
      have h1 : ¬ Hollow k := fun q => h (.inl ⟨k, rfl, q⟩)
      have h2 : ¬ Hollow l := fun q => h (.inr (.inl ⟨l, hl, q⟩))
      obtain ⟨dn, e, D⟩ : ∃ dn, J = bl (cfF k) ++ dn ++ bl (cfB l) ∧ displayName (.node .displayName "display-name" (k :: r) ds a) = .ok dn := by
        rw [dn_eq, dnr_eq, front_ok _ h1]; dsimp only
        obtain ⟨va, hva⟩ : ∃ va, k.value = .ok va := by
          cases q : k.value with
          | ok v => exact ⟨v, rfl⟩
          | error e => rw [joinF, q] at hJ; cases hJ
        obtain ⟨w, hw, ew⟩ := fr_val (ok k (by simp)) hva
        rcases List.eq_nil_or_concat r with rfl | ⟨R, y, rfl⟩
        · have hl' : k = l := by simpa using hl
          subst hl'
          have : J = va := by simp only [joinF, hva] at hJ; cases hJ; simp
          subst this
          obtain ⟨k', e1, o1, o2, o3⟩ := fr_one (ok k (by simp)) h1 fun q => h (.inr (.inr ⟨k, rfl, q⟩))
          have hv' : k'.value = .ok w := by
            rw [e1] at hw; simp only [joinF] at hw
            cases q : k'.value with
            | error e => rw [q] at hw; cases hw
            | ok z => rw [q] at hw; simpa using hw
          obtain ⟨u, hu, eu⟩ := bk_val o1 hv'
          refine ⟨u, by rw [ew, eu, o3, List.append_assoc], ?_⟩
          rw [e1]; show (match backK ([] ++ [k']) with | .error e => .error e | .ok s => joinF Tok.value s : EPy Str) = _
          rw [back_ok _ o2]; exact hu
        · have : y = l := by rw [List.concat_eq_append, ← List.cons_append, List.getLast?_concat] at hl; cases hl; rfl
          subst this
          rw [List.concat_eq_append] at hJ ⊢
          simp only [joinF, hva, join_app] at hJ
          cases q : joinF Tok.value R with
          | error e => rw [q] at hJ; cases hJ
          | ok m =>
            rw [q] at hJ
            cases q2 : y.value with
            | error e => rw [q2] at hJ; cases hJ
            | ok vl =>
              rw [q2] at hJ
              obtain ⟨u, hu, eu⟩ := bk_val (ok y (by simp)) q2
              refine ⟨w ++ m ++ u, ?_, ?_⟩
              · have : J = va ++ (m ++ (vl ++ [])) := by cases hJ; rfl
                rw [this, ew, eu]; simp
              · rw [← List.append_assoc, back_ok _ h2]; dsimp only
                rw [join_app, join_app, hw, q, hu]
      refine ⟨dn, e, D, ?_⟩
      rw [v_eq hl, D, edgeF_ok.1 h1, edgeB_ok.1 h2]
      split
      · rfl
      · exact hJ

/-! ### Wrong functions: `d` for display_name, `v` for value -/
def txt (s : Str) : Tok := .node .atom "atom" [.term .val s "atext" []] [] []
def cfw : Tok := .node .cfws "cfws" [.term .ws [32] "fws" []] [] []
def two : Tok := .node .atom "atom" [cfw, .term .val [97] "atext" [], cfw] [] []
theorem ok_two : ∀ k ∈ [two], ElOk k := by
  intro k hk; cases List.mem_singleton.1 hk
  refine ⟨fun h => absurd h (by decide), fun c hc => ?_, .inr (.inr ⟨_, _, _, _, _, rfl, trivial⟩)⟩
  simp only [two, Tok.kids, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact fun _ => ⟨_, _, _, _, rfl⟩
  · exact fun h => absurd h (by decide)
  · exact fun _ => ⟨_, _, _, _, rfl⟩
theorem ok_cfw : ∀ k ∈ [cfw], ElOk k := by
  intro k hk; cases List.mem_singleton.1 hk
  refine ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun c hc => ?_, .inl rfl⟩
  cases List.mem_singleton.1 hc; exact fun h => absurd h (by decide)
theorem bad_cfw : BadEnds [cfw] := .inr (.inr ⟨_, rfl, .inl rfl⟩)
theorem good_two : ¬ BadEnds [two] := by
  rintro (⟨k, e, h⟩ | ⟨k, e, h⟩ | ⟨k, e, h⟩)
  · cases e; exact absurd h.2.2 (by simp [two, Tok.kids])
  · cases e; exact absurd h.2.2 (by simp [two, Tok.kids])
  · cases e; rcases h with h | ⟨_, c, h, _⟩
    · exact absurd h (by decide)
    · simp [two, Tok.kids] at h
def okStr (r : EPy Str) : Option Str := match r with | .ok s => some s | _ => none
def disp (ks : List Tok) (ds : List Defect) : Tok := .node .displayName "display-name" ks ds []
/-- What the law says for one atom with a blank on both sides: display_name is 'a', and value ' a ', or ' "a" ' if there is a defect -/
theorem two_says {d v : Tok → EPy Str} (h : DispLaw d v) (ds : List Defect) : okStr (d (disp [two] ds)) = some [97] ∧ okStr (v (disp [two] ds)) = some (if ds = [] then [32, 97, 32] else [32, 34, 97, 34, 32]) := by
  obtain ⟨dn, e, h1, h2⟩ := (h [two] ds [] [32, 97, 32] ok_two rfl).2.2 two two rfl rfl good_two
  have : dn = [97] := by
    have e' : [32, 97, 32] = [32] ++ dn ++ [32] := e
    simpa using (List.append_cancel_left (List.append_cancel_right (e'.symm.trans (rfl : _ = [32] ++ [97] ++ [32]))))
  subst this
  refine ⟨congrArg okStr h1, (congrArg okStr h2).trans ?_⟩
  have q : Quoted [two] ds ↔ ds ≠ [] := by
    refine ⟨fun q => q.resolve_right ?_, .inl⟩
    rintro ⟨k, hk, e⟩; cases List.mem_singleton.1 hk; exact absurd e (by decide)
  by_cases hd : ds = []
  · rw [if_neg (by rw [q]; simp [hd]), if_pos hd]; rfl
  · rw [if_pos (q.2 hd), if_neg hd]; rfl
theorem cfw_says {d v : Tok → EPy Str} (h : DispLaw d v) : okStr (d (disp [cfw] [])) = none ∧ okStr (v (disp [cfw] [])) = some [32] := by
  obtain ⟨h1, h2⟩ := (h [cfw] [] [] [32] ok_cfw rfl).2.1 bad_cfw
  refine ⟨congrArg okStr h1, (congrArg okStr h2).trans ?_⟩
  rw [if_neg]; rfl
  rintro (q | ⟨k, hk, e⟩)
  · exact q rfl
  · cases List.mem_singleton.1 hk; exact absurd e (by decide)
/-- display_name is str(self).strip() with the quote marks and comments in it, and an IndexError for comments alone (the function of the note) -/
def stripD (x : Tok) : EPy Str := if x.kids.all (·.ty == "cfws") then .error listIndexError else .ok (lstrip (rstrip x.str))
def quo1 : Tok := .node .quotedString "quoted-string" [.node .bareQuotedString "bare-quoted-string" [.term .val [97] "ptext" []] [] []] [] []
theorem ds_wrong1 : ¬ DispLaw stripD Tok.value := by
  intro h
  have ok : ∀ k ∈ [quo1], ElOk k := by
    intro k hk; cases List.mem_singleton.1 hk
    refine ⟨fun h => absurd h (by decide), fun c hc => ?_, .inr (.inr ⟨_, _, _, _, _, rfl, trivial⟩)⟩
    cases List.mem_singleton.1 hc; exact fun h => absurd h (by decide)
  have g : ¬ BadEnds [quo1] := by
    rintro (⟨k, e, h⟩ | ⟨k, e, h⟩ | ⟨k, e, h⟩)
    · cases e; exact absurd h.2.2 (by simp [quo1, Tok.kids])
    · cases e; exact absurd h.2.2 (by simp [quo1, Tok.kids])
    · cases e; rcases h with h | ⟨_, c, h, h'⟩
      · exact absurd h (by decide)
      · cases h; exact absurd h' (by decide)
  obtain ⟨dn, e, h1, _⟩ := (h [quo1] [] [] [97] ok rfl).2.2 quo1 quo1 rfl rfl g
  have e' : [97] = [] ++ dn ++ [] := e
  have : dn = [97] := by simpa using e'.symm
  subst this
  exact absurd (congrArg okStr h1) (by decide +kernel)
/-- The blanks at the ends stay -/
theorem ds_wrong2 : ¬ DispLaw (fun x => joinF Tok.value x.kids) Tok.value := by
  intro h; exact absurd (two_says h []).1 (by decide +kernel)
/-- Comments alone give the empty name -/
theorem ds_wrong3 : ¬ DispLaw (fun x => match displayName x with | .error _ => .ok [] | r => r) Tok.value := by
  intro h; exact absurd (cfw_says h).1 (by decide +kernel)
/-- Only the blank at the start is taken away -/
theorem ds_wrong4 : ¬ DispLaw (fun x => match displayName x with | .ok s => .ok (s ++ bl ((x.kids.getLast?.map cfB).getD false)) | r => r) Tok.value := by
  intro h; exact absurd (two_says h []).1 (by decide +kernel)
/-- value is always an IndexError (the function of the note) -/
theorem ds_wrong5 : ¬ DispLaw displayName (fun _ => .error listIndexError) := by
  intro h; exact absurd (two_says h []).2 (by decide +kernel)
/-- value never has quote marks -/
theorem ds_wrong6 : ¬ DispLaw displayName (fun x => joinF Tok.value x.kids) := by
  intro h; exact absurd (two_says h [(invalidHeader [])]).2 (by decide +kernel)
/-- value has quote marks whenever there are elements -/
theorem ds_wrong7 : ¬ DispLaw displayName (fun x => if x.kids.isEmpty then .ok [] else match displayName x with | .ok s => .ok (quoteString s) | r => r) := by
  intro h; exact absurd (two_says h []).2 (by decide +kernel)
/-- The blanks outside of the quote marks are lost -/
theorem ds_wrong8 : ¬ DispLaw displayName (fun x => if x.ds.isEmpty then x.value else match displayName x with | .ok s => .ok (quoteString s) | r => r) := by
  intro h; exact absurd (two_says h [(invalidHeader [])]).2 (by decide +kernel)
def DispLawHere : Prop := DispLaw displayName Tok.value
theorem dispLawHere : DispLawHere := dispLaw_proven
end PyLean.TextLibs.Email.Dn
