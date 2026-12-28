import PyLean.CoreLibs.ValMod.Robots2
import PyLean.CoreLibs.ValMod.WebLaws

/-! `RuleLine.__init__` on actual values, Lib/urllib/robotparser.py:232-251 -/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- The expression of a pattern: the texts between the asterisks, escaped; before each one but the first `.*?` in an atomic group, before the last one `.*`; and `.*` in front if there is no asterisk -/
def Expr (p e : T) : Prop := (42 ∉ p ∧ e = cs ".*" ++ escRe p) ∨ ∃ (a z : T) (m : List T), 42 ∉ a ∧ (∀ x ∈ m, 42 ∉ x) ∧ 42 ∉ z ∧ p = a ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z ∧ e = escRe a ++ m.flatMap lazyRe ++ cs ".*" ++ escRe z
theorem has_parts : ∀ n (p : T), p.length ≤ n → 42 ∉ p ∨ ∃ (a z : T) (m : List T), 42 ∉ a ∧ (∀ x ∈ m, 42 ∉ x) ∧ 42 ∉ z ∧ p = a ++ (m.flatMap fun x => 42 :: x) ++ 42 :: z := by
  intro n
  induction n with
  | zero => intro p h; have : p = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp
  | succ n ih =>
    intro p hp
    rcases cut_first 42 p with h | ⟨a, q, rfl, ha⟩
    · exact .inl h
    · rcases ih q (by simp at hp; omega) with h | ⟨b, z, m, h1, h2, h3, rfl⟩
      · exact .inr ⟨a, q, [], ha, by simp, h, by simp⟩
      · exact .inr ⟨a, z, b :: m, ha, by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [h1, h2 x hx], h3, by simp⟩
theorem parts_len (m : List T) : m.length ≤ (m.flatMap fun x => 42 :: x).length := by
  induction m with
  | nil => simp
  | cons a m ih => simp at ih ⊢; omega
theorem trans_v (p : T) : ∃ e, Expr p e ∧ ∀ n, p.length + 1 ≤ n → Gives (rpTranslate Wtr n (.str p)) (.str e) := by
  rcases has_parts _ p (Nat.le_refl _) with h | ⟨a, z, m, h1, h2, h3, rfl⟩
  · exact ⟨_, .inl ⟨h, rfl⟩, fun n hn => trans_none n p h (by omega)⟩
  · refine ⟨_, .inr ⟨a, z, m, h1, h2, h3, rfl, rfl⟩, fun n hn => trans_some n a z m h1 h2 h3 ?_⟩
    have := parts_len m
    simp only [List.length_append, List.length_cons] at hn; omega

/-! ### The substitutions -/

/-- `re.sub('[*]{2,}', '*', t)` -/
def squash : T → T
  | [] => []
  | c :: r => if c = 42 ∧ r.head? = some 42 then squash r else c :: squash r
/-- `re.sub('[$][$*]+', '$', t)`: what follows a `$` and is `$` or `*` is left out; `b` says that the text goes on after such a `$` -/
def dol : Bool → T → T
  | _, [] => []
  | b, c :: r => if b = true ∧ (c = 36 ∨ c = 42) then dol true r else c :: dol (c == 36) r
theorem squash_head (p : T) : (squash p).head? = p.head? := by
  induction p with
  | nil => rfl
  | cons c r ih => unfold squash; split
                   · rename_i h; rw [ih, h.2, h.1]; rfl
                   · rfl
theorem squash_no (p : T) : ∀ x y, squash p ≠ x ++ 42 :: 42 :: y := by
  induction p with
  | nil => intro x y h; simp [squash] at h
  | cons c r ih =>
    intro x y; unfold squash; split
    · exact ih x y
    · rename_i h; intro h2
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        refine h ⟨h2.1, ?_⟩; rw [← squash_head, h2.2]; rfl
      | cons a x => simp only [List.cons_append, List.cons.injEq] at h2; exact ih x y h2.2
theorem fits_star (p t : T) : Fits (42 :: p) t ↔ ∃ a u, t = a ++ u ∧ Fits p u :=
  ⟨fun h => by cases h with | star _ a u h => exact ⟨a, u, rfl, h⟩ | char _ _ _ hc => exact absurd rfl hc, fun ⟨a, u, h, h1⟩ => h ▸ .star p a u h1⟩
theorem fits_char {c : Nat} (hc : c ≠ 42) (p t : T) : Fits (c :: p) t ↔ ∃ u, t = c :: u ∧ Fits p u :=
  ⟨fun h => by cases h with | star => exact absurd rfl hc | char _ _ u _ h => exact ⟨u, rfl, h⟩, fun ⟨u, h, h1⟩ => h ▸ .char c p u hc h1⟩
/-- A run of asterisks fits the same texts as one asterisk. -/
theorem squash_fits (p : T) : ∀ t, Fits (squash p) t ↔ Fits p t := by
  induction p with
  | nil => intro t; rfl
  | cons c r ih =>
    intro t; unfold squash; split
    · rename_i h; obtain ⟨rfl, h⟩ := h
      cases r with
      | nil => cases h
      | cons d r =>
        cases h
        rw [ih, fits_star (42 :: r), fits_star]
        constructor
        · rintro ⟨a, u, rfl, h⟩; exact ⟨a, u, rfl, .star r [] u h⟩
        · rintro ⟨a, u, rfl, h⟩; obtain ⟨b, v, rfl, h'⟩ := (fits_star r u).1 h; exact ⟨a ++ b, v, by simp, h'⟩
    · by_cases hc : c = 42
      · subst hc; simp only [fits_star, ih]
      · simp only [fits_char hc, ih]
theorem mem_squash (x : Nat) (p : T) : x ∈ squash p ↔ x ∈ p := by
  induction p with
  | nil => rfl
  | cons c r ih =>
    unfold squash; split
    · rename_i h; rw [ih, List.mem_cons, h.1]
      constructor
      · exact .inr
      · rintro (rfl | h2); exacts [List.mem_of_mem_head? h.2, h2]
    · rw [List.mem_cons, ih, List.mem_cons]
theorem squash_app (a w : T) : squash (a ++ 36 :: w) = squash a ++ 36 :: squash w := by
  induction a with
  | nil => simp [squash]
  | cons c a ih =>
    have h : ((a ++ 36 :: w).head? = some 42) ↔ (a.head? = some 42) := by cases a <;> simp
    rw [List.cons_append, squash, squash, ih]
    simp only [h]; split <;> rfl
theorem dol_none (t : T) (h : 36 ∉ t) : dol false t = t := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    have hc : (c == 36) = false := by simp only [beq_eq_false_iff_ne]; rintro rfl; exact h (by simp)
    rw [dol, hc, ih (fun h2 => h (by simp [h2]))]; simp
theorem dol_app (x w : T) (h : 36 ∉ x) : dol false (x ++ 36 :: w) = x ++ 36 :: dol true w := by
  induction x with
  | nil => simp [dol]
  | cons c x ih =>
    have hc : (c == 36) = false := by simp only [beq_eq_false_iff_ne]; rintro rfl; exact h (by simp)
    rw [List.cons_append, dol, hc, ih (fun h2 => h (by simp [h2]))]; simp
theorem dol_all (w : T) (h : ∀ c ∈ w, c = 36 ∨ c = 42) : dol true w = [] := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [dol, ite_eq_left ⟨rfl, h c (by simp)⟩, ih (fun d hd => h d (by simp [hd]))]
theorem dol_other (w : T) (h : ∃ c ∈ w, c ≠ 36 ∧ c ≠ 42) : ∃ d y, dol true w = d :: y ∧ d ≠ 36 := by
  induction w with
  | nil => obtain ⟨_, h, _⟩ := h; cases h
  | cons c w ih =>
    by_cases h1 : c = 36 ∨ c = 42
    · rw [dol, ite_eq_left ⟨rfl, h1⟩]
      refine ih ?_
      obtain ⟨x, hx, h2⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd h1 (by omega)
      · exact ⟨x, hx, h2⟩
    · rw [dol, ite_eq_right (fun h => h1 h.2)]; exact ⟨c, _, rfl, fun h => h1 (.inl h)⟩
theorem mem_dol (x : Nat) (t : T) : ∀ b, x ∈ dol b t → x ∈ t := by
  induction t with
  | nil => intro b h; simp [dol] at h
  | cons c t ih =>
    intro b h; unfold dol at h; split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · rcases List.mem_cons.1 h with rfl | h; exacts [by simp, List.mem_cons_of_mem _ (ih _ h)]

/-! ### The `$` in a normal form -/

theorem mem_read (S : T) (c : Nat) : ∀ n (x : T), x.length ≤ n → 37 ∉ S → .inl c ∈ pctRead S x → c ∈ x := by
  intro n
  induction n with
  | zero => intro x h _; have : x = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp [pctRead]
  | succ n ih =>
    intro x hx hS hy
    cases x with
    | nil => simp [pctRead] at hy
    | cons d x =>
      have h1 := ih x (by simp at hx; omega) hS
      by_cases hc : d = 37
      · subst hc
        by_cases h2 : ∃ a b r', x = a :: b :: r' ∧ (TextLibs.Url.isHex a && TextLibs.Url.isHex b) = true
        · obtain ⟨a, b, r', rfl, h2⟩ := h2
          simp only [Bool.and_eq_true] at h2
          rw [rd_esc S _ h2.1 h2.2] at hy
          rcases List.mem_cons.1 hy with h | hy
          · cases h
          · have := ih r' (by simp at hx; omega) hS hy; simp [this]
        · rw [rd_pct hS _ fun a b r' e => by cases h3 : (TextLibs.Url.isHex a && TextLibs.Url.isHex b) with | false => rfl | true => exact absurd ⟨a, b, r', e, h3⟩ h2] at hy
          rcases List.mem_cons.1 hy with h | hy
          · cases h
          · simp [h1 hy]
      · rw [rd_other S d _ hc] at hy
        split at hy
        · rcases List.mem_cons.1 hy with h | hy
          · cases h; simp
          · simp [h1 hy]
        · rcases List.mem_append.1 hy with hy | hy
          · simp at hy
          · simp [h1 hy]
set_option maxRecDepth 20000 in
theorem safe36 : 36 ∉ TextLibs.Url.alwaysSafeSet := by decide
set_option maxRecDepth 20000 in
theorem hex36 : ∀ d < 16, TextLibs.Url.hexUpper.getD d 0 ≠ 36 := by decide
theorem qs_head (b : Nat) : ∃ c y, TextLibs.Url.quoteSpec [47] b = c :: y ∧ c ≠ 36 := by
  unfold TextLibs.Url.quoteSpec; split
  · rename_i h; exact ⟨b, [], rfl, by rintro rfl; exact h.elim safe36 (by decide)⟩
  · exact ⟨37, _, rfl, by decide⟩
theorem qs_no (b : Nat) (hb : b < 256) : 36 ∉ TextLibs.Url.quoteSpec [47] b := by
  unfold TextLibs.Url.quoteSpec; split
  · rename_i h; simp only [List.mem_singleton]; rintro rfl; exact h.elim safe36 (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h)
    · cases h
    · exact hex36 _ (by omega) h.symm
    · exact hex36 _ (by omega) h.symm
theorem write_no {S x : T} (hS : 37 ∉ S) (he : Esc x) (h : 36 ∉ x) : 36 ∉ pctWrite (pctRead S x) := by
  intro h1
  obtain ⟨y, hy, h2⟩ := List.mem_flatMap.1 h1
  cases y with
  | inl c => simp only [wr1, List.mem_singleton] at h2; subst h2; exact h (mem_read S _ _ x (Nat.le_refl _) hS hy)
  | inr b => exact qs_no b (rd_ok S hS _ x (Nat.le_refl _) he _ hy) h2
theorem write_cons (y : Nat ⊕ Nat) (l) : pctWrite (y :: l) = wr1 y ++ pctWrite l := by simp [pctWrite]
theorem write_head {S : T} (hS : 37 ∉ S) (d : Nat) (w : T) (hd : d ≠ 36) : ∃ c y, pctWrite (pctRead S (d :: w)) = c :: y ∧ c ≠ 36 := by
  have key : ∀ b l, ∃ c y, pctWrite (.inr b :: l) = c :: y ∧ c ≠ 36 := fun b l => by
    obtain ⟨c, y, h, h2⟩ := qs_head b
    exact ⟨c, y ++ pctWrite l, by rw [write_cons, show wr1 (.inr b) = _ from h]; rfl, h2⟩
  by_cases hc : d = 37
  · subst hc
    by_cases h2 : ∃ a b r', w = a :: b :: r' ∧ (TextLibs.Url.isHex a && TextLibs.Url.isHex b) = true
    · obtain ⟨a, b, r', rfl, h2⟩ := h2
      simp only [Bool.and_eq_true] at h2
      rw [rd_esc S _ h2.1 h2.2]; exact key _ _
    · rw [rd_pct hS _ fun a b r' e => by cases h3 : (TextLibs.Url.isHex a && TextLibs.Url.isHex b) with | false => rfl | true => exact absurd ⟨a, b, r', e, h3⟩ h2]
      exact key _ _
  · rw [rd_other S d _ hc]; split
    · exact ⟨d, _, write_cons _ _, hd⟩
    · obtain ⟨b, l, h⟩ : ∃ b l, seByte d = b :: l := by
        unfold seByte; split
        · exact ⟨_, _, rfl⟩
        · unfold UnicodeObj.utf8EncodeChar; split
          · exact ⟨_, _, rfl⟩
          · split
            · exact ⟨_, _, rfl⟩
            · split <;> exact ⟨_, _, rfl⟩
      rw [h, List.map_cons, List.cons_append]; exact key _ _
theorem write_dollar {S : T} (hS : 37 ∉ S) (h36 : 36 ∈ S) (x u : T) : pctWrite (pctRead S (x ++ 36 :: u)) = pctWrite (pctRead S x) ++ 36 :: pctWrite (pctRead S u) := by
  rw [rd_append S hS _ (fun c h => by cases h; decide) _ x (Nat.le_refl _), wr_app, rd_other S 36 u (by decide), ite_eq_left h36, write_cons]; rfl
abbrev NormP := Normal (cs "*$") (cs "=&*$")
theorem s2 : 37 ∉ cs "*$" ∧ 36 ∈ cs "*$" := by decide
theorem s3 : 37 ∉ cs "=&*$" ∧ 36 ∈ cs "=&*$" := by decide
theorem np_end {x r : T} (h : NormP x r) : NormP (x ++ [36]) (r ++ [36]) := by
  rcases h with ⟨h1, rfl⟩ | ⟨p, q, rfl, h1, rfl⟩
  · exact .inl ⟨by simp [h1], by rw [write_dollar s2.1 s2.2]; simp [pctRead, pctWrite]⟩
  · exact .inr ⟨p, q ++ [36], by simp, h1, by rw [write_dollar s3.1 s3.2]; simp [pctRead, pctWrite]⟩
theorem np_no {x r : T} (he : Esc x) (h : 36 ∉ x) (hr : NormP x r) : 36 ∉ r := by
  rcases hr with ⟨_, rfl⟩ | ⟨p, q, rfl, _, rfl⟩
  · exact write_no s2.1 he h
  · simp only [List.mem_append, List.mem_cons, not_or] at h ⊢
    exact ⟨write_no s2.1 (esc_app he).1 h.1, by decide, write_no s3.1 (fun c hc => he c (by simp [hc])) h.2.2⟩
theorem np_mid {x w r : T} {d : Nat} (hd : d ≠ 36) (hr : NormP (x ++ 36 :: d :: w) r) : ∃ r1 c y, r = r1 ++ 36 :: c :: y ∧ c ≠ 36 := by
  rcases cut_first 63 x with h1 | ⟨p, q, rfl, h1⟩
  · rcases cut_first 63 (d :: w) with h2 | ⟨p, q, h2, h3⟩
    · have := normal_unique hr (.inl ⟨by simp only [List.mem_append, List.mem_cons, not_or] at h2 ⊢; exact ⟨h1, by decide, h2⟩, rfl⟩)
      obtain ⟨c, y, h4, h5⟩ := write_head s2.1 d w hd
      exact ⟨_, c, y, by rw [this, write_dollar s2.1 s2.2, h4], h5⟩
    · have := normal_unique hr (.inr ⟨x ++ 36 :: p, q, by rw [h2]; simp, by simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨h1, by decide, h3⟩, rfl⟩)
      rw [write_dollar s2.1 s2.2] at this
      cases p with
      | nil => exact ⟨_, 63, _, by rw [this]; simp [pctRead, pctWrite]; rfl, by decide⟩
      | cons e p =>
        cases h2
        obtain ⟨c, y, h4, h5⟩ := write_head s2.1 d p hd
        exact ⟨_, c, _, by rw [this, h4]; simp; rfl, h5⟩
  · have := normal_unique hr (.inr ⟨p, q ++ 36 :: d :: w, by simp, h1, rfl⟩)
    obtain ⟨c, y, h4, h5⟩ := write_head s3.1 d w hd
    exact ⟨pctWrite (pctRead (cs "*$") p) ++ 63 :: pctWrite (pctRead (cs "=&*$") q), c, y, by rw [this, write_dollar s3.1 s3.2, h4]; simp, h5⟩
/-- `t.rstrip(c)` -/
def rstripC (c : Nat) (t : T) : T := (t.reverse.dropWhile (· == c)).reverse
theorem rs_no (t : T) (h : 36 ∉ t) : rstripC 36 t = t ∧ rstripC 36 (t ++ [36]) = t := by
  have : t.reverse.dropWhile (· == 36) = t.reverse := by
    cases h1 : t.reverse with
    | nil => rfl
    | cons c l =>
      have h2 : c ∈ t := by rw [← List.mem_reverse, h1]; simp
      rw [List.dropWhile_cons, ite_eq_right]; simp only [beq_iff_eq]; rintro rfl; exact h h2
  exact ⟨by unfold rstripC; rw [this, List.reverse_reverse], by unfold rstripC; rw [List.reverse_append]; simp [this]⟩
theorem rs_mid (a : T) (c : Nat) (y : T) (h : c ≠ 36) : 36 ∈ rstripC 36 (a ++ 36 :: c :: y) := by
  have key : ∀ (ys k : T), ∃ v, (ys ++ c :: k).dropWhile (· == 36) = v ++ c :: k := by
    intro ys k
    induction ys with
    | nil => exact ⟨[], by simp [h]⟩
    | cons b ys ih =>
      rw [List.cons_append, List.dropWhile_cons]; split
      · exact ih
      · exact ⟨b :: ys, rfl⟩
  unfold rstripC
  obtain ⟨v, hv⟩ := key y.reverse (36 :: a.reverse)
  rw [show (a ++ 36 :: c :: y).reverse = y.reverse ++ c :: 36 :: a.reverse by simp, hv]
  simp
theorem ends36 (r : T) (h : 36 ∉ r) : [36].isSuffixOf r = false ∧ [36].isSuffixOf (r ++ [36]) = true := by
  constructor
  · cases h1 : [36].isSuffixOf r with
    | false => rfl
    | true => obtain ⟨x, hx⟩ := List.isSuffixOf_iff_suffix.1 h1; exact absurd (by rw [← hx]; simp) h
  · exact List.isSuffixOf_iff_suffix.2 ⟨r, rfl⟩
theorem hasSub_one (c : Nat) (t : T) : hasSub [c] t = decide (c ∈ t) := by
  by_cases h : c ∈ t
  · obtain ⟨x, y, rfl⟩ := List.append_of_mem h
    simp only [h, decide_true]; exact (hasSub_iff _ _).2 ⟨x, y, by simp⟩
  · simp only [h, decide_false]
    cases h1 : hasSub [c] t with
    | false => rfl
    | true => obtain ⟨x, y, rfl⟩ := (hasSub_iff _ _).1 h1; exact absurd (by simp) h

/-! ### The rule -/

def riT (n : String) (a : List V) : Option M1 := match n, a with
  | "re.sub(_, _, _)", [.str p, .str q, .str t] => if p = cs "[*]{2,}" ∧ q = [42] then some (pure (.str (squash t))) else if p = cs "[$][$*]+" ∧ q = [36] then some (pure (.str (dol false t))) else none
  | "normalize_pattern(_)", [t] => some (rpNormalizePattern Wnu t)
  | "_.rstrip(_)", [.str t, .str [c]] => some (pure (.str (rstripC c t)))
  | "translate_pattern(_)", [.str t] => some (rpTranslate Wtr (t.length + 1) (.str t))
  | "re.compile(_, _)", [.str t, .name "re.DOTALL"] => some (pure (.obj "Pattern" [("fullmatch", .clo "fullmatch" [.str t]), ("match", .clo "match" [.str t])]))
  | _, _ => none
abbrev Wri : World St V := vX (also riT txt) cmps
theorem ri_sub1 (t : T) (s : St) : Wri.call "re.sub(_, _, _)" [.str (cs "[*]{2,}"), .str [42], .str t] s = (.ok (.str (squash t)), s) := by
  have h0 : iterT "re.sub(_, _, _)" [.str (cs "[*]{2,}"), .str [42], .str t] = none := rfl
  have h1 : riT "re.sub(_, _, _)" [.str (cs "[*]{2,}"), .str [42], .str t] = some (pure (.str (squash t))) := ite_eq_left ⟨rfl, rfl⟩
  simp only [x_call, also, h0, h1]; rfl
theorem ri_sub2 (t : T) (s : St) : Wri.call "re.sub(_, _, _)" [.str (cs "[$][$*]+"), .str [36], .str t] s = (.ok (.str (dol false t)), s) := by
  have h0 : iterT "re.sub(_, _, _)" [.str (cs "[$][$*]+"), .str [36], .str t] = none := rfl
  have h1 : riT "re.sub(_, _, _)" [.str (cs "[$][$*]+"), .str [36], .str t] = some (pure (.str (dol false t))) := (ite_eq_right (by decide)).trans (ite_eq_left ⟨rfl, rfl⟩)
  simp only [x_call, also, h0, h1]; rfl
theorem ri_norm (t : V) (s : St) : Wri.call "normalize_pattern(_)" [t] s = rpNormalizePattern Wnu t s := rfl
theorem ri_end (t u : T) (s : St) : Wri.call "_.endswith(_)" [.str t, .str u] s = (.ok (.bool (u.isSuffixOf t)), s) := rfl
theorem ri_strip (t : T) (c : Nat) (s : St) : Wri.call "_.rstrip(_)" [.str t, .str [c]] s = (.ok (.str (rstripC c t)), s) := rfl
theorem ri_trans (t : T) (s : St) : Wri.call "translate_pattern(_)" [.str t] s = rpTranslate Wtr (t.length + 1) (.str t) s := rfl
theorem ri_comp (t : T) (s : St) : Wri.call "re.compile(_, _)" [.str t, .name "re.DOTALL"] s = (.ok (.obj "Pattern" [("fullmatch", .clo "fullmatch" [.str t]), ("match", .clo "match" [.str t])]), s) := rfl
theorem ri_eq (t u : T) (s : St) : Wri.test "_ == _" [.str t, .str u] s = (.ok (t == u), s) := rfl
theorem ri_in (t u : T) (s : St) : Wri.test "_ in _" [.str t, .str u] s = (.ok (hasSub t u), s) := rfl
theorem ri_attr (n : String) (v : V) (s : St) : Wri.attr n v s = attrI n v s := rfl
/-- The attributes of a new rule: its path, if it is for the whole of a path, its allowance, and the matcher, which is None for a path without an asterisk, else the method `fullmatch` or `match` of the expression of the path -/
def Made (s : St) (path : T) (full allow : Bool) : Prop :=
  look "path" s.attrs = some (.str path) ∧ look "fullmatch" s.attrs = some (.bool full) ∧ look "allowance" s.attrs = some (.bool allow) ∧
  (42 ∉ path → look "matcher" s.attrs = some .none) ∧ (42 ∈ path → ∃ e, Expr path e ∧ look "matcher" s.attrs = some (.clo (if full = true then "fullmatch" else "match") [.str e]))
theorem init_ok (t x r : T) (alw full : Bool) (s : St) (h1 : dol false (squash t) = x ++ (if full = true then [36] else [])) (hx : Esc x) (h36 : 36 ∉ x) (hr : NormP x r) :
    ∃ s', ruleInit Wri (.name "self", .str t, .bool alw) s = (.ok .none, s') ∧ Made s' r full (alw || t.isEmpty) := by
  have hno := np_no hx h36 hr
  have hn : ∀ s, rpNormalizePattern Wnu (.str (dol false (squash t))) s = (.ok (.str (r ++ if full = true then [36] else [])), s) := fun s => by
    cases full with
    | false => obtain ⟨r', h2, h3⟩ := pattern_v hx; rw [h1]; simp only [Bool.false_eq_true, ite_false, List.append_nil]; rw [h3, normal_unique h2 hr]
    | true =>
      have : Esc (x ++ [36]) := fun c hc => by rcases List.mem_append.1 hc with h | h; exacts [hx c h, by simp at h; subst h; decide]
      obtain ⟨r', h2, h3⟩ := pattern_v this; rw [h1]; simp only [ite_true]; rw [h3, normal_unique h2 (np_end hr)]
  have he : [36].isSuffixOf (r ++ if full = true then [36] else []) = full := by cases full; exacts [by simpa using (ends36 r hno).1, by simpa using (ends36 r hno).2]
  have hs : rstripC 36 (r ++ if full = true then [36] else []) = r := by cases full; exacts [by simpa using (rs_no r hno).1, by simpa using (rs_no r hno).2]
  obtain ⟨e, h4, h5⟩ := trans_v r
  have h5 := h5 (r.length + 1) (Nat.le_refl _)
  unfold ruleInit
  have hal : ∀ s : St, (if (t == cs "") = true then (if (!alw) = true then (Except.ok (V.bool true), s) else (.ok (V.bool alw), s)) else (.ok (V.bool alw), s)) = ((Except.ok (V.bool (alw || t.isEmpty)) : Except V V), s) := fun s => by cases t <;> cases alw <;> rfl
  obtain ⟨c, h5⟩ := h5 ⟨("matcher", .none) :: ("fullmatch", .bool full) :: s.attrs, s.cells⟩
  have e1 : ∀ (x : Bool) (s : St), (if x = true then ((Except.ok (!alw) : Except V Bool), s) else (.ok false, s)) = (.ok (x && !alw), s) := fun x s => by cases x <;> rfl
  have e2 : ((t == []) && !alw) = true → V.bool true = V.bool (alw || t.isEmpty) := by cases t <;> cases alw <;> simp
  have e3 : ((t == []) && !alw) = false → V.bool alw = V.bool (alw || t.isEmpty) := by cases t <;> cases alw <;> simp
  have h36' : decide (36 ∈ r) = false := by simp [hno]
  by_cases hm : 42 ∈ r
  · have hm' : decide (42 ∈ r) = true := by simp [hm]
    cases h6 : (t == []) && !alw
    all_goals
      cases full
      all_goals
        simp only [Bool.false_eq_true, ite_false, ite_true] at he hs hn
        simp only [↓bind_run, ↓joined, ↓ite_run, x_s, x_glob, x_setattr, x_bool, x_none, x_exc, x_truth, look, Option.getD_none, ri_eq, ri_sub1, ri_sub2, ri_norm, hn, ri_end, show cs "$" = [36] from rfl, show cs "*" = [42] from rfl, show cs "" = [] from rfl, he, i_set, ri_strip, hs, ri_in, hasSub_one, h36', hm', ri_trans, h5, ri_comp, ri_attr, i_self, i_obj, attrV, t_bool, pure_run, e1, h6, Bool.false_eq_true, ite_true, ite_false, String.reduceEq]
        exact ⟨_, rfl, by simp [look], by simp [look], by first | (simpa [look] using e2 h6) | (simpa [look] using e3 h6), fun h => absurd hm h, fun _ => ⟨e, h4, by simp [look]⟩⟩
  · have hm' : decide (42 ∈ r) = false := by simp [hm]
    cases h6 : (t == []) && !alw
    all_goals
      simp only [↓bind_run, ↓joined, ↓ite_run, x_s, x_glob, x_setattr, x_bool, x_none, x_exc, x_truth, look, Option.getD_none, ri_eq, ri_sub1, ri_sub2, ri_norm, hn, ri_end, show cs "$" = [36] from rfl, show cs "*" = [42] from rfl, show cs "" = [] from rfl, he, i_set, ri_strip, hs, ri_in, hasSub_one, h36', hm', ri_attr, i_self, i_obj, attrV, t_bool, pure_run, e1, h6, Bool.false_eq_true, ite_true, ite_false, String.reduceEq]
      exact ⟨_, rfl, by simp [look], by simp [look], by first | (simpa [look] using e2 h6) | (simpa [look] using e3 h6), fun _ => by simp [look], fun h => absurd h hm⟩
theorem esc_sub {p q : T} (h : Esc p) (hs : ∀ c ∈ q, c ∈ p) : Esc q := fun c hc => h c (hs c hc)
theorem init_bad (a w : T) (alw : Bool) (s : St) (he : Esc (a ++ 36 :: w)) (h36 : 36 ∉ a) (hw : ∃ c ∈ w, c ≠ 36 ∧ c ≠ 42) :
    ∃ s', ruleInit Wri (.name "self", .str (a ++ 36 :: w), .bool alw) s = (.error (bad "ValueError" "$ not at the end of path"), s') := by
  have h36' : 36 ∉ squash a := fun h => h36 ((mem_squash _ _).1 h)
  obtain ⟨d, y, h1, hd⟩ := dol_other (squash w) (by obtain ⟨c, h, h2⟩ := hw; exact ⟨c, (mem_squash _ _).2 h, h2⟩)
  have h2 : dol false (squash (a ++ 36 :: w)) = squash a ++ 36 :: d :: y := by rw [squash_app, dol_app _ _ h36', h1]
  have he2 : Esc (squash a ++ 36 :: d :: y) := by rw [← h2]; exact esc_sub he fun c hc => (mem_squash _ _).1 (mem_dol _ _ _ hc)
  obtain ⟨r, h3, hn⟩ := pattern_v he2
  rw [← h2] at hn
  obtain ⟨r1, c, y2, rfl, hc⟩ := np_mid hd h3
  have h5 : decide (36 ∈ rstripC 36 (r1 ++ 36 :: c :: y2)) = true := by simp only [rs_mid r1 c y2 hc, decide_true]
  unfold ruleInit
  have e1 : ∀ (x : Bool) (s : St), (if x = true then ((Except.ok (!alw) : Except V Bool), s) else (.ok false, s)) = (.ok (x && !alw), s) := fun x s => by cases x <;> rfl
  cases h6 : (a ++ 36 :: w == []) && !alw
  all_goals
    simp only [↓bind_run, ↓joined, ↓ite_run, ↓raise_run, x_s, x_glob, x_setattr, x_bool, x_none, x_exc, x_truth, look, Option.getD_none, ri_eq, ri_sub1, ri_sub2, ri_norm, hn, ri_end, show cs "$" = [36] from rfl, show cs "*" = [42] from rfl, show cs "" = [] from rfl, i_set, ri_strip, ri_in, hasSub_one, h5, t_bool, pure_run, e1, h6, Bool.false_eq_true, ite_true, ite_false]
    exact ⟨_, rfl⟩

/-! ### The statements -/

/-- The four functions on texts. A path is a text as `RobotFileParser.read` makes it: it has no surrogates but U+DC80 to U+DCFF. -/
def RuleInitLaw (f : T → Bool → M1) : Prop := ∀ (t : T) (alw : Bool) (s : St), Esc t →
  (36 ∉ t → ∃ r s', NormP (squash t) r ∧ f t alw s = (.ok .none, s') ∧ Made s' r false (alw || t.isEmpty)) ∧
  (∀ a w, t = a ++ 36 :: w → 36 ∉ a → (∀ c ∈ w, c = 36 ∨ c = 42) → ∃ r s', NormP (squash a) r ∧ f t alw s = (.ok .none, s') ∧ Made s' r true alw) ∧
  (∀ a w, t = a ++ 36 :: w → 36 ∉ a → (∃ c ∈ w, c ≠ 36 ∧ c ≠ 42) → ∃ s', f t alw s = (.error (bad "ValueError" "$ not at the end of path"), s'))
theorem ruleInit_law : RuleInitLaw fun t alw => ruleInit Wri (.name "self", .str t, .bool alw) := by
  intro t alw s he
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have hx : Esc (squash t) := esc_sub he fun c hc => (mem_squash _ _).1 hc
    obtain ⟨r, hr, _⟩ := pattern_v hx
    have h36 : 36 ∉ squash t := fun h2 => h ((mem_squash _ _).1 h2)
    obtain ⟨s', h1, h2⟩ := init_ok t (squash t) r alw false s (by rw [dol_none _ h36]; simp) hx h36 hr
    exact ⟨r, s', hr, h1, h2⟩
  · rintro a w rfl h hw
    have h36 : 36 ∉ squash a := fun h2 => h ((mem_squash _ _).1 h2)
    have hx : Esc (squash a) := esc_sub he fun c hc => by have := (mem_squash _ _).1 hc; simp [this]
    obtain ⟨r, hr, _⟩ := pattern_v hx
    obtain ⟨s', h1, h2⟩ := init_ok (a ++ 36 :: w) (squash a) r alw true s (by rw [squash_app, dol_app _ _ h36, dol_all _ (fun c hc => hw c ((mem_squash _ _).1 hc))]; rfl) hx h36 hr
    exact ⟨r, s', hr, h1, by rwa [show (a ++ 36 :: w).isEmpty = false by cases a <;> rfl, Bool.or_false] at h2⟩
  · rintro a w rfl h hw
    exact init_bad a w alw s he h hw
end PyLean.CoreLibs.ValMod.Web
