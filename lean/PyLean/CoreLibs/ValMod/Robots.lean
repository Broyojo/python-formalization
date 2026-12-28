import PyLean.CoreLibs.ValMod.Web2
import PyLean.CoreLibs.ValMod.Escapes

/-!
Paths and patterns of robots.txt on actual values: normalize, normalize_uri, normalize_pattern, translate_pattern, RuleLine.__init__ and merge_entries, Lib/urllib/robotparser.py:232-251, 330-363
-/

namespace PyLean.CoreLibs.ValMod.Web

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.EmailMod (overE)
open Sm (Law law_of law_no law_gives ofE)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-! ### normalize -/

/-- `unquote(t, errors=h)` and `quote(t, errors=h)` of the project's model of urllib.parse. A text that `quote` cannot encode is outside of what is stated. -/
def nmT (n : String) (a : List V) : Option M1 := match n, a with
  | "urllib.parse.unquote(_, errors=_)", [.str t, .str h] => some (if h = cs "surrogateescape" then (match TextLibs.Url.unquote (.str t) none (some .surrogateescape) with | .ok u => pure (.str u) | .error _ => unmodelled) else unmodelled)
  | "urllib.parse.quote(_, errors=_)", [.str t, .str h] => some (if h = cs "surrogateescape" then (match TextLibs.Url.quote (.str t) (.str [47]) none (some .surrogateescape) with | .ok u => pure (.str u) | .error _ => unmodelled) else unmodelled)
  | _, _ => none
table nmT
abbrev Wnm : World St V := vX nmT cmps
theorem normalize_v (s : St) {t : T} (h : Esc t) : rpNormalize Wnm (.str t) s = (.ok (.str (pctWrite (pctRead [] t))), s) := by
  obtain ⟨u, h1, h2, h3⟩ := unquote_esc _ t (Nat.le_refl _) h
  unfold rpNormalize
  run2 [h1, quote_esc h2]
  rw [← h3, wr_bytes]

/-! ### `re.sub('[^S]+', f, t)` -/

/-- The text cut into the characters of `S` and the longest runs of other characters -/
def segs (S : T) : T → List (Nat ⊕ T)
  | [] => []
  | c :: r => if c ∈ S then .inl c :: segs S r else match segs S r with | .inr w :: l => .inr (c :: w) :: l | l => .inr [c] :: l
def unseg : Nat ⊕ T → T | .inl c => [c] | .inr w => w
/-- Each run of characters that are not in `S` gives way to what `f` says of it. -/
def subRuns (f : T → M St V T) : List (Nat ⊕ T) → M St V T
  | [] => pure []
  | .inl c :: l => do let r ← subRuns f l; return c :: r
  | .inr w :: l => do let x ← f w; let r ← subRuns f l; return x ++ r
/-- No run is empty or has a character of `S`, and a run is followed by such a character. -/
inductive Alt (S : T) : List (Nat ⊕ T) → Prop
  | nil : Alt S []
  | sep (c l) (h : c ∈ S) (hl : Alt S l) : Alt S (.inl c :: l)
  | last (w) (h : ∀ c ∈ w, c ∉ S) : Alt S [.inr w]
  | run (w c l) (h : ∀ c ∈ w, c ∉ S) (hl : Alt S (.inl c :: l)) : Alt S (.inr w :: .inl c :: l)
theorem segs_alt (S t : T) : Alt S (segs S t) ∧ (segs S t).flatMap unseg = t := by
  induction t with
  | nil => exact ⟨.nil, rfl⟩
  | cons c r ih =>
    unfold segs
    by_cases h : c ∈ S
    · rw [ite_eq_left h]; exact ⟨.sep c _ h ih.1, by rw [List.flatMap_cons, ih.2]; rfl⟩
    · rw [ite_eq_right h]
      generalize segs S r = l at ih
      obtain ⟨h1, h2⟩ := ih
      cases h1 with
      | nil => exact ⟨.last _ (by simpa using h), by rw [← h2]; rfl⟩
      | sep d l hd hl => exact ⟨.run _ d l (by simpa using h) (.sep d l hd hl), by rw [← h2]; rfl⟩
      | last w hw => exact ⟨.last _ (by intro d hd; rcases List.mem_cons.1 hd with rfl | hd; exacts [h, hw d hd]), by rw [← h2]; rfl⟩
      | run w d l hw hl => exact ⟨.run _ d l (by intro d hd; rcases List.mem_cons.1 hd with rfl | hd; exacts [h, hw d hd]) hl, by rw [← h2]; rfl⟩
theorem subRuns_rd {S : T} (hS : Seps S) (f : T → M St V T) (hf : ∀ w, Esc w → ∀ s, f w s = (.ok (pctWrite (pctRead [] w)), s)) :
    ∀ l, Alt S l → Esc (l.flatMap unseg) → ∀ s, subRuns f l s = (.ok (pctWrite (pctRead S (l.flatMap unseg))), s) := by
  have h37 : 37 ∉ S := fun h => (hS 37 h).2.2.1 rfl
  intro l hl
  induction hl with
  | nil => intro _ s; rfl
  | sep c l h hl ih =>
    intro he s
    rw [List.flatMap_cons] at he ⊢
    unfold subRuns
    rw [bind_run, ih (esc_app he).2 s, show unseg (.inl c) = [c] from rfl, List.singleton_append, rd_other S c _ (hS c h).2.2.1, ite_eq_left h]
    rfl
  | last w h =>
    intro he s
    rw [show [(.inr w : Nat ⊕ T)].flatMap unseg = w by simp [unseg]] at he ⊢
    unfold subRuns
    rw [bind_run, hf w he, rd_nosep S h37 _ w (Nat.le_refl _) h]
    simp [subRuns, bind_run, pure_run]
  | run w c l h hl ih =>
    intro he s
    rw [List.flatMap_cons] at he ⊢
    have hc : c ∈ S := by cases hl; assumption
    unfold subRuns
    rw [bind_run, hf w (esc_app he).1]
    dsimp only
    rw [bind_run, ih (esc_app he).2 s, show unseg (.inr w) = w from rfl, rd_append S h37 _ (fun d hd => by simp only [List.flatMap_cons, unseg, List.singleton_append, List.head?_cons, Option.some.injEq] at hd; rw [← hd]; exact (hS c hc).2.1) _ w (Nat.le_refl _), wr_app, rd_nosep S h37 _ w (Nat.le_refl _) h]
    rfl

/-! ### normalize_uri and normalize_pattern -/

/-- `t.partition(c)` for one character -/
def partT (c : Nat) (t : T) : V := if c ∈ t then .tup [.str (t.takeWhile (· != c)), .str [c], .str ((t.dropWhile (· != c)).drop 1)] else .tup [.str t, .str [], .str []]
/-- The class of characters that a pattern `[^...]+` leaves out -/
def outOf (p : T) : Option T := if p = cs "[^=&]+" then some (cs "=&") else if p = cs "[^*$]+" then some (cs "*$") else if p = cs "[^=&*$]+" then some (cs "=&*$") else none
def callNorm (w : T) : M St V T := do match (← rpNormalize Wnm (.str w)) with | .str t => pure t | _ => unmodelled
def nuT (n : String) (a : List V) : Option M1 := match n, a with
  | "_.partition(_)", [.str t, .str [c]] => some (pure (partT c t))
  | "normalize(_)", [t] => some (rpNormalize Wnm t)
  | "re.sub(_, _, _)", [.str p, .clo "lambda m: normalize(m[0])" [], .str t] => (outOf p).map fun S => do return .str (← subRuns callNorm (segs S t))
  | _, _ => none
table nuT
abbrev Wnu : World St V := vX (also nuT txt) cmps
theorem sub_v {S : T} (hS : Seps S) {t : T} (h : Esc t) (s : St) : subRuns callNorm (segs S t) s = (.ok (pctWrite (pctRead S t)), s) := by
  have h1 := segs_alt S t
  have := subRuns_rd hS callNorm (fun w hw s => by unfold callNorm; rw [bind_run, normalize_v s hw]; rfl) _ h1.1 (by rw [h1.2]; exact h) s
  rwa [h1.2] at this
theorem seps1 : Seps (cs "=&") := by unfold Seps; decide
theorem seps2 : Seps (cs "*$") := by unfold Seps; decide
theorem seps3 : Seps (cs "=&*$") := by unfold Seps; decide
theorem seps0 : Seps [] := by unfold Seps; simp
theorem out1 : outOf (cs "[^=&]+") = some (cs "=&") := by decide
theorem out2 : outOf (cs "[^*$]+") = some (cs "*$") := by decide
theorem out3 : outOf (cs "[^=&*$]+") = some (cs "=&*$") := by decide
theorem part_no {c : Nat} {t : T} (h : c ∉ t) : partT c t = .tup [.str t, .str [], .str []] := by unfold partT; rw [ite_eq_right h]
theorem part_yes {c : Nat} {t q : T} (h : c ∉ t) : partT c (t ++ c :: q) = .tup [.str t, .str [c], .str q] := by
  unfold partT
  have h1 : ∀ x ∈ t, (x != c) = true := fun x hx => by simp only [bne_iff_ne]; rintro rfl; exact h hx
  rw [ite_eq_left (by simp), List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1]
  simp
/-- The text before the first `?` is read without separators, or with those of `S`; the text after it with those of `Q`. -/
def Normal (S Q : T) (t : T) (r : T) : Prop := (63 ∉ t ∧ r = pctWrite (pctRead S t)) ∨ ∃ p q, t = p ++ 63 :: q ∧ 63 ∉ p ∧ r = pctWrite (pctRead S p) ++ 63 :: pctWrite (pctRead Q q)
theorem cut_first (c : Nat) (t : T) : c ∉ t ∨ ∃ p q, t = p ++ c :: q ∧ c ∉ p := by
  induction t with
  | nil => simp
  | cons a t ih =>
    by_cases h : a = c
    · subst h; exact .inr ⟨[], t, rfl, by simp⟩
    · rcases ih with h1 | ⟨p, q, rfl, h1⟩
      · exact .inl (by simp [Ne.symm h, h1])
      · exact .inr ⟨a :: p, q, rfl, by simp [Ne.symm h, h1]⟩
theorem uri_v {t : T} (h : Esc t) : ∃ r, Normal [] (cs "=&") t r ∧ ∀ s, rpNormalizeUri Wnu (.str t) s = (.ok (.str r), s) := by
  rcases cut_first 63 t with h1 | ⟨p, q, rfl, h1⟩
  · refine ⟨_, .inl ⟨h1, rfl⟩, fun s => ?_⟩
    unfold rpNormalizeUri
    run2 [show cs "?" = [63] from rfl, part_no h1, normalize_v _ h, List.isEmpty_nil, Bool.not_true]
  · refine ⟨_, .inr ⟨p, q, rfl, h1, rfl⟩, fun s => ?_⟩
    have hq : Esc q := fun c hc => h c (by simp [hc])
    unfold rpNormalizeUri
    run2 [show cs "?" = [63] from rfl, part_yes h1, normalize_v _ (esc_app h).1, List.isEmpty_cons, Bool.not_false, out1, Option.map_some, sub_v seps1 hq, List.singleton_append]
theorem pattern_v {t : T} (h : Esc t) : ∃ r, Normal (cs "*$") (cs "=&*$") t r ∧ ∀ s, rpNormalizePattern Wnu (.str t) s = (.ok (.str r), s) := by
  rcases cut_first 63 t with h1 | ⟨p, q, rfl, h1⟩
  · refine ⟨_, .inl ⟨h1, rfl⟩, fun s => ?_⟩
    unfold rpNormalizePattern
    run2 [show cs "?" = [63] from rfl, part_no h1, out2, Option.map_some, sub_v seps2 h, List.isEmpty_nil, Bool.not_true]
  · refine ⟨_, .inr ⟨p, q, rfl, h1, rfl⟩, fun s => ?_⟩
    have hq : Esc q := fun c hc => h c (by simp [hc])
    unfold rpNormalizePattern
    run2 [show cs "?" = [63] from rfl, part_yes h1, out2, out3, Option.map_some, sub_v seps2 (esc_app h).1, List.isEmpty_cons, Bool.not_false, sub_v seps3 hq, List.singleton_append]
theorem normal_unique {S Q t r r' : T} (h : Normal S Q t r) (h' : Normal S Q t r') : r = r' := by
  rcases h with ⟨h1, rfl⟩ | ⟨p, q, rfl, h1, rfl⟩ <;> rcases h' with ⟨h2, rfl⟩ | ⟨p', q', h3, h2, rfl⟩
  · rfl
  · subst h3; exact absurd (by simp) h1
  · exact absurd (by simp) h2
  · have key : ∀ (p p' q q' : T), 63 ∉ p → 63 ∉ p' → p ++ 63 :: q = p' ++ 63 :: q' → p = p' ∧ q = q' := by
      intro p
      induction p with
      | nil => intro p' q q' _ h2 h3; cases p' with
        | nil => simpa using h3
        | cons a p' => simp at h3; exact absurd (by simp [h3.1]) h2
      | cons a p ih => intro p' q q' h1 h2 h3; cases p' with
        | nil => simp at h3; exact absurd (by simp [h3.1]) h1
        | cons b p' =>
          simp only [List.cons_append, List.cons.injEq] at h3
          obtain ⟨h4, h5⟩ := ih p' q q' (by simp at h1; exact h1.2) (by simp at h2; exact h2.2) h3.2
          exact ⟨by rw [h3.1, h4], h5⟩
    obtain ⟨rfl, rfl⟩ := key _ _ _ _ h1 h2 h3; rfl
end PyLean.CoreLibs.ValMod.Web
