import PyLean.CoreLibs.ValMod.UqRedir

/-! # Wrong bodies for `UqRedir.lean`, each refuted on actual values; the closed statements -/

namespace PyLean.CoreLibs.ValMod.Uq.RedirWrong

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open PyLean.CoreLibs.ValMod.Uq

/-! `http_error_302` -/
abbrev HrF := Up → Rr → Int → T → Option T → Option T → Except V Rd
/-- URI before Location. -/
def hrUri : HrF := fun P r c m l u => http302 P r c m u l
/-- No ftp. -/
def hrFtp : HrF := fun P r c m l u => match (if l.isSome then l else u) with
  | some v => match P.urlparse v with
    | .ok (s, _) => if s = cs "ftp" then .ok (.httpError v m) else http302 P r c m l u
    | .error e => .error e
  | none => .ok .nothing
/-- The empty path of a host stays empty. -/
def hrPath : HrF := fun P r c m l u => match (if l.isSome then l else u) with
  | some v => match P.urlparse v with
    | .ok x => http302 { P with urlunparse := fun _ => P.urlunparse x } r c m l u
    | .error e => .error e
  | none => .ok .nothing
/-- A percent sign is quoted again. -/
def hrPercent : HrF := fun P r c m l u => http302 { P with urljoin := fun b u => P.urljoin b (u.flatMap fun c => if c = 37 then cs "%25" else [c]) } r c m l u
/-- One visit too many. -/
def hrLoop : HrF := fun P r c m l u => http302 P { r with redirects := r.redirects.map (·.map fun p => (p.1, p.2 - 1)) } c m l u

def errOf {A : Type} : Except V A → Option V | .error e => some e | .ok _ => none
def okR : Except V Rd → Option Rd := Except.toOption
/-- The joined URL is shown by an error. -/
def P1 (s n p : T) : Up := ⟨fun v => if v = [98] then .error (.str v) else .ok (s, n, p, [], [], []), fun x => x.2.2.1, fun _ u => .error (.str u), id⟩
def r1 (d : Option (List (T × Nat))) : Rr := ⟨[], cs "GET", [], d⟩
theorem hr_no (F : HrF) (s n p : T) (hs : s = cs "http" ∨ s = cs "https" ∨ s = cs "ftp" ∨ s = []) (w : T) (hw : w = if n ≠ [] ∧ p = [] then [47] else p) (h2 : ∀ c ∈ w, c < 256)
    (hd : ∀ x, F (P1 s n p) (r1 none) 301 [] (some [97]) none = .error (.str x) → x ≠ w.flatMap sent) : ¬Http302Spec F := fun hF => by
  obtain ⟨U, ⟨s', n', p', a, q, f, h3, h4⟩, h5, _⟩ := (((hF (P1 s n p) (r1 none) 301 [] (some [97]) none).2 [97] (.inl rfl)).2 s (n, p, [], [], []) rfl).2 hs
  have h3 : (s, n, p, ([] : T), ([] : T), ([] : T)) = (s', n', p', a, q, f) := by injection h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h3
  have := (h4 w (fun h => by rw [hw, if_pos h]) (fun h => by rw [hw, if_neg]; rintro ⟨a, b⟩; rcases h with h | h; exact a h; exact h b)).1 h2
  exact hd _ (h5 _ this) rfl
theorem not_hrUri : ¬Http302Spec hrUri := fun hF => by
  have := ((hF (P1 [] [] []) (r1 none) 301 [] (some [98]) (some [97])).2 [98] (.inl rfl)).1 _ rfl
  exact absurd (congrArg (fun x => (errOf x).map fun v => match v with | .str t => t | _ => []) this) (by decide +kernel)
theorem not_hrFtp : ¬Http302Spec hrFtp := hr_no _ (cs "ftp") [] [97] (by simp) [97] rfl (by decide) (by intro x h; cases h)
theorem not_hrPath : ¬Http302Spec hrPath := hr_no _ [] [104] [] (by simp) [47] rfl (by decide) (by
  intro x h; have : Except.error (V.str []) = (Except.error (V.str x) : Except V Rd) := h
  injection this with h; injection h with h; subst h; decide +kernel)
theorem not_hrPercent : ¬Http302Spec hrPercent := hr_no _ [] [] [37] (by simp) [37] rfl (by decide) (by
  intro x h; have : Except.error (V.str (cs "%25")) = (Except.error (V.str x) : Except V Rd) := h
  injection this with h; injection h with h; subst h; decide +kernel)
def P2 : Up := ⟨fun _ => .ok ([], [], [], [], [], []), fun _ => [], fun _ _ => .ok [117], id⟩
theorem not_hrLoop : ¬Http302Spec hrLoop := fun hF => by
  obtain ⟨U, ⟨s', n', p', a, q, f, _, h4⟩, _, h6⟩ := (((hF P2 (r1 (some [([117], 4)])) 301 [] (some [97]) none).2 [97] (.inl rfl)).2 [] ([], [], [], [], []) rfl).2 (by simp)
  have hU := (h4 (if n' ≠ [] ∧ p' = [] then [47] else p') (fun h => by rw [if_pos h]) (fun h => by rw [if_neg]; rintro ⟨a, b⟩; rcases h with h | h; exact a h; exact h b)).1 (by simp [P2])
  have := ((h6 [117] hU).2 [117] (cs "GET") [] rfl).1 (.inl ⟨4, rfl, by decide⟩)
  exact absurd (congrArg okR this) (by decide +kernel)

/-! `_parse_realm` -/
abbrev PrF := (T → List T) → T → List (T × Option T) × Nat × Bool
/-- Only the first challenge. -/
def prFirst : PrF := fun ws h => let r := parseRealm ws h; (r.1.take 1, r.2.1, r.2.2)
/-- A comma inside a value without quotes ends it. -/
def prComma : PrF := fun ws h => let r := parseRealm ws h; (r.1.map fun p => (p.1, p.2.map fun v => v.takeWhile (· ≠ 44)), r.2)
/-- The scheme of a header without a realm is left out. -/
def prNone : PrF := fun ws h => let r := parseRealm ws h; if r.1.all fun p => p.2.isNone then ([], 0, false) else r
/-- `realm=` only in small letters. -/
def prCase : PrF := fun ws h => parseRealm ws (h.map fun c => if 65 ≤ c ∧ c ≤ 90 then 120 else c)
/-- No warning. -/
def prWarn : PrF := fun ws h => let r := parseRealm ws h; (r.1, 0, r.2.2)
theorem pr_no (F : PrF) (ws : T → List T) (h : T) (hd : F ws h ≠ parseRealm ws h) : ¬ParseRealmSpec F := fun hF => by
  obtain ⟨⟨l, hl⟩, h1⟩ := hF ws h
  have h1 := h1 l hl; have h2 := (parseRealm_spec ws h).2 l hl
  apply hd
  by_cases e : l = []
  · by_cases e2 : h = []
    · rw [(h1.2 e).1 e2, (h2.2 e).1 e2]
    · cases e3 : ws h with
      | nil => rw [((h1.2 e).2 e2).2 e3, ((h2.2 e).2 e2).2 e3]
      | cons w r => rw [((h1.2 e).2 e2).1 w r e3, ((h2.2 e).2 e2).1 w r e3]
  · rw [h1.1 e, h2.1 e]
theorem not_prFirst : ¬ParseRealmSpec prFirst := pr_no _ (fun _ => []) (cs "a realm=\"b\",c realm=\"d\"") (by decide +kernel)
theorem not_prComma : ¬ParseRealmSpec prComma := pr_no _ (fun _ => []) (cs "a realm=b,c") (by decide +kernel)
theorem not_prNone : ¬ParseRealmSpec prNone := pr_no _ (fun _ => [cs "a"]) (cs "a") (by decide +kernel)
theorem not_prCase : ¬ParseRealmSpec prCase := pr_no _ (fun _ => []) (cs "a REALM='b'") (by decide +kernel)
theorem not_prWarn : ¬ParseRealmSpec prWarn := pr_no _ (fun _ => []) (cs "a realm=b") (by decide +kernel)

end PyLean.CoreLibs.ValMod.Uq.RedirWrong

namespace PyLean.CoreLibs.ValMod.Uq

def Http302Values : Prop := Http302Spec http302
theorem http302Values : Http302Values := http302_spec
def ParseRealmValues : Prop := ParseRealmSpec parseRealm
theorem parseRealmValues : ParseRealmValues := parseRealm_spec

end PyLean.CoreLibs.ValMod.Uq
