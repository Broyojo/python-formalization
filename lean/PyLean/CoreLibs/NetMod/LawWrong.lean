import PyLean.CoreLibs.NetMod.HostLaw
import PyLean.CoreLibs.NetMod.AllowLaw
import PyLean.CoreLibs.NetMod.ExpiryLaw
import PyLean.CoreLibs.NetMod.CjWordsWrongDefs
import PyLean.CoreLibs.NetMod.CjCookieWrongDefs
import PyLean.CoreLibs.NetMod.CjJarWrongDefs
import PyLean.CoreLibs.NetMod.RpRulesWrongDefs

/-! Altered bodies for which the laws are false -/

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- A `domain_match` that does not know equal names: '' and '' -/
theorem hostLaw_w1_refuted : ¬∀ (A B : T), ∃ b, domainMatch_w3 (hW' id fun _ => false) ((.str A, .str B) : P Unit × P Unit) () = (.ok (.bool b), ()) ∧ (b = true ↔ Matches (fun _ => false) A B) := by
  intro h
  obtain ⟨b, h1, h2⟩ := h [] []
  have h3 : domainMatch_w3 (hW' id fun _ => false) ((.str [], .str []) : P Unit × P Unit) () = (.ok (.bool false), ()) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with h1; injection h1 with h1; injection h1 with h1; subst h1
  exact absurd (h2.2 (.inl rfl)) (by decide)
/-- A `reach` that does not know 'local': 'a.local' -/
theorem hostLaw_w2_refuted : ¬∀ (h : T), ∃ r, reach_w1 (hW' id fun _ => false) (.str h : P Unit) () = (.ok (.str r), ()) ∧ (∀ b, Reaches (fun _ => false) h b → r = dot :: b) := by
  intro h
  obtain ⟨r, h1, h2⟩ := h (cs "a.local")
  have h3 : reach_w1 (hW' id fun _ => false) (.str (cs "a.local") : P Unit) () = (.ok (.str (cs "a.local")), ()) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with h1; injection h1 with h1; injection h1 with h1; subst h1
  exact absurd (h2 (cs "local") ⟨⟨cs "a", by decide, by decide⟩, by decide, .inr rfl⟩) (by decide)
/-- An `allowance` that lets the last of equal rules decide -/
theorem allowanceLaw_w1_refuted : ¬AllowanceLawOf fun W n a => entryAllowance_w1 W n a := by
  intro h
  obtain ⟨b, s', h1, h2⟩ := h [(1, true), (1, false)] [] 3 (by decide)
  have h3 : entryAllowance_w1 (aW [(1, true), (1, false)]) 3 (.name "entry", .name "filename") [] = (.ok (.bool false), []) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with h1; injection h1 with h1; injection h1 with h1; subst h1
  exact absurd (h2.2 (.inr ⟨(1, true), by simp, by simp, rfl, by simp⟩)) (by decide)
/-- An `allowance` that lets a Disallow win over an equal Allow -/
theorem allowanceLaw_w2_refuted : ¬AllowanceLawOf fun W n a => entryAllowance_w3 W n a := by
  intro h
  obtain ⟨b, s', h1, h2⟩ := h [(1, false), (1, true)] [] 3 (by decide)
  have h3 : entryAllowance_w3 (aW [(1, false), (1, true)]) 3 (.name "entry", .name "filename") [] = (.ok (.bool false), []) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with h1; injection h1 with h1; injection h1 with h1; subst h1
  exact absurd (h2.2 (.inr ⟨(1, true), by simp, by simp, rfl, by simp⟩)) (by decide)
/-- An `is_expired` that is not expired at the very time -/
theorem expiredLaw_w1_refuted : ¬ExpiredLawOf fun W a => cookieIsExpired_w1 W a := by
  intro h
  have h1 := (h 0 ⟨[], [], [], some 0⟩ ⟨[], [], 0⟩).1 0
  have h3 : cookieIsExpired_w1 (eW 0) (.ref ⟨[], [], [], some 0⟩, some (.int 0)) ⟨[], [], 0⟩ = (.ok (.bool false), ⟨[], [], 0⟩) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with h1; injection h1 with h1; injection h1 with h1; exact absurd h1 (by decide)
/-- An `is_expired` that never expires with 0 -/
theorem expiredLaw_w2_refuted : ¬ExpiredLawOf fun W a => cookieIsExpired_w2 W a := by
  intro h
  have h1 := (h 0 ⟨[], [], [], some 0⟩ ⟨[], [], 0⟩).1 0
  have h3 : cookieIsExpired_w2 (eW 0) (.ref ⟨[], [], [], some 0⟩, some (.int 0)) ⟨[], [], 0⟩ = (.ok (.bool false), ⟨[], [], 0⟩) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with h1; injection h1 with h1; injection h1 with h1; exact absurd h1 (by decide)
/-- A `clear_expired_cookies` that does not take the lock, and so cannot release it -/
theorem clearLaw_w1_refuted : ¬ClearLawOf fun W n a => jarClearExpired_w3 W n a := by
  intro h
  have h1 := h 0 ⟨[], [], 0⟩ 1 (by decide) (by decide)
  have h3 : jarClearExpired_w3 (jW 0) 1 (.name "jar") ⟨[], [], 0⟩ = (.error (.exc "RuntimeError" []), ⟨[], [], 0⟩) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with h1; cases h1
/-- A `clear_expired_cookies` that takes out nothing -/
theorem clearLaw_w2_refuted : ¬ClearLawOf fun _ _ _ => (pure .none) := by
  intro h
  have h1 := h 0 ⟨[⟨[], [], [], some 0⟩], [], 0⟩ 2 (by decide) (by decide)
  have h3 : (pure .none : M JSt (P Ck) (P Ck)) ⟨[⟨[], [], [], some 0⟩], [], 0⟩ = (.ok .none, ⟨[⟨[], [], [], some 0⟩], [], 0⟩) := rfl
  replace h1 := h3.symm.trans h1; injection h1 with _ h1; injection h1 with h1; exact absurd h1 (by decide)
end PyLean.CoreLibs.NetMod
