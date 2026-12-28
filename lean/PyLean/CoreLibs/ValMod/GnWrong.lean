import PyLean.CoreLibs.ValMod.GnText

/-! What the statements of GnVal and GnText speak of is there once, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Gn

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
open Hd (joinT)
open Hl (Ends cut)

theorem under_one {t n : T} (h : Under t n) : n = under t := by
  apply List.ext_getElem?; intro i
  cases hi : t[i]? with
  | none => rw [List.getElem?_eq_none_iff] at hi; rw [List.getElem?_eq_none_iff.2 (by have := h.1; omega), List.getElem?_eq_none_iff.2 (by simpa [under] using hi)]
  | some c => rw [h.2 i c hi, (under_ok t).2 i c hi]
/-- goes by the main type only -/
def ds_w1 (m : Mg.Msg) : Except V T := match Mg.mainF m with | .ok (.str a) => if under a ∈ handlers then .ok (cs "_handle_" ++ under a) else .ok (cs "_writeBody") | _ => dispatchF m
/-- does not write `_` for `-` -/
def ds_w2 (m : Mg.Msg) : Except V T := match Mg.mainF m, Mg.subF m with | .ok (.str a), .ok (.str b) => if a ++ cs "_" ++ b ∈ handlers then .ok (cs "_handle_" ++ a ++ cs "_" ++ b) else if a ∈ handlers then .ok (cs "_handle_" ++ a) else .ok (cs "_writeBody") | _, _ => dispatchF m
/-- goes to `_writeBody` if the full type has no method -/
def ds_w3 (m : Mg.Msg) : Except V T := match Mg.mainF m, Mg.subF m with | .ok (.str a), .ok (.str b) => if under (a ++ cs "_" ++ b) ∈ handlers then dispatchF m else .ok (cs "_writeBody") | _, _ => dispatchF m
def okT : Except V T → T | .ok t => t | _ => []
def strO : Except V V → Option T | .ok (.str t) => some t | _ => none
theorem strO_is {r : Except V V} {t : T} (h : strO r = some t) : r = .ok (.str t) := by
  unfold strO at h; split at h
  · injection h with h; rw [h]
  · cases h
theorem ds_no (f : Mg.Msg → Except V T) (d a b : T) (h1 : strO (Mg.mainF ⟨[], d⟩) = some a) (h2 : strO (Mg.subF ⟨[], d⟩) = some b)
    (h : okT (f ⟨[], d⟩) ≠ if under (a ++ cs "_" ++ b) ∈ handlers then cs "_handle_" ++ under (a ++ cs "_" ++ b) else if under a ∈ handlers then cs "_handle_" ++ under a else cs "_writeBody") : ¬DispatchLaw f := by
  intro hf
  obtain ⟨s, g, e1, e2, e3, e4, e5⟩ := (hf ⟨[], d⟩).1 a b (strO_is h1) (strO_is h2)
  rw [← under_one e1, ← under_one e2] at h
  by_cases i : s ∈ handlers
  · rw [e3 i, if_pos i] at h; exact h rfl
  · by_cases j : g ∈ handlers
    · rw [e4 i j, if_neg i, if_pos j] at h; exact h rfl
    · rw [e5 i j, if_neg i, if_neg j] at h; exact h rfl
theorem ds_w1_no : ¬DispatchLaw ds_w1 := ds_no _ (cs "multipart/signed") (cs "multipart") (cs "signed") (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ds_w2_no : ¬DispatchLaw ds_w2 := ds_no _ (cs "message/delivery-status") (cs "message") (cs "delivery-status") (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem ds_w3_no : ¬DispatchLaw ds_w3 := ds_no _ (cs "multipart/mixed") (cs "multipart") (cs "mixed") (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### Headers -/

theorem good_or {p : Pol} {t : T} {x : V} (h : Good p t) (h' : Refused p t x) : False := by
  obtain ⟨r, h1, h2⟩ := h h'.1
  rcases h'.2 with ⟨h3, _⟩ | ⟨⟨q, h3, h4⟩, _⟩
  · exact h3 ⟨r, h1⟩
  · rw [h1] at h3; rw [List.append_cancel_right h3] at h2; exact h2 h4
theorem refused_one {p : Pol} {t : T} {x y : V} (h : Refused p t x) (h' : Refused p t y) : x = y := by
  rcases h.2 with ⟨h1, h2⟩ | ⟨⟨r, h1, _⟩, h2⟩ <;> rcases h'.2 with ⟨h3, h4⟩ | ⟨⟨q, h3, _⟩, h4⟩
  · rw [h2, h4]
  · exact absurd ⟨q, h3⟩ h1
  · exact absurd ⟨r, h1⟩ h3
  · rw [h2, h4]
theorem wrote_one {p : Pol} {hs : List (T × T)} {o o' : T} {x x' : Option V} (h : Wrote p hs o x) (h' : Wrote p hs o' x') : o = o' ∧ x = x' := by
  induction h generalizing o' x' with
  | «end» => cases h'; exact ⟨rfl, rfl⟩
  | next h r t o x h1 h2 h3 ih => cases h' with
    | next _ _ t' _ _ g1 g2 g3 => rw [h1] at g1; injection g1 with g1; subst g1; obtain ⟨rfl, rfl⟩ := ih g3; exact ⟨rfl, rfl⟩
    | fail _ _ e g1 => rw [h1] at g1; cases g1
    | refuse _ _ t' y g1 g2 => rw [h1] at g1; injection g1 with g1; subst g1; exact (good_or h2 g2).elim
  | fail h r e h1 => cases h' with
    | next _ _ t' _ _ g1 g2 g3 => rw [h1] at g1; cases g1
    | fail _ _ e g1 => rw [h1] at g1; injection g1 with g1; subst g1; exact ⟨rfl, rfl⟩
    | refuse _ _ t' y g1 g2 => rw [h1] at g1; cases g1
  | refuse h r t x h1 h2 => cases h' with
    | next _ _ t' _ _ g1 g2 g3 => rw [h1] at g1; injection g1 with g1; subst g1; exact (good_or g2 h2).elim
    | fail _ _ e g1 => rw [h1] at g1; cases g1
    | refuse _ _ t' y g1 g2 => rw [h1] at g1; injection g1 with g1; subst g1; rw [refused_one h2 g2]; exact ⟨rfl, rfl⟩
/-- does not write the empty line -/
def hw_w1 (p : Pol) (hs : List (T × T)) : Except V Unit × T := let r := headF p hs; (r.1, r.2.take (r.2.length - p.nl.length))
/-- does not look at the folded text -/
def hw_w2 (p : Pol) (hs : List (T × T)) : Except V Unit × T := headF { p with verify := false } hs
/-- writes a header before it is refused -/
def hw_w3 (p : Pol) : List (T × T) → Except V Unit × T
  | [] => (.ok (), p.nl)
  | h :: r => match p.fold h.1 h.2 with
    | .error e => (.error e, [])
    | .ok t => if p.verify = true ∧ search (t.take (t.length - p.nl.length)) = true then (.error .none, t) else ((hw_w3 p r).1, t ++ (hw_w3 p r).2)
/-- takes every line end in a header for one that ends it, also one before a blank -/
def hw_w4 (p : Pol) (hs : List (T × T)) : Except V Unit × T := if hs.any (fun h => h.2.contains 10) then (.error .none, []) else headF p hs
def pol0 : Pol := ⟨fun h v => .ok (h ++ cs ": " ++ v ++ [10]), [10], true, false⟩
theorem hw_no (f : Pol → List (T × T) → Except V Unit × T) (hs : List (T × T)) (h : (f pol0 hs).2 ≠ (headF pol0 hs).2) : ¬HeadersLaw f := by
  intro hf
  obtain ⟨x, h1, _⟩ := hf pol0 hs (by decide)
  obtain ⟨y, h2, _⟩ := headersLaw_proven pol0 hs (by decide)
  exact h (wrote_one h1 h2).1
theorem hw_w1_no : ¬HeadersLaw hw_w1 := hw_no _ [(cs "A", cs "b")] (by decide +kernel)
theorem hw_w2_no : ¬HeadersLaw hw_w2 := hw_no _ [(cs "A", cs "b\nc")] (by decide +kernel)
theorem hw_w3_no : ¬HeadersLaw hw_w3 := hw_no _ [(cs "A", cs "b\nc")] (by decide +kernel)
theorem hw_w4_no : ¬HeadersLaw hw_w4 := hw_no _ [(cs "A", cs "b\n c")] (by decide +kernel)

/-! ### Texts -/

theorem quoted_one {t u : T} (h : Quoted t u) : u = fcre true t := by
  obtain ⟨l, l', rfl, rfl, h1, h2, rfl⟩ := h; exact (fcre_joined l h1 h2).symm
def wantT (p : Par) (u : T) : T := (Wo.joinT p.w.nl (cut (if p.mangle = true then fcre true u else u))).map p.w.low
theorem written_one {p : Par} {u : T} {r : Except V Unit × Tx} (h : Written p u r) (hk : ∀ c ∈ (if p.mangle = true then fcre true u else u), p.w.ok c = true) : r.2.out = wantT p u := by
  obtain ⟨v, o, x, h1, h2, _, h4⟩ := h
  have hv : v = if p.mangle = true then fcre true u else u := by
    cases hm : p.mangle <;> rw [hm] at h1 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h1 ⊢
    · exact h1
    · exact quoted_one h1
  rw [← hv] at hk
  unfold wantT; rw [← hv, h4]
  rcases h2 with ⟨_, _, w, h5, h6⟩ | ⟨a, l, b, w, rfl, _, _, ⟨c, hc, h7⟩, _⟩
  · rw [h6, show w = Wo.joinT p.w.nl (cut v) from Hl.ends_one (Hl.cut_ends p.w.nl v) h5]
  · rw [hk c (by simp [hc])] at h7; cases h7
/-- never writes the `>` -/
def tx_w1 (p : Par) (v : V) : Except V Unit × Tx := textF { p with mangle := false } v
/-- looks at the start of the text only -/
def tx_w2 (p : Par) (v : V) : Except V Unit × Tx := match v with | .str t => textF { p with mangle := false } (.str (if p.mangle = true ∧ fromS.isPrefixOf t = true then 62 :: t else t)) | v => textF p v
/-- writes the line ends as they are -/
def tx_w3 (p : Par) (v : V) : Except V Unit × Tx := match v with | .str t => (.ok (), ⟨if p.mangle = true then fcre true t else t, v, none, .none⟩) | v => textF p v
/-- goes to the method of the Generator for the texts with bytes too -/
def tx_w4 (p : Par) (v : V) : Except V Unit × Tx := textF { p with seven := true } v
def par0 : Par := ⟨⟨[13, 10], false⟩, true, false, .none, fun _ _ => .error .none⟩
def par1 : Par := ⟨⟨[10], true⟩, false, false, .none, fun _ _ => .error .none⟩
theorem tx_no (f : Par → V → Except V Unit × Tx) (t : T) (hs : sur t = false) (h : (f par0 (.str t)).2.out ≠ wantT par0 t) : ¬TextLaw f := by
  intro hf
  exact h (written_one (((hf par0 (by decide)).2.2 t).1 hs).1 fun c _ => rfl)
theorem tx_w1_no : ¬TextLaw tx_w1 := tx_no _ (cs "From a") (by decide +kernel) (by decide +kernel)
theorem tx_w2_no : ¬TextLaw tx_w2 := tx_no _ (cs "a\nFrom b") (by decide +kernel) (by decide +kernel)
theorem tx_w3_no : ¬TextLaw tx_w3 := tx_no _ (cs "a\nb") (by decide +kernel) (by decide +kernel)
theorem tx_w4_no : ¬TextLaw tx_w4 := by
  intro hf
  have := written_one ((((hf par1 (by decide)).2.2 [0xDC80]).2.1 (by decide +kernel) rfl rfl).1) (by decide +kernel)
  exact absurd this (by decide +kernel)
def GeneratorValues : Prop := DispatchLaw dispatchF ∧ HeadersLaw headF ∧ LinesLaw linesF ∧ TextLaw textF
theorem generatorValues_proven : GeneratorValues := ⟨dispatchLaw_proven, headersLaw_proven, linesLaw_proven, textLaw_proven⟩
end PyLean.CoreLibs.ValMod.Gn
