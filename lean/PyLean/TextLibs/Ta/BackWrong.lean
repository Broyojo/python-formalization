import PyLean.TextLibs.Ta.HeadWrong

/-!
Wrong functions for reading a header, and the law of the way back for a name whose first part is empty, which is false.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 20000
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-! ### `_frombuf` -/

/-- The block of a dictionary -/
def blockOf (i : Info) : Block := match createHeader W0 i 0 L1 strictT with
  | .ok b => ⟨field b 0 100, field b 100 108, field b 108 116, field b 116 124, field b 124 136, field b 136 148, field b 148 156, field b 156 157, field b 157 257, field b 257 265, field b 265 297, field b 297 329, field b 329 337, field b 337 345, field b 345 500, field b 500 512⟩
  | .error _ => ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩
/-- An old directory `d/` with a prefix `p` -/
def iOld : Info := { i0 with name := some (cs "d/"), type := some (some [0]), prefix_ := some (cs "p"), uname := some (some (cs "u")) }
def kOld : Block := blockOf iOld
def sumOf (k : Block) : Int := match nti k.ck with | .ok n => n | _ => 0
theorem old_ok : kOld.Ok := by unfold Block.Ok; decide +kernel
theorem sums {k : Block} {s : Int × Int} (h : calcChksums k.bytes = .ok s) : calcChksums k.bytes = .ok (s.1, s.2) := h
theorem old_read {f : Txt → B → T → T → Bool → Py TF} (H : FrombufSpec f) (dc : Bool) : f W0 kOld.bytes L1 strictT dc = .ok (readBack dc (cs "d/") (cs "p") 420 0 0 0 0 [0] [] (cs "u") [] 0 0 (sumOf kOld)) :=
  (((H W0 L1 strictT dc).2.2.2 kOld old_ok (by decide +kernel)).2 (sumOf kOld) (cs "d/") 420 0 0 0 0 [] (cs "u") [] 0 0 (cs "p") (sumOf kOld) (sumOf kOld) (by decide +kernel) (by decide +kernel) (.inl rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 (by cases dc <;> decide +kernel)
/-- The checksum field of zeros -/
def kBad : Block := { kOld with ck := List.replicate 8 48 }
def edit (g : TF → TF) (f : Txt → B → T → T → Bool → Py TF) : Txt → B → T → T → Bool → Py TF := fun W b e r dc => (f W b e r dc).map g
theorem frombuf'_wrong : (¬FrombufSpec (F := Nat) fun W b e r _ => frombuf' W b e r true) ∧ (¬FrombufSpec (F := Nat) (edit (fun t => { t with uname := t.gname, gname := t.uname }) frombuf')) ∧ (¬FrombufSpec (F := Nat) (edit (fun t => { t with name := t.name.drop 2 }) frombuf')) ∧ (¬FrombufSpec (F := Nat) (edit (fun t => { t with offset := 512 }) frombuf')) ∧
    (¬FrombufSpec (F := Nat) fun W b e r dc => match frombuf' W b e r dc with | .error (.named "InvalidHeaderError" _) => .ok t0 | x => x) ∧ ¬FrombufSpec (F := Nat) fun W b e r dc => if b.length < 512 then .error (.named "TruncatedHeaderError" "truncated header") else frombuf' W b e r dc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · no fun H => old_read H false
  · no fun H => old_read H true
  · no fun H => old_read H true
  · no fun H => old_read H true
  · no fun H => ((H W0 L1 strictT true).2.2.2 kBad (by unfold Block.Ok; decide +kernel) (by decide +kernel)).1 (.named "InvalidHeaderError" "bad checksum") (by decide +kernel)
  · no fun H => (H W0 L1 strictT true).1
theorem frombuf_wrong : (¬FrombufIs (F := Nat) fun W b e r => frombuf' W b e r false) ∧ (¬FrombufIs (F := Nat) fun W b e r => frombuf' W b L1 r true) ∧ ¬FrombufIs (F := Nat) fun W b e r => frombuf' W (b.take 512) e r true := by
  refine ⟨?_, ?_, ?_⟩
  · no fun H => H W0 kOld.bytes L1 strictT
  · no fun H => H W0 (blockOf { i0 with name := some [200] }).bytes asciiT strictT
  · no fun H => H W0 (kOld.bytes ++ [0]) L1 strictT

/-! ### There and back -/

/-- All characters as they are, but none from 256 on -/
def W1 : Txt := { W0 with enc := fun _ _ s => if s.all (· < 256) = true then .ok s else .error (.named "UnicodeEncodeError" "no"), dec := fun _ _ b => .ok b }
theorem w1_bytes : (Txt.codec W1 L1 strictT).Bytes := by
  refine ⟨rfl, fun s b h c hc => ?_⟩
  have e : (Txt.codec W1 L1 strictT).enc s = if s.all (· < 256) = true then .ok s else .error (.named "UnicodeEncodeError" "no") := rfl
  rw [e] at h; split at h
  · next q => cases h; simpa using List.all_eq_true.1 q c hc
  · cases h
theorem w1_fits {s : T} {n : Nat} (h : s.all (· < 256) = true ∧ 0 ∉ s ∧ s.length ≤ n) : TextFits (Txt.codec W1 L1 strictT) s n := ⟨s, by show (if _ then _ else _) = _; rw [if_pos h.1], h.2.1, h.2.2, rfl⟩
theorem back_at {fits : Txt → T → T → Int → T → Prop} {w : Txt → TF → Int → T → T → Py B} {r : Txt → B → T → T → Py TF} (H : BackLaw Nat fits w r) (n : T) (hn : fits W1 L1 strictT 0 n) :
    ∃ b, w W1 { t0 with name := n, uname := some (cs "u") } 0 L1 strictT = .ok b ∧ ∃ ck : Int, r W1 b L1 strictT = .ok { t0 with name := n, uname := some (cs "u"), chksum := ck } := by
  obtain ⟨b, h1, _, m, ck, h2, h3⟩ := H W1 L1 strictT 0 { t0 with name := n, uname := some (cs "u") } 420 0 0 0 (cs "u") [] (.inl rfl) rfl rfl rfl rfl rfl rfl w1_bytes rfl hn (show TextFits _ [] 100 from w1_fits (by decide)) (w1_fits (by decide)) (w1_fits (by decide)) (by decide) (by decide) (show InField 12 0 0 by decide) (by decide) (fun h => absurd (show isDevB [48] = true from h) (by decide)) rfl (show ∀ c ∈ ([48] : B), c < 256 by decide) (show ([48] : B) ∉ ([[83], [76], [75]] : List B) by decide) (fun h => absurd (show ([48] : B) = [0] from h) (by decide))
  replace h2 : m = n := (if_neg (show ¬([48] : B) = [53] by decide)).mp h2
  subst h2; exact ⟨b, h1, ck, h3⟩
/-- What the two functions give for a member, but for the checksum -/
def trip (w : Txt → TF → Int → T → T → Py B) (r : Txt → B → T → T → Py TF) (n : T) : Py TF := (w W1 { t0 with name := n, uname := some (cs "u") } 0 L1 strictT >>= fun b => r W1 b L1 strictT).map fun t => { t with chksum := 0 }
theorem trip_at {fits : Txt → T → T → Int → T → Prop} {w : Txt → TF → Int → T → T → Py B} {r : Txt → B → T → T → Py TF} (H : BackLaw Nat fits w r) (n : T) (hn : fits W1 L1 strictT 0 n) : trip w r n = .ok { t0 with name := n, uname := some (cs "u"), chksum := 0 } := by
  obtain ⟨b, h1, ck, h2⟩ := back_at H n hn
  unfold trip; rw [h1]; show (r W1 b L1 strictT).map _ = _; rw [h2]; rfl
theorem long_fits : NameFits W1 L1 strictT 0 (cs "p/" ++ aa 100) := .inr ⟨rfl, cs "p/" ++ aa 100, cs "p", aa 100, by decide +kernel, by decide +kernel, by decide +kernel, w1_fits (by decide +kernel), w1_fits (by decide +kernel), by decide +kernel⟩
theorem back_wrong : (¬BackLaw Nat NameFits tobuf fun W b e r => (frombuf W b e r).map fun t => { t with uname := t.gname }) ∧ (¬BackLaw Nat NameFits (fun W t f e r => tobuf W { t with name := t.name.take 100 } f e r) frombuf) ∧ ¬BackLaw Nat NameFits tobuf fun W b e r => frombuf W (b.take 345 ++ List.replicate 167 0) e r := by
  refine ⟨?_, ?_, ?_⟩
  · no fun H => trip_at H (cs "f") (.inl (w1_fits (by decide)))
  · no fun H => trip_at H _ long_fits
  · no fun H => trip_at H _ long_fits
/-- The name has room as `_posix_split_name` sees it: the first part may be empty. -/
def NameRoom (W : Txt) (e er : T) (fmt : Int) (n : T) : Prop := TextFits (W.codec e er) n 100 ∨ fmt = 0 ∧ ∃ b p m, W.enc e er n = .ok b ∧ 100 < b.length ∧ posixSplit W n e er = .ok (p, m) ∧ TextFits (W.codec e er) p 155 ∧ TextFits (W.codec e er) m 100
def BackSlash : Prop := BackLaw Nat NameRoom tobuf frombuf
theorem backSlash_refuted : ¬BackSlash := by
  no fun H => trip_at H (47 :: aa 100) (.inr ⟨rfl, 47 :: aa 100, [], aa 100, by decide +kernel, by decide +kernel, by decide +kernel, w1_fits (by decide +kernel), w1_fits (by decide +kernel)⟩)
theorem headerLaw_wrong : (¬HeaderLaw Nat (fun W i f e r => createHeader W (swapN i) f e r) frombuf') ∧ ¬HeaderLaw Nat createHeader fun W b e r dc => (frombuf' W b e r dc).map fun t => { t with devmajor := 0 } := by
  have go : ∀ {w : Txt → Info → Int → T → T → Py B} {r : Txt → B → T → T → Bool → Py TF}, HeaderLaw Nat w r → (w W1 ⟨some (cs "f"), some (some 0), some (.int 0), some (.int 0), some (.int 0), some (.int 0), some 0, some (some [51]), some [], some (some (cs "u")), some (some []), some 5, some 6, some posixMagic, some []⟩ 0 L1 strictT >>= fun b => r W1 b L1 strictT true).map (fun t => { t with chksum := 0 }) = .ok (readBack true (cs "f") [] 0 0 0 0 0 [51] [] (cs "u") [] 5 6 0) := by
    intro w r H
    obtain ⟨b, h1, _, ck, h2⟩ := H W1 L1 strictT 0 (cs "f") [] (cs "u") [] [] 0 0 0 0 0 5 6 (some 0) [51] posixMagic w1_bytes (w1_fits (by decide)) (w1_fits (by decide)) (w1_fits (by decide)) (w1_fits (by decide)) (w1_fits (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide)
    rw [h1]; show (r W1 b L1 strictT true).map _ = _; rw [h2 true]; rfl
  exact ⟨by no fun H => go H, by no fun H => go H⟩
end PyLean.TextLibs.Ta
