import PyLean.TextLibs.Tar.RecLaw
import PyLean.TextLibs.Tar.ReadWrong

/-! Wrong functions for the record law. -/

set_option linter.unusedVariables false
set_option maxRecDepth 40000
namespace PyLean.TextLibs.Taf.Rw

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta PyLean.TextLibs.Taf
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- One file, which is its bytes; every other gives as many bytes 1 as are asked for. -/
def dw : FileW B Unit where
  read _ n s := (.ok (List.replicate n.toNat 1), s)
  tell _ s := (.ok s.length, s)
  seek _ _ s := (.ok (), s)
  write _ b s := (.ok (), s ++ b)
  close _ s := (.ok (), s)
  err _ s := (.ok (), s)
  txt := { Pw.W2 with enc := fun e r s => if s.all (· < 256) = true then .ok s else .error (.named "UnicodeEncodeError" "no") }
  intB := Pw.dig
  isA := isa
def dt : TF Unit := { cls := cs "My", name := none, mode := cs "w", rawMode := cs "wb", fileobj := (), ext := false, stream := false, fmt := 0, dereference := false, ignoreZeros := false, encoding := L1, errors := strictT, pax := [], debug := 0, errorlevel := 1, copybufsize := none, closed := false, members := [], loaded := false, offset := 0, inodes := [], unames := [], gnames := [], first := none, made := 0 }
theorem dw_writing : Writing dw List.length (dt, ([] : B)) where
  disk := ⟨fun b u u' h => by cases h; simp, fun f n u b u' h => by cases h; refine ⟨rfl, fun h => ?_⟩; rw [List.length_replicate]; omega, fun f u u' h => by cases h; rfl⟩
  codec := fun e r s b h => by
    have h : (if s.all (· < 256) = true then Except.ok s else .error (.named "UnicodeEncodeError" "no") : Py B) = .ok b := h
    split at h
    · rename_i c; cases h; exact fun x hx => of_decide_eq_true (List.all_eq_true.1 c x hx)
    · cases h
  closed := rfl
  mode := by decide +kernel
  buf := fun x h => by cases h
  offset := rfl
  block := rfl
def l1 : List (TI Nat × Option Unit) := [({ tiInit (cs "a") with size := 3 }, some ())]
theorem l1_fine : ∀ x ∈ l1, 0 ≤ x.1.size ∧ Bytes x.1.type := by
  intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨by decide, show ∀ x ∈ ([48] : B), x < 256 by decide⟩
def both2 {α β : Type} : Py α → Py β → Bool | .ok _, .ok _ => true | _, _ => false
theorem both2_no {α β : Type} (y : Py α) (x : PyExc) : both2 y (.error x : Py β) = false := by cases y <;> rfl
/-- What the law says of one member of 3 bytes, for the lengths before the call, after it, and after `close` -/
theorem at_l1 {addf : ∀ {U F : Type}, FileW U F → TI Nat → Option F → AM U F Unit} {cl : ∀ {U F : Type}, FileW U F → AM U F Unit} (H : RecordLaw addf cl) :
    let r := puts List.length (addf dw) l1 (dt, ([] : B))
    let c := cl dw r.2
    both2 r.1 c.1 = true → r.2.2.length % 512 = 0 ∧ r.2.1.offset = r.2.2.length ∧ c.2.2.length % 10240 = 0 ∧ r.2.2.length + 1024 ≤ c.2.2.length ∧ c.2.2.length < r.2.2.length + 1024 + 10240 := by
  intro r c h
  have hr : ∃ ns, puts List.length (addf dw) l1 (dt, ([] : B)) = (.ok ns, r.2) := by
    rcases e : puts List.length (addf dw) l1 (dt, ([] : B)) with ⟨x | ns, s⟩
    · have : r.1 = .error x := by show (puts List.length (addf dw) l1 (dt, ([] : B))).1 = _; rw [e]
      rw [this] at h; cases h
    · exact ⟨ns, by show _ = (_, (puts List.length (addf dw) l1 (dt, ([] : B))).2); rw [e]⟩
  obtain ⟨ns, hr⟩ := hr
  obtain ⟨_, h2, h3, h4⟩ := H B Unit dw List.length _ dw_writing l1 l1_fine ns _ hr
  have hc : cl dw r.2 = (.ok (), c.2) := by
    rcases e : cl dw r.2 with ⟨x | u, s⟩
    · have : c.1 = .error x := by show (cl dw r.2).1 = _; rw [e]
      rw [this, both2_no] at h; cases h
    · show _ = (_, (cl dw r.2).2); rw [e]
  have h5 := h4 _ hc
  exact ⟨h2, h3, h5⟩
/-- `addfile` without the bytes 0 behind the data; `addfile` whose offset does not count the data; `close` that writes nothing; `close` that does not count its 1024 bytes for the end of the record; `close` that always writes a whole record behind -/
theorem recordLaw_wrong :
    (¬RecordLaw (fun W t f => match f with | none => addfile W t none | some f => (do addfile W { t with size := 0 } none; let s ← self_; low (copyfileobj (pair W f s.fileobj) (.named "OSError") (some t.size) none))) close) ∧
    (¬RecordLaw (fun W t f => (do let o := (← self_).offset; addfile W t f; set_ fun s => { s with offset := o + 512 })) close) ∧
    (¬RecordLaw addfile fun W => (do set_ fun s => { s with closed := true }; closeOwn W)) ∧
    (¬RecordLaw addfile fun W => (do low (W.write (← self_).fileobj (zeros 1024)); let s ← self_; low (W.write s.fileobj (zeros (10240 - s.offset.fmod 10240))); closeOwn W)) ∧
    ¬RecordLaw addfile fun W => (do close W; low (W.write (← self_).fileobj (zeros 10240))) :=
  ⟨fun H => absurd (at_l1 H (by decide +kernel)) (by decide +kernel), fun H => absurd (at_l1 H (by decide +kernel)) (by decide +kernel), fun H => absurd (at_l1 H (by decide +kernel)) (by decide +kernel),
   fun H => absurd (at_l1 H (by decide +kernel)) (by decide +kernel), fun H => absurd (at_l1 H (by decide +kernel)) (by decide +kernel)⟩
end PyLean.TextLibs.Taf.Rw
