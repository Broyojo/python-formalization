import PyLean.TextLibs.Zm.Laws
import PyLean.TextLibs.Zm.PutWrong

/-! Wrong functions for the laws of an archive that is written. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)

/-- After a call that raises nothing, the law speaks of the state. -/
theorem member_no (f : ∀ {U O P Mt : Type}, ZW U O P Mt → T ⊕ Nat → T ⊕ B → Option Int → Option Int → Z U Unit) (s : Zip × Fl) (n : T) (hs : Sound s.1) (h : (f zw (.inl n) (.inr [1]) none none s).1 = .ok ())
    (hn : ¬((f zw (.inl n) (.inr [1]) none none s).2.1.files = s.1.files ++ [s.1.objs.length] ∧ (getinfo n (f zw (.inl n) (.inr [1]) none none s).2).1 = .ok s.1.objs.length ∧ (f zw (.inl n) (.inr [1]) none none s).2.1.writing = false)) (hc : sanitize posix n = n) : ¬MemberLaw f := by
  intro L
  have := L Fl Nat T Nat zw (.inl n) (.inr [1]) none none s (f zw (.inl n) (.inr [1]) none none s).2 hs (fun q h => by cases h) (Prod.ext h rfl)
  dsimp only at this
  have e : (zw).os = posix := rfl
  rw [e, hc] at this
  exact hn ⟨this.2.1, this.2.2.2.1, this.2.2.2.2.2.2.1⟩
instance (z : Zip) : Decidable (Sound z) := inferInstanceAs (Decidable (∀ q ∈ z.files, q < z.objs.length))
/-- `writestr`: the second member of a name takes the place of the first; `getinfo` gives the first; the new member is put in front; the archive stays locked; nothing is written. -/
theorem member_wrong : ¬MemberLaw (fun W t d c l => do let z ← self_; writestr W t d c l; let y ← self_; if (z.names.lookup (y.obj (y.files.getLastD 0)).name).isSome = true then set_ fun y => { y with files := y.files.filter fun q => q = y.files.getLastD 0 ∨ (y.obj q).name ≠ (y.obj (y.files.getLastD 0)).name }) ∧
    ¬MemberLaw (fun W t d c l => do let z ← self_; writestr W t d c l; set_ fun y => { y with names := z.names ++ y.names.filter fun p => (z.names.lookup p.1).isNone }) ∧
    ¬MemberLaw (fun W t d c l => do let z ← self_; writestr W t d c l; set_ fun y => { y with files := y.files.drop z.files.length ++ z.files }) ∧
    ¬MemberLaw (fun W t d c l => do writestr W t d c l; set_ fun y => { y with writing := true }) ∧ ¬MemberLaw (fun _ _ _ _ _ => pure ()) :=
  ⟨member_no _ ao [97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), member_no _ ao [97] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), member_no _ ao [98] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    member_no _ ao [98] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), member_no _ ao [98] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
def busy : Zip × Fl := ({ (ao).1 with writing := true }, fl [])
/-- `close` that closes the archive under a writer, that only does nothing, or that waits for the writer by freeing the archive, is refused by the law. -/
theorem busy_wrong : ¬BusyLaw (fun W => do set_ fun z => { z with writing := false }; zClose W) ∧ ¬BusyLaw (fun _ => pure ()) ∧ ¬BusyLaw (fun W => do set_ fun z => { z with fp := none }; raise (.valueError "Can't close the ZIP file while there is an open writing handle on it. Close the writing handle before closing the zip.")) := by
  have key : ∀ cl : (∀ {U O P Mt : Type}, ZW U O P Mt → Z U Unit), cl zw busy ≠ (.error (.valueError "Can't close the ZIP file while there is an open writing handle on it. Close the writing handle before closing the zip."), busy) → ¬BusyLaw cl :=
    fun cl h L => h (L Fl Nat T Nat zw busy rfl (by decide +kernel)).1
  refine ⟨key _ fun h => ?_, key _ fun h => ?_, key _ fun h => ?_⟩
  · exact absurd (congrArg Prod.fst h) (by decide +kernel)
  · exact absurd (congrArg Prod.fst h) (by decide +kernel)
  · exact absurd (congrArg (fun x => x.2.1.fp) h) (by decide +kernel)
/-- A `close` of the writer that frees the archive only when nothing is raised; one that does not free it; one that does not mark the writer as closed. -/
theorem free_wrong : ¬FreeLaw (fun W => do
      if (← self_).closed = true then return () else do
        set_ fun y => { y with closed := true }
        wrFinish W; wrLimits; wrHeader W
        set_ fun y => { y with files := y.files ++ [y.ref] }
        set_ fun y => { y with names := putName y.names y.info.name y.ref }
        set_ fun y => { y with writing := false }) ∧
    ¬FreeLaw (fun W => do let z ← self_; wrClose W; set_ fun y => { y with writing := z.writing }) ∧ ¬FreeLaw (fun W => do let z ← self_; wrClose W; set_ fun y => { y with closed := z.closed }) := by
  let w : Wr Nat := { info := file1, closed := false }
  refine ⟨fun L => ?_, fun L => ?_, fun L => ?_⟩
  · exact absurd (L Fl Nat T Nat (zw { fail := ["write"] }) w ({ (w1).1 with writing := true, seekable := false }, fl []) rfl).1 (by decide +kernel)
  · exact absurd (L Fl Nat T Nat zw w ({ (w1).1 with writing := true }, fl []) rfl).1 (by decide +kernel)
  · exact absurd (L Fl Nat T Nat zw w ({ (w1).1 with writing := true }, fl []) rfl).2.2.2.1 (by decide +kernel)
end PyLean.TextLibs.Zm
