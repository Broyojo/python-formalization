import PyLean.CoreLibs.MimeMod.Spec
import PyLean.CoreLibs.MimeMod.Tape

/-! What the two tables of an object have to do with each other, apart from the code. -/

namespace PyLean.CoreLibs.MimeMod

open PyLean
open PyLean.CoreLibs.GettextMod (Str cs)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.GettextMod.Locale (addNew addNew_eq firsts)

/-- Each extension that has a type is in the list of this type. -/
def Coherent (d : DB) : Prop := ∀ strict ext type, (d.types strict).lookup ext = some type → ∃ l, (d.inv strict).lookup type = some l ∧ ext ∈ l

theorem mem_firsts : ∀ (l : List Str) (x : Str), x ∈ firsts l ↔ x ∈ l
  | [], _ => Iff.rfl
  | y :: l, x => by
    unfold firsts
    by_cases h : x = y <;> simp [h, mem_firsts l]
theorem mem_addNew (a b : List Str) (x : Str) : x ∈ addNew a b ↔ x ∈ a ∨ x ∈ b := by
  rw [addNew_eq]
  by_cases h : x ∈ a <;> simp [h, mem_firsts]
theorem lookup_types (d : DB) (type ext : Str) (b : Bool) (x : Str) : ((d.add type ext b).types b).lookup x = if x = ext then some type else (d.types b).lookup x := by
  rw [(add_holds d type ext b).2.2.2.2.1, lookup_put]
/-- The list of a type after `add`. -/
theorem lookup_inv (d : DB) (type ext : Str) (b : Bool) (t : Str) : ((d.add type ext b).inv b).lookup t =
    if t = type then some (let l := ((d.inv b).lookup type).getD []; if ext ∈ l then l else l ++ [ext]) else (d.inv b).lookup t := by
  obtain ⟨_, _, _, _, _, h1, h2⟩ := add_holds d type ext b
  cases c : (d.inv b).lookup type with
  | none => rw [h1 c, lookup_put]; simp
  | some l =>
    by_cases m : ext ∈ l
    · rw [(h2 l c).1 m]
      by_cases e : t = type
      · subst e; simp [c, m]
      · simp [e]
    · rw [(h2 l c).2 m, lookup_put]; simp [m]
theorem coherent_add (d : DB) (type ext : Str) (b : Bool) (h : Coherent d) : Coherent (d.add type ext b) := by
  intro c x t hx
  by_cases hc : c = b
  · subst hc
    rw [lookup_types] at hx
    rw [lookup_inv]
    by_cases e : x = ext
    · subst e
      rw [ite_eq_left rfl] at hx
      cases hx
      rw [ite_eq_left rfl]
      refine ⟨_, rfl, ?_⟩
      dsimp only
      split <;> simp [*]
    · rw [ite_eq_right e] at hx
      obtain ⟨l, h1, h2⟩ := h c x t hx
      by_cases et : t = type
      · subst et
        rw [ite_eq_left rfl, h1]
        refine ⟨_, rfl, ?_⟩
        dsimp only [Option.getD]
        split
        · exact h2
        · exact List.mem_append_left _ h2
      · rw [ite_eq_right et]; exact ⟨l, h1, h2⟩
  · have hc := not_eq hc
    subst hc
    obtain ⟨_, _, h1, h2, _⟩ := add_holds d type ext b
    rw [h1] at hx; rw [h2]; exact h _ x t hx

/-- `add_type`: the extension has the type now, and is in the list of the type; every other extension keeps its type; no list loses an extension; and if
each extension was in the list of its type before, it is so again. An object without entries is so. -/
def AddLaw : Prop :=
  Coherent {} ∧ ∀ (d : DB) (type ext : Str) (strict : Bool), let d' := d.add type ext strict
    (d'.types strict).lookup ext = some type ∧ (∃ l, (d'.inv strict).lookup type = some l ∧ ext ∈ l) ∧
    (∀ b x, ¬ (b = strict ∧ x = ext) → (d'.types b).lookup x = (d.types b).lookup x) ∧
    (∀ b t l x, (d.inv b).lookup t = some l → x ∈ l → ∃ l', (d'.inv b).lookup t = some l' ∧ x ∈ l') ∧
    (Coherent d → Coherent d')
theorem addLaw_proven : AddLaw := by
  refine ⟨fun _ _ _ h => (nomatch h), ?_⟩
  intro d type ext strict d'
  refine ⟨?_, ?_, fun b x h => ?_, fun b t l x h hx => ?_, coherent_add d type ext strict⟩
  · rw [lookup_types, ite_eq_left rfl]
  · rw [lookup_inv, ite_eq_left rfl]
    refine ⟨_, rfl, ?_⟩
    dsimp only
    split <;> simp [*]
  · by_cases hb : b = strict
    · subst hb; rw [lookup_types, ite_eq_right fun e => h ⟨rfl, e⟩]
    · rw [not_eq hb, (add_holds d type ext strict).2.2.1]
  · by_cases hb : b = strict
    · subst hb
      rw [lookup_inv]
      by_cases et : t = type
      · subst et
        rw [ite_eq_left rfl, h]
        refine ⟨_, rfl, ?_⟩
        dsimp only [Option.getD]
        split
        · exact hx
        · exact List.mem_append_left _ hx
      · rw [ite_eq_right et]; exact ⟨l, h, hx⟩
    · rw [not_eq hb] at h ⊢
      rw [(add_holds d type ext strict).2.2.2.1]; exact ⟨l, h, hx⟩

/-- A type that was guessed for a path gives the extension of this path back: for an object in which each extension is in the list of its type, and a type in
lower case, guess_all_extensions of the type has the extension that was looked up. -/
def GuessLaw : Prop := ∀ {ω F V : Type} (O : Ops ω F V) (r : Nat) (ext : Str) (strict : Bool) (enc e : Option Str) (t : Str) (s s1 : Mod ω V),
  Coherent (s.heap r) → O.lower t = t → look O r ext strict enc s = (.ok (some t, e), s1) →
  ∃ l, guessAll O r t strict s1 = (.ok l, s1) ∧ O.lower ext ∈ l
theorem guessLaw_proven : GuessLaw := by
  intro ω F V O r ext strict enc e t s s1 hc ht h
  have h := (look_iff O r ext strict enc s _).2 h.symm
  refine ⟨(s1.heap r).extensions (O.lower t) strict, rfl, ?_⟩
  rw [ht]
  have std : ∀ s1 : Mod ω V, (∃ l, ((s1.heap r).inv true).lookup t = some l ∧ O.lower ext ∈ l) → O.lower ext ∈ (s1.heap r).extensions t strict := by
    rintro s1 ⟨l, h1, h2⟩
    unfold DB.extensions
    dsimp only
    rw [h1]
    cases strict
    · exact (mem_addNew _ _ _).2 (.inl h2)
    · exact h2
  cases c : ((s.heap r).types true).lookup (O.lower ext) with
  | some t' => cases h.1 t' c; exact std s (hc _ _ _ c)
  | none =>
    cases strict
    · have h := (h.2 c).2 rfl
      have h1 : ((s.heap r).types false).lookup (O.lower ext) = some t := (congrArg Prod.fst (Except.ok.inj (congrArg Prod.fst h))).symm
      cases congrArg Prod.snd h
      obtain ⟨l, h2, h3⟩ := hc _ _ _ h1
      unfold DB.extensions
      dsimp only
      rw [h2]
      exact (mem_addNew _ _ _).2 (.inr h3)
    · exact absurd ((h.2 c).1 rfl) nofun

/-- The converse, as the docs have it: the extensions that guess_all_extensions gives for a type "would be mapped to the MIME type by guess_type()", for
every object that add_type made. -/
def ExtensionsLaw : Prop := ∀ (adds : List (Str × Str)) (t ext : Str), let d : DB := adds.foldl (fun (d : DB) (p : Str × Str) => d.add p.1 p.2 true) {}
  ext ∈ d.extensions t true → (d.types true).lookup ext = some t
theorem extensionsLaw_refuted : ¬ ExtensionsLaw := by
  intro h
  exact absurd (h [(cs "text/plain", cs ".txt"), (cs "a/b", cs ".txt")] (cs "text/plain") (cs ".txt") (by decide +kernel)) (by decide +kernel)
end PyLean.CoreLibs.MimeMod
