import PyLean.TextLibs.Dom.MendFind
import PyLean.TextLibs.Dom.Refute

/-! `Document.getElementById` (Lib/xml/dom/minidom.py:1755-1811): wrong functions that the law excludes, and two statements that are false of minidom -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- The document 0 with `<a><b k="v"/></a>`; the attribute 3 is an ID by setIdAttribute if b. -/
def twoIds (nm : T) (b : Bool) : H := heap [{ ty := 9, kids := [1], count := if b then 1 else 0 }, { ty := 1, name := cs "a", doc := some 0, parent := some 0, kids := [2] },
  { ty := 1, name := cs "b", doc := some 0, parent := some 1, attrs := some [(nm, 3)], attrsNS := some [((none, some nm), 3)], magic := if b then 1 else 0 }, { ty := 2, name := nm, data := cs "v", isId := b, doc := some 0, owner := some 2 }]
/-- The DTD declares the attribute k of the elements b as an ID. -/
def infB : Infs := fun e => if e = 2 then some (· = cs "k") else none
def noInf : Infs := fun _ => none
theorem under_two {nm : T} {b : Bool} {e : Nat} (u : Under (twoIds nm b) 1 e) : e = 1 ∨ e = 2 := by
  induction u with
  | refl => exact .inl rfl
  | step p c _ hc ih =>
    rcases ih with rfl | rfl
    · have : c ∈ [2] := by cases b <;> exact hc
      exact .inr (List.mem_singleton.1 this)
    · have : c ∈ ([] : List Nat) := by cases b <;> exact hc
      cases this
theorem hasId_two {inf : Infs} {nm : T} {b : Bool} {e : Nat} {v : T} (he : e = 1 ∨ e = 2) (h : HasId inf (twoIds nm b) e v) : e = 2 ∧ IsIdAttr inf (twoIds nm b) 2 3 := by
  obtain ⟨a, ha, hi, _⟩ := h
  rcases he with rfl | rfl
  · have : a ∈ ([] : List Nat) := by cases b <;> exact ha
    cases this
  · have : a ∈ [3] := by cases b <;> exact ha
    rw [List.mem_singleton.1 this] at hi; exact ⟨rfl, hi⟩
theorem two_state {has : Bool} {inf : Infs} {nm : T} {b : Bool} (i1 : inf 1 = none) (i2 : inf 2 = none ∨ b = false) (hi : has = false → b = false → ¬ IsIdAttr inf (twoIds nm b) 2 3) : State has inf (twoIds nm b) 0 1 := by
  refine ⟨fun v e he => ?_, .inl ⟨?_, ?_⟩, fun h1 h2 e v hu hh => ?_, fun e hu => ?_, ⟨2, ?_⟩⟩
  · have : (none : Option Nat) = some e := by cases b <;> exact he
    cases this
  · cases b <;> rfl
  · cases b <;> rfl
  · have q : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd h2 (by show ¬ (1 : Int) = 0; decide)
    exact hi h1 q (hasId_two (under_two hu) hh).2
  · rcases under_two hu with rfl | rfl
    · refine ⟨fun _ => ?_, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
      · cases b <;> rfl
      · cases b <;> rfl
      all_goals rw [i1] at hf; cases hf
    · refine ⟨fun hn => ?_, ?_, fun f hf a ha => ?_, fun f hf => ?_, fun f hf => ?_⟩
      · have : [(nm, 3)] = ([] : List (T × Nat)) := by cases b <;> exact hn
        cases this
      · cases b <;> rfl
      · have : a ∈ [3] := by cases b <;> exact ha
        rw [List.mem_singleton.1 this]; cases b <;> rfl
      · refine Nat.le_trans (List.length_filter_le _ _) ?_; cases b <;> exact Nat.le_refl 1
      · rcases i2 with q | q
        · rw [q] at hf; cases hf
        · subst q; exact .inl rfl
  · have s2 : Size (twoIds nm b) [2] 1 := .cons 2 [] 0 0 (by cases b <;> exact .nil) .nil
    exact .cons 1 [] 1 0 (by cases b <;> exact s2) .nil
/-- If 3 is an ID, "v" must be found; if it is not, it must not. -/
theorem two_part {f : ById} (H : ByIdLaw f) {has : Bool} {inf : Infs} {nm : T} {b : Bool} (S : State has inf (twoIds nm b) 0 1) :
    ∃ n0, ∀ n, n0 ≤ n → ∃ r g, f has inf n 0 (cs "v") (twoIds nm b) = (.ok r, g) ∧ (IsIdAttr inf (twoIds nm b) 2 3 → r ≠ none) ∧ (¬ IsIdAttr inf (twoIds nm b) 2 3 → r = none) := by
  obtain ⟨n0, q⟩ := (H has inf 0 (cs "v") (twoIds nm b)).1 1 (by cases b <;> rfl) S
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨r, g, e, p1, p2, _⟩ := q n hn
  refine ⟨r, g, e, fun hi hr => p2 hr 2 (.step 1 2 .refl (by cases b <;> exact .head _)) ⟨3, by cases b <;> exact .head _, hi, by cases b <;> rfl⟩, fun hi => ?_⟩
  cases r with
  | none => rfl
  | some z => have := p1 z rfl; exact absurd (hasId_two (under_two this.1) this.2).2 hi
theorem set_id : IsIdAttr noInf (twoIds (cs "k") true) 2 3 := .inr rfl
theorem dtd_id : IsIdAttr infB (twoIds (cs "k") false) 2 3 := .inl ⟨_, rfl, by decide⟩
theorem not_id (nm : T) : ¬ IsIdAttr noInf (twoIds nm false) 2 3 := by rintro (⟨f, hf, _⟩ | h); · cases hf
                                                                       · have : false = true := h; cases this
/-- only the documentElement is looked at, not what is below it -/
theorem byId_wrong1 : ¬ ByIdLaw fun has inf n d id h => match docElem h d with
    | some r => look inf d r id h
    | none => getById has inf n d id h := fun H => by
  obtain ⟨n0, q⟩ := two_part H (two_state (has := false) (nm := cs "k") (b := true) (inf := noInf) rfl (.inl rfl) (fun _ h => by cases h))
  obtain ⟨r, g, e, p, _⟩ := q n0 (Nat.le_refl _)
  have t : some none = some r := congrArg (·.1.toOption) e
  exact p set_id (Option.some.inj t).symm
/-- each attribute with the name "id" is an ID, as in HTML -/
theorem byId_wrong2 : ¬ ByIdLaw fun has inf n d id h => getById true (fun _ => some (· = cs "id")) n d id h := fun H => by
  obtain ⟨n0, q⟩ := two_part H (two_state (has := false) (nm := cs "id") (b := false) (inf := noInf) rfl (.inl rfl) (fun _ _ => not_id _))
  obtain ⟨r, g, e, _, p⟩ := q (n0 + 3) (by omega)
  have t : some (some 2) = some r := congrArg (·.1.toOption) e
  rw [p (not_id _)] at t; cases t
/-- what the DTD declares is not looked at -/
theorem byId_wrong3 : ¬ ByIdLaw fun has inf n d id h => getById has noInf n d id h := fun H => by
  obtain ⟨n0, q⟩ := two_part H (two_state (has := true) (nm := cs "k") (b := false) (inf := infB) rfl (.inr rfl) (fun h => by cases h))
  obtain ⟨r, g, e, p, _⟩ := q (n0 + 3) (by omega)
  have t : some none = some r := congrArg (·.1.toOption) e
  exact p dtd_id (Option.some.inj t).symm
/-- if the document has no infos, None at once, although setIdAttribute has made IDs -/
theorem byId_wrong4 : ¬ ByIdLaw fun has inf n d id h => if has = false then (.ok none, h) else getById has inf n d id h := fun H => by
  obtain ⟨n0, q⟩ := two_part H (two_state (has := false) (nm := cs "k") (b := true) (inf := noInf) rfl (.inl rfl) (fun _ h => by cases h))
  obtain ⟨r, g, e, p, _⟩ := q n0 (Nat.le_refl _)
  have t : some none = some r := congrArg (·.1.toOption) e
  exact p set_id (Option.some.inj t).symm
/-- a document without a documentElement gives None and no error -/
theorem byId_wrong5 : ¬ ByIdLaw fun has inf n d id h => if docElem h d = none then (.ok none, h) else getById has inf n d id h := fun H => by
  have q := ((H true noInf 0 [] (heap [{ ty := 9 }])).2 rfl rfl 0).1 (.inl rfl) rfl
  have t := congrArg (·.1.toOption) q
  revert t; decide

/-! ### Two statements that are false -/
/-- If a document has a documentElement, no error comes. -/
def NoIdError : Prop := ∀ (has : Bool) (inf : Infs) (n d : Nat) (id : T) (h : H), docElem h d ≠ none → ∀ e, (getById has inf n d id h).1 = .error e → e = outOfFuel
/-- `<!DOCTYPE a [<!ATTLIST a id ID #IMPLIED>]><a xmlns:p="u" id="i"/>`: the DTD has declared an attribute of a, and the first one that is looked at is in a namespace. -/
theorem noIdError_refuted : ¬ NoIdError := fun H => by
  have q := H true (fun e => if e = 1 then some (· = cs "id") else none) 2 0 (cs "i") (heap [{ ty := 9, kids := [1] }, { ty := 1, name := cs "a", doc := some 0, parent := some 0, attrs := some [(cs "xmlns:p", 2)], attrsNS := some [((some (cs "http://www.w3.org/2000/xmlns/"), some (cs "p")), 2)] },
    { ty := 2, name := cs "xmlns:p", ns := some (cs "http://www.w3.org/2000/xmlns/"), data := cs "u", doc := some 0, owner := some 1 }]) (by decide) isIdNSErr rfl
  revert q; decide
/-- An Element whose attribute the DTD declares as an ID is found by its value. -/
def DeclaredFound : Prop := ∀ (inf : Infs) (d root : Nat) (id : T) (h : H), docElem h d = some root → (h.nd d).stack = none → (h.nd d).cache = [] →
  (∀ e, (h.nd e).magic = (((attrsOf h e).map (·.2)).filter fun a => (h.nd a).isId).length ∧ ∀ a ∈ (attrsOf h e).map (·.2), full (h.nd a).ns = false) →
  (∃ f, inf root = some f ∧ ∃ a ∈ (attrsOf h root).map (·.2), f (h.nd a).name = true ∧ (h.nd a).data = id) → ∃ n g, getById true inf n d id h = (.ok (some root), g)
/-- `<!DOCTYPE a [<!ATTLIST a id ID #IMPLIED>]><a x="j" id="i"/>` after setIdAttribute("x"): the loop ends at x, since `_magic_id_nodes` is 1. -/
def missed : H := heap [{ ty := 9, kids := [1], count := 1 }, { ty := 1, name := cs "a", doc := some 0, parent := some 0, attrs := some [(cs "x", 2), (cs "id", 3)], attrsNS := some [((none, some (cs "x")), 2), ((none, some (cs "id")), 3)], magic := 1 },
  { ty := 2, name := cs "x", data := cs "j", isId := true, doc := some 0, owner := some 1 }, { ty := 2, name := cs "id", data := cs "i", doc := some 0, owner := some 1 }]
theorem declaredFound_refuted : ¬ DeclaredFound := fun H => by
  obtain ⟨n, g, q⟩ := H (fun e => if e = 1 then some (· = cs "id") else none) 0 1 (cs "i") missed rfl rfl rfl (fun e => by
    match e with
    | 0 => exact ⟨rfl, by decide⟩
    | 1 => exact ⟨rfl, by decide⟩
    | 2 => exact ⟨rfl, by decide⟩
    | 3 => exact ⟨rfl, by decide⟩
    | k + 4 => exact ⟨rfl, fun a ha => by cases ha⟩) ⟨_, rfl, 3, by decide, by decide, by decide⟩
  have t : (getById true (fun e => if e = 1 then some (· = cs "id") else none) n 0 (cs "i") missed).1.toOption = some (some 1) := by rw [q]; rfl
  match n with
  | 0 => cases t
  | 1 => revert t; decide
  | k + 2 => have : some none = some (some 1) := t; cases this
end PyLean.TextLibs.Dom.Mend
