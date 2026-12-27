import PyLean.TextLibs.Et.C14n
import PyLean.TextLibs.Et.LawBase

/-! What the escapes make of a text: no `<` is left, and each reference in it stands for the character that was there. -/

namespace PyLean.TextLibs.Et

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lh (tryX_ok)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-- The text with `r` for each `c` -/
def putFor (c : Nat) (r t : T) : T := t.flatMap fun x => if x = c then r else [x]
/-- The world of the escapes: `c in text` and `text.replace(c, r)` for one character `c` -/
def escW (σ : Type) : World (Q σ) Z := { base σ with
  test := fun m a => match m, a with
    | "_ in _", [.str [c], .str t] => give (t.contains c)
    | m, a => (base σ).test m a
  call := fun m a => match m, a with
    | "_.replace(_, _)", [.str t, .str [c], .str r] => give (.str (putFor c r t))
    | m, a => (base σ).call m a }
theorem putFor_id {c : Nat} {r : T} : ∀ {t : T}, t.contains c = false → putFor c r t = t
  | [], _ => rfl
  | x :: t, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have := putFor_id (r := r) h.2
    unfold putFor at this ⊢
    rw [List.flatMap_cons, this, ite_eq_right (fun e => h.1 e.symm)]; rfl
/-- The pairs as the statement of the function has them, and the characters that they stand for -/
theorem escape_run {σ : Type} (s : Q σ) : ∀ (l : List (String × String)) (l' : List (Nat × T)) (t : T), l.map (fun p => (cs p.1, cs p.2)) = l'.map (fun p => ([p.1], p.2)) →
    escapeWith (escW σ) l (.str t) s = (.ok (.str (l'.foldl (fun t p => putFor p.1 p.2 t) t)), s)
  | [], [], t, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | (c, r) :: l, (k, r') :: l', t, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h⟩ := h
    unfold escapeWith
    have hs : ∀ (c : String), (escW σ).s c = .str (cs c) := fun _ => rfl
    rw [hs, hs, h1, h2]
    refine (bind_ok (s' := s) (a := some (Z.str (putFor k r' t))) (tryX_ok ?_)).trans (escape_run s l l' _ h)
    refine (bind_ok (s' := s) (a := t.contains k) rfl).trans ?_
    cases e : t.contains k with
    | true => rfl
    | false => rw [ite_eq_right Bool.false_ne_true, putFor_id e]; rfl

/-! ### References -/

/-- The text that an escaped text stands for; None if it has an `&` that does not begin one of these references -/
def unesc : T → Option T
  | [] => some []
  | 38 :: 97 :: 109 :: 112 :: 59 :: r => (unesc r).map (38 :: ·)
  | 38 :: 108 :: 116 :: 59 :: r => (unesc r).map (60 :: ·)
  | 38 :: 103 :: 116 :: 59 :: r => (unesc r).map (62 :: ·)
  | 38 :: 113 :: 117 :: 111 :: 116 :: 59 :: r => (unesc r).map (34 :: ·)
  | 38 :: 35 :: 49 :: 51 :: 59 :: r => (unesc r).map (13 :: ·)
  | 38 :: 35 :: 49 :: 48 :: 59 :: r => (unesc r).map (10 :: ·)
  | 38 :: 35 :: 48 :: 57 :: 59 :: r => (unesc r).map (9 :: ·)
  | 38 :: 35 :: 120 :: 68 :: 59 :: r => (unesc r).map (13 :: ·)
  | 38 :: 35 :: 120 :: 65 :: 59 :: r => (unesc r).map (10 :: ·)
  | 38 :: 35 :: 120 :: 57 :: 59 :: r => (unesc r).map (9 :: ·)
  | x :: r => if x = 38 then none else (unesc r).map (x :: ·)
theorem unesc_plain {x : Nat} (h : x ≠ 38) (r : T) : unesc (x :: r) = (unesc r).map (x :: ·) := by
  rw [unesc.eq_def]; split <;> simp_all
/-- An escape as a function of one character -/
def esc1 (l : List (Nat × T)) (x : Nat) : T := match l.lookup x with | some r => r | none => [x]
theorem putFor_append (c : Nat) (r a b : T) : putFor c r (a ++ b) = putFor c r a ++ putFor c r b := by unfold putFor; rw [List.flatMap_append]
theorem fold_append (l : List (Nat × T)) : ∀ a b : T, l.foldl (fun t p => putFor p.1 p.2 t) (a ++ b) = l.foldl (fun t p => putFor p.1 p.2 t) a ++ l.foldl (fun t p => putFor p.1 p.2 t) b := by
  induction l with
  | nil => intro _ _; rfl
  | cons p l ih => intro a b; simp only [List.foldl_cons]; rw [putFor_append, ih]
theorem fold_nil (l : List (Nat × T)) : l.foldl (fun t p => putFor p.1 p.2 t) [] = [] := by induction l with | nil => rfl | cons p l ih => simpa [putFor] using ih
theorem fold_other {l : List (Nat × T)} {x : Nat} (h : ∀ p ∈ l, p.1 ≠ x) : l.foldl (fun t p => putFor p.1 p.2 t) [x] = [x] := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have := h p List.mem_cons_self
    simp only [List.foldl_cons]; rw [show putFor p.1 p.2 [x] = [x] by simp [putFor, Ne.symm this]]; exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
theorem lookup_other {l : List (Nat × T)} {x : Nat} (h : ∀ p ∈ l, p.1 ≠ x) : l.lookup x = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have := h p List.mem_cons_self
    rw [show p = (p.1, p.2) from rfl, List.lookup_cons, show (x == p.1) = false by simpa using Ne.symm this]; exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)
/-- The replacements one after the other do for each character what the table says. -/
theorem fold_eq {l : List (Nat × T)} (h : ∀ p ∈ l, l.foldl (fun t p => putFor p.1 p.2 t) [p.1] = esc1 l p.1) : ∀ t : T, l.foldl (fun t p => putFor p.1 p.2 t) t = t.flatMap (esc1 l)
  | [] => fold_nil l
  | x :: t => by
    have h1 : l.foldl (fun t p => putFor p.1 p.2 t) [x] = esc1 l x := by
      by_cases hx : ∃ p ∈ l, p.1 = x
      · obtain ⟨p, hp, rfl⟩ := hx; exact h p hp
      · rw [fold_other (fun p hp e => hx ⟨p, hp, e⟩), esc1, lookup_other (fun p hp e => hx ⟨p, hp, e⟩)]
    rw [show x :: t = [x] ++ t from rfl, fold_append, h1, fold_eq h t]; rfl
def cdataT : List (Nat × T) := [(38, cs "&amp;"), (60, cs "&lt;"), (62, cs "&gt;")]
def attribT : List (Nat × T) := [(38, cs "&amp;"), (60, cs "&lt;"), (62, cs "&gt;"), (34, cs "&quot;"), (13, cs "&#13;"), (10, cs "&#10;"), (9, cs "&#09;")]
def htmlT : List (Nat × T) := [(38, cs "&amp;"), (62, cs "&gt;"), (34, cs "&quot;")]
def cdataC : List (Nat × T) := [(38, cs "&amp;"), (60, cs "&lt;"), (62, cs "&gt;"), (13, cs "&#xD;")]
def attribC : List (Nat × T) := [(38, cs "&amp;"), (60, cs "&lt;"), (34, cs "&quot;"), (9, cs "&#x9;"), (10, cs "&#xA;"), (13, cs "&#xD;")]
/-- A table that has `&`, and whose texts are references for the characters -/
def Refs (l : List (Nat × T)) : Prop := (l.lookup 38).isSome = true ∧ ∀ p ∈ l, ∀ r, unesc (p.2 ++ r) = (unesc r).map (p.1 :: ·)
theorem lookup_mem {l : List (Nat × T)} {x : Nat} {r : T} (h : l.lookup x = some r) : (x, r) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    rw [show p = (p.1, p.2) from rfl, List.lookup_cons] at h
    split at h
    · next e => simp at e h; subst e; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)
theorem unesc_esc {l : List (Nat × T)} (hl : Refs l) : ∀ t : T, unesc (t.flatMap (esc1 l)) = some t
  | [] => rfl
  | x :: t => by
    rw [List.flatMap_cons]; unfold esc1; split
    · next r e => rw [hl.2 (x, r) (lookup_mem e)]; have := unesc_esc hl t; unfold esc1 at this; rw [this]; rfl
    · next e =>
      have : x ≠ 38 := by rintro rfl; have h := hl.1; rw [e] at h; simp at h
      have ih := unesc_esc hl t
      show unesc (x :: t.flatMap (esc1 l)) = _
      rw [unesc_plain this, ih]; rfl
theorem not_in_esc {l : List (Nat × T)} {c : Nat} (h1 : (l.lookup c).isSome = true) (h2 : ∀ p ∈ l, c ∉ p.2) (t : T) : c ∉ t.flatMap (esc1 l) := by
  intro h
  obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h
  unfold esc1 at h; split at h
  · next r e => exact h2 _ (lookup_mem e) h
  · next e => simp at h; subst h; rw [e] at h1; simp at h1
theorem none_in_esc {l : List (Nat × T)} {out : List Nat} (h : ∀ c ∈ out, (l.lookup c).isSome = true ∧ ∀ p ∈ l, c ∉ p.2) (t : T) : ∀ c ∈ out, c ∉ t.flatMap (esc1 l) := fun c hc => not_in_esc (h c hc).1 (h c hc).2 t
theorem refs_cdata : Refs cdataT := ⟨rfl, by intro p hp r; simp only [cdataT, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl⟩
theorem refs_attrib : Refs attribT := ⟨rfl, by intro p hp r; simp only [attribT, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
theorem refs_html : Refs htmlT := ⟨rfl, by intro p hp r; simp only [htmlT, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> rfl⟩
theorem refs_cdataC : Refs cdataC := ⟨rfl, by intro p hp r; simp only [cdataC, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> rfl⟩
theorem refs_attribC : Refs attribC := ⟨rfl, by intro p hp r; simp only [attribC, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl⟩
theorem cdata_run {σ : Type} (t : T) (s : Q σ) : escapeCdata (escW σ) (.str t) s = (.ok (.str (t.flatMap (esc1 cdataT))), s) := by
  rw [show escapeCdata (escW σ) = escapeWith (escW σ) cdataPairs from rfl, escape_run s cdataPairs cdataT t (by decide), fold_eq (by decide)]
theorem attrib_run {σ : Type} (t : T) (s : Q σ) : escapeAttrib (escW σ) (.str t) s = (.ok (.str (t.flatMap (esc1 attribT))), s) := by
  rw [show escapeAttrib (escW σ) = escapeWith (escW σ) attribPairs from rfl, escape_run s attribPairs attribT t (by decide), fold_eq (by decide)]
theorem html_run {σ : Type} (t : T) (s : Q σ) : escapeAttribHtml (escW σ) (.str t) s = (.ok (.str (t.flatMap (esc1 htmlT))), s) := by
  rw [show escapeAttribHtml (escW σ) = escapeWith (escW σ) htmlPairs from rfl, escape_run s htmlPairs htmlT t (by decide), fold_eq (by decide)]
theorem cdataC_run {σ : Type} (t : T) (s : Q σ) : escapeCdataC14n (escW σ) (.str t) s = (.ok (.str (t.flatMap (esc1 cdataC))), s) := by
  rw [show escapeCdataC14n (escW σ) = escapeWith (escW σ) c14nCdataPairs from rfl, escape_run s c14nCdataPairs cdataC t (by decide), fold_eq (by decide)]
theorem attribC_run {σ : Type} (t : T) (s : Q σ) : escapeAttribC14n (escW σ) (.str t) s = (.ok (.str (t.flatMap (esc1 attribC))), s) := by
  rw [show escapeAttribC14n (escW σ) = escapeWith (escW σ) c14nAttribPairs from rfl, escape_run s c14nAttribPairs attribC t (by decide), fold_eq (by decide)]
/-- The outcome of the escape `f` for any text: a text that `unesc` reads back as the first one, so each `&` in it begins a reference, and that has none of the characters `out`. -/
def Escapes (f : ∀ {U O : Type}, World U O → O → M U O O) (out : List Nat) : Prop :=
  ∀ t : T, ∃ e : T, f (escW Unit) (.str t) ((), []) = (.ok (.str e), ((), [])) ∧ unesc e = some t ∧ ∀ c ∈ out, c ∉ e
/-- For any text: the escape of text leaves no `<` and `>`; that of attributes no `<`, `>`, `"`, tab, LF and CR; that of HTML attributes no `>` and `"`; that of C14N text no `<`, `>` and CR; that of C14N attributes no `<`, `"`, tab, LF and CR. -/
def EscapeLaw : Prop := Escapes escapeCdata (cs "<>") ∧ Escapes escapeAttrib (cs "<>\"\t\n\r") ∧ Escapes escapeAttribHtml (cs ">\"") ∧ Escapes escapeCdataC14n (cs "<>\r") ∧ Escapes escapeAttribC14n (cs "<\"\t\n\r")
theorem escapeLaw_proven : EscapeLaw := by
  exact ⟨fun t => ⟨_, cdata_run t _, unesc_esc refs_cdata t, none_in_esc (by decide) t⟩, fun t => ⟨_, attrib_run t _, unesc_esc refs_attrib t, none_in_esc (by decide) t⟩, fun t => ⟨_, html_run t _, unesc_esc refs_html t, none_in_esc (by decide) t⟩,
    fun t => ⟨_, cdataC_run t _, unesc_esc refs_cdataC t, none_in_esc (by decide) t⟩, fun t => ⟨_, attribC_run t _, unesc_esc refs_attribC t, none_in_esc (by decide) t⟩⟩
end PyLean.TextLibs.Et
